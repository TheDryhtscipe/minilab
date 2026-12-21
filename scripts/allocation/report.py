"""Validate the complete grids and compare policies within each sampling stream."""

import csv
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import product
from math import isfinite
from pathlib import Path
from statistics import mean

from forecast import TOLERANCES, grid, guard
from pydantic import BaseModel, ConfigDict, Field
from qkv.analyse import compare

GUIDES = ("local", "update", "loss")
ARMS = ("low", "fixed", *GUIDES)
SEEDS = range(31, 39)


class Record(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True, allow_inf_nan=False)


class Trial(Record):
    distance: float
    selection: float


class Probe(Record):
    step: int
    anchor: str
    fp_step: float
    fp_audit: float
    low_distance: float
    low_selection: float
    low_audit: float
    local: list[float]
    scores: list[Trial]
    audit: list[float]
    picks: dict[str, int]

    def values(self, metric: str) -> dict[str, float]:
        sites = range(6)
        if any(len(x) != 6 for x in (self.local, self.scores, self.audit)):
            raise ValueError("Missing candidate")
        expected = {
            "local": max(sites, key=self.local.__getitem__),
            "update": min(sites, key=lambda i: self.scores[i].distance),
            "loss": min(sites, key=lambda i: self.scores[i].selection),
        }
        if self.picks != expected:
            raise ValueError("Incorrect candidate selection")
        if metric == "audit":
            vals, low = self.audit, self.low_audit
        elif metric == "selection":
            vals, low = [s.selection for s in self.scores], self.low_selection
        elif metric == "distance":
            vals, low = [s.distance / self.low_distance for s in self.scores], 1.0
        else:
            raise ValueError("Unknown metric")
        return {
            **{r: vals[i] for r, i in self.picks.items()},
            "low": low,
            "fixed": vals[4],
            "random": mean(vals),
            "best": min(vals),
        }


class Endpoint(Record):
    route: str
    schedule: list[int]
    weights: str
    ce: float


class Run(Record):
    seed: int
    init: str
    initial_ce: float
    streams: list[str] = Field(min_length=4, max_length=4)
    probes: list[Probe]
    results: list[Endpoint]

    def endpoints(self) -> dict[str, float]:
        if [p.step for p in self.probes] != [0, 16, 32, 48] or self.init != self.probes[0].anchor:
            raise ValueError("Wrong calibration checkpoints")
        if sorted(r.route for r in self.results) != sorted(ARMS):
            raise ValueError("Incomplete policy grid")
        checks: dict[tuple[int, ...], tuple[str, float]] = {}
        for r in self.results:
            expected = (
                [-1] * 4
                if r.route == "low"
                else [4] * 4
                if r.route == "fixed"
                else [p.picks[r.route] for p in self.probes]
            )
            if r.schedule != expected:
                raise ValueError("Wrong applied schedule")
            outcome = r.weights, r.ce
            if checks.setdefault(tuple(expected), outcome) != outcome:
                raise ValueError("Identical schedules led to different states")
        return {r.route: r.ce for r in self.results}


def contrasts(rows: list[dict[str, float]]) -> None:
    print("Mean", {r: round(mean(z[r] for z in rows), 9) for r in rows[0]})
    for r in ("update", "loss"):
        for ref in ("local", "fixed", "low", "random"):
            if ref in rows[0]:
                delta, lo, hi, wins = compare([z[r] for z in rows], [z[ref] for z in rows])
                print(r, ref, f"{delta:.9f} [{lo:.9f}, {hi:.9f}] wins {wins}/{len(rows)}")


def verify_repeat(row: dict[str, str], endpoint: Endpoint | None) -> float:
    schedule = [int(x) for x in row["schedule"].split()]
    score = float(row["additional"])
    if (
        not isfinite(score)
        or score < 0
        or len(schedule) != 4
        or not isfinite(float(row["original"]))
    ):
        raise ValueError("Invalid replay values")
    if endpoint is not None:
        if (
            row["weights"] != endpoint.weights
            or schedule != endpoint.schedule
            or row["route"] != endpoint.route
            or float(row["original"]) != endpoint.ce
        ):
            raise ValueError("Divergent replay")
    elif row["route"] != "random" or any(i not in range(6) for i in schedule):
        raise ValueError("Invalid random replay")
    return score


def repeats(folder: Path, runs: list[Run]) -> None:
    values: dict[tuple[int, str], float] = {}
    hashes: set[str] = set()
    expected = {(r.seed, v.route): v for r in runs for v in r.results}
    with (folder / "repeat.csv").open() as f:
        for row in csv.DictReader(f):
            key = (int(row["seed"]), row["route"])
            if key in values:
                raise ValueError("Duplicate replay")
            hashes.add(row["validation"])
            values[key] = verify_repeat(row, expected.get(key))
    if (
        values.keys() != set(product(SEEDS, (*ARMS, "random")))
        or len(hashes) != 1
        or runs[0].streams[-1] in hashes
    ):
        raise ValueError("Incorrect additional validation grid")
    print("Additional validation")
    contrasts([{arm: values[s, arm] for arm in (*ARMS, "random")} for s in SEEDS])


def policies(folder: Path) -> None:
    runs = [Run.model_validate_json(p.read_bytes()) for p in sorted(folder.glob("*.json"))]
    if [r.seed for r in runs] != list(SEEDS):
        raise ValueError("Missing or extra seed")
    if any(len(set(r.streams)) != 4 for r in runs):
        raise ValueError("Invalid partition digests")
    if len({(r.init, r.initial_ce, r.streams[3]) for r in runs}) != 1:
        raise ValueError("Different starting states or endpoints")
    if len({r.streams[0] for r in runs}) != len(runs):
        raise ValueError("Repeated training stream")
    end = [r.endpoints() for r in runs]
    for route in GUIDES:
        print(route, sorted(Counter(p.picks[route] for r in runs for p in r.probes).items()))
    for metric in ("distance", "selection", "audit"):
        print(metric)
        grouped: list[dict[str, float]] = []
        for r in runs:
            scores = [p.values(metric) for p in r.probes]
            grouped.append({name: mean(v[name] for v in scores) for name in scores[0]})
        contrasts(grouped)
    print("Final FP32 validation")
    contrasts(end)
    repeats(folder, runs)


@dataclass(frozen=True)
class Forecast:
    tolerance: float
    predicted: int
    observed: int
    at_prediction: float
    with_guard: float

    def __post_init__(self) -> None:
        values = (self.tolerance, self.at_prediction, self.with_guard)
        if (
            not all(isfinite(v) and v >= 0 for v in values)
            or self.tolerance == 0
            or min(self.predicted, self.observed) < 0
        ):
            raise ValueError("Invalid forecast")


def grade(rows: list[Forecast]) -> dict[str, int]:
    deltas = [r.predicted - r.observed for r in rows]
    return {
        "n": len(rows),
        "exact": deltas.count(0),
        "short": sum(d < 0 for d in deltas),
        "high": sum(d > 0 for d in deltas),
        "worst_short": max(0, -min(deltas)),
        "worst_high": max(0, max(deltas)),
        "miss": sum(r.at_prediction > r.tolerance for r in rows),
        "guard_miss": sum(r.with_guard > r.tolerance for r in rows),
    }


def budgets(folder: Path, extra: bool = False) -> None:
    guards = misses = 0
    prefix = "extra_" if extra else ""
    rows: dict[tuple[str, str, float], Forecast] = {}
    for key in ("gpt2", "smol"):
        with (folder / f"{prefix}{key}.csv").open() as f:
            for row in csv.DictReader(f):
                tol = float(row["tolerance"])
                label = row["case"], row["plan"], tol
                if label in rows or label[0] not in grid(key, extra):
                    raise ValueError("Unexpected forecast record")
                pred, obs = int(row["predicted"]), int(row["observed"])
                if not (
                    0 <= obs <= int(row["sufficient"]) and 0 <= float(row["first_error"]) <= tol
                ):
                    raise ValueError("Invalid observation")
                rms = float(row["base_rms"])
                if not isfinite(rms) or rms < 0:
                    raise ValueError("Invalid RMS forecast")
                rows[label] = Forecast(
                    tol, pred, obs, float(row["at_prediction"]), float(row["with_guard"])
                )
                use = guard(rms, pred, tol)
                guards += use
                current = rows[label]
                misses += int((current.with_guard if use else current.at_prediction) > tol)
    expected = {
        (case, plan, tol)
        for case, tol in product(grid("gpt2", extra) | grid("smol", extra), TOLERANCES)
        for plan in ("tile", "joint", "tuned")
        if plan != "tuned" or case.endswith("qkv")
    }
    if rows.keys() != expected:
        raise ValueError("Unexpected forecast grid")
    print(prefix + "guard comparison", grade(list(rows.values())), guards, misses)
    if extra:
        return
    fresh = {k: r for k, r in rows.items() if k[2] != 0.01}
    print("All new thresholds", grade(list(fresh.values())))
    for model in ("gpt2", "smol"):
        print(model, grade([v for k, v in fresh.items() if k[0].startswith(model)]))
    for plan in ("tile", "joint", "tuned"):
        print(plan, grade([v for k, v in fresh.items() if k[1] == plan]))
    for tol in TOLERANCES:
        print(tol, grade([r for r in rows.values() if r.tolerance == tol]))


if __name__ == "__main__":
    root = Path(sys.argv[1])
    budgets(root)
    budgets(root, True)
    policies(root)
