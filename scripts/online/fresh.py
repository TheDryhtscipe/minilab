"""Apply the frozen gradient adjustment on additional windows and depths."""

import csv
import hashlib
import sys
from itertools import product
from pathlib import Path
from statistics import mean

import numpy as np
from panel import NATIVE, cast_grid, measure
from precision.probe import joint, limits
from transfer.ranks import read

LAST = {"14": 5, "70": 5, "160": 11, "smol": 29}
OFFSETS = (20480, 28672)


def cases() -> set[str]:
    return {
        f"{key}_{text}_{offset}_{layer}_{proj}"
        for key, last in LAST.items()
        for text, offset, layer, proj in product(
            ("play", "wiki"), OFFSETS, (last - 1, last), ("qkv", "up")
        )
    }


def score(source: Path, dest: Path) -> None:
    from small import predict

    with dest.open("x") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            [
                "case",
                "source",
                "format",
                "changed",
                "bits",
                "plan",
                "error",
                "rms",
                "lattice",
                "inside",
                "adjusted",
            ]
        )
        for key in sorted(cases()):
            fmt = NATIVE[key.split("_")[0]]
            path = source / f"{key}.npz"
            with path.open("rb") as file:
                digest = hashlib.file_digest(file, "sha256").hexdigest()
            with np.load(path, allow_pickle=False) as a:
                x, w, g = [a[k].astype(np.float64) for k in ("x", "w", "g")]
            if (
                not np.array_equal(w, cast_grid(w, fmt))
                or g.shape[0] != 256
                or (x.shape[1], g.shape[1]) != w.shape
            ):
                raise ValueError("Wrong format or shape")
            req = limits(x, 127, 32), limits(w, 127, 32), limits(g, 127, 32)
            for plan, (_, s, u) in (("joint", joint(req)), ("tile", req)):
                r = measure(g, w.T, u, s.T, fmt, 32)[1]
                pred, inside = predict(g, w, u, s, fmt, r.rms, r.lattice)
                out.writerow(
                    [key, digest, fmt, 0, r.bits, plan, r.error, r.rms, r.lattice, inside, pred]
                )
            f.flush()


def report(table: Path) -> None:
    from small import paired

    rows = read(table)
    if [(r["case"], r["plan"]) for r in rows] != list(product(sorted(cases()), ("joint", "tile"))):
        raise ValueError("Unexpected replication grid")
    sources: dict[str, str] = {}
    for row in rows:
        name = row["case"]
        if (
            sources.setdefault(name, row["source"]) != row["source"]
            or row["format"] != NATIVE[name.split("_")[0]]
        ):
            raise ValueError("Replication source mismatch")
    if len(set(sources.values())) != len(cases()):
        raise ValueError("Repeated capture")
    values = paired(rows, rows)
    groups = {"all": values}
    for key in LAST:
        groups[key] = [v for v in values if v.case.startswith(key + "_")]
    for proj in ("qkv", "up"):
        groups[proj] = [v for v in values if v.case.endswith("_" + proj)]
    for d, tag in enumerate(("last", "penultimate")):
        groups[tag] = [
            v for v in values if int(v.case.split("_")[3]) == LAST[v.case.split("_")[0]] - d
        ]
    for name, group in groups.items():
        print(
            name,
            len(group),
            round(mean(v.continuous for v in group) * 100, 4),
            round(mean(v.lattice for v in group) * 100, 4),
            round(mean(v.adjusted for v in group) * 100, 4),
            "worse",
            sum(v.adjusted > v.lattice for v in group),
        )
    print("largest adjusted error", max(values, key=lambda v: v.adjusted))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        score(Path(sys.argv[1]), Path(sys.argv[2]))
