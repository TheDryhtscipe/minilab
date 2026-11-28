"""The benchmark's pair list (build plan Task 18).

The curator writes only the pair list to the repo. This checks that the file is
a list of distinct domain pairs within the benchmark's limit, and nothing else.
"""

import json
from pathlib import Path

from pydantic import JsonValue

from minilab.cli import choose_pairs
from minilab.pipeline import BENCHMARK_MAX_PAIRS
from minilab.scheduler import canonical_pair

PAIRS_FILE = Path(__file__).resolve().parent.parent / "benchmark" / "pairs.json"


def _raw() -> JsonValue:
    assert PAIRS_FILE.is_file(), f"{PAIRS_FILE} is missing"
    return json.loads(PAIRS_FILE.read_text(encoding="utf-8"))


def test_pairs_file_holds_only_pairs_of_domain_names() -> None:
    raw = _raw()
    assert isinstance(raw, list) and raw
    for item in raw:
        assert isinstance(item, list) and len(item) == 2
        assert all(isinstance(d, str) for d in item)


def test_pairs_are_distinct_canonical_and_within_the_limit(tmp_path: Path) -> None:
    raw = _raw()
    assert isinstance(raw, list)
    pairs = choose_pairs(str(PAIRS_FILE), count=0, state_path=tmp_path / "s.json", seed=None)
    assert 1 <= len(pairs) <= BENCHMARK_MAX_PAIRS
    assert len(set(pairs)) == len(pairs)
    for item, pair in zip(raw, pairs, strict=True):
        assert isinstance(item, list)
        assert tuple(item) == canonical_pair(pair)
