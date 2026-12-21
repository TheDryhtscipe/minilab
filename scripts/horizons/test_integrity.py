"""Check that plausible table mutations cannot survive the published replay."""

import csv
from pathlib import Path
from shutil import copyfile

import pytest
from audit import explain
from outcome import report
from transfer.ranks import read

RESULTS = Path(__file__).parent / "results"


def alter(path: Path, column: str, value: str, index: int = 0) -> None:
    rows = read(path)
    rows[index][column] = value
    with path.open("w") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def test_decomposition_identity(tmp_path: Path) -> None:
    for name in ("terms.csv", "spacing.csv"):
        copyfile(RESULTS / name, tmp_path / name)
    alter(tmp_path / "terms.csv", "right_marginal", "0", 5)
    with pytest.raises(ValueError, match="identity"):
        explain(tmp_path)


@pytest.mark.parametrize(
    ("file", "field", "error"),
    [("calibration.csv", "accuracy", "digest"), ("streams.csv", "count", "count")],
)
def test_selection_inputs(tmp_path: Path, file: str, field: str, error: str) -> None:
    for name in ("calibration.csv", "streams.csv", "endpoints.csv", "rankings.csv"):
        copyfile(RESULTS / name, tmp_path / name)
    alter(tmp_path / file, field, "0")
    with pytest.raises(ValueError, match=error):
        report(tmp_path)
