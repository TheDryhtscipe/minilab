"""Repository licensing, third-party fixture hygiene, and gitignore checks (minilab-b4f088)."""

import ast
import json
import subprocess
import sys
import tomllib
import xml.etree.ElementTree as ET
from pathlib import Path

import pytest

from minilab.records import check_record_id, check_run_id

ROOT = Path(__file__).resolve().parent.parent
LIT = ROOT / "tests" / "fixtures" / "literature"
ATOM = "{http://www.w3.org/2005/Atom}"


def _imported_roots(tree: ast.Module) -> set[str]:
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            roots.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
    return roots


def test_apache_2_license_and_notice_files_exist() -> None:
    license_path = ROOT / "LICENSE"
    notice_path = ROOT / "NOTICE"
    assert license_path.is_file(), "LICENSE must exist at the repository root"
    assert notice_path.is_file(), "NOTICE must exist at the repository root"

    license_text = license_path.read_text(encoding="utf-8")
    assert "Apache License" in license_text
    assert "Version 2.0, January 2004" in license_text
    assert "END OF TERMS AND CONDITIONS" in license_text

    notice_text = notice_path.read_text(encoding="utf-8")
    assert "Copyright 2026 TheDryhtscipe" in notice_text
    assert "Apache License, Version 2.0" in notice_text


def test_pyproject_declares_apache_2_license_and_checks_gen_script() -> None:
    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    project = data["project"]
    assert project.get("license") == "Apache-2.0"
    assert project.get("license-files") == ["LICENSE", "NOTICE"]
    assert data["build-system"]["requires"] == ["hatchling>=1.27"]
    assert "scripts/signed_variance/gen.py" in data["tool"]["pyright"]["include"]


def test_literature_fixtures_are_synthetic_and_free_of_cc_by_sa() -> None:
    fixture_files = sorted(p for p in LIT.iterdir() if p.is_file())
    assert len(fixture_files) >= 5
    for fixture_file in fixture_files:
        raw = fixture_file.read_text(encoding="utf-8")
        assert "cc by-sa" not in raw.lower(), f"{fixture_file.name} contains CC BY-SA text"

    mo_search = json.loads((LIT / "mo_search.json").read_text(encoding="utf-8"))
    mo_answers = json.loads((LIT / "mo_answers.json").read_text(encoding="utf-8"))
    assert len(mo_search["items"]) == 5
    assert len(mo_answers["items"]) == 2

    for item in mo_search["items"]:
        assert str(item.get("title", "")).lower().startswith("synthetic ")
    for fixture_name, items in (
        ("mo_search.json", mo_search["items"]),
        ("mo_answers.json", mo_answers["items"]),
    ):
        for item in items:
            for forbidden in ("content_license", "owner", "last_editor"):
                assert forbidden not in item, f"{fixture_name} item retains {forbidden!r}"
            body = str(item.get("body", "")).lower()
            assert body.startswith("<p>synthetic "), (
                f"{fixture_name} item body must start with synthetic marker: {body[:50]!r}"
            )

    feed = ET.fromstring((LIT / "arxiv_feed.xml").read_text(encoding="utf-8"))
    entries = feed.findall(f"{ATOM}entry")
    assert len(entries) == 4
    for entry in entries:
        title_el = entry.find(f"{ATOM}title")
        assert title_el is not None and title_el.text is not None
        title_low = title_el.text.strip().lower()
        assert title_low.startswith(("synthetic ", "a synthetic ")), (
            f"arxiv_feed.xml entry title must be synthetic: {title_el.text!r}"
        )
        summary_el = entry.find(f"{ATOM}summary")
        assert summary_el is not None and summary_el.text is not None
        assert summary_el.text.strip().lower().startswith("synthetic "), (
            f"arxiv_feed.xml entry summary must be synthetic: {summary_el.text[:60]!r}"
        )
        authors = [
            name_el.text
            for author in entry.findall(f"{ATOM}author")
            if (name_el := author.find(f"{ATOM}name")) is not None and name_el.text
        ]
        assert all(a.strip().lower().startswith("synthetic ") for a in authors), (
            f"arxiv_feed.xml entry names real authors: {authors!r}"
        )


def test_gitignore_ignores_runs_and_artefacts_except_probe_reports() -> None:
    for ignored_path in (
        "runs/bench-plain-1/records/r.json",
        "runs/bench-plain-1/literature/r.json",
        "runs/probes/manifest.json",
        "runs/probes/records/probes.a.json",
        "runs/probes/literature/probes.a.json",
        "dist/minilab-0.1.0-py3-none-any.whl",
        "graphs8.pkl",
        "scripts/signed_variance/graphs8.pkl",
    ):
        res = subprocess.run(["git", "check-ignore", "-q", ignored_path], cwd=ROOT, check=False)
        assert res.returncode == 0, f"{ignored_path} must be gitignored"

    for tracked_path in ("runs/probes/2026-11-28.json", "runs/probes/2026-12-09.json"):
        res = subprocess.run(["git", "check-ignore", "-q", tracked_path], cwd=ROOT, check=False)
        assert res.returncode == 1, f"{tracked_path} must remain unignored"

    with pytest.raises(ValueError, match="not a valid run ID"):
        check_run_id("probes")
    with pytest.raises(ValueError, match="not a valid record ID"):
        check_record_id("probes.a")


def test_no_gpl_pynauty_dependency_in_repo() -> None:
    for meta_file in ("pyproject.toml", "uv.lock"):
        text = (ROOT / meta_file).read_text(encoding="utf-8").lower()
        assert "pynauty" not in text, f"GPLv3+ pynauty present in {meta_file}"

    py_files = [
        *sorted((ROOT / "src").rglob("*.py")),
        *sorted((ROOT / "scripts").rglob("*.py")),
        *sorted((ROOT / "tests").rglob("*.py")),
    ]
    assert len(py_files) >= 50
    offenders: list[str] = []
    for path in py_files:
        if path.resolve() == Path(__file__).resolve():
            continue
        source = path.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(path))
        rel = path.relative_to(ROOT).as_posix()
        if "pynauty" in _imported_roots(tree) or "pynauty" in source.lower():
            offenders.append(rel)
    assert offenders == [], f"GPLv3+ pynauty referenced in Apache-2.0 repo: {offenders}"


def test_signed_variance_gen_canonical_certificate() -> None:
    scripts_dir = str(ROOT / "scripts")
    added = scripts_dir not in sys.path
    if added:
        sys.path.insert(0, scripts_dir)
    try:
        from signed_variance.gen import cert, main
    finally:
        if added:
            sys.path.remove(scripts_dir)

    # OEIS A000088: exact count of unlabelled simple graphs on n = 1..6 vertices.
    prev: list[list[tuple[int, int]]] = [[]]
    counts: list[int] = []
    for n in range(1, 7):
        seen: dict[int, list[tuple[int, int]]] = {}
        for edges in prev:
            for mask in range(1 << (n - 1)):
                extended = edges + [(i, n - 1) for i in range(n - 1) if (mask >> i) & 1]
                code = cert(n, extended)
                if code not in seen:
                    seen[code] = extended
        prev = list(seen.values())
        counts.append(len(prev))
    assert counts == [1, 2, 4, 11, 34, 156]
    assert cert(0, []) == 0

    # Invalid vertex counts, out-of-range endpoints, and self-loops must raise ValueError.
    for bad_n, bad_edges in (
        (-1, []),
        (0, [(0, 1)]),
        (1, [(0, 1)]),
        (1, [(5, 99)]),
        (2, [(0, 0)]),
        (3, [(0, 1), (2, 2)]),
        (3, [(-1, 1)]),
        (3, [(0, 3)]),
    ):
        with pytest.raises(ValueError):
            cert(bad_n, bad_edges)
    with pytest.raises(ValueError):
        main([])

    # 1-WL-indistinguishable regular graphs (C_6 vs 2 * C_3) must get distinct certificates,
    # while relabelled copies of each must get identical certificates.
    c6 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
    c6_perm = [(2, 5), (5, 0), (0, 4), (4, 1), (1, 3), (3, 2)]
    two_c3 = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
    two_c3_perm = [(0, 3), (3, 5), (5, 0), (1, 2), (2, 4), (4, 1)]
    assert cert(6, c6) == cert(6, c6_perm)
    assert cert(6, two_c3) == cert(6, two_c3_perm)
    assert cert(6, c6) != cert(6, two_c3)

    # Strongly regular SRG(16, 6, 2, 2): 4x4 Rook's graph vs Shrikhande graph.
    rook: list[tuple[int, int]] = []
    shrikhande: list[tuple[int, int]] = []
    shrikhande_steps = {(0, 1), (0, 3), (1, 0), (3, 0), (1, 1), (3, 3)}
    for u in range(16):
        ru, cu = divmod(u, 4)
        for v in range(u + 1, 16):
            rv, cv = divmod(v, 4)
            if ru == rv or cu == cv:
                rook.append((u, v))
            if ((rv - ru) % 4, (cv - cu) % 4) in shrikhande_steps:
                shrikhande.append((u, v))
    perm = [5, 14, 2, 9, 11, 0, 7, 13, 3, 15, 6, 1, 12, 8, 4, 10]
    shrikhande_perm = [(min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in shrikhande]
    assert cert(16, shrikhande) == cert(16, shrikhande_perm)
    assert cert(16, rook) != cert(16, shrikhande)
