---
id: doc-wfj
title: 'Repository licence: Apache License 2.0, synthetic literature fixtures, and
  local run storage'
type: decision
scope: internal
created_at: '2026-12-09T21:27:07.665699Z'
updated_at: '2026-12-09T21:37:08.228736Z'
---

# Repository licence: Apache License 2.0, synthetic literature fixtures, and local run storage

## Decision

Minilab is licensed under the Apache License, Version 2.0, with copyright notice `Copyright 2026 TheDryhtscipe` (`LICENSE`, `NOTICE`, and `pyproject.toml`).

The licence covers the software harness and, to the extent copyrightable, the model-generated mathematical outputs in this repository (see `doc-q7v`).

## Why Apache 2.0 fits the stack

Lean 4, Mathlib, and `lake comparator` use Apache 2.0, so Lean statements and proofs from Minilab can move into Mathlib without licence friction.

Every direct and transitive Python package in `pyproject.toml` and `uv.lock` is compatible with Apache 2.0 (`MIT`, `BSD`, `Apache-2.0`, `ISC`, `PSF-2.0`, `0BSD`, `Zlib`, `CC0-1.0`, and unmodified `certifi` under `MPL-2.0`). The `python-flint` wrapper uses `MIT`, and its wheel bundles `libflint`, `libmpfr`, and `libgmp` under `LGPL-3.0-or-later`, which places no copyleft obligation on Minilab's source repository. External tools such as `pdftotext`, `bwrap`, `claude`, `codex`, `ollama`, and MuninnDB run across process or HTTP boundaries.

## Hygiene rules required by Apache 2.0

1. Literature fixtures under `tests/fixtures/literature/` (`arxiv_feed.xml`, `mo_search.json`, and `mo_answers.json`) use synthetic titles, abstracts, and post bodies rather than third-party `CC BY-SA` MathOverflow content (`doc-53t`).
2. `.gitignore` ignores `runs/*` while keeping dated isolation probe reports (`runs/probes/YYYY-MM-DD.json`) tracked, and `RunId` reserves `"probes"`. Run evidence files under `runs/<run_id>/literature/` store verbatim MathOverflow (`CC BY-SA`) and arXiv excerpts, so run directories stay local. This supersedes the earlier plan in `doc-gmj` and `doc-5wh` to commit `runs/<run_id>/records/` and ignore only `runs/*/tmp/`.
3. Graph enumeration in `scripts/signed_variance/gen.py` (`minilab-631e8a`) uses a pure-Python canonical adjacency certificate rather than `pynauty` (`GPL-3.0-or-later`).