# Erdos #142 Six-Term AP-Free Sets on [1, 148]: k=5, k=6, and All 12 Long-U k=7 Residue Pairs Closed in Lean 4.36.0

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/erdos142-ap6-finite-grid-lean4>  
**Release:** `v1.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Pure-Init Lean 4.36.0 finite-grid closure (`r18_pi`, `FlankEnd.lean`, `AfterFlank.lean`) for 6-term AP-free subsets of `[1, 148]`:
- Eliminates all **12 ordered long-U `k = 7` residue column pairs** (direct proof + reflection symmetry).
- Proves that if three columns each hold 23 points and `U` is a long column with distinct `V >= 20`, then `U <= 6` and total `N <= 95` (exact maximum `95` for `(0,3)` and `(1,3)`).
- Corollary `all_long`: if `N >= 96` and three columns hold 23 points each, every long column holds at least `N - 88` points.

## Honest Scope & Open Boundaries

Short-U pairs `(3,0), (3,1), (3,2), (3,4)`, `k = 8..13`, unrestricted `N <= 95/96`, and asymptotic Erdos #142 bounds remain open.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `1489` (1,797,102 bytes uncompressed; `135` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=16 err=0, json_checked=10 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
