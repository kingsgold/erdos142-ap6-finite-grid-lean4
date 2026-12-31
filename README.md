# s06-erdos142-ap6-lean4 (v1.0.0, Round 18 Snapshot)

Self-contained Lean 4.36.0 and multi-checker arithmetic verification package for 6-term
arithmetic-progression-free subsets of `{1, ..., 148}` (positive common difference only),
focusing on the `k = 7` long-`U`, short-`V` residue-column pairs `(0, 3)`, `(0, 4)`, and
`(1, 3)` and their reflections `(2, 4)`, `(2, 3)`, and `(1, 4)`.

Author: **Zining Li** (Independent Researcher)
Visibility: **PRIVATE** (Zenodo **Draft only**; no public release or record claim)

## Contents

- `lean/` -- Exact minimal transitive pure-source closure of **895** Lean 4.36.0 modules
  (`117` modules from round 18 plus `778` prerequisite modules from rounds 3--17), zero
  external packages (`Init` only), **1,513** formal theorems (`154` in round 18, `152`
  public), **1,313** `#print axioms` probes. Sixty-five genuinely unused historical modules
  and all prebuilt `.olean` binaries are excluded.
- `run/` -- **1,330** witness, conflict, edge, clique, domain, and certificate files
  referenced by the independent checkers.
- `checks/verify.cpp` -- Standalone C++17 bitset checker (verbatim).
- `checks/population.py` -- Independent odd-even parity-split domain reconstruction and
  endpoint-indexed pair census verifier.
- `checks/independent.py` -- Independent certificate and conditional-tree verifier with
  **68** built-in mutation rejections (`23 + 22 + 23` across directions `3`, `4`, `13`).
- `verify_all.py` -- Unified cold verifier covering hygiene/DAG validation, three-checker
  cross-verification (`endpoint pairs`, C++17 `bitset`, `stride recurrence`), full
  from-source Lean 4.36.0 compilation of all 895 modules, `lake env leanchecker -v` replay
  of 19 milestone/interface/end modules, and 5 built-in Lean negative-control tampers.
- `reproduce_all.sh` -- Audited single-core cold runner.
- `lean-toolchain` (`leanprover/lean4:v4.36.0`), `lakefile.toml`, `LICENSE` (MIT),
  `arxiv_metadata.txt`, `zenodo_metadata.json`.

## Verified Theorem Highlights (`FlankEnd.lean`, `AfterFlank.lean`)

Zero-indexed mod-5 columns are `c in {0,1,2,3,4}` with rows `1 + c + 5*i <= 148`:
columns `0, 1, 2` have 30 sites (long) and columns `3, 4` have 29 sites (short).

| Lean Theorem | Statement Summary |
| --- | --- |
| `Flank.complete` | Closes directions `(0,3)`, `(0,4)`, `(1,3)` (`q in {3,4,13}`): with 3 saturated (23-pt) columns and `|V| >= 20`, long `U` satisfies `|U| <= 6`. |
| `Flank.long_first` | Order-free list form over all permutations `[a,b,c,u,v]` with `u < 3`, `v < 5`, `|U| >= 7`, `|V| >= 20`. |
| `Flank.pairs` | All 12 ordered long-`U` residue pairs `(u,v)` (`u < 3`, `v < 5`, `u != v`) satisfy `Eleven.At u v`. |
| `Flank.upper` | Under 3 saturated columns, long `U`, and `|V| >= 20`, total size `|S| <= 95`. |
| `Flank.sharp3` | Exact restricted maximum **95** for `(0,3)` (using `V = 21` witness) and `(1,3)` (using `V = 20` witness). |
| `Flank.lower4` | Formalized interval **[94, 95]** for `(0,4)` (independent program enumeration reports max 94; not Lean-exhausted). |
| `Flank.all_long` | If `|S| >= 96` and `S` has 3 saturated columns, then all three long columns (`0, 1, 2`) satisfy `column s r >= |S| - 88`. |
| `Flank.reduce` / `Flank.remaining` | Appends `(k = 7 -> u = 3)` to `Eleven.Rest`, reducing to `Flank.Rest` and conditional `ResidualCheck`. |

## Honest Open Boundaries

- The four `k = 7` residue pairs with short `U` remain **OPEN**: `(3,0)`, `(3,1)`, `(3,2)`, `(3,4)`.
- The full `k = 7` layer is **NOT** closed.
- Layers `k = 8..13`, general `ResidualCheck`, unrestricted `r_6(148) in {95, 96}`, and the
  asymptotic formula for Erdos Problem #142 remain **OPEN**.
- The three-saturated-column hypothesis in `Flank.all_long` cannot be dropped.
- The `0 / 0 / 6` count of 95-point sets at `V = 20` across `(0,3)`, `(0,4)`, `(1,3)`
  (`18` distinct total, `36` with reflection) is an independent program count, **NOT** a
  Lean-exhausted classification.

## Reproducing Cold Verification

Single-core audited command (requires Lean `4.36.0` via `elan`, `g++`, and Python 3.12+;
expected runtime is roughly 95 minutes on one core because all 895 Lean modules compile
from source with zero prebuilt `.olean` caches):

```bash
env -i HOME="$HOME" \
  PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:/usr/local/bin:/usr/bin:/bin" \
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  MIMALLOC_ARENA_RESERVE=65536 LEAN_STACK_SIZE_KB=32768 \
  LAKE_NO_CACHE=1 PYTHONDONTWRITEBYTECODE=1 \
  nice -n 10 taskset -c 0 python3 -IB verify_all.py
```

Or run `./reproduce_all.sh`. On multi-core machines, you may pass `--jobs N` to compile
independent DAG levels concurrently (default is `--jobs 1`, strictly sequential).
