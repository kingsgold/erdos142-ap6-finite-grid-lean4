#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if command -v taskset >/dev/null 2>&1; then
  exec env -i HOME="$HOME" \
    PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:/usr/local/bin:/usr/bin:/bin" \
    OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
    MIMALLOC_ARENA_RESERVE=65536 LEAN_STACK_SIZE_KB=32768 \
    LAKE_NO_CACHE=1 PYTHONDONTWRITEBYTECODE=1 \
    nice -n 10 taskset -c 0 python3 -IB verify_all.py "$@"
else
  exec env -i HOME="$HOME" \
    PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:/usr/local/bin:/usr/bin:/bin" \
    OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
    MIMALLOC_ARENA_RESERVE=65536 LEAN_STACK_SIZE_KB=32768 \
    LAKE_NO_CACHE=1 PYTHONDONTWRITEBYTECODE=1 \
    nice -n 10 python3 -IB verify_all.py "$@"
fi
