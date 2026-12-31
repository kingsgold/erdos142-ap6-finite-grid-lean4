#!/usr/bin/env python3
"""Self-contained cold verifier for the [1,148] 6-AP-free Lean 4.36.0 release.

Default mode performs:
  1. Source hygiene, manifest, OPSEC, and import-DAG validation (895 Lean + 1,330 run files).
  2. Independent arithmetic audit (odd-even domain split, pair census across 1,288,556,208
     V=20 pairs), three-checker cross-verification (endpoint pairs, C++17 bitset, stride
     recurrence) on 6,275 positive and 2,259 negative sets, and 68/68 mutation rejections.
  3. Cold from-source Lean 4.36.0 compilation of all 895 pure-Init modules in topological
     order with #print axioms validation (1,313 probes; standard axioms only).
  4. External `lake env leanchecker -v` kernel replay of 19 milestone/interface/end modules.
  5. Five built-in Lean negative-control tampers verifying rejection by the Lean kernel.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
LEAN_DIR = ROOT / "lean"
RUN_DIR = ROOT / "run"
CHECKS_DIR = ROOT / "checks"

EXPECTED_LEAN_COUNT = 895
EXPECTED_RUN_COUNT = 1330
EXPECTED_AXIOM_PROBES = 1313
MAX_FILE_BYTES = 2 * 1024 * 1024
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

LEANCHECKER_MILESTONES = [
    "Columns",
    "Finish",
    "TrayEnd",
    "DecEnd",
    "SextantEnd",
    "LongEnd",
    "FlankRows",
    "FlankMeter",
    "FlankRoute",
    "AfterFlank",
    "FlankMargin",
    "FlankLayer",
    "Flank3End",
    "Flank4End",
    "Flank13End",
    "Flank3Examples",
    "Flank4Examples",
    "Flank13Examples",
    "FlankEnd",
]

REQUIRED_FLANK_AXIOMS = {
    "Flank.coordinates",
    "Flank.grid",
    "Flank.conflict",
    "Flank.wide",
    "Flank.obligation",
    "Flank.impossible",
    "Flank.packing",
    "Flank.thresholds",
    "Flank.forbid",
    "Flank.chapter",
    "Flank.guarded",
    "Flank.back",
    "Flank.project",
    "Flank.pairs_if",
    "Flank.upper_if",
    "Flank.floor_if",
    "Flank.exclude_if",
    "Flank.all_long_if",
    "Flank.V3.pass",
    "Flank.V3.covers",
    "Flank.V3.bound",
    "Flank.V4.pass",
    "Flank.V4.covers",
    "Flank.V4.bound",
    "Flank.V13.pass",
    "Flank.V13.covers",
    "Flank.V13.bound",
    "Flank.V3.good0",
    "Flank.V3.good1",
    "Flank.V3.good2",
    "Flank.V4.good0",
    "Flank.V4.good1",
    "Flank.V4.good2",
    "Flank.V4.good3",
    "Flank.V4.good4",
    "Flank.V4.good5",
    "Flank.V13.good0",
    "Flank.complete",
    "Flank.reduce",
    "Flank.remaining",
    "Flank.long_first",
    "Flank.pairs",
    "Flank.upper",
    "Flank.interval",
    "Flank.all_long",
    "Flank.attains",
    "Flank.lower4",
    "Flank.sharp3",
}

FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|extern|unsafe|opaque|run_tac|run_cmd|Mathlib|implemented_by|partial)\b"
)
IMP_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+", re.MULTILINE)
HASH_CMD_RE = re.compile(r"^\s*#(?!print\s+axioms\s+)", re.MULTILINE)
AXIOMS_DEP_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", re.MULTILINE)
AXIOMS_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$", re.MULTILINE)

EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
PRIV_IP_RE = re.compile(
    r"\b(?:10\.\d+\.\d+\.\d+|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d+\.\d+|"
    r"192\.168\.\d+\.\d+|172\.(?:1[6-9]|2\d|3[01])\.\d+\.\d+)\b"
)
ABS_PATH_RE = re.compile(
    r"(?:"
    + "/" + "home/"
    + "|" + "/" + "Users/"
    + "|" + "/" + "tmp/"
    + "|" + "file:" + "///"
    + "|" + r"[A-Za-z]:\\" + "Users" + r"\\"
    + r")"
)


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def strip_lean_comments(src: str) -> str:
    """Remove Lean line comments (--) and nested block comments (/- ... -/)."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                nl = src.find("\n", i + 2)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
            else:
                out.append(src[i])
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def encode_set(n: int, xs: list[int]) -> bytes:
    return (" ".join(map(str, [n, len(xs), *xs])) + "\n").encode("ascii")


def endpoint_parse(raw: bytes, n: int, k: int) -> list[int] | None:
    try:
        a, b, *xs = map(int, raw.split())
    except ValueError:
        return None
    if not (
        0 < k <= n <= 5000
        and (a, b) == (n, k)
        and len(xs) == k
        and raw == encode_set(n, xs)
        and all(u < v for u, v in zip([0] + xs, xs + [n + 1]))
    ):
        return None
    return xs


def endpoint_verify(raw: bytes, n: int, k: int) -> bool:
    xs = endpoint_parse(raw, n, k)
    if xs is None:
        return False
    pool = set(xs)
    for i, a in enumerate(xs):
        for b in xs[i + 1 :]:
            d, t = divmod(b - a, 5)
            if t == 0 and a + d in pool and b - d in pool and a + 2 * d in pool and b - 2 * d in pool:
                return False
    return True


def stride_read(raw: bytes, n: int, k: int) -> list[int] | None:
    if not re.fullmatch(rb"[1-9][0-9]*( [1-9][0-9]*)+\n", raw):
        return None
    a, b, *xs = map(int, raw.split())
    if (a, b) != (n, k) or not 1 <= k <= n <= 5000 or len(xs) != k or xs != sorted(set(xs)) or xs[-1] > n:
        return None
    for d in range(1, (n - 1) // 5 + 1):
        count = [0] * (n + 1)
        for x in xs:
            count[x] = count[x - d] + 1 if x > d else 1
            if count[x] == 6:
                return None
    return xs


def triple_check(exe: Path, raw: bytes, n: int, k: int, expected: bool) -> None:
    require(endpoint_verify(raw, n, k) is expected, f"endpoint checker mismatch on n={n}, k={k}")
    proc = subprocess.run([str(exe), str(n), str(k)], input=raw, capture_output=True, timeout=10)
    want = (0, b"valid\n", b"") if expected else (1, b"", b"")
    require((proc.returncode, proc.stdout, proc.stderr) == want, f"C++ checker mismatch on n={n}, k={k}")
    require((stride_read(raw, n, k) is not None) is expected, f"stride checker mismatch on n={n}, k={k}")


def hygiene_and_dag() -> tuple[dict, list[list[str]], dict[str, str], dict[str, int]]:
    symlinks = 0
    binaries = 0
    file_count = 0
    total_bytes = 0
    max_file_bytes = 0
    max_file_rel = ""
    email_hits = 0
    priv_ip_hits = 0
    abs_path_hits = 0
    forbidden_lean_hits = 0
    snapshot: dict[str, bytes] = {}
    bad_exts = {".olean", ".o", ".so", ".a", ".exe", ".dll", ".dylib", ".pyc", ".pdf"}

    for dirpath, dirnames, filenames in os.walk(ROOT, followlinks=False):
        dirnames[:] = sorted(d for d in dirnames if d != "__pycache__" and d != ".lake")
        for fn in sorted(filenames):
            fp = Path(dirpath) / fn
            rel = fp.relative_to(ROOT).as_posix()
            if fp.is_symlink():
                symlinks += 1
                continue
            require(fp.is_file(), f"non-regular file: {rel}")
            if fp.suffix in bad_exts:
                binaries += 1
            data = fp.read_bytes()
            sz = len(data)
            file_count += 1
            total_bytes += sz
            if sz > max_file_bytes:
                max_file_bytes = sz
                max_file_rel = rel
            require(sz <= MAX_FILE_BYTES, f"file exceeds 2 MiB: {rel} ({sz} B)")
            if rel.startswith(("lean/", "checks/", "run/")) or rel in (
                "lean-toolchain",
                "lakefile.toml",
                "verify_all.py",
                "reproduce_all.sh",
                "README.md",
                "LICENSE",
                "arxiv_metadata.txt",
                "zenodo_metadata.json",
            ):
                snapshot[rel] = data
            if b"\x00" in data:
                binaries += 1
                continue
            txt = data.decode("utf-8")
            email_hits += len(EMAIL_RE.findall(txt))
            priv_ip_hits += len(PRIV_IP_RE.findall(txt))
            abs_path_hits += len(ABS_PATH_RE.findall(txt))

    require(symlinks == 0, f"found {symlinks} symlinks")
    require(binaries == 0, f"found {binaries} binary/cache files")
    require(email_hits == 0, f"found {email_hits} email hits")
    require(priv_ip_hits == 0, f"found {priv_ip_hits} private IP hits")
    require(abs_path_hits == 0, f"found {abs_path_hits} absolute user path hits")

    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8")
    require(toolchain == "leanprover/lean4:v4.36.0\n", f"unexpected lean-toolchain: {toolchain!r}")

    lean_files = sorted(LEAN_DIR.glob("*.lean"))
    require(len(lean_files) == EXPECTED_LEAN_COUNT, f"expected {EXPECTED_LEAN_COUNT} .lean files, got {len(lean_files)}")
    run_files = sorted(f for f in RUN_DIR.iterdir() if f.is_file())
    require(len(run_files) == EXPECTED_RUN_COUNT, f"expected {EXPECTED_RUN_COUNT} run/ files, got {len(run_files)}")

    sources: dict[str, str] = {}
    adj: dict[str, list[str]] = {}
    probe_counts: dict[str, int] = {}
    for fp in lean_files:
        mod = fp.stem
        txt = fp.read_text(encoding="utf-8")
        stripped = strip_lean_comments(txt)
        if FORBIDDEN_LEAN_RE.search(stripped):
            forbidden_lean_hits += 1
            raise ValueError(f"forbidden Lean token in {mod}.lean")
        require(not HASH_CMD_RE.search(stripped), f"unexpected # command in {mod}.lean")
        deps = [d for d in IMP_RE.findall(stripped) if d != "Init" and not d.startswith("Init.")]
        for d in deps:
            require("." not in d, f"unexpected dotted local import {d} in {mod}.lean")
        sources[mod] = txt
        adj[mod] = deps
        probe_counts[mod] = len(PRINT_AXIOMS_RE.findall(stripped))

    require(sum(probe_counts.values()) == EXPECTED_AXIOM_PROBES, f"expected {EXPECTED_AXIOM_PROBES} #print axioms probes, got {sum(probe_counts.values())}")
    for mod, deps in adj.items():
        for d in deps:
            require(d in sources, f"missing imported module {d} referenced by {mod}")

    # Level-grouped topological sort (deterministic)
    indeg = {m: len(deps) for m, deps in adj.items()}
    rev: dict[str, list[str]] = {m: [] for m in sources}
    for m, deps in adj.items():
        for d in deps:
            rev[d].append(m)
    levels: list[list[str]] = []
    cur = sorted(m for m, deg in indeg.items() if deg == 0)
    seen = 0
    while cur:
        levels.append(cur)
        seen += len(cur)
        nxt_set: set[str] = set()
        for m in cur:
            for ch in rev[m]:
                indeg[ch] -= 1
                if indeg[ch] == 0:
                    nxt_set.add(ch)
        cur = sorted(nxt_set)
    require(seen == EXPECTED_LEAN_COUNT, f"cycle in Lean DAG: {seen}/{EXPECTED_LEAN_COUNT}")

    info = {
        "file_count": file_count,
        "total_bytes": total_bytes,
        "max_file_bytes": max_file_bytes,
        "max_file": max_file_rel,
        "lean_modules": len(lean_files),
        "run_files": len(run_files),
        "dag_levels": len(levels),
        "axiom_probes_declared": sum(probe_counts.values()),
        "symlinks": symlinks,
        "binaries": binaries,
        "email_hits": email_hits,
        "private_ip_hits": priv_ip_hits,
        "abs_path_hits": abs_path_hits,
        "forbidden_lean_hits": forbidden_lean_hits,
        "_snapshot": snapshot,
    }
    return info, levels, sources, probe_counts


def run_independent_checks() -> dict:
    t0 = time.monotonic()
    sys.path.insert(0, str(CHECKS_DIR))
    import population  # type: ignore
    import independent  # type: ignore

    with tempfile.TemporaryDirectory(prefix="s06_cpp_") as tmp:
        exe = Path(tmp) / "verify"
        subprocess.run(
            ["g++", "-O2", "-std=c++17", "-Wall", "-Wextra", "-Werror", str(CHECKS_DIR / "verify.cpp"), "-o", str(exe)],
            check=True,
            timeout=60,
        )
        # Format negative controls across all three checkers
        fmt_cases = [
            (148, 6, b"148 6 1 2 3 4 5\n"),
            (148, 6, b"148 6 1 2 3 4 5 149\n"),
            (148, 6, b"148 6 1 2 3 4 5 5\n"),
            (148, 6, b"148 6 2 1 3 4 5 7\n"),
            (148, 6, b"148 6 1 2 3 4 5 6\n"),
            (148, 6, b"148 6 1 2 3 4 5 7"),
            (148, 6, b"148  6 1 2 3 4 5 7\n"),
            (148, 6, b"148 6 3 32 61 90 119 148\n"),
        ]
        for n, k, raw in fmt_cases:
            triple_check(exe, raw, n, k, False)

        domains = population.odd_even()
        stats, good, bad = population.census(domains)
        bands = independent.audit_cards(domains)

        require((len(good), len(bad)) == (6275, 2259), f"unexpected fixture counts: {(len(good), len(bad))}")
        require(
            stats["false_cliques"] == 876
            and stats["edge_photos"] == 400
            and stats["pure_cliques"] == 5
            and stats["pure_U"] == 14
            and stats["total_95"] == 18
            and stats["reflected_union_95"] == 36
            and stats["new_95"] == 6
            and stats["first_layer_pairs"] == 1288556208,
            "arithmetic census mismatch",
        )
        require(
            (stats["3_20"]["n95"], stats["4_20"]["n95"], stats["13_20"]["n95"]) == (0, 0, 6),
            "V=20 95-point counts mismatch",
        )
        expected_bands = {
            "3": (156, 360535, 137, 137, 5),
            "4": (117, 270449, 55, 55, 3),
            "13": (132, 304917, 267, 266, 4),
        }
        got_bands = {
            q: (x["rules"], x["main_lanes"], x["supplement_lanes"], x["ten_only"], x["leaves"])
            for q, x in bands.items()
        }
        require(got_bands == expected_bands, f"directional rule totals mismatch: {got_bands}")
        for code, info in bands.items():
            require(
                info["rules"] * 2312 == info["main_lanes"] + info["supplement_lanes"]
                and info["last_row_charged"] == info["rules"] * 2312,
                f"per-direction coverage mismatch for {code}",
            )
        controls = sum(len(d["rejected"]) for d in bands.values())
        require(controls == 68, f"expected 68 mutation rejections, got {controls}")

        for xs in good:
            triple_check(exe, encode_set(148, xs), 148, len(xs), True)
        for xs in bad:
            raw = encode_set(148, xs)
            require(endpoint_parse(raw, 148, len(xs)) is not None, "bad negative control format")
            triple_check(exe, raw, 148, len(xs), False)

    elapsed = round(time.monotonic() - t0, 2)
    return {
        "independent_seconds": elapsed,
        "format_controls_rejected": len(fmt_cases),
        "positive_per_checker": len(good),
        "negative_per_checker": len(bad),
        "first_layer_pairs": stats["first_layer_pairs"],
        "v20_95_counts": [stats["3_20"]["n95"], stats["4_20"]["n95"], stats["13_20"]["n95"]],
        "total_95": stats["total_95"],
        "reflected_union_95": stats["reflected_union_95"],
        "new_95": stats["new_95"],
        "false_cliques": stats["false_cliques"],
        "edge_photos": stats["edge_photos"],
        "pure_cliques": stats["pure_cliques"],
        "pure_U": stats["pure_U"],
        "band_totals": got_bands,
        "independent_mutation_rejections": controls,
    }


def make_lean_env(lib: Path | None = None) -> dict[str, str]:
    env = os.environ.copy()
    for key in list(env):
        if key.startswith(("LEAN_", "LAKE_", "ELAN_TOOLCHAIN")):
            env.pop(key)
    env["LEAN_STACK_SIZE_KB"] = env.get("LEAN_STACK_SIZE_KB", "32768")
    env["MALLOC_ARENA_MAX"] = "1"
    env["MIMALLOC_ARENA_RESERVE"] = env.get("MIMALLOC_ARENA_RESERVE", "64M")
    env["LAKE_NO_CACHE"] = "1"
    if lib is not None:
        env["LEAN_PATH"] = str(lib)
    return env


def run_lean_and_tampers(levels: list[list[str]], sources: dict[str, str], probe_counts: dict[str, int], jobs: int) -> dict:
    with tempfile.TemporaryDirectory(prefix="s06_lean_") as tmp:
        proof = Path(tmp) / "proof"
        lib = proof / ".lake" / "build" / "lib" / "lean"
        lib.mkdir(parents=True)
        shutil.copyfile(ROOT / "lakefile.toml", proof / "lakefile.toml")
        shutil.copyfile(ROOT / "lean-toolchain", proof / "lean-toolchain")
        for mod, src in sources.items():
            (proof / f"{mod}.lean").write_text(src, encoding="utf-8")

        base_env = make_lean_env()
        ver = subprocess.run(["lean", "--version"], cwd=proof, env=base_env, capture_output=True, text=True, check=True, timeout=30)
        require(ver.stdout.startswith("Lean (version 4.36.0,"), f"wrong Lean version: {ver.stdout.strip()}")

        compile_env = make_lean_env(lib)
        axioms: dict[str, list[str]] = {}
        t_compile0 = time.monotonic()
        done = 0
        total = len(sources)

        def compile_one(mod: str) -> tuple[str, str]:
            proc = subprocess.run(
                ["lean", "-j1", "-s8192", "-o", str(lib / f"{mod}.olean"), f"{mod}.lean"],
                cwd=proof,
                env=compile_env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=300,
            )
            if proc.returncode != 0:
                raise RuntimeError(f"Lean compile failed for {mod} (exit {proc.returncode}):\n{proc.stdout[-1500:]}")
            out = proc.stdout
            for bad in ("warning:", "error:", "sorryAx", "failed to"):
                require(bad not in out, f"diagnostic {bad!r} in {mod}:\n{out[-800:]}")
            return mod, out

        def record_axioms(mod: str, out: str) -> None:
            deps_found = AXIOMS_DEP_RE.findall(out)
            none_found = AXIOMS_NONE_RE.findall(out)
            require(
                len(deps_found) + len(none_found) == probe_counts[mod],
                f"axiom probe count mismatch in {mod}: got {len(deps_found) + len(none_found)}, expected {probe_counts[mod]}",
            )
            for name, ax_str in deps_found:
                ax_list = [a.strip() for a in ax_str.split(",") if a.strip()]
                require(set(ax_list) <= ALLOWED_AXIOMS, f"forbidden axiom in {name}: {ax_list}")
                axioms[name] = ax_list
            for name in none_found:
                axioms[name] = []

        for level in levels:
            if jobs <= 1 or len(level) == 1:
                for mod in level:
                    _, out = compile_one(mod)
                    record_axioms(mod, out)
                    done += 1
                    if done % 25 == 0 or done == total:
                        print(f"[lean {done}/{total}] {mod} elapsed={time.monotonic() - t_compile0:.1f}s", flush=True)
            else:
                with ThreadPoolExecutor(max_workers=min(jobs, len(level))) as ex:
                    futs = {ex.submit(compile_one, mod): mod for mod in level}
                    for fut in as_completed(futs):
                        mod, out = fut.result()
                        record_axioms(mod, out)
                        done += 1
                        if done % 25 == 0 or done == total:
                            print(f"[lean {done}/{total}] {mod} elapsed={time.monotonic() - t_compile0:.1f}s", flush=True)

        compile_seconds = round(time.monotonic() - t_compile0, 2)
        require(len(axioms) == EXPECTED_AXIOM_PROBES, f"expected {EXPECTED_AXIOM_PROBES} unique axioms entries, got {len(axioms)}")
        missing_req = sorted(REQUIRED_FLANK_AXIOMS - set(axioms))
        require(not missing_req, f"missing required Flank axioms: {missing_req}")

        # External kernel replay via lake env leanchecker -v on 19 milestone modules
        t_lc0 = time.monotonic()
        for mod in LEANCHECKER_MILESTONES:
            proc = subprocess.run(
                ["lake", "env", "leanchecker", "-v", mod],
                cwd=proof,
                env=base_env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=300,
            )
            if proc.returncode != 0:
                raise RuntimeError(f"leanchecker failed for {mod} (exit {proc.returncode}):\n{proc.stdout[-1500:]}")
            out = proc.stdout
            for bad in ("warning:", "error:", "sorryAx", "failed to"):
                require(bad not in out, f"leanchecker diagnostic {bad!r} in {mod}")
            replayed = re.findall(r"^replaying (.+)$", out, re.MULTILINE)
            require(replayed == [mod], f"unexpected leanchecker output for {mod}: {replayed}")
            print(f"[leanchecker] {mod} ok", flush=True)
        leanchecker_seconds = round(time.monotonic() - t_lc0, 2)

        mf_path = proof / "lake-manifest.json"
        require(mf_path.is_file(), "lake-manifest.json missing after lake env leanchecker")
        mf = json.loads(mf_path.read_text(encoding="utf-8"))
        require(mf.get("packages") == [], f"unexpected external packages in lake-manifest.json: {mf.get('packages')}")

        # Five built-in Lean negative-control tampers
        t_tamper0 = time.monotonic()
        sample_orig = "690603722999288822630762263593533736088366966"
        sample_ap6 = str(int(sample_orig) | 126)  # injects [1,2,3,4,5,6]
        tampers = [
            ("tamper_upper_94", "FlankEnd.lean", "d : Eleven.Dense u v s) : s.length≤95 :=", "d : Eleven.Dense u v s) : s.length≤94 :=", 1),
            ("tamper_limit_5", "FlankRoute.lean", "U.length≤6", "U.length≤5", 1),
            ("tamper_rest_no_u3", "AfterFlank.lean", "(k=7 → u=3) →\n  ", "", 1),
            ("tamper_part_stride", "Flank3Part0.lean", "(64, 10)", "(64, 11)", 1),
            ("tamper_example_ap6", "Flank13Examples.lean", sample_orig, sample_ap6, 2),
        ]
        rejected_tampers: list[str] = []
        for tag, fname, old, new, expected_count in tampers:
            orig_txt = sources[Path(fname).stem]
            require(orig_txt.count(old) == expected_count, f"tamper pattern mismatch for {tag}")
            mut_txt = orig_txt.replace(old, new)
            tfile = proof / f"__tamper_{tag}.lean"
            tfile.write_text(mut_txt, encoding="utf-8")
            proc = subprocess.run(
                ["lean", "-j1", "-s8192", str(tfile)],
                cwd=proof,
                env=compile_env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=180,
            )
            tfile.unlink(missing_ok=True)
            require(proc.returncode != 0, f"Lean negative control unexpectedly passed: {tag}")
            rejected_tampers.append(tag)
            print(f"[tamper rejected] {tag} (exit {proc.returncode})", flush=True)
        tamper_seconds = round(time.monotonic() - t_tamper0, 2)

    return {
        "lean_version": ver.stdout.strip(),
        "compiled_modules": len(sources),
        "compile_total_seconds": compile_seconds,
        "leanchecker_modules": len(LEANCHECKER_MILESTONES),
        "leanchecker_seconds": leanchecker_seconds,
        "lake_manifest_packages": 0,
        "axioms_checked": len(axioms),
        "required_flank_axioms_verified": len(REQUIRED_FLANK_AXIOMS),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "lean_neg_controls_passed": len(rejected_tampers),
        "lean_neg_controls": rejected_tampers,
        "tamper_seconds": tamper_seconds,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify s06-erdos142-ap6-lean4 release package.")
    parser.add_argument("--jobs", type=int, default=1, help="Parallel jobs across independent DAG levels (default: 1).")
    parser.add_argument("--skip-lean", action="store_true", help="Skip Lean build/replay (dev smoke-test only).")
    parser.add_argument("--json-out", type=str, default="", help="Optional path to write JSON audit metrics.")
    args = parser.parse_args()
    require(args.jobs >= 1, "--jobs must be >= 1")

    t_start = time.monotonic()
    hygiene, levels, sources, probe_counts = hygiene_and_dag()
    snapshot = hygiene.pop("_snapshot")
    print(
        f"[hygiene] ok: {hygiene['file_count']} files, {hygiene['total_bytes']} B, "
        f"{hygiene['lean_modules']} Lean modules ({hygiene['dag_levels']} DAG levels), "
        f"{hygiene['run_files']} run files",
        flush=True,
    )

    indep = run_independent_checks()
    print(f"[independent] ok in {indep['independent_seconds']}s", flush=True)

    if args.skip_lean:
        lean_res = {"skipped": True}
    else:
        lean_res = run_lean_and_tampers(levels, sources, probe_counts, args.jobs)

    # Post-run drift check
    for rel, orig in snapshot.items():
        require((ROOT / rel).read_bytes() == orig, f"source drift detected in {rel}")

    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    summary = {
        "all_passed": (not args.skip_lean),
        "skip_lean": args.skip_lean,
        "jobs": args.jobs,
        "wall_seconds": round(time.monotonic() - t_start, 2),
        "child_peak_rss_KiB": ru.ru_maxrss,
        "child_peak_rss_GiB": round(ru.ru_maxrss / (1024 * 1024), 3),
        "hygiene": hygiene,
        "independent": indep,
        "lean": lean_res,
    }
    raw = json.dumps(summary, indent=2) + "\n"
    if args.json_out:
        Path(args.json_out).write_text(raw, encoding="utf-8")
    print(raw, end="", flush=True)


if __name__ == "__main__":
    main()
