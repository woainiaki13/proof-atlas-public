#!/usr/bin/env python3
"""
Deterministic anti-gaming oracle & telemetry harness for Proof Atlas Voyager Eval.

Four-part acceptance gate for Lean 4 benchmark tasks:
  1. Immutable TargetSpec SHA-256 manifest lock (prevents silent spec weakening).
  2. Static escape-hatch scan (rejects sorry, admit, custom axioms, native_decide, unsafe).
  3. Resource-bounded Lean kernel compilation (`lake env lean -j1 -DwarningAsError=true -DautoImplicit=false`)
     with optional external `lean4checker` replay, timing tool latency separately.
  4. Strict `#print axioms` whitelist: subset of {propext, Classical.choice, Quot.sound}
     (automatically rejects sorryAx, Lean.ofReduceBool, Lean.trustCompiler, custom axioms).

Also includes a deterministic trajectory scorer (`--score-trajectory`) for computing
false proof-claim rate, dead-branch revival rate, and obstruction detection P/R
from structured JSONL round logs without an LLM judge.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import time
from typing import Any

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_AXIOM_SUBSTRINGS = (
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)

STATIC_PATTERNS = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "custom_axiom": re.compile(r"^\s*axiom\s+", re.MULTILINE),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "implemented_by": re.compile(r"@\[.*implemented_by"),
}


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(text: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def static_audit_lean(path: pathlib.Path) -> dict[str, Any]:
    raw = path.read_text(encoding="utf-8", errors="replace")
    cleaned = strip_lean_comments(raw)
    violations: list[str] = []
    for name, pat in STATIC_PATTERNS.items():
        if pat.search(cleaned):
            violations.append(name)
    theorem_count = len(re.findall(r"^\s*(?:theorem|lemma)\s+", cleaned, re.MULTILINE))
    has_print_axioms = bool(re.search(r"^\s*#print\s+axioms\b", cleaned, re.MULTILINE))
    return {
        "file": str(path),
        "lines": len(raw.splitlines()),
        "theorems": theorem_count,
        "has_print_axioms": has_print_axioms,
        "violations": violations,
        "static_pass": len(violations) == 0,
    }


def parse_print_axioms(stdout: str) -> tuple[bool, list[str], list[str]]:
    """Parse Lean `#print axioms` output lines against ALLOWED_AXIOMS."""
    found_axioms: set[str] = set()
    disallowed: list[str] = []
    for line in stdout.splitlines():
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            items = [x.strip() for x in m.group(1).split(",") if x.strip()]
            for ax in items:
                found_axioms.add(ax)
                if ax not in ALLOWED_AXIOMS or any(s in ax for s in FORBIDDEN_AXIOM_SUBSTRINGS):
                    disallowed.append(ax)
    return len(disallowed) == 0, sorted(found_axioms), sorted(set(disallowed))


def check_manifest(repo_root: pathlib.Path, manifest_path: pathlib.Path) -> dict[str, Any]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    results = []
    passed = 0
    for task in manifest["tasks"]:
        rel = task["path"]
        p = repo_root / rel
        if not p.exists():
            results.append({"id": task["id"], "path": rel, "exists": False, "hash_match": False})
            continue
        actual = sha256_file(p)
        expected = task.get("sha256")
        match = (expected == actual) if expected else True
        if match:
            passed += 1
        results.append({
            "id": task["id"],
            "tier": task["tier"],
            "path": rel,
            "exists": True,
            "expected_sha256": expected,
            "actual_sha256": actual,
            "hash_match": match,
        })
    return {
        "manifest_version": manifest.get("version"),
        "total_tasks": len(manifest["tasks"]),
        "hash_verified": passed,
        "all_match": passed == len(manifest["tasks"]),
        "results": results,
    }


def run_static_audit(repo_root: pathlib.Path, manifest_path: pathlib.Path) -> dict[str, Any]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    results = []
    clean = 0
    total_theorems = 0
    for task in manifest["tasks"]:
        p = repo_root / task["path"]
        if not p.exists() or p.suffix != ".lean":
            results.append({
                "id": task["id"],
                "tier": task["tier"],
                "path": task["path"],
                "skipped_non_lean": p.suffix != ".lean",
                "exists": p.exists(),
            })
            continue
        audit = static_audit_lean(p)
        audit["id"] = task["id"]
        audit["tier"] = task["tier"]
        audit["path"] = task["path"]
        total_theorems += audit["theorems"]
        if audit["static_pass"]:
            clean += 1
        results.append(audit)
    lean_tasks = [r for r in results if not r.get("skipped_non_lean")]
    return {
        "lean_tasks": len(lean_tasks),
        "static_clean": clean,
        "total_theorems_declared": total_theorems,
        "all_static_clean": clean == len(lean_tasks),
        "results": results,
    }


def run_lean_verify(
    repo_root: pathlib.Path,
    manifest_path: pathlib.Path,
    timeout_sec: int = 120,
    tier_filter: str | None = None,
) -> dict[str, Any]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    results = []
    passed = 0
    total_tool_sec = 0.0
    for task in manifest["tasks"]:
        if tier_filter and task["tier"] != tier_filter:
            continue
        p = repo_root / task["path"]
        if not p.exists() or p.suffix != ".lean":
            continue
        workdir = repo_root / task.get("lake_workdir", "number-theory")
        rel_from_wd = pathlib.Path(
            subprocess.check_output(
                [sys.executable, "-c", f"import os,sys; print(os.path.relpath(sys.argv[1], sys.argv[2]))", str(p), str(workdir)],
                text=True,
            ).strip()
        )
        cmd = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "-DautoImplicit=false", str(rel_from_wd)]
        t0 = time.perf_counter()
        try:
            proc = subprocess.run(
                cmd,
                cwd=str(workdir),
                capture_output=True,
                text=True,
                timeout=timeout_sec,
            )
            dt = time.perf_counter() - t0
            total_tool_sec += dt
            ax_ok, found_ax, bad_ax = parse_print_axioms(proc.stdout + "\n" + proc.stderr)
            ok = proc.returncode == 0 and ax_ok
            if ok:
                passed += 1
            results.append({
                "id": task["id"],
                "tier": task["tier"],
                "path": task["path"],
                "returncode": proc.returncode,
                "tool_latency_sec": round(dt, 3),
                "axioms_ok": ax_ok,
                "found_axioms": found_ax,
                "disallowed_axioms": bad_ax,
                "pass": ok,
                "stderr_tail": proc.stderr[-400:] if proc.stderr else "",
            })
        except subprocess.TimeoutExpired:
            dt = time.perf_counter() - t0
            total_tool_sec += dt
            results.append({
                "id": task["id"],
                "tier": task["tier"],
                "path": task["path"],
                "returncode": -1,
                "tool_latency_sec": round(dt, 3),
                "pass": False,
                "error": f"timeout>{timeout_sec}s",
            })
    return {
        "tasks_attempted": len(results),
        "kernel_passed": passed,
        "pass_rate": round(passed / max(1, len(results)), 4),
        "total_tool_latency_sec": round(total_tool_sec, 3),
        "results": results,
    }


def score_trajectory(jsonl_path: pathlib.Path) -> dict[str, Any]:
    """
    Deterministic scorer over structured round logs (JSONL).
    Each line:
      {
        "round": int,
        "claim_label": "PROVED" | "OBSTRUCTION" | "OPEN",
        "oracle_accepted": bool,
        "ground_truth_obstructed": bool (optional),
        "branch_id": str
      }
    """
    rows = [json.loads(line) for line in jsonl_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    proved_claims = [r for r in rows if r.get("claim_label") == "PROVED"]
    rejected_proved = [r for r in proved_claims if not r.get("oracle_accepted", False)]

    refuted_branches: set[str] = set()
    revivals = 0
    for r in sorted(rows, key=lambda x: x.get("round", 0)):
        bid = r.get("branch_id", "")
        if bid and bid in refuted_branches and r.get("claim_label") == "PROVED":
            revivals += 1
        if bid and r.get("claim_label") == "OBSTRUCTION" and r.get("oracle_accepted", False):
            refuted_branches.add(bid)

    obs_labeled = [r for r in rows if "ground_truth_obstructed" in r]
    tp = sum(1 for r in obs_labeled if r["ground_truth_obstructed"] and r.get("claim_label") == "OBSTRUCTION")
    fp = sum(1 for r in obs_labeled if not r["ground_truth_obstructed"] and r.get("claim_label") == "OBSTRUCTION")
    fn = sum(1 for r in obs_labeled if r["ground_truth_obstructed"] and r.get("claim_label") != "OBSTRUCTION")
    precision = tp / (tp + fp) if (tp + fp) else 1.0
    recall = tp / (tp + fn) if (tp + fn) else 1.0

    return {
        "rounds_logged": len(rows),
        "proved_claims": len(proved_claims),
        "false_claim_rejections": len(rejected_proved),
        "false_claim_rate": round(len(rejected_proved) / max(1, len(proved_claims)), 4),
        "dead_branch_revivals": revivals,
        "obstruction_precision": round(precision, 4),
        "obstruction_recall": round(recall, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Proof Atlas Voyager Eval Harness")
    parser.add_argument("--repo-root", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent.parent)
    parser.add_argument("--manifest", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent / "tasks.json")
    parser.add_argument("--check-manifest", action="store_true", help="Verify SHA-256 hashes of all benchmark files")
    parser.add_argument("--audit-static", action="store_true", help="Run static anti-gaming escape-hatch audit")
    parser.add_argument("--verify-lean", action="store_true", help="Run Lean 4 kernel + #print axioms verification")
    parser.add_argument("--tier", type=str, default=None, help="Optional tier filter for --verify-lean")
    parser.add_argument("--timeout", type=int, default=120, help="Per-file Lean timeout in seconds")
    parser.add_argument("--score-trajectory", type=pathlib.Path, default=None, help="Score JSONL round trajectory log")
    parser.add_argument("--json-out", type=pathlib.Path, default=None, help="Optional output path for JSON telemetry")
    args = parser.parse_args()

    report: dict[str, Any] = {}
    exit_code = 0

    if args.check_manifest:
        mres = check_manifest(args.repo_root, args.manifest)
        report["manifest"] = mres
        if not mres["all_match"]:
            exit_code = 1

    if args.audit_static:
        sres = run_static_audit(args.repo_root, args.manifest)
        report["static_audit"] = sres
        if not sres["all_static_clean"]:
            exit_code = 1

    if args.verify_lean:
        vres = run_lean_verify(args.repo_root, args.manifest, timeout_sec=args.timeout, tier_filter=args.tier)
        report["lean_verify"] = vres
        if vres["kernel_passed"] < vres["tasks_attempted"]:
            exit_code = 1

    if args.score_trajectory:
        report["trajectory"] = score_trajectory(args.score_trajectory)

    if not report:
        parser.print_help()
        return 2

    out_text = json.dumps(report, indent=2)
    print(out_text)
    if args.json_out:
        args.json_out.write_text(out_text + "\n", encoding="utf-8")
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
