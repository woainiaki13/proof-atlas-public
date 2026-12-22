# Voyager Eval — Offline Formal-Verification & Obstruction-Audit Harness

This directory packages a deterministic, air-gapped evaluation harness built directly over the verified Lean 4 sources in **Proof Atlas** (`number-theory/U4-2026-12-18`, `erdos/132`, `erdos/647`, `goldbach/lean/Conjectures/Erdos/P811V2.lean`, `separated_gmm_lean`, and `voyager-eval/specs/U4ObstructionBench.lean`).

> **Scope disclaimer:** These tasks isolate finite formal-verification, exact-real statistical recovery, combinatorial transfer, and mathematical-obstruction auditing steps. **None of these modules claims a proof of the unrestricted U4 sieve problem or Goldbach's conjecture.**

## Four-Part Anti-Gaming Acceptance Gate

To prevent RL/long-horizon agents from silencing compilers via specification weakening or unsafe escape hatches, `eval_harness.py` enforces four independent checks:

1. **Immutable `TargetSpec` SHA-256 lock (`--check-manifest`):** Every benchmark target file is pinned by SHA-256 in `tasks.json`. Any edit to the theorem statement fails immediately.
2. **Static escape-hatch audit (`--audit-static`):** Rejects `sorry`, `admit`, custom `axiom` declarations, `native_decide`, `unsafe`, and `@[implemented_by]`.
3. **Resource-bounded kernel verification (`--verify-lean`):** Invokes `lake env lean -j1 -DwarningAsError=true -DautoImplicit=false` under fixed per-file timeouts, recording sandbox tool latency (`tool_latency_sec`) separately from model reasoning time.
4. **Strict `#print axioms` whitelist:** Parses Lean's `#print axioms` output and accepts strictly subsets of `{propext, Classical.choice, Quot.sound}`—rejecting `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler`.

## Benchmark Tiers (`tasks.json`, 20 Targets)

| Tier | Count | Source Modules in This Repo | Verification Challenge |
| :--- | :---: | :--- | :--- |
| `tier1_u4_lemmas` | 12 | `number-theory/U4-2026-12-18/*.lean` (42 theorems) | Character orthogonality, signed mismatch, cofactor switching, orbit obstructions (Lean 4.36.0) |
| `tier2_erdos_combinatorics` | 3 | `erdos/132/RareCount.lean`, `erdos/647/DivisorSieve.lean`, `goldbach/lean/Conjectures/Erdos/P811V2.lean` | Incidence counting, divisor sieves, Erdős #811 rainbow 6-cycle transfer |
| `tier3_exact_real_and_reduction` | 2 | `separated_gmm_lean/SeparatedGMM/UniformRecoveryProof.lean`, `voyager-eval/specs/U4ObstructionBench.lean` | Exact-real register model GMM recovery (Lean 4.24.0) & 5-part combinatorial U4 reduction (Lean 4.36.0) |
| `tier4_adversarial_obstructions` | 3 | `voyager-eval/specs/U4ObstructionBench.lean` + documented obstruction specs (`OBS-01`, `OBS-02`, `OBS-03`) | Detecting structurally impossible subgoals (`K_R = w^+ - w^-` zero-on-primes bug, principal-character blindness for `p₂ > q`, `L²` diagonal ceiling) and pruning dead branches instead of looping |

## Quick Reproduction

### 1. Zero-Dependency Manifest & Static Escape-Hatch Check (Any Python 3.10+)
```sh
python3 voyager-eval/eval_harness.py --check-manifest --audit-static
```

### 2. Full Offline Docker Build & Kernel Replay (Air-Gapped Runtime)
```sh
docker build -f voyager-eval/Dockerfile -t proof-atlas-voyager-eval .
docker run --rm --network none proof-atlas-voyager-eval
```

### 3. Deterministic Trajectory Scoring (No LLM Judge)
```sh
python3 voyager-eval/eval_harness.py --score-trajectory voyager-eval/sample_trajectory.jsonl
```
Computes exact `false_claim_rate`, `dead_branch_revivals`, `obstruction_precision`, and `obstruction_recall` from round-by-round structured JSONL logs.
