# U4 · Finite lemmas, 18 December 2026

[Sources and related work](../../bibliography/u4.md) · [BibTeX](../../bibliography/u4.bib)

These files isolate finite arguments from a sieve problem. In the underlying problem one exchanges equally many primes and composites below a fixed even integer $H$, avoids pairs summing to $H$, and bounds the discrepancy on Dirichlet characters. The open step is to control the exchange size uniformly. **These lemmas do not prove the unrestricted U4 statement or Goldbach's conjecture.**

## Reading guide

| Source | Scope |
| --- | --- |
| [MissingClass](U4MissingClass.lean) | Orthogonality converts a bound on nonprincipal character sums and mass at one unit class into a bound on the principal sum. |
| [SingleTwist](U4SingleTwist.lean) | Single-factor and short-interval reductions under explicit hypotheses. |
| [LineEnergy](U4LineEnergy.lean) | An energy inequality for real vectors with bounds on their squared lengths and pairwise inner products. |
| [LabelCapacity](U4LabelCapacity.lean) | Bounds additional overlap by the smaller of free mass and total positive deficit. |
| [DistinctCells](U4DistinctCells.lean) | Counts distinct endpoints from finite cell capacities and injections. |
| [FarSigned](U4FarSigned.lean) | Signed mismatch, weighted sums and cutoff errors. |
| [CofactorSwitch](U4CofactorSwitch.lean) | Equal sieve flags transfer roughness, not primality; finite block error estimates. |
| [ShiftLoad](U4ShiftLoad.lean) | Aggregates costs using a bound on the weight per shift. |
| [TagCut](U4TagCut.lean) | Tracks losses when removing mass from tagged endpoints. |
| [OrbitObstruction](U4OrbitObstruction.lean) | A finite inequality testing multiple orientations with a common fractional witness. |
| [OrbitReserve](U4OrbitReserve.lean) | Scalar and aggregate bounds for paired capacity constraints. |
| [CoefficientMass](U4CoefficientMass.lean) | Bounds linear combinations using row sums of absolute coefficients. |

For example, `U4MissingClass.missing` takes a function $R$ on residues modulo $q$, a unit class $a$, and a bound $B$ on every nonprincipal character sum. With $T(\chi)=\sum_n R(n)\chi(n)$, it gives

$$
|T(1)|\le \varphi(q)|R(a)|+(\varphi(q)-1)B.
$$

The principal character is zero off the units. In particular, a missing unit class removes the first term. This is a consequence of character orthogonality, not a novelty claim. The arithmetic hypotheses required to apply the other finite bounds to a specific exchange must likewise be checked separately.

## Reproduce

From the repository root, use the parent project's pinned Lean 4.36.0 and mathlib:

```sh
set -e
cd number-theory
lake exe cache get
for f in U4-2026-12-18/*.lean; do
  lake env lean -j1 -DwarningAsError=true -DautoImplicit=false "$f"
done
```

The source files include `#print axioms` queries. Check both the exit code and the reported dependencies.
