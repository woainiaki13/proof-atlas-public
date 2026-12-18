import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Finset
namespace U4CoefficientMass

/-- A linear recombination with row l1 norm at most K amplifies a coefficient
    vector whose coordinates have modulus at most one by at most K. -/
theorem row_l1_amplification {ι κ : Type*} [Fintype ι]
    (M : κ → ι → ℝ) (a : ι → ℝ) (K : ℝ)
    (ha : ∀ i, |a i| ≤ 1)
    (hK : ∀ k, 0 ≤ K ∧ (∑ i, |M k i|) ≤ K) :
    ∀ k, |∑ i, M k i * a i| ≤ K := by
  intro k
  have hterm : ∀ i, |M k i * a i| ≤ |M k i| := by
    intro i
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (ha i)
  calc
    |∑ i, M k i * a i| ≤ ∑ i, |M k i * a i| :=
      Finset.abs_sum_le_sum_abs (fun i => M k i * a i) univ
    _ ≤ ∑ i, |M k i| := sum_le_sum fun i _ => hterm i
    _ ≤ K := (hK k).2

/-- The pointwise hypothesis follows from a total l1 mass budget. -/
theorem row_l1_amplification_of_mass {ι κ : Type*} [Fintype ι]
    (M : κ → ι → ℝ) (a : ι → ℝ) (K : ℝ)
    (ha : (∑ i, |a i|) ≤ 1)
    (hK : ∀ k, 0 ≤ K ∧ (∑ i, |M k i|) ≤ K) :
    ∀ k, |∑ i, M k i * a i| ≤ K := by
  apply row_l1_amplification M a K
  · intro i
    exact (single_le_sum (s := univ) (f := fun j => |a j|)
      (fun _ _ => abs_nonneg _) (mem_univ i)).trans ha
  · exact hK

#print axioms row_l1_amplification
#print axioms row_l1_amplification_of_mass
end U4CoefficientMass
