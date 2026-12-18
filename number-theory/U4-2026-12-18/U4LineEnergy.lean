import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Finset
namespace U4LineEnergy

/-- The ambient coordinate set is arbitrary. It counts each frequency once. -/
theorem overlap {ι α : Type*} [DecidableEq ι] (I : Finset ι) (U : Finset α)
    (v : ι → α → ℝ) (m : ι → ℝ)
    (diag : ∀ i ∈ I, ∑ x ∈ U, v i x * v i x ≤ m i)
    (off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ x ∈ U, v i x * v j x ≤ 1) :
    (∑ x ∈ U, (∑ i ∈ I, v i x)^2) ≤
      (∑ i ∈ I, m i) + (I.card : ℝ) * (I.card - 1 : ℝ) := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ U, v i x * v j x := by
      simp_rw [pow_two, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (1 + if j = i then m i - 1 else 0) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases hij : j = i
      · subst j
        simpa using diag i hi
      · simpa [hij] using off i hi j hj (Ne.symm hij)
    _ = _ := by
      calc
        _ = ∑ i ∈ I, ((I.card : ℝ) + (m i - 1)) := by
          refine sum_congr rfl fun i hi => ?_
          simp [sum_add_distrib, hi]
        _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib]
          simp only [sum_const, nsmul_eq_mul]
          ring

/-- Real unsigned energy on the union from line sums and pairwise overlap.
    For the number theoretic application z is the modulus of the Fourier
    coefficient, possibly set to zero below a threshold. -/
theorem union_energy {ι α : Type*} [DecidableEq ι] (I : Finset ι) (U : Finset α)
    (v : ι → α → ℝ) (m : ι → ℝ) (z : α → ℝ) (W : ℝ)
    (diag : ∀ i ∈ I, ∑ x ∈ U, v i x * v i x ≤ m i)
    (off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ x ∈ U, v i x * v j x ≤ 1)
    (hw : 0 ≤ W) (hm : ∀ i ∈ I, 0 ≤ m i)
    (signal : ∀ i ∈ I, m i * W ≤ ∑ x ∈ U, v i x * z x) :
    ((∑ i ∈ I, m i) * W)^2 ≤
      ((∑ i ∈ I, m i) + (I.card : ℝ) * (I.card - 1 : ℝ)) * ∑ x ∈ U, (z x)^2 := by
  have hl : (∑ i ∈ I, m i) * W ≤ ∑ x ∈ U, (∑ i ∈ I, v i x) * z x := by
    simp_rw [sum_mul]
    rw [sum_comm (s := U)]
    exact sum_le_sum signal
  have hp := mul_nonneg (sum_nonneg hm) hw
  calc
    _ ≤ (∑ x ∈ U, (∑ i ∈ I, v i x) * z x)^2 := pow_le_pow_left₀ hp hl 2
    _ ≤ (∑ x ∈ U, (∑ i ∈ I, v i x)^2) * ∑ x ∈ U, (z x)^2 :=
      sum_mul_sq_le_sq_mul_sq U (fun x => ∑ i ∈ I, v i x) z
    _ ≤ _ := mul_le_mul_of_nonneg_right (overlap I U v m diag off)
      (sum_nonneg fun _ _ => sq_nonneg _)

#check @overlap
#check @union_energy
#print axioms overlap
#print axioms union_energy
end U4LineEnergy
