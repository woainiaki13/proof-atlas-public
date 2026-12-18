import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Finset
namespace U4ShiftLoad

/-- One cell: pay the maximum number of physical representations only once.
    This also covers a cell with zero mass. -/
theorem one_cell {α : Type*} (I : Finset α) (x : α → ℝ) (m W N : ℝ)
    (hN : 0 ≤ N) (hn : ∀ h ∈ I, 0 ≤ x h)
    (hm : ∑ h ∈ I, x h = m)
    (hprod : ∀ h ∈ I, m * x h ≤ W^2 * N) :
    (∑ h ∈ I, (x h)^2) ≤ W^2 * N := by
  have hpos : 0 ≤ m := hm ▸ sum_nonneg hn
  rcases eq_or_lt_of_le hpos with hz | hp
  · have allZero : ∀ h ∈ I, x h = 0 := fun h hh => by
      have hs := single_le_sum hn hh
      rw [hm, ← hz] at hs
      exact le_antisymm hs (hn h hh)
    by_cases hI : I.Nonempty
    · obtain ⟨h,hh⟩ := hI
      have h0 := hprod h hh
      rw [← hz, zero_mul] at h0
      rw [sum_eq_zero (fun i hi => by rw [allZero i hi]; exact zero_pow (by decide))]
      exact h0
    · simp only [not_nonempty_iff_eq_empty.mp hI, sum_empty]
      exact mul_nonneg (sq_nonneg _) hN
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_sum]
    calc
      _ ≤ ∑ h ∈ I, W^2 * N * x h := by
        apply sum_le_sum
        intro h hh
        rw [pow_two (x h), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hprod h hh) (hn h hh)
      _ = _ := by rw [← mul_sum, hm, mul_comm]

/-- Sum over tags without paying their number. For each physical shift,
    take u to be the square root of each active tag weight, zero otherwise,
    and v to be its charge divided by that square root. -/
theorem aggregate {α ι : Type*} (I : Finset ι) (H : Finset α)
    (u v : ι → α → ℝ) (b : ι → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (local_cap : ∀ h ∈ H, ∑ i ∈ I, (u i h)^2 ≤ C)
    (cost : ∀ i ∈ I, ∑ h ∈ H, (v i h)^2 ≤ b i) :
    (∑ h ∈ H, (∑ i ∈ I, u i h * v i h)^2) ≤ C * ∑ i ∈ I, b i := by
  calc
    _ ≤ ∑ h ∈ H, C * ∑ i ∈ I, (v i h)^2 := by
      refine sum_le_sum fun h hh => ?_
      exact (sum_mul_sq_le_sq_mul_sq I (fun i => u i h) (fun i => v i h)).trans
        (mul_le_mul_of_nonneg_right (local_cap h hh) (sum_nonneg fun i _ => sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum cost) hc

/-- The two new edges have the same sum or the same absolute difference
    only along one of the three stated lines in the old matching. -/
theorem forbidden (x y r a : ℤ)
    (h : x+a = r+y ∨ |x-a| = |r-y|) :
    r-a = x-y ∨ r+a = x+y ∨ r-a = y-x := by
  rcases h with h|h
  · left; omega
  rw [abs_eq_abs] at h
  rcases h with h|h
  · right; left; omega
  · right; right; omega

theorem absorb_margin (K missing n : ℕ) (hk : 4 ≤ K) (h : 100*missing ≤ K)
    (hm : n + missing = K) : 18*K + 300 < 100*n := by omega

#check @one_cell
#check @aggregate
#print axioms one_cell
#print axioms aggregate
#print axioms forbidden
#print axioms absorb_margin
end U4ShiftLoad
