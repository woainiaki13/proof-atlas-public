import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Finset

namespace U4CofactorSwitch

/-- For equal sieve flags, a prime on the left forces the right to
avoid all tested small prime divisors. No primality of the right is asserted. -/
def rough (Y t : ℕ) : Prop :=
  ∀ d : ℕ, d.Prime → d ≤ Y → ¬ d ∣ t

theorem twin_flag {Y u v : ℕ} (hu : Y < u) (hp : u.Prime)
    (heq : rough Y u ↔ rough Y v) : rough Y v := by
  apply heq.mp
  intro d hd hdy hdvd
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · exact hd.ne_one h
  · exact (not_le_of_gt hu) (h ▸ hdy)

theorem both_composite {Y u v : ℕ} (hu : Y < u) (hv : Y < v)
    (heq : rough Y u ↔ rough Y v) (h : ¬ rough Y u) :
    ¬ u.Prime ∧ ¬ v.Prime :=
  ⟨fun hp => h (twin_flag hu hp Iff.rfl), fun hp => h (twin_flag hv hp heq.symm)⟩

/-- The finite excess majorant, including the empty family of blocks. -/
theorem block_error {α : Type*} [DecidableEq α] (I : Finset α)
    (W E : α → ℝ) (hit : α → Prop) [DecidablePred hit]
    (nw : ∀ i ∈ I, 0 ≤ W i) (ne : ∀ i ∈ I, 0 ≤ E i)
    (miss : ∀ i ∈ I, ¬hit i → W i = 1)
    (bound : ∀ i ∈ I, hit i → W i ≤ E i) :
    let excess := (∏ i ∈ I, W i) - (if ∃ i ∈ I, hit i then (0:ℝ) else 1)
    0 ≤ excess ∧ excess ≤ ∑ i ∈ I, E i * ∏ j ∈ I.erase i, W j := by
  classical
  have np : ∀ i ∈ I, 0 ≤ E i * ∏ j ∈ I.erase i, W j := by
    intro i hi
    exact mul_nonneg (ne i hi) (prod_nonneg fun j hj => nw j (mem_of_mem_erase hj))
  by_cases h : ∃ i ∈ I, hit i
  · simp only [h, ↓reduceIte, sub_zero]
    refine ⟨prod_nonneg nw, ?_⟩
    obtain ⟨i,hi,hp⟩ := h
    calc
      _ = W i * ∏ j ∈ I.erase i, W j := (mul_prod_erase I W hi).symm
      _ ≤ E i * ∏ j ∈ I.erase i, W j := mul_le_mul_of_nonneg_right (bound i hi hp)
        (prod_nonneg fun j hj => nw j (mem_of_mem_erase hj))
      _ ≤ _ := single_le_sum np hi
  · have hw : (∏ i ∈ I, W i) = 1 :=
      prod_eq_one fun i hi => miss i hi (fun hh => h ⟨i,hi,hh⟩)
    simp only [h, ↓reduceIte, hw, sub_self, le_refl, true_and]
    exact sum_nonneg np

/-- Transfer the total error with a single global discrepancy,
rather than estimating the selected deletion set by the ambient density. -/
theorem transfer {α : Type*} (I : Finset α) (a d upperA upperD errA errD : α → ℝ)
    (e : ℝ)
    (ha : ∀ i ∈ I, 0 ≤ upperA i - a i ∧ upperA i - a i ≤ errA i)
    (hd : ∀ i ∈ I, 0 ≤ upperD i - d i ∧ upperD i - d i ≤ errD i)
    (hE : (∑ i ∈ I, errD i) ≤ (∑ i ∈ I, errA i) + e) :
    ∑ i ∈ I, |a i - d i| ≤
      (∑ i ∈ I, |upperA i - upperD i|) + 2*(∑ i ∈ I, errA i) + e := by
  calc
    _ ≤ ∑ i ∈ I, (|upperA i - upperD i| + errA i + errD i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h₁,h₂⟩ := ha i hi
      obtain ⟨h₃,h₄⟩ := hd i hi
      have h₅ := le_abs_self (upperA i - upperD i)
      have h₆ := neg_le_abs (upperA i - upperD i)
      apply abs_le.mpr
      constructor <;> linarith
    _ ≤ _ := by simp only [sum_add_distrib]; linarith

/-- Both colors can use different partitions. The bound on the full
    partition and two bounds on the rough subpartition are sufficient. -/
theorem split_cost {α : Type*} (I : Finset α) (x y z : α → ℝ) :
    ∑ i ∈ I, (|x i - y i| + |z i|) ≤
      (∑ i ∈ I, |x i|) + (∑ i ∈ I, |y i|) + (∑ i ∈ I, |z i|) := by
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i _ => add_le_add_left (abs_sub (x i) (y i)) _

#check @block_error
#check @transfer
#print axioms twin_flag
#print axioms both_composite
#print axioms block_error
#print axioms transfer
#print axioms split_cost
end U4CofactorSwitch
