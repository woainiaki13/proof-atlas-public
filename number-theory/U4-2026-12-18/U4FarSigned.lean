import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Finset

namespace U4FarSigned

/-- The overlap on a single cell is paired in both directions. -/
theorem mismatch (a d u v : ℝ)
    :
    |min (max (a-d) 0) (max (v-u) 0) -
      min (max (d-a) 0) (max (u-v) 0) - (a-d)| ≤ |a-d+u-v| := by
  have h₁ := le_abs_self (a-d+u-v)
  have h₂ := neg_le_abs (a-d+u-v)
  have h₃ := abs_nonneg (a-d+u-v)
  apply abs_le.mpr
  rcases le_total a d with p | p <;> rcases le_total u v with q | q
  · rw [max_eq_right (show a-d ≤ 0 by linarith), max_eq_left (show 0 ≤ d-a by linarith),
        max_eq_right (show u-v ≤ 0 by linarith), min_eq_left (le_max_right _ _),
        min_eq_right (show 0 ≤ d-a by linarith)]
    constructor <;> linarith
  · rw [max_eq_right (show a-d ≤ 0 by linarith), max_eq_left (show 0 ≤ d-a by linarith),
        max_eq_left (show 0 ≤ u-v by linarith), min_eq_left (le_max_right _ _)]
    rcases le_total (d-a) (u-v) with h | h
    · rw [min_eq_left h]; constructor <;> linarith
    · rw [min_eq_right h]; constructor <;> linarith
  · rw [max_eq_left (show 0 ≤ a-d by linarith), max_eq_right (show d-a ≤ 0 by linarith),
        max_eq_left (show 0 ≤ v-u by linarith), min_eq_left (le_max_right _ _)]
    rcases le_total (a-d) (v-u) with h | h
    · rw [min_eq_left h]; constructor <;> linarith
    · rw [min_eq_right h]; constructor <;> linarith
  · rw [max_eq_left (show 0 ≤ a-d by linarith), max_eq_right (show d-a ≤ 0 by linarith),
        max_eq_right (show v-u ≤ 0 by linarith), min_eq_left (le_max_right _ _),
        min_eq_right (show 0 ≤ a-d by linarith)]
    constructor <;> linarith

/-- Only the positive occurrences that escape the selected interval
    need to be numerous. No injectivity of the deletion endpoint is used. -/
theorem outside (target loss localMass distant forward back : ℝ)
    (hs : target ≤ forward - back + loss)
    (hback : 0 ≤ back)
    (hcover : forward ≤ localMass + distant) :
    target - loss - localMass ≤ distant := by linarith

/-- Weighted transfer of a cell identity after summation. -/
theorem weighted {α : Type*} (I : Finset α) (w x y : α → ℝ)
    (hw : ∀ i ∈ I, |w i| ≤ 1) :
    |(∑ i ∈ I, w i * x i) - ∑ i ∈ I, w i * y i| ≤
      ∑ i ∈ I, |x i - y i| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw i hi)

/-- Assignment of the middle term after moving the far cutoff. -/
theorem cutoff (small large middle₁ middle₂ err : ℝ)
    (ht : |small + large| ≤ err)
    (hm : |large + middle₂/2| ≤ middle₁) :
    |small - middle₂/2| ≤ err+middle₁ := by
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#check @mismatch
#check @weighted
#print axioms mismatch
#print axioms outside
#print axioms weighted
#print axioms cutoff
end U4FarSigned
