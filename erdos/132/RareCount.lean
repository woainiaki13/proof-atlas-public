import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- Finite counting steps of the circle manuscript. The geometric input
   (number of distances and overlap bound) is not proved in this file. -/
set_option autoImplicit false
open Finset
namespace ProofAtlas.RareCount

theorem union_lower {α : Type*} [DecidableEq α] (chords radii : Finset α)
    (m : ℕ) (hc : m / 2 ≤ chords.card) (hr : (m + 1) / 2 ≤ radii.card)
    (overlap : (chords ∩ radii).card ≤ 12) :
    m ≤ (chords ∪ radii).card + 12 := by
  have h := card_union_add_card_inter chords radii
  omega

/-- If the multiplicities on the set of attained distances consume at most
    n choose 2 unordered pairs, fewer than n/2 distances occur over n times. -/
theorem few_frequent {α : Type*} (D : Finset α) (mult : α → ℕ) (n : ℕ)
    (hn : 0 < n) (budget : 2 * (∑ x ∈ D, mult x) + n ≤ n * n) :
    2 * (D.filter (fun x => n < mult x)).card < n := by
  let F := D.filter (fun x => n < mult x)
  have h : F.card * (n + 1) ≤ ∑ x ∈ D, mult x := by
    calc
      _ = ∑ _x ∈ F, (n + 1) := by simp [sum_const]
      _ ≤ ∑ x ∈ F, mult x := by
        apply sum_le_sum
        intro x hx
        exact Nat.succ_le_of_lt (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  change 2 * F.card < n
  by_contra! bad
  have hmul := Nat.mul_le_mul_right (n + 1) bad
  nlinarith

/-- Twice the manuscript's rare-distance lower bound, without subtraction
    or division in the natural numbers. D lists positive attained lengths. -/
theorem rare_lower {α : Type*} (D : Finset α) (mult : α → ℕ) (n m C : ℕ)
    (hn : 0 < n) (budget : 2 * (∑ x ∈ D, mult x) + n ≤ n * n)
    (geometry : m ≤ D.card + C) :
    2 * m < 2 * (D.filter (fun x => mult x ≤ n)).card + n + 2 * C := by
  have h := few_frequent D mult n hn budget
  have split := card_filter_add_card_filter_not (s := D) (fun x => n < mult x)
  simp only [not_lt] at split
  omega

#print axioms union_lower
#print axioms few_frequent
#print axioms rare_lower
end ProofAtlas.RareCount
