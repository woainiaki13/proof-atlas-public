import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Finset

namespace U4DistinctCells

/-- The test uses the actual same-cell counts. No floor is taken after adding an
error to a single cell. The two copies interpretation is recorded separately. -/
theorem slot_bound (m n : ℕ) (e : ℝ)
    (he : 0 ≤ e) (h : (m : ℝ)/2 ≤ n+e) :
    (m : ℝ)/2 ≤ (min m n : ℕ) + e ∧
    (m : ℝ) ≤ (min m (2*n) : ℕ) + 2*e := by
  constructor
  · rcases le_total m n with hmn | hmn
    · rw [min_eq_left hmn]
      have pos : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    · rw [min_eq_right hmn]; exact h
  · rcases le_total m (2*n) with hmn | hmn
    · rw [min_eq_left hmn]; linarith
    · rw [min_eq_right hmn, Nat.cast_mul, Nat.cast_ofNat]
      linarith

/-- A family of injections, using subsets of actual left vertices.
The last clause certifies uniqueness of both endpoints across all cells. -/
theorem distinct_endpoints {ι : Type*} (I : Finset ι)
    (D A : ι → Finset ℕ) (e : ι → ℝ)
    (disD : ∀ i ∈ I, ∀ j ∈ I, ∀ n ∈ D i, n ∈ D j → i = j)
    (disA : ∀ i ∈ I, ∀ j ∈ I, ∀ n ∈ A i, n ∈ A j → i = j)
    (he : ∀ i ∈ I, 0 ≤ e i)
    (h : ∀ i ∈ I, ((D i).card : ℝ)/2 ≤ (A i).card + e i) :
    ∃ (T : ι → Finset ℕ) (f : ∀ i, ↥(T i) ↪ ↥(A i)),
      (∀ i, T i ⊆ D i ∧ (T i).card = min (D i).card (A i).card) ∧
      (∑ i ∈ I, ((D i).card : ℝ))/2 ≤
        (∑ i ∈ I, ((T i).card : ℝ)) + ∑ i ∈ I, e i ∧
      ∀ i ∈ I, ∀ j ∈ I, ∀ x : ↥(T i), ∀ y : ↥(T j),
        (x.val = y.val ∨ (f i x).val = (f j y).val) →
          i = j ∧ x.val = y.val ∧ (f i x).val = (f j y).val := by
  classical
  have small : ∀ i, ∃ S ⊆ D i, S.card = min (D i).card (A i).card :=
    fun i => exists_subset_card_eq (min_le_left _ _)
  choose T ht hs using small
  have emb : ∀ i, Nonempty (↥(T i) ↪ ↥(A i)) := by
    intro i
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe, hs]
    exact min_le_right _ _
  let f := fun i => Classical.choice (emb i)
  refine ⟨T, f, fun i => ⟨ht i, hs i⟩, ?_, ?_⟩
  · rw [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← div_eq_mul_inv, hs]
    exact (slot_bound _ _ _ (he i hi) (h i hi)).1
  · intro i hi j hj x y hor
    have eq : i = j := by
      rcases hor with hx | hf
      · exact disD i hi j hj _ (ht i x.property) (hx.symm ▸ ht j y.property)
      · exact disA i hi j hj _ (f i x).property (hf.symm ▸ (f j y).property)
    subst j
    have xy : x = y := by
      rcases hor with hx | hf
      · exact Subtype.ext hx
      · exact (f i).injective (Subtype.ext hf)
    subst y
    exact ⟨rfl, rfl, rfl⟩

#check @distinct_endpoints
#print axioms slot_bound
#print axioms distinct_endpoints
end U4DistinctCells
