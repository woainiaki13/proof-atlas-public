import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Finset
namespace U4LabelCapacity

theorem min_increment (w f a : ℝ) (hf : 0 ≤ f) :
    min (w + f) a - min w a = min f (max (a - w) 0) := by
  by_cases h : a ≤ w
  · have hsum : a ≤ w + f := le_trans h (le_add_of_nonneg_right hf)
    rw [min_eq_right hsum, min_eq_right h]
    rw [max_eq_right (sub_nonpos.mpr h), min_eq_right hf]
    linarith
  · have hw : w ≤ a := le_of_lt (lt_of_not_ge h)
    rw [min_eq_left hw]
    by_cases hsum : w + f ≤ a
    · rw [min_eq_left hsum, max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
      rw [min_eq_left]
      · linarith
      · linarith
    · have hsum' : a ≤ w + f := le_of_not_ge hsum
      rw [min_eq_right hsum', max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
      rw [min_eq_right]
      · linarith

/-- Sharp scalar overlap bound when only total free label mass is known. -/
theorem overlap_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (w f a : ι → ℝ) (F : ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i) (hF : ∑ i ∈ I, f i ≤ F)
    (_hF0 : 0 ≤ F) :
    ∑ i ∈ I, min (w i + f i) (a i) ≤
      (∑ i ∈ I, min (w i) (a i)) +
        min F (∑ i ∈ I, max (a i - w i) 0) := by
  have heq :
      (∑ i ∈ I, min (w i + f i) (a i)) -
          (∑ i ∈ I, min (w i) (a i)) =
        ∑ i ∈ I, min (f i) (max (a i - w i) 0) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun i hi => min_increment (w i) (f i) (a i) (hf i hi))
  have hleft :
      (∑ i ∈ I, min (f i) (max (a i - w i) 0)) ≤ F := by
    exact (sum_le_sum (fun i hi => min_le_left _ _)).trans hF
  have hright :
      (∑ i ∈ I, min (f i) (max (a i - w i) 0)) ≤
        ∑ i ∈ I, max (a i - w i) 0 :=
    sum_le_sum (fun i hi => min_le_right _ _)
  have hmin := le_min hleft hright
  linarith only [heq, hmin]

/-- If every free endpoint carries at most one unit of total label mass,
    it cannot cover a strict excess of added mass over forced mass. -/
theorem deficit_bound {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (W F A : Finset α) (weight : α → ι → ℝ)
    (cap : ∀ x ∈ F, ∑ i ∈ I, weight x i ≤ 1)
    (cover : ∀ i ∈ I,
      (∑ x ∈ A, weight x i) ≤
        (∑ x ∈ W, weight x i) + (∑ x ∈ F, weight x i)) :
    (∑ i ∈ I, ∑ x ∈ A, weight x i) -
      (∑ i ∈ I, ∑ x ∈ W, weight x i) ≤ (F.card : ℝ) := by
  have hs := sum_le_sum (s := I) (fun i hi => cover i hi)
  rw [sum_add_distrib] at hs
  have hc : (∑ x ∈ F, ∑ i ∈ I, weight x i) ≤ (F.card : ℝ) := by
    have h := sum_le_sum (s := F) (fun x hx => cap x hx)
    rw [sum_const, nsmul_eq_mul] at h
    simpa using h
  rw [sum_comm] at hc
  linarith

theorem no_cover_of_strict
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (W F A : Finset α) (weight : α → ι → ℝ)
    (cap : ∀ x ∈ F, ∑ i ∈ I, weight x i ≤ 1)
    (strict : (F.card : ℝ) <
      (∑ i ∈ I, ∑ x ∈ A, weight x i) -
        (∑ i ∈ I, ∑ x ∈ W, weight x i)) :
    ¬ (∀ i ∈ I,
      (∑ x ∈ A, weight x i) ≤
        (∑ x ∈ W, weight x i) + (∑ x ∈ F, weight x i)) := by
  intro h
  exact (not_lt_of_ge (deficit_bound I W F A weight cap h)) strict

#print axioms deficit_bound
#print axioms no_cover_of_strict
#print axioms min_increment
#print axioms overlap_bound
end U4LabelCapacity
