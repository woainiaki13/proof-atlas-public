import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Finset
namespace U4TagCut

/-- Left and right endpoint costs are charged only on the mass removed. -/
theorem one_tag (d a l r u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : d ≤ l+u) (ha : a ≤ r+v) :
    min d a ≤ min l r + u + v := by
  rcases le_total l r with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

/-- Direct transfer with no rank term, no dependence on number of tags. -/
theorem transfer {ι : Type*} (I : Finset ι) (d a l r u v : ι → ℝ)
    (K B C F E : ℝ)
    (hu : ∀ i ∈ I, 0 ≤ u i) (hv : ∀ i ∈ I, 0 ≤ v i)
    (hd : ∀ i ∈ I, d i ≤ l i + u i) (ha : ∀ i ∈ I, a i ≤ r i + v i)
    (hc : K ≤ (∑ i ∈ I, min (d i) (a i)) + E)
    (hs : (∑ i ∈ I, u i) + ∑ i ∈ I, v i ≤ 2*(B+C) + F) :
    K ≤ 2*(B+C) + (∑ i ∈ I, min (l i) (r i)) + F + E := by
  have h : (∑ i ∈ I, min (d i) (a i)) ≤
      ∑ i ∈ I, (min (l i) (r i) + u i + v i) :=
    sum_le_sum fun i hi => one_tag _ _ _ _ _ _ (hu i hi) (hv i hi) (hd i hi) (ha i hi)
  rw [sum_add_distrib, sum_add_distrib] at h
  linarith only [hc,hs,h]

/-- Every orbit has a nonnegative change. Active prime orbits cost at least half. -/
theorem fee_change (p η η' : ℝ)
    (hm : 0 ≤ η') (h : η ≤ η' + p) :
    0 ≤ p - η + η' ∧ (1 ≤ p → η < 1/2 → 1 ≤ 2*(p - η + η')) := by
  constructor
  · linarith only [h]
  · intro hp ha
    linarith only [hm,hp,ha]

/-- Count distinct active endpoint losses using one common injection. -/
theorem leak {α β : Type*} [DecidableEq β] (S : Finset α) (I : Finset β)
    (key : α → β) (slack : β → ℝ)
    (inj : Set.InjOn key ↑S)
    (sub : ∀ x ∈ S, key x ∈ I)
    (charge : ∀ x ∈ S, 1/2 ≤ slack (key x))
    (pos : ∀ y ∈ I, 0 ≤ slack y) :
    (S.card : ℝ) ≤ 2 * ∑ y ∈ I, slack y := by
  have h₁ : ∑ _x ∈ S, (1/2:ℝ) ≤ ∑ x ∈ S, slack (key x) := sum_le_sum charge
  have h₂ : S.image key ⊆ I := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact sub x hx
  rw [← sum_image inj] at h₁
  have h₃ := sum_le_sum_of_subset_of_nonneg h₂ (f:=slack) (fun y hy _ => pos y hy)
  rw [sum_const,nsmul_eq_mul] at h₁
  linarith only [h₁,h₃]

/-- An arbitrary finite incidence system with integral shift support.
   The sum of weighted block prices is controlled by actual shift labels. -/
theorem shift_cost {ι α : Type*} (I : Finset ι) (H : Finset α)
    (charge cost : ι → ℝ) (load : ι → α → ℝ)
    (bound : ∀ i ∈ I, 2*cost i ≤ (∑ h ∈ H, load i h) + charge i)
    (perShift : ∀ h ∈ H, (∑ i ∈ I, load i h) ≤ 2) :
    2*(∑ i ∈ I, cost i) ≤ 2*(H.card:ℝ) + ∑ i ∈ I, charge i := by
  have h := sum_le_sum bound
  rw [← mul_sum, sum_add_distrib, sum_comm] at h
  have ht := sum_le_sum perShift
  rw [sum_const,nsmul_eq_mul] at ht
  linarith only [h,ht]

#check @transfer
#check @leak
#print axioms one_tag
#print axioms transfer
#print axioms fee_change
#print axioms leak
#print axioms shift_cost
end U4TagCut
