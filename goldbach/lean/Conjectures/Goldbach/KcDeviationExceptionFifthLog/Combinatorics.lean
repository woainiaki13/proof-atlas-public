import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.KcDeviationExceptionFifthLog.Model

-- Extracted from Conjectures.Goldbach.DyadicExceptionLittleOSqrt.
/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
The finite Balog–Szemerédi–Gowers argument below is from roos-j/lean-trilinearht,
TrilinearHT/Auto/Prerequisites/BalogSzemerediGowers.lean,
revision 7b4209609e6a7fb9d9935973ee8541495f943660. It uses Mathlib only.
-/
namespace KcFifthBsg
open scoped BigOperators Pointwise NNReal

/-- Neighborhood in the first part of a finite bipartite relation. -/
noncomputable def bipartiteNeighborhood {α β : Type*} [Fintype α]
    (E : α → β → Prop) (b : β) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => E a b)

/-- The ordinary counting cardinality of the bipartite edge set. -/
noncomputable def bipartiteEdgeCount {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) : ℕ := by
  classical
  exact ((Finset.univ : Finset (α × β)).filter (fun p => E p.1 p.2)).card

/-- The number of common neighbors of an ordered pair of first-part vertices. -/
noncomputable def bipartiteCodegree {α β : Type*} [Fintype β]
    (E : α → β → Prop) (a a' : α) : ℕ := by
  classical
  exact ((Finset.univ : Finset β).filter (fun b => E a b ∧ E a' b)).card

theorem bipartiteCodegree_symm {α β : Type*} [Fintype β]
    (E : α → β → Prop) (a a' : α) : bipartiteCodegree E a a' = bipartiteCodegree E a' a := by
  classical
  unfold bipartiteCodegree
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- Counting edges by their second-part endpoint gives the neighborhood first moment. -/
theorem bipartite_sum_neighborhood_card {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) :
    ∑ b, (bipartiteNeighborhood E b).card = bipartiteEdgeCount E := by
  classical
  simp only [bipartiteNeighborhood, bipartiteEdgeCount, Finset.card_filter,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Finite Cauchy-Schwarz gives the lower second moment used by dependent random choice. -/
theorem bipartite_edge_sq_le_neighborhood_sq {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) :
    (bipartiteEdgeCount E : ℝ) ^ 2 ≤
      (Fintype.card β : ℝ) * ∑ b, ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
    (fun _ => (1 : ℝ)) (fun b => ((bipartiteNeighborhood E b).card : ℝ))
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Nat.cast_sum, bipartite_sum_neighborhood_card] using h

/-- Source second moment without division, valid also when the part-size bound is zero. -/
theorem bipartite_second_moment_lower {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hη : 0 ≤ η)
    (hβ : Fintype.card β ≤ n) (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    η ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) *
      ∑ b, ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
  have h := bipartite_edge_sq_le_neighborhood_sq E
  have hsq := pow_le_pow_left₀ (mul_nonneg hη (sq_nonneg _)) hedges 2
  have hc : (Fintype.card β : ℝ) ≤ n := by exact_mod_cast hβ
  calc
    _ = (η * (n : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (bipartiteEdgeCount E : ℝ) ^ 2 := hsq
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg
      (fun _ _ => sq_nonneg _)))

/-! ### Bad-pair averaging -/

/-- Ordered pairs in a finite set whose common-neighbor count is below a threshold. -/
noncomputable def bipartiteBadPairs {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) : Finset (α × α) := by
  classical
  exact (Y ×ˢ Y).filter (fun p => (bipartiteCodegree E p.1 p.2 : ℝ) < τ)

/-- Bad partners of a specified vertex, with ordered-pair convention. -/
noncomputable def bipartiteBadPartners {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (a : α) : Finset α := by
  classical
  exact Y.filter (fun a' => (bipartiteCodegree E a a' : ℝ) < τ)

theorem bipartiteBadPairs_card_eq_sum {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) :
    (bipartiteBadPairs E τ Y).card = ∑ a ∈ Y, (bipartiteBadPartners E τ Y a).card := by
  classical
  simp only [bipartiteBadPairs, bipartiteBadPartners, Finset.card_filter, Finset.sum_product]

open scoped Classical in
theorem bipartiteBadPairs_neighborhood_card {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (b : β) :
    (bipartiteBadPairs E τ (bipartiteNeighborhood E b)).card =
      ∑ a, ∑ a', if (bipartiteCodegree E a a' : ℝ) < τ then
        (if E a b ∧ E a' b then 1 else 0) else 0 := by
  classical
  simp only [bipartiteBadPairs, bipartiteNeighborhood, Finset.card_filter,
    Finset.sum_product, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : E a b
  · simp only [ha, ite_true, true_and]
    apply Finset.sum_congr rfl
    intro a' _
    by_cases ha' : E a' b <;>
      by_cases hbad : (bipartiteCodegree E a a' : ℝ) < τ <;> simp [ha', hbad]
  · simp [ha]

/-- A bad ordered pair belongs to exactly its codegree many neighborhoods. -/
theorem bipartite_bad_pairs_double_count {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (τ : ℝ) :
    ∑ b, (bipartiteBadPairs E τ (bipartiteNeighborhood E b)).card =
      ∑ a, ∑ a', if (bipartiteCodegree E a a' : ℝ) < τ then
        bipartiteCodegree E a a' else 0 := by
  classical
  simp_rw [bipartiteBadPairs_neighborhood_card]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  by_cases hbad : (bipartiteCodegree E a a' : ℝ) < τ
  · simp only [hbad, ite_true]
    simp only [bipartiteCodegree, Finset.card_filter]
  · simp [hbad]

/-- The total bad-pair count is at most the codegree threshold times the
number of ordered pairs in the first part. -/
theorem bipartite_bad_pairs_sum_le {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ b, ((bipartiteBadPairs E τ (bipartiteNeighborhood E b)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ 2 * τ := by
  classical
  calc
    _ = ∑ a, ∑ a', ((if (bipartiteCodegree E a a' : ℝ) < τ then
        bipartiteCodegree E a a' else 0 : ℕ) : ℝ) := by
      exact_mod_cast bipartite_bad_pairs_double_count E τ
    _ ≤ ∑ _a : α, ∑ _a' : α, τ := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro a' _
      split_ifs with hbad
      · exact hbad.le
      · simpa only [Nat.cast_zero] using hτ
    _ = _ := by simp; ring

/-- Blueprint `lem:four-paths`, lines 670-674: select an actual neighborhood
whose squared size minus one hundred times its bad ordered pairs is at least
half the density-squared scale. The zero-size case is handled separately by
the final graph theorem, so the sampling step has a positive size bound. -/
theorem bipartite_dense_neighborhood {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hn : 0 < n) (hη : 0 < η)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    ∃ b : β, η ^ 2 * (n : ℝ) ^ 2 / 2 ≤
      ((bipartiteNeighborhood E b).card : ℝ) ^ 2 -
        100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b)).card : ℝ) := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := bipartite_second_moment_lower E hη.le hβ hedges
  have hmoment : η ^ 2 * (n : ℝ) ^ 3 ≤
      ∑ b, ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hnr).mp
    nlinarith only [hm]
  have hbad := bipartite_bad_pairs_sum_le E
    (τ := η ^ 2 * n / 100000) (by positivity)
  have hαr : (Fintype.card α : ℝ) ≤ n := by exact_mod_cast hα
  have hβr : (Fintype.card β : ℝ) ≤ n := by exact_mod_cast hβ
  have hbad' : ∑ b, ((bipartiteBadPairs E (η ^ 2 * n / 100000)
      (bipartiteNeighborhood E b)).card : ℝ) ≤ η ^ 2 * (n : ℝ) ^ 3 / 100000 := by
    apply hbad.trans
    calc
      _ ≤ (n : ℝ) ^ 2 * (η ^ 2 * n / 100000) := by gcongr
      _ = _ := by ring
  have hepos : 0 < bipartiteEdgeCount E := by
    have h : (0 : ℝ) < bipartiteEdgeCount E :=
      (mul_pos hη (sq_pos_of_pos hnr)).trans_le hedges
    exact_mod_cast h
  have hnonempty : (Finset.univ : Finset β).Nonempty := by
    apply Finset.nonempty_of_sum_ne_zero
      (f := fun b => (bipartiteNeighborhood E b).card)
    rw [bipartite_sum_neighborhood_card]
    exact hepos.ne'
  have hsum : (Fintype.card β : ℝ) * (η ^ 2 * (n : ℝ) ^ 2 / 2) ≤
      ∑ b, (((bipartiteNeighborhood E b).card : ℝ) ^ 2 -
        100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b)).card : ℝ)) := by
    apply (mul_le_mul_of_nonneg_right hβr (by positivity)).trans
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    nlinarith only [mul_nonneg (sq_nonneg η) (pow_nonneg hnr.le 3), hnr, hm, hbad']
  have hs : (∑ _b : β, η ^ 2 * (n : ℝ) ^ 2 / 2) ≤
      ∑ b, (((bipartiteNeighborhood E b).card : ℝ) ^ 2 -
        100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b)).card : ℝ)) := by simpa using hsum
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_sum_le hnonempty hs
  exact ⟨b, hb⟩

/-! ### Deleting vertices with many bad partners -/

/-- Retain exactly the vertices with at most one quarter of the neighborhood
as bad partners, as in the source deletion step. -/
noncomputable def bipartiteRetained {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) : Finset α := by
  classical
  exact Y.filter (fun a => ((bipartiteBadPartners E τ Y a).card : ℝ) ≤ Y.card / 4)

theorem mem_bipartiteRetained {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (a : α) :
    a ∈ bipartiteRetained E τ Y ↔ a ∈ Y ∧
      ((bipartiteBadPartners E τ Y a).card : ℝ) ≤ Y.card / 4 := by
  classical
  simp [bipartiteRetained]

theorem bipartiteRetained_subset {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) : bipartiteRetained E τ Y ⊆ Y := by
  intro a ha
  exact ((mem_bipartiteRetained E τ Y a).mp ha).1

open Classical in
/-- Source deletion count: fewer than `|Y|/25` vertices are deleted when
fewer than `|Y|^2/100` ordered pairs are bad. -/
theorem bipartite_deleted_card_lt {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α)
    (hbad : 100 * ((bipartiteBadPairs E τ Y).card : ℝ) < (Y.card : ℝ) ^ 2) :
    ((Y \ bipartiteRetained E τ Y).card : ℝ) < (Y.card : ℝ) / 25 := by
  classical
  have hY : (0 : ℝ) < Y.card := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) Y.card,
      Nat.cast_nonneg (α := ℝ) (bipartiteBadPairs E τ Y).card, hbad]
  have hd : ((Y \ bipartiteRetained E τ Y).card : ℝ) * (Y.card : ℝ) / 4 ≤
      ((bipartiteBadPairs E τ Y).card : ℝ) := by
    calc
      _ = ∑ _a ∈ Y \ bipartiteRetained E τ Y, (Y.card : ℝ) / 4 := by simp; ring
      _ ≤ ∑ a ∈ Y \ bipartiteRetained E τ Y, ((bipartiteBadPartners E τ Y a).card : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        rcases Finset.mem_sdiff.mp ha with ⟨haY, haN⟩
        exact (lt_of_not_ge (fun h => haN ((mem_bipartiteRetained E τ Y a).mpr
          ⟨haY, h⟩))).le
      _ ≤ ∑ a ∈ Y, ((bipartiteBadPartners E τ Y a).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by exact_mod_cast (bipartiteBadPairs_card_eq_sum E τ Y).symm
  apply (mul_lt_mul_iff_right₀ hY).mp
  nlinarith only [hd, hbad]

/-- At least twenty-four twenty-fifths of the neighborhood remains. -/
theorem bipartiteRetained_card_lower {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α)
    (hbad : 100 * ((bipartiteBadPairs E τ Y).card : ℝ) < (Y.card : ℝ) ^ 2) :
    24 * (Y.card : ℝ) / 25 < (bipartiteRetained E τ Y).card := by
  classical
  have hd := bipartite_deleted_card_lt E τ Y hbad
  have he : ((Y \ bipartiteRetained E τ Y).card : ℝ) +
      (bipartiteRetained E τ Y).card = Y.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (bipartiteRetained_subset E τ Y)
  linarith only [hd, he]

/-- Blueprint `lem:four-paths`, line 675: the selected neighborhood is large,
and the actual retained set has size at least `eta*n/4`. Every retained vertex
has at most a quarter of the original neighborhood as bad partners. -/
theorem bipartite_dense_retained_neighborhood {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hn : 0 < n) (hη : 0 < η)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    ∃ b : β, η * n / 2 ≤ ((bipartiteNeighborhood E b).card : ℝ) ∧
      η * n / 4 ≤ ((bipartiteRetained E (η ^ 2 * n / 100000)
        (bipartiteNeighborhood E b)).card : ℝ) ∧
      ∀ a ∈ bipartiteRetained E (η ^ 2 * n / 100000) (bipartiteNeighborhood E b),
        ((bipartiteBadPartners E (η ^ 2 * n / 100000)
          (bipartiteNeighborhood E b) a).card : ℝ) ≤ (bipartiteNeighborhood E b).card / 4 := by
  obtain ⟨b, hb⟩ := bipartite_dense_neighborhood E hn hη hα hβ hedges
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hbad0 := Nat.cast_nonneg (α := ℝ)
    (bipartiteBadPairs E (η ^ 2 * n / 100000) (bipartiteNeighborhood E b)).card
  have hY : η * n / 2 ≤ ((bipartiteNeighborhood E b).card : ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    nlinarith only [sq_nonneg (η * (n : ℝ)), hb]
  have hbad : 100 * ((bipartiteBadPairs E (η ^ 2 * n / 100000)
      (bipartiteNeighborhood E b)).card : ℝ) < ((bipartiteNeighborhood E b).card : ℝ) ^ 2 := by
    have hp : 0 < η ^ 2 * (n : ℝ) ^ 2 / 2 := by positivity
    linarith
  have hret := bipartiteRetained_card_lower E (η ^ 2 * n / 100000)
    (bipartiteNeighborhood E b) hbad
  refine ⟨b, hY, ?_, ?_⟩
  · have hx : 0 ≤ η * (n : ℝ) := mul_nonneg hη.le hnr.le
    linarith
  · intro a ha
    exact ((mem_bipartiteRetained E _ _ a).mp ha).2

/-! ### Common middle vertices and four-step paths -/

/-- The common good partners of two retained endpoints inside the original neighborhood. -/
noncomputable def bipartiteCommonGood {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (x y : α) : Finset α := by
  classical
  exact Y \ (bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y)

theorem mem_bipartiteCommonGood {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) (x y u : α) :
    u ∈ bipartiteCommonGood E τ Y x y ↔ u ∈ Y ∧
      τ ≤ (bipartiteCodegree E x u : ℝ) ∧ τ ≤ (bipartiteCodegree E y u : ℝ) := by
  classical
  simp only [bipartiteCommonGood, bipartiteBadPartners, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hu, hbad⟩
    exact ⟨hu, le_of_not_gt (fun h => hbad (Or.inl ⟨hu, h⟩)),
      le_of_not_gt (fun h => hbad (Or.inr ⟨hu, h⟩))⟩
  · rintro ⟨hu, hx, hy⟩
    exact ⟨hu, fun h => h.elim (fun h => (not_lt_of_ge hx) h.2)
      (fun h => (not_lt_of_ge hy) h.2)⟩

/-- At least half the original neighborhood is a good partner of both retained endpoints. -/
theorem bipartiteCommonGood_card_lower {α β : Type*} [Fintype β]
    (E : α → β → Prop) (τ : ℝ) (Y : Finset α) {x y : α}
    (hx : x ∈ bipartiteRetained E τ Y) (hy : y ∈ bipartiteRetained E τ Y) :
    (Y.card : ℝ) / 2 ≤ (bipartiteCommonGood E τ Y x y).card := by
  classical
  have hsub : bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y ⊆ Y := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu <;>
      exact (Finset.mem_filter.mp hu).1
  have he : ((bipartiteCommonGood E τ Y x y).card : ℝ) +
      (bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y).card = Y.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hc : ((bipartiteBadPartners E τ Y x ∪ bipartiteBadPartners E τ Y y).card : ℝ) ≤
      (bipartiteBadPartners E τ Y x).card + (bipartiteBadPartners E τ Y y).card := by
    exact_mod_cast Finset.card_union_le (bipartiteBadPartners E τ Y x)
      (bipartiteBadPartners E τ Y y)
  have hxb := ((mem_bipartiteRetained E τ Y x).mp hx).2
  have hyb := ((mem_bipartiteRetained E τ Y y).mp hy).2
  linarith only [he, hc, hxb, hyb]

/-- Actual four-step paths with fixed endpoints. The three interior vertices
are freely chosen; repeated vertices are permitted. -/
noncomputable def bipartiteFourPaths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (x y : α) : Finset (β × α × β) := by
  classical
  exact Finset.univ.filter (fun p =>
    E x p.1 ∧ E p.2.1 p.1 ∧ E p.2.1 p.2.2 ∧ E y p.2.2)

theorem mem_bipartiteFourPaths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (x y : α) (p : β × α × β) :
    p ∈ bipartiteFourPaths E x y ↔ E x p.1 ∧ E p.2.1 p.1 ∧ E p.2.1 p.2.2 ∧ E y p.2.2 := by
  classical
  simp [bipartiteFourPaths]

/-- Counting paths by their middle vertex gives the product of the two codegrees. -/
theorem bipartiteFourPaths_card {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (x y : α) :
    (bipartiteFourPaths E x y).card =
      ∑ u, bipartiteCodegree E x u * bipartiteCodegree E u y := by
  classical
  simp only [bipartiteFourPaths, bipartiteCodegree, Finset.card_filter,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases h1 : E x b <;> by_cases h2 : E u b <;>
    by_cases h3 : E u c <;> by_cases h4 : E y c <;> simp [h1, h2, h3, h4]

/-- Each common good middle vertex contributes at least the square of the
codegree threshold many distinct paths. -/
theorem bipartiteFourPaths_card_lower {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {τ : ℝ} (hτ : 0 ≤ τ) (Y : Finset α) {x y : α}
    (hx : x ∈ bipartiteRetained E τ Y) (hy : y ∈ bipartiteRetained E τ Y) :
    (Y.card : ℝ) / 2 * τ ^ 2 ≤ (bipartiteFourPaths E x y).card := by
  classical
  apply (mul_le_mul_of_nonneg_right (bipartiteCommonGood_card_lower E τ Y hx hy)
    (sq_nonneg τ)).trans
  calc
    _ = ∑ _u ∈ bipartiteCommonGood E τ Y x y, τ ^ 2 := by simp
    _ ≤ ∑ u ∈ bipartiteCommonGood E τ Y x y,
        (bipartiteCodegree E x u : ℝ) * (bipartiteCodegree E u y : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      have hgood := (mem_bipartiteCommonGood E τ Y x y u).mp hu
      rw [pow_two, bipartiteCodegree_symm E u y]
      exact mul_le_mul hgood.2.1 hgood.2.2 hτ (Nat.cast_nonneg _)
    _ ≤ ∑ u, (bipartiteCodegree E x u : ℝ) * (bipartiteCodegree E u y : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by exact_mod_cast (bipartiteFourPaths_card E x y).symm

/-- The quantitative path count at the exact source codegree threshold. -/
theorem bipartite_retained_four_paths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (_hη : 0 ≤ η) (Y : Finset α)
    (hY : η * n / 2 ≤ (Y.card : ℝ)) {x y : α}
    (hx : x ∈ bipartiteRetained E (η ^ 2 * n / 100000) Y)
    (hy : y ∈ bipartiteRetained E (η ^ 2 * n / 100000) Y) :
    η ^ 5 * (n : ℝ) ^ 3 / 40000000000 ≤ (bipartiteFourPaths E x y).card := by
  have h := bipartiteFourPaths_card_lower E
    (τ := η ^ 2 * n / 100000) (by positivity) Y hx hy
  calc
    _ = (η * n / 2) / 2 * (η ^ 2 * n / 100000) ^ 2 := by ring
    _ ≤ (Y.card : ℝ) / 2 * (η ^ 2 * n / 100000) ^ 2 := by gcongr
    _ ≤ _ := h

/-! ### Dense four-path theorem and proper colors -/

/-- Blueprint `lem:four-paths`, lines 668-679. Both bounds use the same
universal constant `1/40000000000`; paths may repeat vertices. -/
theorem bipartite_dense_four_paths {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) {η : ℝ} {n : ℕ} (hη : 0 < η)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n)
    (hedges : η * (n : ℝ) ^ 2 ≤ bipartiteEdgeCount E) :
    ∃ S : Finset α, η * n / 40000000000 ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        η ^ 5 * (n : ℝ) ^ 3 / 40000000000 ≤ (bipartiteFourPaths E x y).card := by
  by_cases hn : n = 0
  · subst n
    exact ⟨∅, by simp, by simp⟩
  obtain ⟨b, hY, hS, _⟩ := bipartite_dense_retained_neighborhood E
    (Nat.pos_of_ne_zero hn) hη hα hβ hedges
  refine ⟨bipartiteRetained E (η ^ 2 * n / 100000) (bipartiteNeighborhood E b), ?_, ?_⟩
  · have hpos : 0 ≤ η * (n : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
    linarith only [hS]
  · intro x hx y hy
    exact bipartite_retained_four_paths E hη.le _ hY hx hy

/-- Properness means that an incident color determines the opposite endpoint
at a vertex in either part of a bipartite graph. -/
def ProperBipartiteColoring {α β γ : Type*} (E : α → β → Prop)
    (color : α → β → γ) : Prop :=
  (∀ a b b', E a b → E a b' → color a b = color a b' → b = b') ∧
  (∀ a a' b, E a b → E a' b → color a b = color a' b → a = a')

/-- The ordered colors along a four-step path, including the final endpoint. -/
def bipartitePathColors {α β γ : Type*} (color : α → β → γ)
    (x y : α) (p : β × α × β) : γ × γ × γ × γ :=
  (color x p.1, color p.2.1 p.1, color p.2.1 p.2.2, color y p.2.2)

/-- Blueprint `lem:four-paths`, lines 679-680: a start vertex and four ordered
colors recover all three interior vertices and the final endpoint. -/
theorem bipartite_proper_color_recovery {α β γ : Type*}
    (E : α → β → Prop) (color : α → β → γ) (hproper : ProperBipartiteColoring E color)
    {x y y' : α} {p q : β × α × β}
    (hp : E x p.1 ∧ E p.2.1 p.1 ∧ E p.2.1 p.2.2 ∧ E y p.2.2)
    (hq : E x q.1 ∧ E q.2.1 q.1 ∧ E q.2.1 q.2.2 ∧ E y' q.2.2)
    (hc : bipartitePathColors color x y p = bipartitePathColors color x y' q) :
    p = q ∧ y = y' := by
  rcases p with ⟨b, u, c⟩
  rcases q with ⟨b', u', c'⟩
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg (fun z : γ × γ × γ × γ => z.2.1) hc
  have h3 := congrArg (fun z : γ × γ × γ × γ => z.2.2.1) hc
  have h4 := congrArg (fun z : γ × γ × γ × γ => z.2.2.2) hc
  have hb : b = b' := hproper.1 x b b' hp.1 hq.1 h1
  subst b'
  have hu : u = u' := hproper.2 u u' b hp.2.1 hq.2.1 h2
  subst u'
  have hcc : c = c' := hproper.1 u c c' hp.2.2.1 hq.2.2.1 h3
  subst c'
  exact ⟨rfl, hproper.2 y y' c hp.2.2.2 hq.2.2.2 h4⟩

theorem bipartitePathColors_injOn {α β γ : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (color : α → β → γ) (hproper : ProperBipartiteColoring E color)
    (x y : α) : Set.InjOn (bipartitePathColors color x y) (bipartiteFourPaths E x y) := by
  intro p hp q hq hc
  exact (bipartite_proper_color_recovery E color hproper
    ((mem_bipartiteFourPaths E x y p).mp hp)
    ((mem_bipartiteFourPaths E x y q).mp hq) hc).1

/-! ### Popular sums and the energy graph -/

/-- Number of ordered representations of a group element as a sum of two
elements of the given finite set. -/
def sumRepresentationCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card

theorem sumRepresentationCount_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s : G) : sumRepresentationCount A s ≤ A.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq he
    apply Prod.ext he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact add_left_cancel (he ▸ hp'.trans hq'.symm)

theorem sum_sumRepresentationCount {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : ∑ s ∈ A + A, sumRepresentationCount A s = A.card ^ 2 := by
  unfold sumRepresentationCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  rw [Finset.filter_eq_self.mpr]
  · simp [pow_two]
  · intro p hp
    exact Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2

theorem addEnergy_eq_sum_representation_sq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : Finset.addEnergy A A = ∑ s ∈ A + A, sumRepresentationCount A s ^ 2 :=
  Finset.addEnergy_eq_sum_sq' A A

/-- Popular sums at a real threshold; restricting to the sumset makes this
finite even when the ambient abelian group is infinite. -/
noncomputable def popularSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) : Finset G := by
  classical
  exact (A + A).filter (fun s => t ≤ (sumRepresentationCount A s : ℝ))

theorem mem_popularSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) (s : G) :
    s ∈ popularSums A t ↔ s ∈ A + A ∧ t ≤ (sumRepresentationCount A s : ℝ) := by
  classical
  simp [popularSums]

theorem popularSums_mass_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) :
    ∑ s ∈ popularSums A t, (sumRepresentationCount A s : ℝ) ≤ (A.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ s ∈ A + A, (sumRepresentationCount A s : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by exact_mod_cast sum_sumRepresentationCount A

theorem popularSums_card_mul_threshold_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) : (popularSums A t).card * t ≤ (A.card : ℝ) ^ 2 := by
  calc
    _ = ∑ _s ∈ popularSums A t, t := by simp
    _ ≤ ∑ s ∈ popularSums A t, (sumRepresentationCount A s : ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      exact ((mem_popularSums A t s).mp hs).2
    _ ≤ _ := popularSums_mass_le A t

/-- Splitting at the popularity threshold bounds the energy by the popular
mass times `|A|`, plus the threshold times the total representation mass. -/
theorem addEnergy_le_popular_mass {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {t : ℝ} (ht : 0 ≤ t) :
    (Finset.addEnergy A A : ℝ) ≤
      A.card * (∑ s ∈ popularSums A t, (sumRepresentationCount A s : ℝ)) +
        t * (A.card : ℝ) ^ 2 := by
  classical
  have he : (Finset.addEnergy A A : ℝ) =
      ∑ s ∈ A + A, (sumRepresentationCount A s : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_eq_sum_representation_sq A
  have hm : ∑ s ∈ A + A, (sumRepresentationCount A s : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_sumRepresentationCount A
  rw [he, popularSums, Finset.sum_filter]
  rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hr : 0 ≤ (sumRepresentationCount A s : ℝ) := Nat.cast_nonneg _
  have hrn : (sumRepresentationCount A s : ℝ) ≤ A.card := by
    exact_mod_cast sumRepresentationCount_le A s
  split_ifs with hs
  · nlinarith only [mul_nonneg ht hr, hrn]
  · have hrt := (not_le.mp hs).le
    nlinarith

/-- Blueprint `lem:BSG`, lines 685-692: at threshold `|A|/(2K)`, the popular
sumset has at most `2K|A|` elements. -/
theorem popularSums_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K) :
    ((popularSums A ((A.card : ℝ) / (2 * K))).card : ℝ) ≤ 2 * K * A.card := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h := popularSums_card_mul_threshold_le A ((A.card : ℝ) / (2 * K))
  have ht : 0 < (A.card : ℝ) / (2 * K) := by positivity
  apply (mul_le_mul_iff_left₀ ht).mp
  calc
    _ ≤ (A.card : ℝ) ^ 2 := h
    _ = _ := by field_simp

/-- The energy hypothesis forces at least `|A|^2/(2K)` popular ordered pairs. -/
theorem popularSums_mass_lower {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (henergy : (A.card : ℝ) ^ 3 / K ≤ Finset.addEnergy A A) :
    (A.card : ℝ) ^ 2 / (2 * K) ≤
      ∑ s ∈ popularSums A ((A.card : ℝ) / (2 * K)), (sumRepresentationCount A s : ℝ) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h := addEnergy_le_popular_mass A (t := (A.card : ℝ) / (2 * K)) (by positivity)
  apply (mul_le_mul_iff_right₀ hn).mp
  have hid : (A.card : ℝ) * ((A.card : ℝ) ^ 2 / (2 * K)) +
      (A.card : ℝ) / (2 * K) * (A.card : ℝ) ^ 2 = (A.card : ℝ) ^ 3 / K := by ring
  linarith

/-- Graph on two copies of `A`, colored by sums belonging to the popular set. -/
def popularSumGraph {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) (a b : A) : Prop := (a : G) + (b : G) ∈ popularSums A t

theorem popularSumGraph_edge_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) :
    bipartiteEdgeCount (popularSumGraph A t) =
      ∑ s ∈ popularSums A t, sumRepresentationCount A s := by
  classical
  unfold sumRepresentationCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  unfold bipartiteEdgeCount
  apply Finset.card_bij (fun p _ => ((p.1 : G), (p.2 : G)))
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.property, p.2.property⟩,
      (Finset.mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpA, hpD⟩
    rcases Finset.mem_product.mp hpA with ⟨ha, hb⟩
    refine ⟨(⟨p.1, ha⟩, ⟨p.2, hb⟩), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpD⟩

theorem popularSumGraph_proper {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) :
    ProperBipartiteColoring (popularSumGraph A t) (fun a b : A => (a : G) + (b : G)) := by
  constructor
  · intro a b b' _ _ h
    exact Subtype.ext (add_left_cancel h)
  · intro a a' b _ _ h
    exact Subtype.ext (add_right_cancel h)

/-- Blueprint `lem:BSG`, lines 685-692: the popular-sum graph has density
at least `1/(2K)`, and addition gives a proper edge coloring. -/
theorem popularSumGraph_dense {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (henergy : (A.card : ℝ) ^ 3 / K ≤ Finset.addEnergy A A) :
    (1 / (2 * K)) * (A.card : ℝ) ^ 2 ≤
      bipartiteEdgeCount (popularSumGraph A ((A.card : ℝ) / (2 * K))) := by
  have h := popularSums_mass_lower A hA hK henergy
  have he : (bipartiteEdgeCount (popularSumGraph A ((A.card : ℝ) / (2 * K))) : ℝ) =
      ∑ s ∈ popularSums A ((A.card : ℝ) / (2 * K)), (sumRepresentationCount A s : ℝ) := by
    exact_mod_cast popularSumGraph_edge_count A ((A.card : ℝ) / (2 * K))
  rw [he]
  convert h using 1; ring

/-! ### Encoding paths for distinct differences -/

/-- Alternating four sum colors recovers the difference of the endpoints. -/
theorem sumPathColors_alternating {G : Type*} [AddCommGroup G]
    {A : Finset G} (x y : A) (p : A × A × A) :
    let c := bipartitePathColors (fun a b : A => (a : G) + (b : G)) x y p
    c.1 - c.2.1 + c.2.2.1 - c.2.2.2 = (x : G) - (y : G) := by
  dsimp [bipartitePathColors]
  abel

/-- Blueprint `lem:BSG`, lines 693-697. For one chosen endpoint pair per
difference, all four-step paths inject into ordered quadruples of popular
sums. Consequently the difference count times any uniform path lower bound
is at most the fourth power of the number of popular sums. -/
theorem popularSumGraph_difference_card_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (t : ℝ) (S : Finset A) (L : ℝ)
    (hpaths : ∀ x ∈ S, ∀ y ∈ S, L ≤ (bipartiteFourPaths (popularSumGraph A t) x y).card) :
    (((S.image (fun a : A => (a : G))) - (S.image (fun a : A => (a : G)))).card : ℝ) * L ≤
      ((popularSums A t).card : ℝ) ^ 4 := by
  classical
  let T : Finset G := S.image (fun a : A => (a : G))
  let Δ : Finset G := T - T
  have hend : ∀ d : Δ, ∃ x ∈ S, ∃ y ∈ S, (x : G) - (y : G) = (d : G) := by
    intro d
    rcases Finset.mem_sub.mp d.property with ⟨a, ha, b, hb, hab⟩
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    exact ⟨x, hx, y, hy, hab⟩
  choose x hx y hy hxy using hend
  let P : Finset (Σ _d : Δ, A × A × A) :=
    Finset.univ.sigma (fun d => bipartiteFourPaths (popularSumGraph A t) (x d) (y d))
  let colors : (Σ _d : Δ, A × A × A) → G × G × G × G := fun p =>
    bipartitePathColors (fun a b : A => (a : G) + (b : G)) (x p.1) (y p.1) p.2
  have hmap : Set.MapsTo colors P
      ((popularSums A t ×ˢ popularSums A t ×ˢ popularSums A t ×ˢ popularSums A t) :
        Finset (G × G × G × G)) := by
    intro p hp
    have hedges := (mem_bipartiteFourPaths _ _ _ _).mp (Finset.mem_sigma.mp hp).2
    exact Finset.mem_product.mpr ⟨hedges.1, Finset.mem_product.mpr
      ⟨hedges.2.1, Finset.mem_product.mpr ⟨hedges.2.2.1, hedges.2.2.2⟩⟩⟩
  have hinj : Set.InjOn colors P := by
    rintro ⟨d, p⟩ hp ⟨d', q⟩ hq hc
    have halt := congrArg (fun c : G × G × G × G => c.1 - c.2.1 + c.2.2.1 - c.2.2.2) hc
    have hd : d = d' := by
      apply Subtype.ext
      rw [← hxy d, ← hxy d']
      simpa only [colors, sumPathColors_alternating] using halt
    subst d'
    have hp' := (Finset.mem_sigma.mp hp).2
    have hq' := (Finset.mem_sigma.mp hq).2
    have heq := bipartitePathColors_injOn (popularSumGraph A t)
      (fun a b : A => (a : G) + (b : G)) (popularSumGraph_proper A t) (x d) (y d) hp' hq' hc
    exact congrArg (Sigma.mk d) heq
  have hcard := Finset.card_le_card_of_injOn colors hmap hinj
  have hlower : (Δ.card : ℝ) * L ≤ (P.card : ℝ) := by
    calc
      _ = ∑ _d : Δ, L := by simp
      _ ≤ ∑ d : Δ, ((bipartiteFourPaths (popularSumGraph A t) (x d) (y d)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        exact hpaths (x d) (hx d) (y d) (hy d)
      _ = _ := by simp only [P, Finset.card_sigma, Nat.cast_sum]
  change (Δ.card : ℝ) * L ≤ _
  apply hlower.trans
  have hu : (P.card : ℝ) ≤
      ((popularSums A t).card : ℝ) * ((popularSums A t).card *
        ((popularSums A t).card * (popularSums A t).card)) := by
    exact_mod_cast (by simpa only [Finset.card_product] using hcard)
  convert hu using 1; ring

/-! ### Energy to a small difference set -/

/-- Blueprint `lem:BSG`, lines 683-698: if a nonempty finite subset of an
abelian group has additive energy at least `|A|^3/K`, it has a subset of
size at least `|A|/(80000000000 K)` whose difference set has size at most
`10^25 K^10` times its own size. The two numerical constants are universal. -/
theorem balog_szemeredi_gowers {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (henergy : (A.card : ℝ) ^ 3 / K ≤ Finset.addEnergy A A) :
    ∃ S : Finset G, S ⊆ A ∧ (A.card : ℝ) / (80000000000 * K) ≤ S.card ∧
      ((S - S).card : ℝ) ≤ (10 : ℝ) ^ 25 * K ^ 10 * S.card := by
  classical
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  let t : ℝ := (A.card : ℝ) / (2 * K)
  let η : ℝ := 1 / (2 * K)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨S, hS, hpaths⟩ := bipartite_dense_four_paths (popularSumGraph A t) hη
    (n := A.card) (by simp) (by simp) (popularSumGraph_dense A hA hKpos henergy)
  let T : Finset G := S.image (fun a : A => (a : G))
  have hcardT : T.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hsub : T ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
    exact b.property
  have hsize : (A.card : ℝ) / (80000000000 * K) ≤ T.card := by
    rw [hcardT]
    convert hS using 1; dsimp [η]; ring
  refine ⟨T, hsub, hsize, ?_⟩
  let L : ℝ := η ^ 5 * (A.card : ℝ) ^ 3 / 40000000000
  have hL : 0 < L := by dsimp [L]; positivity
  have hcount : ((T - T).card : ℝ) * L ≤ ((popularSums A t).card : ℝ) ^ 4 :=
    popularSumGraph_difference_card_bound A t S L hpaths
  have hD : ((popularSums A t).card : ℝ) ≤ 2 * K * A.card := popularSums_card_le A hA hKpos
  have hD4 : ((popularSums A t).card : ℝ) ^ 4 ≤ (2 * K * A.card) ^ 4 := by
    gcongr
  have hfirst : ((T - T).card : ℝ) ≤ 20480000000000 * K ^ 9 * A.card := by
    apply (mul_le_mul_iff_left₀ hL).mp
    calc
      _ ≤ ((popularSums A t).card : ℝ) ^ 4 := hcount
      _ ≤ (2 * K * A.card) ^ 4 := hD4
      _ = _ := by dsimp [L, η]; field_simp; ring
  have hnT : (A.card : ℝ) ≤ 80000000000 * K * T.card := by
    have h := (div_le_iff₀ (show (0 : ℝ) < 80000000000 * K by positivity)).mp hsize
    nlinarith only [h]
  calc
    ((T - T).card : ℝ) ≤ 20480000000000 * K ^ 9 * A.card := hfirst
    _ ≤ 20480000000000 * K ^ 9 * (80000000000 * K * T.card) := by
      exact mul_le_mul_of_nonneg_left hnT (by positivity)
    _ = 1638400000000000000000000 * K ^ 10 * T.card := by ring
    _ ≤ (10 : ℝ) ^ 25 * K ^ 10 * T.card := by
      gcongr
      norm_num

end KcFifthBsg

namespace KcFifthLog

open Finset
open scoped Pointwise

noncomputable def energy (j : ℕ) (B : Finset ℤ) : ℝ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
    ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
      if (∑ i, f i) = (∑ i, g i) then 1 else 0

def Missing (n : ℤ) : Prop :=
  Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n

def InWindow (N : ℝ) (n : ℤ) : Prop := N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N

def MomentBound (C : ℝ) : Prop :=
  ∀ N : ℝ, 3 ≤ N → ∀ (a d : ℤ) (m : ℕ), d ≠ 0 → 2 ≤ m →
    (∀ k ∈ range m, InWindow N (a + d * (k : ℤ))) →
    ∀ B : Finset ℤ, B.Nonempty →
    (∀ n ∈ B, ∃ k ∈ range m, n = a + d * (k : ℤ) ∧ Missing n) →
    ∀ j : ℕ, 1 ≤ j →
    (B.card : ℝ) ^ (2 * j) / (Real.sqrt (m : ℝ) * Real.log (3 * N) *
      (C * Real.log (3 * N) ^ 2) ^ j) ≤ energy j B

theorem energy_one (B : Finset ℤ) : energy 1 B = B.card := by
  classical
  unfold energy
  simp only [Fin.sum_univ_one]
  rw [show Fintype.piFinset (fun _ : Fin 1 => B) = B.image (fun n _ => n) by
    ext f
    simp only [Fintype.mem_piFinset, mem_image]
    constructor
    · intro hf
      exact ⟨f 0, hf 0, funext fun i => congrArg f (Subsingleton.elim _ _)⟩
    · rintro ⟨n, hn, rfl⟩ i
      exact hn]
  have hinj : Function.Injective (fun (n : ℤ) (_ : Fin 1) => n) :=
    fun _ _ h => congrFun h 0
  rw [sum_image hinj.injOn]
  simp_rw [sum_image hinj.injOn]
  calc
    _ = ∑ _x ∈ B, (1 : ℝ) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_eq_single x]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · exact fun h => (h hx).elim
    _ = _ := by simp

theorem affine_injective (a d : ℤ) (hd : d ≠ 0) :
    Function.Injective (fun k : ℕ => a + d * (k : ℤ)) := by
  intro k l h
  exact Int.ofNat.inj (mul_left_cancel₀ hd (add_left_cancel h))

noncomputable def progression (a d : ℤ) (m : ℕ) : Finset ℤ :=
  (range m).image (fun k : ℕ => a + d * (k : ℤ))

theorem progression_card (a d : ℤ) (m : ℕ) (hd : d ≠ 0) :
    (progression a d m).card = m := by
  rw [progression, card_image_of_injective _ (affine_injective a d hd), card_range]

private theorem affine_between {a d : ℤ} {k l r : ℕ} (hl : l ≤ k) (hr : k ≤ r) :
    min (a + d * (l : ℤ)) (a + d * (r : ℤ)) ≤ a + d * (k : ℤ) ∧
    a + d * (k : ℤ) ≤ max (a + d * (l : ℤ)) (a + d * (r : ℤ)) := by
  have hl' : (l : ℤ) ≤ (k : ℤ) := by exact_mod_cast hl
  have hr' : (k : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  rcases le_total 0 d with hd | hd
  · exact ⟨(min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left hl' hd) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left hr' hd) _).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left hr' hd) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left hl' hd) _).trans (le_max_left _ _)⟩

theorem progression_count {C N : ℝ} (hC : 1 ≤ C) (hM : MomentBound C) (hN : 3 ≤ N)
    {B : Finset ℤ} (hB : ∀ n ∈ B, InWindow N n ∧ Missing n)
    (a d : ℤ) (m : ℕ) (hm : 1 ≤ m) (hd : d ≠ 0) :
    ((B ∩ progression a d m).card : ℝ) ≤ C * Real.log (3 * N) ^ 3 * Real.sqrt m := by
  classical
  let Q := B ∩ progression a d m
  let I := (range m).filter (fun k : ℕ => a + d * (k : ℤ) ∈ B)
  have hQ : Q = I.image (fun k : ℕ => a + d * (k : ℤ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxB, hxP⟩ := mem_inter.mp hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hxP
      exact mem_image.mpr ⟨k, mem_filter.mpr ⟨hk, hxB⟩, rfl⟩
    · intro hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hk).2, mem_image.mpr ⟨k, (mem_filter.mp hk).1, rfl⟩⟩
  have hL : 1 ≤ Real.log (3 * N) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
  have hpow : 1 ≤ Real.log (3 * N) ^ 3 := one_le_pow₀ hL
  have hsq : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  change (Q.card : ℝ) ≤ _
  by_cases hI : I.Nonempty
  · let l := I.min' hI
    let r := I.max' hI
    let w := r + 1 - l
    have hlI : l ∈ I := min'_mem _ _
    have hrI : r ∈ I := max'_mem _ _
    have hlr : l ≤ r := le_max' _ _ hlI
    have hrm : r < m := mem_range.mp (mem_filter.mp hrI).1
    have hwm : w ≤ m := by dsimp [w]; omega
    have hQne : Q.Nonempty := hQ ▸ hI.image _
    have hwQ : Q.card ≤ w := by
      rw [hQ, card_image_of_injective _ (affine_injective a d hd)]
      have hb : I ⊆ Icc l r := fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
      simpa [w] using card_le_card hb
    by_cases hw : 2 ≤ w
    · let b := a + d * (l : ℤ)
      have htrans (k : ℕ) : b + d * (k : ℤ) = a + d * ((l + k : ℕ) : ℤ) := by
        push_cast
        dsimp [b]
        ring
      have hWin : ∀ k ∈ range w, InWindow N (b + d * (k : ℤ)) := by
        intro k hk
        have hkr : l + k ≤ r := by have := mem_range.mp hk; dsimp [w] at this; omega
        obtain ⟨hlo, hhi⟩ := affine_between (a := a) (d := d) (Nat.le_add_right l k) hkr
        have hlo' : (min (a + d * (l : ℤ)) (a + d * (r : ℤ)) : ℤ) ≤ a + d * ((l + k : ℕ) : ℤ) := hlo
        have hlz := (hB _ (mem_filter.mp hlI).2).1
        have hrz := (hB _ (mem_filter.mp hrI).2).1
        rcases le_total (a + d * (l : ℤ)) (a + d * (r : ℤ)) with h | h
        · rw [min_eq_left h] at hlo'
          rw [max_eq_right h] at hhi
          rw [InWindow, htrans]
          exact ⟨hlz.1.trans (by exact_mod_cast hlo'), (by exact_mod_cast hhi :
            ((a + d * ((l + k : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((a + d * (r : ℤ) : ℤ) : ℝ)).trans hrz.2⟩
        · rw [min_eq_right h] at hlo'
          rw [max_eq_left h] at hhi
          rw [InWindow, htrans]
          exact ⟨hrz.1.trans (by exact_mod_cast hlo'), (by exact_mod_cast hhi :
            ((a + d * ((l + k : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((a + d * (l : ℤ) : ℤ) : ℝ)).trans hlz.2⟩
      have hExc : ∀ n ∈ Q, ∃ k ∈ range w, n = b + d * (k : ℤ) ∧ Missing n := by
        intro n hn
        rw [hQ] at hn
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
        have hlk : l ≤ k := min'_le _ _ hk
        have hkr : k ≤ r := le_max' _ _ hk
        refine ⟨k - l, mem_range.mpr (by dsimp [w]; omega), ?_, (hB _ (mem_filter.mp hk).2).2⟩
        rw [htrans, Nat.add_sub_of_le hlk]
      have h := hM N hN b d w hd hw hWin Q hQne hExc 1 le_rfl
      rw [energy_one, pow_one] at h
      norm_num only [Nat.mul_one] at h
      have hpos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQne.card_pos
      have hdpos : 0 < Real.sqrt (w : ℝ) * Real.log (3 * N) *
          (C * Real.log (3 * N) ^ 2) := by
        have hw' : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
        positivity
      have hh := (div_le_iff₀ hdpos).mp h
      have hh' : (Q.card : ℝ) ≤ Real.sqrt (w : ℝ) * Real.log (3 * N) *
          (C * Real.log (3 * N) ^ 2) := by
        apply le_of_mul_le_mul_right _ hpos
        linear_combination hh
      calc
        _ ≤ _ := hh'
        _ = C * Real.log (3 * N) ^ 3 * Real.sqrt w := by ring
        _ ≤ _ := by gcongr
    · have hq1 : (Q.card : ℝ) ≤ 1 := by exact_mod_cast (show Q.card ≤ 1 by omega)
      exact hq1.trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hpow) hsq)
  · rw [not_nonempty_iff_eq_empty.mp hI, image_empty] at hQ
    rw [hQ, card_empty, Nat.cast_zero]
    positivity

theorem translate_sum_bound (S P : Finset ℤ) {H : ℝ} (hS : S.Nonempty)
    (h : ∀ y : ℤ, ((S.filter (fun x => x - y ∈ P)).card : ℝ) ≤ H)
    {D : ℝ} (_hD : 1 ≤ D) (hd : ((S - S).card : ℝ) ≤ D * S.card)
    (hP : P ⊆ 2 • S - 2 • S) : (P.card : ℝ) ≤ D ^ 5 * H := by
  classical
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans (h 0)
  have hsub : S - P ⊆ 3 • S - 2 • S := by
    intro x hx
    obtain ⟨s, hs, p, hp, rfl⟩ := mem_sub.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp (hP hp)
    rw [show 3 • S = S + 2 • S by norm_num [succ_nsmul, add_comm]]
    convert sub_mem_sub (add_mem_add hs hb) ha using 1
    abel
  have hSc : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcards : ((S - P).card : ℝ) ≤ D ^ 5 * S.card := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    have hruzsa := (NNRat.cast_le (K := ℝ)).mpr
      (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hS S 3 2)
    push_cast at hruzsa
    apply hruzsa.trans
    apply mul_le_mul_of_nonneg_right _ hSc.le
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hSc).mpr hd) _
  have hsum : ∑ y ∈ S - P, ((S.filter (fun x => x - y ∈ P)).card : ℝ) =
      (S.card : ℝ) * P.card := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    have hf (x : ℤ) (hx : x ∈ S) :
        (∑ y ∈ S - P, if x - y ∈ P then (1 : ℝ) else 0) = (P.card : ℝ) := by
      rw [← sum_filter]
      have hset : (S - P).filter (fun y => x - y ∈ P) = P.image (fun p => x - p) := by
        ext y
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨_, hp⟩
          exact ⟨x - y, hp, by abel⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨sub_mem_sub hx hp, by convert hp using 1 <;> abel⟩
      rw [hset, sum_const, nsmul_eq_mul, mul_one, card_image_of_injective]
      intro p q hh
      change x - p = x - q at hh
      omega
    rw [sum_congr rfl hf, sum_const, nsmul_eq_mul]
  have hmul : (S.card : ℝ) * P.card ≤ (D ^ 5 * S.card) * H := calc
    _ = _ := hsum.symm
    _ ≤ ∑ _ ∈ S - P, H := sum_le_sum (fun y _ => h y)
    _ = ((S - P).card : ℝ) * H := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcards hH
  apply le_of_mul_le_mul_left _ hSc
  simpa only [mul_left_comm (S.card : ℝ), mul_assoc, mul_comm (S.card : ℝ)] using hmul

end KcFifthLog

namespace KcFifthLog

open Finset
open scoped Pointwise

noncomputable section

def convolve (A : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ a ∈ A, if z - a ∈ A then f a * g (z - a) else 0

def convolutionEnergy (A : Finset ℤ) (f : ℤ → ℝ) : ℝ :=
  ∑ z ∈ A + A, convolve A f f z ^ 2

theorem convolve_eq_filter (A : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) :
    convolve A f g z = ∑ a ∈ A.filter (fun a => z - a ∈ A), f a * g (z - a) :=
  (Finset.sum_filter _ _).symm

private theorem convolve_comm (A : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) :
    convolve A f g z = convolve A g f z := by
  rw [convolve_eq_filter, convolve_eq_filter]
  refine Finset.sum_bij (fun a _ => z - a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    simpa only [sub_sub_cancel] using ha.symm
  · intro a ha b hb hab
    omega
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨z - b, Finset.mem_filter.mpr (by simpa only [sub_sub_cancel] using hb.symm),
      sub_sub_cancel _ _⟩
  · intro a ha
    simp only [sub_sub_cancel, mul_comm]

private theorem convolve_add_left (A : Finset ℤ) (f g h : ℤ → ℝ) (z : ℤ) :
    convolve A (fun x => f x + g x) h z = convolve A f h z + convolve A g h z := by
  simp only [convolve_eq_filter, add_mul, Finset.sum_add_distrib]

private theorem convolve_mono_right {A : Finset ℤ} {f g h : ℤ → ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) (hgh : ∀ a ∈ A, g a ≤ h a) (z : ℤ) :
    convolve A f g z ≤ convolve A f h z := by
  rw [convolve_eq_filter, convolve_eq_filter]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
  exact mul_le_mul_of_nonneg_left (hgh _ hza) (hf _ ha)

private theorem convolve_nonneg {A : Finset ℤ} {f g : ℤ → ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) (hg : ∀ a ∈ A, 0 ≤ g a) (z : ℤ) :
    0 ≤ convolve A f g z := by
  rw [convolve_eq_filter]
  apply Finset.sum_nonneg
  intro a ha
  obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
  exact mul_nonneg (hf _ ha) (hg _ hza)

private theorem sum_translate (A : Finset ℤ) (g : ℤ → ℝ) {a : ℤ} (ha : a ∈ A) :
    (∑ z ∈ A + A, if z - a ∈ A then g (z - a) else 0) = ∑ b ∈ A, g b := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ => z - a) ?_ ?_ ?_ ?_
  · intro z hz
    exact (Finset.mem_filter.mp hz).2
  · intro u hu v hv huv
    omega
  · intro b hb
    exact ⟨a + b, Finset.mem_filter.mpr
      ⟨Finset.add_mem_add ha hb, by simpa only [add_sub_cancel_left]⟩, by omega⟩
  · intro z hz
    rfl

private theorem convolve_young {A : Finset ℤ} {f g : ℤ → ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) :
    (∑ z ∈ A + A, convolve A f g z ^ 2) ≤
      (∑ a ∈ A, f a) ^ 2 * (∑ b ∈ A, g b ^ 2) := by
  let M : ℝ := ∑ a ∈ A, f a
  have hcs (z : ℤ) : convolve A f g z ^ 2 ≤
      M * ∑ a ∈ A, f a * (if z - a ∈ A then g (z - a) ^ 2 else 0) := by
    unfold convolve
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact hf
    · intro a ha
      exact mul_nonneg (hf a ha) (by split <;> positivity)
    · intro a ha
      split
      · rw [mul_pow]
        exact le_of_eq (by ring)
      · simp
  calc
    (∑ z ∈ A + A, convolve A f g z ^ 2) ≤
        ∑ z ∈ A + A, M * (∑ a ∈ A, f a * (if z - a ∈ A then g (z - a) ^ 2 else 0)) :=
      Finset.sum_le_sum (fun z _ => hcs z)
    _ = M ^ 2 * (∑ b ∈ A, g b ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun a ha =>
        congrArg (fun t => f a * t) (sum_translate A (fun b => g b ^ 2) ha)),
        ← Finset.sum_mul, ← mul_assoc, ← pow_two]

private theorem repr_eq_card (U : Finset ℤ) (z : ℤ) :
    (U.filter (fun a => z - a ∈ U)).card =
      ((U ×ˢ U).filter (fun ab => ab.1 + ab.2 = z)).card := by
  refine Finset.card_bij (fun a _ => (a, z - a)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hza⟩, by omega⟩
  · intro a ha b hb hab
    exact congrArg Prod.fst hab
  · rintro ⟨a, b⟩ hab
    obtain ⟨hab, hs⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    change a + b = z at hs
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, ?_⟩
    · simpa only [show z - a = b by omega] using hb
    · congr 1
      omega

private theorem convolve_truncated_sq {A U : Finset ℤ} (hU : U ⊆ A) {f : ℤ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ a ∈ U, 0 ≤ f a ∧ f a ≤ M) :
    convolutionEnergy A (fun a => if a ∈ U then f a else 0) ≤ M ^ 4 * U.addEnergy U := by
  let g : ℤ → ℝ := fun a => if a ∈ U then f a else 0
  have hg : ∀ z, convolve A g g z = ∑ a ∈ U.filter (fun a => z - a ∈ U), f a * f (z - a) := by
    intro z
    rw [convolve_eq_filter]
    have hsub : U.filter (fun a => z - a ∈ U) ⊆ A.filter (fun a => z - a ∈ A) := by
      intro a ha
      obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hU ha, hU hza⟩
    calc
      _ = ∑ a ∈ U.filter (fun a => z - a ∈ U), g a * g (z - a) := by
        symm
        refine Finset.sum_subset hsub ?_
        intro a _ hnot
        simp only [Finset.mem_filter, not_and] at hnot
        by_cases ha' : a ∈ U
        · simp [g, ha', hnot ha']
        · simp [g, ha']
      _ = _ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
        simp [g, ha, hza]
  have hz (z : ℤ) : convolve A g g z ≤ M ^ 2 *
      (((U ×ˢ U).filter (fun ab => ab.1 + ab.2 = z)).card : ℝ) := by
    rw [hg, ← repr_eq_card]
    calc
      _ ≤ ∑ a ∈ U.filter (fun a => z - a ∈ U), M ^ 2 := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨ha, hza⟩ := Finset.mem_filter.mp ha
        rw [pow_two]
        exact mul_le_mul (hf _ ha).2 (hf _ hza).2 (hf _ hza).1 hM
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hgn : ∀ a ∈ A, 0 ≤ g a := by
    intro a ha
    by_cases hu : a ∈ U
    · simpa [g, hu] using (hf a hu).1
    · simp [g, hu]
  let R : ℤ → ℕ := fun z => ((U ×ˢ U).filter (fun ab => ab.1 + ab.2 = z)).card
  have hsum : (∑ z ∈ A + A, (R z : ℝ) ^ 2) = U.addEnergy U := by
    rw [Finset.addEnergy_eq_sum_sq', Nat.cast_sum]
    push_cast
    symm
    refine Finset.sum_subset (by gcongr) ?_
    intro z hz hz'
    have hzero : R z = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.filter_eq_empty_iff.mpr (by
        rintro ⟨a, b⟩ hab hab'
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        exact hz' (hab' ▸ Finset.add_mem_add ha hb))
    change (R z : ℝ) ^ 2 = 0
    simp [hzero]
  change (∑ z ∈ A + A, convolve A g g z ^ 2) ≤ _
  calc
    _ ≤ ∑ z ∈ A + A, (M ^ 2 * (R z : ℝ)) ^ 2 :=
      Finset.sum_le_sum (fun z _ => pow_le_pow_left₀ (convolve_nonneg hgn hgn z) (hz z) 2)
    _ = _ := by simp_rw [mul_pow, ← pow_mul, ← Finset.mul_sum, hsum]

private theorem energy_le_cube (U : Finset ℤ) : U.addEnergy U ≤ U.card ^ 3 := by
  let Q := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter
    (fun x : (ℤ × ℤ) × ℤ × ℤ => x.1.1 + x.2.1 = x.1.2 + x.2.2)
  change Q.card ≤ U.card ^ 3
  let φ (x : (ℤ × ℤ) × ℤ × ℤ) : ℤ × ℤ × ℤ := (x.1.1, x.1.2, x.2.1)
  have h := Finset.card_le_card_of_injOn (t := U ×ˢ (U ×ˢ U)) φ (s := Q) (by
    intro x hx
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp ha
    exact Finset.mem_product.mpr ⟨hc, Finset.mem_product.mpr ⟨hd, (Finset.mem_product.mp hb).1⟩⟩)
    (by
      rintro ⟨⟨a,b⟩,c,d⟩ hx ⟨⟨u,v⟩,w,z⟩ hy h
      have hx' : a + c = b + d := (Finset.mem_filter.mp hx).2
      have hy' : u + w = v + z := (Finset.mem_filter.mp hy).2
      obtain ⟨rfl, rfl, rfl⟩ : a = u ∧ b = v ∧ c = w := by simpa [φ] using h
      have hdz : d = z := by omega
      subst z
      rfl)
  simpa [pow_succ, Nat.mul_assoc] using h

private theorem sq_le_twice_add {a b c d : ℝ} (ha : 0 ≤ a) (hle : a ≤ b + 2 * (c + d)) :
    a ^ 2 ≤ 2 * b ^ 2 + 16 * (c ^ 2 + d ^ 2) := by
  calc
    a ^ 2 ≤ (b + 2 * (c + d)) ^ 2 := pow_le_pow_left₀ ha hle 2
    _ ≤ _ := by nlinarith only [sq_nonneg (b - 2 * (c + d)), sq_nonneg (c - d)]

private theorem truncate_energy {A : Finset ℤ} {f : ℤ → ℝ} {P K : ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) (hmass : ∑ a ∈ A, f a = 1)
    (hP : P = ∑ a ∈ A, f a ^ 2) (hPpos : 0 < P)
    (hK : 1 ≤ K) (henergy : P / K ≤ convolutionEnergy A f) :
    ∃ U : Finset ℤ, U ⊆ A ∧ (∀ a ∈ U, P / (64 * K) ≤ f a) ∧
      P / (4 * K) ≤ (64 * K * P) ^ 4 * U.addEnergy U ∧
      (U.card : ℝ) * (P / (64 * K)) ≤ 1 := by
  let t := 64 * K
  let U := A.filter (fun a => P / t ≤ f a ∧ f a ≤ t * P)
  let g : ℤ → ℝ := fun a => if a ∈ U then f a else 0
  let lo : ℤ → ℝ := fun a => if f a < P / t then f a else 0
  let hi : ℤ → ℝ := fun a => if t * P < f a then f a else 0
  have hKpos : 0 < K := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have hends : P / t ≤ t * P := by
    calc
      _ ≤ P := div_le_self hPpos.le ht1
      _ = 1 * P := (one_mul P).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ht1 hPpos.le
  have hnon {B : ℤ → Prop} [DecidablePred B] :
      ∀ a ∈ A, 0 ≤ (if B a then f a else 0) :=
    fun a ha => by split <;> first | exact hf a ha | exact le_refl 0
  have hle {B : ℤ → Prop} [DecidablePred B] :
      ∀ a ∈ A, (if B a then f a else 0) ≤ f a :=
    fun a ha => by split <;> first | exact le_refl _ | exact hf a ha
  have hpart (a : ℤ) (ha : a ∈ A) : f a = g a + (lo a + hi a) := by
    dsimp only [g, lo, hi]
    have hm : a ∈ U ↔ P / t ≤ f a ∧ f a ≤ t * P := by simp [U, ha]
    by_cases hl : f a < P / t
    · have hu : ¬ t * P < f a := not_lt.mpr (hl.le.trans hends)
      have hn : a ∉ U := fun h => hl.not_ge (hm.mp h).1
      simp [hn, hl, hu]
    · by_cases hu : t * P < f a
      · have hn : a ∉ U := fun h => hu.not_ge (hm.mp h).2
        simp [hn, hl, hu]
      · have hy : a ∈ U := hm.mpr ⟨le_of_not_gt hl, le_of_not_gt hu⟩
        simp [hy, hl, hu]
  have hsplit (k : ℤ → ℝ) (z : ℤ) :
      convolve A f k z = convolve A g k z + (convolve A lo k z + convolve A hi k z) := by
    rw [← convolve_add_left, ← convolve_add_left]
    simp only [convolve_eq_filter]
    exact Finset.sum_congr rfl (fun a ha => congrArg (fun a' => a' * k (z-a))
      (hpart a (Finset.mem_filter.mp ha).1))
  have hpoint (z : ℤ) : convolve A f f z ^ 2 ≤
      2 * convolve A g g z ^ 2 + 16 * (convolve A lo f z ^ 2 + convolve A hi f z ^ 2) := by
    apply sq_le_twice_add (convolve_nonneg hf hf _)
    rw [hsplit f z, convolve_comm A g f z, hsplit g z, convolve_comm A g g z]
    have hl := convolve_mono_right (hnon (B := fun a => f a < P / t))
      (hle (B := fun a => a ∈ U)) z (f := lo) (g := g)
    have hh := convolve_mono_right (hnon (B := fun a => t * P < f a))
      (hle (B := fun a => a ∈ U)) z (f := hi) (g := g)
    linarith only [hl, hh]
  have hlo : (∑ z ∈ A + A, convolve A lo f z ^ 2) ≤ P / t := by
    simp_rw [convolve_comm A lo f]
    apply (convolve_young (g := lo) hf).trans
    rw [hmass, one_pow, one_mul]
    calc
      _ ≤ ∑ a ∈ A, (P / t) * f a := by
        apply Finset.sum_le_sum
        intro a ha
        dsimp only [lo]
        split
        · rw [pow_two]
          exact mul_le_mul_of_nonneg_right (le_of_lt (by assumption)) (hf _ ha)
        · simpa using mul_nonneg (div_nonneg hPpos.le ht.le) (hf _ ha)
      _ = _ := by rw [← Finset.mul_sum, hmass, mul_one]
  have hhiMass : (∑ a ∈ A, hi a) ≤ 1 / t := by
    have hs : t * P * (∑ a ∈ A, hi a) ≤ P := by
      rw [Finset.mul_sum]
      refine le_trans ?_ hP.ge
      apply Finset.sum_le_sum
      intro a ha
      dsimp only [hi]
      split
      · rw [pow_two]
        exact mul_le_mul_of_nonneg_right (le_of_lt (by assumption)) (hf _ ha)
      · simp only [mul_zero, sq_nonneg]
    apply (le_div_iff₀ ht).mpr
    apply (mul_le_mul_iff_left₀ hPpos).mp
    linear_combination hs
  have hhi : (∑ z ∈ A + A, convolve A hi f z ^ 2) ≤ P / t ^ 2 := by
    apply (convolve_young (f := hi) hnon).trans
    rw [← hP]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg hnon) hhiMass 2)
      hPpos.le).trans_eq
    rw [div_pow, one_pow, one_div, div_eq_mul_inv, mul_comm]
  have hsum := Finset.sum_le_sum (s := A + A) (fun z _ => hpoint z)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsmall : 16 * (P / t + P / t ^ 2) ≤ P / (2 * K) := by
    have hst : P / t ^ 2 ≤ P / t := by
      apply div_le_div_of_nonneg_left hPpos.le ht
      nlinarith only [mul_le_mul_of_nonneg_right ht1 ht.le]
    have he : 16 * (P / t + P / t) = P / (2 * K) := by
      dsimp [t]
      field_simp
      ring
    linarith only [hst, he]
  have hmiddle : P / (4 * K) ≤ convolutionEnergy A g := by
    have hscale : P / K = 2 * (P / (4 * K)) + P / (2 * K) := by ring
    unfold convolutionEnergy at henergy ⊢
    linarith only [henergy, hsum, hlo, hhi, hsmall, hscale]
  have hU : U ⊆ A := Finset.filter_subset _ _
  refine ⟨U, hU, fun a ha => (Finset.mem_filter.mp ha).2.1, ?_, ?_⟩
  · exact hmiddle.trans (convolve_truncated_sq hU (mul_nonneg ht.le hPpos.le)
      (fun a ha => ⟨hf a (hU ha), (Finset.mem_filter.mp ha).2.2⟩))
  · change (U.card : ℝ) * (P / t) ≤ 1
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← hmass]
    exact (Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2.1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hU (fun a ha _ => hf a ha))

set_option maxRecDepth 4000 in
/-- A probability distribution with a large convolution moment has a large
subset of its support with controlled difference set and weights bounded below. -/
theorem weighted_small_doubling {A : Finset ℤ} {f : ℤ → ℝ} {P K : ℝ}
    (hf : ∀ a ∈ A, 0 ≤ f a) (hmass : ∑ a ∈ A, f a = 1)
    (hP : P = ∑ a ∈ A, f a ^ 2) (hPpos : 0 < P)
    (hK : 1 ≤ K) (henergy : P / K ≤ convolutionEnergy A f) :
    let D : ℝ := 10 ^ 165 * K ^ 80
    ∃ S : Finset ℤ, S ⊆ A ∧ S.Nonempty ∧
      1 / (D * P) ≤ (S.card : ℝ) ∧ ((S - S).card : ℝ) ≤ D * S.card ∧
      ∀ s ∈ S, P / (64 * K) ≤ f s := by
  classical
  let t : ℝ := 64 * K
  let Q : ℝ := 10 ^ 14 * K ^ 8
  let D : ℝ := 10 ^ 165 * K ^ 80
  have hKpos := zero_lt_one.trans_le hK
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith only [hK]
  have hQ₁ : 1 ≤ Q := by dsimp [Q]; exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  have hQ := zero_lt_one.trans_le hQ₁
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨U, hUA, hUweight, hUenergy, hUmul⟩ := truncate_energy hf hmass hP hPpos hK henergy
  change P / (4 * K) ≤ (t * P) ^ 4 * U.addEnergy U at hUenergy
  change (U.card : ℝ) * (P / t) ≤ 1 at hUmul
  have hUcard : (U.card : ℝ) ≤ t / P := by
    apply (le_div_iff₀ hPpos).mpr
    have hh : (U.card : ℝ) * P / t ≤ 1 := by simpa only [mul_div_assoc] using hUmul
    simpa only [one_mul] using (div_le_iff₀ ht).mp hh
  have hscale : 4 * K * t ^ 7 ≤ Q := calc
    _ = (4 * 64 ^ 7 : ℝ) * K ^ 8 := by dsimp [t]; ring
    _ ≤ Q := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hUr : (t / P) ^ 3 / Q ≤ (U.addEnergy U : ℝ) := calc
    _ ≤ (t / P) ^ 3 / (4 * K * t ^ 7) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hscale
    _ = (P / (4 * K)) / (t * P) ^ 4 := by
      field_simp [ht.ne', hPpos.ne', hKpos.ne']
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hUenergy)
  have hUcube : (U.addEnergy U : ℝ) ≤ (U.card : ℝ) ^ 3 := by exact_mod_cast energy_le_cube U
  have hUlo : 1 / (Q * P) ≤ (U.card : ℝ) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) U.card) hUcard 2
    have hc : (t / P) ^ 3 / Q ≤ (U.card : ℝ) * (t / P) ^ 2 := by
      refine (hUr.trans hUcube).trans ?_
      simpa only [pow_succ _ 2, mul_comm ((U.card : ℝ) ^ 2)] using
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) U.card)
    have hcancel : t / (Q * P) ≤ (U.card : ℝ) := by
      apply (mul_le_mul_iff_left₀ (show 0 < (t / P) ^ 2 by positivity)).mp
      have heq : t / (Q * P) * (t / P) ^ 2 = (t / P) ^ 3 / Q := by ring
      rwa [heq]
    exact (div_le_div_of_nonneg_right ht₁ (by positivity)).trans hcancel
  have hUne : U.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (show (0 : ℝ) < U.card from (by positivity : 0 < 1 / (Q * P)).trans_le hUlo))
  have hUE : (U.card : ℝ) ^ 3 / Q ≤ (U.addEnergy U : ℝ) := by
    refine le_trans ?_ hUr
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hUcard 3) hQ.le
  obtain ⟨S, hSU, hSsize, hSD⟩ := KcFifthBsg.balog_szemeredi_gowers U hUne hQ₁ hUE
  have hQscale : (80000000000 : ℝ) * Q ^ 2 ≤ D := by
    calc
      _ = (80000000000 * (10 : ℝ) ^ 28) * K ^ 16 := by dsimp [Q]; ring
      _ ≤ (10 : ℝ) ^ 165 * K ^ 80 := by gcongr <;> norm_num
  have hSlo : 1 / (D * P) ≤ (S.card : ℝ) := calc
    _ ≤ 1 / (80000000000 * Q ^ 2 * P) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right hQscale hPpos.le
    _ = (1 / (Q * P)) / (80000000000 * Q) := by ring
    _ ≤ (U.card : ℝ) / (80000000000 * Q) := div_le_div_of_nonneg_right hUlo (by positivity)
    _ ≤ _ := hSsize
  have hSne : S.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (show (0 : ℝ) < S.card from (by positivity : 0 < 1 / (D * P)).trans_le hSlo))
  refine ⟨S, hSU.trans hUA, hSne, hSlo, ?_, fun s hs => hUweight s (hSU hs)⟩
  convert hSD using 1
  dsimp [D, Q]
  ring

end

end KcFifthLog

namespace KcFifthLog

open Finset

theorem interval_energy_lower {C N : ℝ} (hC : 1 ≤ C) (hM : MomentBound C) (hN : 3 ≤ N)
    {B : Finset ℤ} (hB : B.Nonempty) (hwin : ∀ n ∈ B, InWindow N n ∧ Missing n)
    {j : ℕ} (hj : 1 ≤ j) :
    (B.card : ℝ) ^ (2 * j) / (Real.sqrt (3 * N) * Real.log (3 * N) *
      (C * Real.log (3 * N) ^ 2) ^ j) ≤ energy j B := by
  let a : ℤ := ⌈N⌉
  let e : ℤ := ⌊2 * N⌋
  let m : ℕ := (e - a + 1).toNat
  have ha₁ : N ≤ (a : ℝ) := Int.le_ceil N
  have ha₂ : (a : ℝ) < N + 1 := Int.ceil_lt_add_one N
  have he₁ : (e : ℝ) ≤ 2 * N := Int.floor_le _
  have he₂ : 2 * N < (e : ℝ) + 1 := Int.lt_floor_add_one _
  have hae : a + 1 ≤ e := by
    have hh : (a : ℝ) + 1 ≤ (e : ℝ) := by linarith
    exact_mod_cast hh
  have hmcast : (m : ℤ) = e - a + 1 := Int.toNat_of_nonneg (by omega)
  have hm : 2 ≤ m := by omega
  have hmR : (m : ℝ) ≤ 3 * N := by
    have h : (m : ℝ) = (e : ℝ) - (a : ℝ) + 1 := by exact_mod_cast hmcast
    linarith
  have hAP : ∀ k ∈ range m, InWindow N (a + 1 * (k : ℤ)) := by
    intro k hk
    have hk' := mem_range.mp hk
    have hleft : a ≤ a + 1 * (k : ℤ) := by omega
    have hright : a + 1 * (k : ℤ) ≤ e := by omega
    exact ⟨ha₁.trans (by exact_mod_cast hleft), (by exact_mod_cast hright :
      ((a + 1 * (k : ℤ) : ℤ) : ℝ) ≤ (e : ℝ)).trans he₁⟩
  have hAPB : ∀ n ∈ B, ∃ k ∈ range m, n = a + 1 * (k : ℤ) ∧ Missing n := by
    intro n hn
    obtain ⟨⟨hlo, hhi⟩, hmiss⟩ := hwin n hn
    have han : a ≤ n := Int.ceil_le.mpr hlo
    have hne : n ≤ e := Int.le_floor.mpr hhi
    have hkn : (((n - a).toNat : ℕ) : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
    refine ⟨(n - a).toNat, mem_range.mpr ?_, ?_, hmiss⟩ <;> omega
  have hL : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  have hn : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  refine le_trans ?_ (hM N hN a 1 m one_ne_zero hm hAP B hB hAPB j hj)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

end KcFifthLog

namespace KcFifthLog

open Finset
open scoped Pointwise

noncomputable section

private def tupleSum (B : Finset ℤ) (j : ℕ) (f : Fin j → B) : ℤ :=
  ∑ i, (f i : ℤ)

/-- The finite set of possible values of the sum of an ordered tuple. -/
def tupleSupport (B : Finset ℤ) (j : ℕ) : Finset ℤ :=
  univ.image (tupleSum B j)

private def tupleCount (B : Finset ℤ) (j : ℕ) (z : ℤ) : ℝ :=
  ((univ.filter (fun f => tupleSum B j f = z)).card : ℕ)

/-- The sum distribution of an ordered tuple drawn uniformly from the given set. -/
def tupleWeight (B : Finset ℤ) (j : ℕ) (z : ℤ) : ℝ :=
  tupleCount B j z / (B.card : ℝ) ^ j

def tupleMoment (B : Finset ℤ) (j : ℕ) : ℝ :=
  ∑ z ∈ tupleSupport B j, tupleWeight B j z ^ 2

theorem tupleWeight_nonneg (B : Finset ℤ) (j : ℕ) (z : ℤ) : 0 ≤ tupleWeight B j z := by
  unfold tupleWeight tupleCount
  positivity

private theorem tupleWeight_of_not_mem {B : Finset ℤ} {j : ℕ} {z : ℤ}
    (hz : z ∉ tupleSupport B j) : tupleWeight B j z = 0 := by
  have he : univ.filter (fun f => tupleSum B j f = z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact hz (mem_image.mpr ⟨f, mem_univ _, (mem_filter.mp hf).2⟩)
  simp [tupleWeight, tupleCount, he]

private theorem sum_tupleCount (B : Finset ℤ) (j : ℕ) (φ : ℤ → ℝ) :
    (∑ z ∈ tupleSupport B j, tupleCount B j z * φ z) =
      ∑ f : Fin j → B, φ (tupleSum B j f) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := tupleSum B j)
    (s := (univ : Finset (Fin j → B))) (t := tupleSupport B j)
    (fun f hf => Finset.mem_image_of_mem _ hf) (fun f => φ (tupleSum B j f))]
  apply Finset.sum_congr rfl
  intro z hz
  rw [tupleCount, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro f hf
  rw [(mem_filter.mp hf).2]

private theorem sum_tupleWeight (B : Finset ℤ) (j : ℕ) (φ : ℤ → ℝ) :
    (∑ z ∈ tupleSupport B j, tupleWeight B j z * φ z) =
      (∑ f : Fin j → B, φ (tupleSum B j f)) / (B.card : ℝ) ^ j := by
  simp only [tupleWeight, div_mul_eq_mul_div, ← Finset.sum_div, sum_tupleCount]

theorem tupleWeight_sum {B : Finset ℤ} (hB : B.Nonempty) (j : ℕ) :
    (∑ z ∈ tupleSupport B j, tupleWeight B j z) = 1 := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  simpa [Fintype.card_fun, Fintype.card_coe, hcard] using sum_tupleWeight B j (fun _ => 1)

theorem tupleMoment_pos {B : Finset ℤ} (hB : B.Nonempty) (j : ℕ) : 0 < tupleMoment B j := by
  unfold tupleMoment
  have h : ∃ z ∈ tupleSupport B j, 0 < tupleWeight B j z := by
    by_contra! hn
    have hh := Finset.sum_nonpos hn
    rw [tupleWeight_sum hB j] at hh
    norm_num at hh
  obtain ⟨z, hz, hp⟩ := h
  exact Finset.sum_pos' (fun x hx => sq_nonneg _) ⟨z, hz, sq_pos_of_pos hp⟩

private theorem sum_tuple_subtype (B : Finset ℤ) (j : ℕ) (F : (Fin j → ℤ) → ℝ) :
    (∑ f : Fin j → B, F (fun i => ↑(f i))) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B), F f := by
  refine Finset.sum_bij (fun f _ i => (f i : ℤ)) ?_ ?_ ?_ ?_
  · intro f hf
    exact Fintype.mem_piFinset.mpr (fun i => (f i).property)
  · intro a ha b hb hab
    exact funext (fun i => Subtype.ext (congrFun hab i))
  · intro g hg
    exact ⟨fun i => ⟨g i, Fintype.mem_piFinset.mp hg i⟩, mem_univ _, rfl⟩
  · intro f hf
    rfl

private theorem sum_tupleCount_square (B : Finset ℤ) (j : ℕ) :
    (∑ z ∈ tupleSupport B j, tupleCount B j z ^ 2) = energy j B := by
  simp only [pow_two, sum_tupleCount]
  unfold energy
  rw [← sum_tuple_subtype]
  apply Finset.sum_congr rfl
  intro f hf
  rw [← sum_tuple_subtype]
  unfold tupleCount tupleSum
  simp only [eq_comm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem tupleMoment_eq_energy (B : Finset ℤ) (j : ℕ) :
    tupleMoment B j = energy j B / (B.card : ℝ) ^ (2 * j) := by
  simp only [tupleMoment, tupleWeight, div_pow, ← Finset.sum_div, sum_tupleCount_square]
  rw [← pow_mul, mul_comm]

private theorem sum_tuple_add (B : Finset ℤ) (i j : ℕ) (φ : ℤ → ℝ) :
    (∑ f : Fin (i + j) → B, φ (tupleSum B (i + j) f)) =
      ∑ (a : Fin i → B), ∑ b : Fin j → B, φ (tupleSum B i a + tupleSum B j b) := by
  rw [← (Fin.appendEquiv i j).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  congr 1
  simp [tupleSum, Fin.appendEquiv, Fin.sum_univ_add]

private theorem sum_tupleWeight_add (B : Finset ℤ) (i j : ℕ) (φ : ℤ → ℝ) :
    (∑ z ∈ tupleSupport B (i + j), tupleWeight B (i + j) z * φ z) =
      ∑ a ∈ tupleSupport B i,
        ∑ b ∈ tupleSupport B j, tupleWeight B i a * (tupleWeight B j b * φ (a + b)) := by
  simp_rw [← Finset.mul_sum, sum_tupleWeight]
  rw [sum_tuple_add]
  simp only [pow_add, ← Finset.sum_div, div_div, mul_comm ((B.card : ℝ) ^ j)]

private theorem sum_tupleWeight_delta (B : Finset ℤ) (j : ℕ) (z : ℤ) :
    (∑ a ∈ tupleSupport B j, tupleWeight B j a * (if a = z then 1 else 0)) = tupleWeight B j z := by
  classical
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
  split
  · rfl
  · exact (tupleWeight_of_not_mem (by assumption)).symm

private theorem tupleWeight_add (B : Finset ℤ) (i j : ℕ) (z : ℤ) :
    tupleWeight B (i + j) z = ∑ a ∈ tupleSupport B i, tupleWeight B i a * tupleWeight B j (z - a) := by
  rw [← sum_tupleWeight_delta B (i + j) z, sum_tupleWeight_add]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mul_sum, ← sum_tupleWeight_delta B j (z - a)]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  simp only [show a + b = z ↔ b = z - a by omega]

private theorem tupleSupport_add (B : Finset ℤ) (i j : ℕ) :
    tupleSupport B (i + j) = tupleSupport B i + tupleSupport B j := by
  ext z
  simp only [tupleSupport, mem_image, mem_univ, true_and, mem_add]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨_, ⟨fun k => f (Fin.castAdd j k), rfl⟩, _, ⟨fun k => f (Fin.natAdd i k), rfl⟩, ?_⟩
    exact (Fin.sum_univ_add (fun k : Fin (i+j) => (f k : ℤ))).symm
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine ⟨Fin.append a b, ?_⟩
    simp [tupleSum, Fin.sum_univ_add]

theorem tupleMoment_double {B : Finset ℤ} (j : ℕ) :
    tupleMoment B (2*j) = convolutionEnergy (tupleSupport B j) (tupleWeight B j) := by
  rw [two_mul, tupleMoment, tupleSupport_add, convolutionEnergy]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  rw [tupleWeight_add, convolve]
  apply Finset.sum_congr rfl
  intro a ha
  split
  · rfl
  · rename_i h
    rw [tupleWeight_of_not_mem h, mul_zero]

private theorem sum_tupleWeight_one (B : Finset ℤ) (φ : ℤ → ℝ) :
    (∑ z ∈ tupleSupport B 1, tupleWeight B 1 z * φ z) =
      (∑ b ∈ B, φ b) / (B.card : ℝ) := by
  rw [sum_tupleWeight, pow_one, ← (Equiv.funUnique (Fin 1) B).symm.sum_comp]
  simp only [tupleSum, Fin.sum_univ_one, Equiv.funUnique_symm_apply, uniqueElim_const]
  rw [Finset.sum_coe_sort]

theorem tupleMoment_one {B : Finset ℤ} (hB : B.Nonempty) : tupleMoment B 1 = 1 / (B.card : ℝ) := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hs : tupleSupport B 1 = B := by
    ext z
    simp only [tupleSupport, mem_image, mem_univ, true_and, tupleSum, Fin.sum_univ_one]
    constructor
    · rintro ⟨f, rfl⟩
      exact (f 0).property
    · intro hz
      exact ⟨fun _ => ⟨z, hz⟩, rfl⟩
  have hw (z : ℤ) (hz : z ∈ B) : tupleWeight B 1 z = 1 / (B.card : ℝ) := by
    rw [← sum_tupleWeight_delta B 1 z, sum_tupleWeight_one, Finset.sum_ite_eq']
    simp only [hz, ite_true]
  unfold tupleMoment
  rw [hs, Finset.sum_congr rfl (fun z hz => congrArg (fun r : ℝ => r ^ 2) (hw z hz))]
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

private theorem tupleWeight_succ (B : Finset ℤ) (j : ℕ) (z : ℤ) :
    tupleWeight B (j + 1) z = (∑ b ∈ B, tupleWeight B j (z - b)) / B.card := by
  rw [Nat.add_comm j 1, tupleWeight_add, sum_tupleWeight_one]

private theorem sum_shift_square_le (B : Finset ℤ) (j : ℕ) (Q : Finset ℤ) (c : ℤ) :
    (∑ z ∈ Q, tupleWeight B j (z - c) ^ 2) ≤ tupleMoment B j := by
  let R := Q.image (fun z => z - c)
  calc
    _ = ∑ z ∈ R, tupleWeight B j z ^ 2 := by
      rw [Finset.sum_image]
      intro x hx y hy h
      change x - c = y - c at h
      omega
    _ = ∑ z ∈ R ∩ tupleSupport B j, tupleWeight B j z ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.inter_subset_left) ?_
      intro z hz h
      have hnot : z ∉ tupleSupport B j := fun hpos => h (mem_inter.mpr ⟨hz, hpos⟩)
      simp [tupleWeight_of_not_mem hnot]
    _ ≤ tupleMoment B j :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun z _ _ => sq_nonneg _)

theorem tupleMoment_antitone {B : Finset ℤ} (hB : B.Nonempty) : Antitone (tupleMoment B) := by
  apply antitone_nat_of_succ_le
  intro j
  have hcard : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hbound (z : ℤ) : tupleWeight B (j + 1) z ^ 2 ≤
      (∑ b ∈ B, tupleWeight B j (z - b) ^ 2) / B.card := by
    have hcs : (∑ b ∈ B, tupleWeight B j (z - b)) ^ 2 ≤
        B.card * ∑ b ∈ B, tupleWeight B j (z - b) ^ 2 := by
      simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq B
        (fun _ => (1 : ℝ)) (fun b => tupleWeight B j (z - b))
    rw [tupleWeight_succ, div_pow]
    apply (div_le_div_of_nonneg_right hcs (sq_nonneg (B.card : ℝ))).trans_eq
    field_simp
  calc
    tupleMoment B (j+1) ≤
        ∑ z ∈ tupleSupport B (j+1), (∑ b ∈ B, tupleWeight B j (z - b) ^ 2) / B.card :=
      Finset.sum_le_sum (fun z _ => hbound z)
    _ = (∑ b ∈ B, ∑ z ∈ tupleSupport B (j+1), tupleWeight B j (z - b) ^ 2) / B.card := by
      rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ tupleMoment B j := by
      apply (div_le_iff₀ hcard).mpr
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun b _ => sum_shift_square_le B j _ b)

/-- The normalized mass in translates of a set is bounded by the maximum one-step mass. -/
theorem tupleWeight_local_bound {B P : Finset ℤ} (hB : B.Nonempty) {j : ℕ} (hj : 1 ≤ j)
    {H : ℝ} (h : ∀ y : ℤ, ((B.filter (fun x => x - y ∈ P)).card : ℝ) ≤ H) (y : ℤ) :
    (∑ x ∈ (tupleSupport B j).filter (fun x => x - y ∈ P), tupleWeight B j x) ≤ H / B.card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 1 k]
  have hfilter :
      (∑ x ∈ (tupleSupport B (k + 1)).filter (fun x => x - y ∈ P), tupleWeight B (k + 1) x) =
        ∑ x ∈ tupleSupport B (k + 1), tupleWeight B (k + 1) x * (if x - y ∈ P then 1 else 0) := by
    rw [Finset.sum_filter]
    simp only [mul_ite, mul_one, mul_zero]
  rw [hfilter, sum_tupleWeight_add]
  have hone (a : ℤ) : (∑ b ∈ tupleSupport B 1,
      tupleWeight B 1 b * (if a + b - y ∈ P then (1 : ℝ) else 0)) ≤ H / B.card := by
    rw [sum_tupleWeight_one]
    simp only [show ∀ b : ℤ, a + b - y = b - (y - a) by intro b; omega]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_le_div_of_nonneg_right (h (y - a)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ a ∈ tupleSupport B k, tupleWeight B k a * (H / B.card) := by
      refine Finset.sum_le_sum (fun a ha => ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hone a) (tupleWeight_nonneg B k a)
    _ = _ := by rw [← Finset.sum_mul, tupleWeight_sum hB, one_mul]

end

end KcFifthLog

namespace KcFifthLog

open Finset FifthLogParameters

noncomputable section

private def badThrough (m : ℕ) : Finset ℕ := by
  classical
  exact (Icc 4 m).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)

private theorem mem_badThrough {n m : ℕ} :
    n ∈ badThrough m ↔ 4 ≤ n ∧ n ≤ m ∧ Even n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  classical
  simp only [badThrough, mem_filter, mem_Icc, and_assoc]

private theorem badThrough_card_le (m : ℕ) : (badThrough m).card ≤ m := by
  have hsub : badThrough m ⊆ Icc 1 m := by
    intro n hn
    have h := mem_badThrough.mp hn
    exact mem_Icc.mpr ⟨by omega, h.2.1⟩
  exact (card_le_card hsub).trans (by simp)

private theorem half_slice_bound {a N₀ : ℝ}
    (hlocal : ∀ N : ℝ, N₀ ≤ N → ∀ B : Finset ℤ,
      (∀ n ∈ B, InWindow N n ∧ Missing n) →
      (B.card : ℝ) ≤ Real.sqrt N * Real.exp (-saving a (Real.log (3 * N))))
    (m : ℕ) (hm : N₀ ≤ (m : ℝ) / 2) :
    (((badThrough m) \ (badThrough (m / 2))).card : ℝ) ≤
      Real.sqrt ((m : ℝ) / 2) * Real.exp (-saving a (Real.log (3 * ((m : ℝ) / 2)))) := by
  let A := badThrough m \ badThrough (m / 2)
  have hA : ∀ n ∈ A.image Int.ofNat, InWindow ((m : ℝ) / 2) n ∧ Missing n := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    obtain ⟨hhi, hlo⟩ := mem_sdiff.mp hk
    obtain ⟨hk4, hkm, hke, hkb⟩ := mem_badThrough.mp hhi
    have hhalf : m / 2 < k := lt_of_not_ge fun h => hlo (mem_badThrough.mpr ⟨hk4, h, hke, hkb⟩)
    have h2 : m ≤ 2 * k := by omega
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have h2r : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2
      change (m : ℝ) / 2 ≤ ((k : ℤ) : ℝ)
      rw [Int.cast_natCast]
      linarith
    · have hkr : (k : ℝ) ≤ m := by exact_mod_cast hkm
      change ((k : ℤ) : ℝ) ≤ 2 * ((m : ℝ) / 2)
      rw [Int.cast_natCast]
      linarith
    · obtain ⟨j, hj⟩ := hke
      refine ⟨(j : ℤ), ?_⟩
      change (k : ℤ) = (j : ℤ) + (j : ℤ)
      exact_mod_cast hj
    · rintro ⟨p, q, hp, hq, heq⟩
      change (p : ℤ) + (q : ℤ) = (k : ℤ) at heq
      exact hkb ⟨p, q, hp, hq, by exact_mod_cast heq⟩
  have h := hlocal _ hm _ hA
  rwa [card_image_of_injective _ Int.ofNat_injective] at h

private theorem sqrt_half_le (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (x / 2) ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  rw [Real.sqrt_div hx]
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr
  have h : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  calc
    Real.sqrt x = Real.sqrt x * ((4 / 5 : ℝ) * (5 / 4)) := by ring
    _ ≤ Real.sqrt x * ((4 / 5 : ℝ) * Real.sqrt 2) := by gcongr
    _ = _ := by ring

private theorem scaled_saving {a c X N : ℝ} (ha : 0 < a) (hc : c ≤ a / 4) (hX : 0 < X)
    (hL : 16 ≤ Real.log X) (hN : X ^ (1 / 4 : ℝ) ≤ N) :
    saving c (Real.log X) ≤ saving a (Real.log (3 * N)) := by
  let L := Real.log X
  let M := Real.log (3 * N)
  have hLp : 0 < L := by dsimp [L]; linarith
  have hL₁ : 1 ≤ L := by dsimp [L]; linarith
  have h4 : L / 4 ≤ M := by
    have hp := Real.rpow_pos_of_pos hX (1 / 4 : ℝ)
    have hb : X ^ (1 / 4 : ℝ) ≤ 3 * N := by linarith [hp.le]
    have h := Real.log_le_log hp hb
    rw [Real.log_rpow hX] at h
    dsimp [L, M]
    linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL₁
  have hlog4 : Real.log 4 ≤ Real.log L / 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4 ^ (2 : ℕ))
      (show (4 : ℝ) ^ (2 : ℕ) ≤ L by norm_num; exact hL)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hlog : Real.log L / 4 ≤ Real.log M := by
    have h := Real.log_le_log (div_pos hLp (by norm_num : (0 : ℝ) < 4)) h4
    rw [Real.log_div hLp.ne' (by norm_num : (4 : ℝ) ≠ 0)] at h
    linarith
  change c * L ^ (1 / 5 : ℝ) * Real.log L ^ (4 / 5 : ℝ) ≤
    a * M ^ (1 / 5 : ℝ) * Real.log M ^ (4 / 5 : ℝ)
  calc
    _ ≤ a / 4 * L ^ (1 / 5 : ℝ) * Real.log L ^ (4 / 5 : ℝ) := by gcongr
    _ = a * (L / 4) ^ (1 / 5 : ℝ) * (Real.log L / 4) ^ (4 / 5 : ℝ) := by
      rw [Real.div_rpow hLp.le (by norm_num), Real.div_rpow hlogL (by norm_num)]
      symm
      rw [mul_assoc a, div_mul_div_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      norm_num
      ring
    _ ≤ _ := by
      have hlogL₄ : 0 ≤ Real.log L / 4 := div_nonneg hlogL (by norm_num)
      have hM : 0 ≤ M := (div_nonneg hLp.le (by norm_num : (0 : ℝ) ≤ 4)).trans h4
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h4 (by norm_num)) ha.le
      · exact Real.rpow_le_rpow hlogL₄ hlog (by norm_num)
      · exact Real.rpow_nonneg hlogL₄ _
      · exact mul_nonneg ha.le (Real.rpow_nonneg hM _)

private theorem quarter_le_envelope {c X : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hX : 3 ≤ X) :
    X ^ (1 / 4 : ℝ) ≤ Real.sqrt X * Real.exp (-saving c (Real.log X)) := by
  have hXp : 0 < X := by linarith
  have hL : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hLp := zero_lt_one.trans_le hL
  have hs : saving c (Real.log X) ≤ Real.log X / 4 := by
    let L := Real.log X
    have hpos : 0 < L := hLp
    have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    change c * L ^ (1 / 5 : ℝ) * Real.log L ^ (4 / 5 : ℝ) ≤ L / 4
    calc
      _ ≤ c * L ^ (1 / 5 : ℝ) * L ^ (4 / 5 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_nonneg hL) hlog (by norm_num))
          (by positivity)
      _ = c * L := by rw [mul_assoc, ← Real.rpow_add hpos]; norm_num
      _ ≤ L / 4 := by linarith only [mul_le_mul_of_nonneg_right hc' hpos.le]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXp, Real.rpow_def_of_pos hXp, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem global_bound_of_dyadic {a N₀ : ℝ} (ha : 0 < a)
    (hlocal : ∀ N : ℝ, N₀ ≤ N → ∀ B : Finset ℤ,
      (∀ n ∈ B, InWindow N n ∧ Missing n) →
      (B.card : ℝ) ≤ Real.sqrt N * Real.exp (-saving a (Real.log (3 * N)))) : (by
    classical
    exact ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      ((Icc 4 (Nat.floor X)).filter (fun n : ℕ =>
        Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)).card ≤
        C * Real.sqrt X * Real.exp (-c * Real.log X ^ (1 / 5 : ℝ) * Real.log (Real.log X) ^ (4 / 5 : ℝ))) := by
  classical
  let c := min (a / 4) (1 / 4 : ℝ)
  let C := Real.exp 16 + (2 * (1 + max 0 N₀) + 4)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c, C, hc, hC, fun X hX => ?_⟩
  let w := Real.exp (-saving c (Real.log X))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hX₀ : 0 ≤ X := by linarith
  have hX₁ : 1 ≤ X := by linarith
  have hquarter := quarter_le_envelope hc (min_le_right _ _) hX
  have hunfold : -c * Real.log X ^ (1 / 5 : ℝ) * Real.log (Real.log X) ^ (4 / 5 : ℝ) =
      -saving c (Real.log X) := by unfold saving; ring
  rw [hunfold, mul_assoc]
  change ((badThrough ⌊X⌋₊).card : ℝ) ≤ C * (Real.sqrt X * w)
  have hfloor := Nat.floor_le hX₀
  by_cases hlarge : Real.exp 16 ≤ X
  · let t := X ^ (1 / 4 : ℝ)
    let Y := 2 * max N₀ t
    have hL : 16 ≤ Real.log X := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlarge
    have ht : 1 ≤ t := Real.one_le_rpow hX₁ (by norm_num)
    have hY : Y ≤ 2 * (1 + max 0 N₀) * t := by
      calc
        Y ≤ 2 * ((1 + max 0 N₀) * t) := by
          dsimp [Y]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply max_le
          · exact (le_max_right 0 N₀).trans ((le_add_of_nonneg_left zero_le_one).trans
              (le_mul_of_one_le_right (by positivity) ht))
          · exact le_mul_of_one_le_left (by positivity) (by have := le_max_left 0 N₀; linarith)
        _ = _ := by ring
    have hcounts : ∀ m ≤ ⌊X⌋₊, ((badThrough m).card : ℝ) ≤ Y + 4 * Real.sqrt m * w := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hmX
        by_cases hm : (m : ℝ) ≤ Y
        · exact ((Nat.cast_le.mpr (badThrough_card_le m)).trans hm).trans
            (le_add_of_nonneg_right (by positivity))
        have hmY : Y < (m : ℝ) := lt_of_not_ge hm
        have htN : t ≤ (m : ℝ) / 2 := by
          have := le_max_right N₀ t
          dsimp [Y] at hmY
          linarith
        have hN : N₀ ≤ (m : ℝ) / 2 := by
          have := le_max_left N₀ t
          dsimp [Y] at hmY
          linarith
        have hmpos : 0 < m := Nat.cast_pos.mp (by linarith only [ht, htN] : (0 : ℝ) < (m : ℝ))
        have hlt : m / 2 < m := by omega
        have hsplit : badThrough (m / 2) ⊆ badThrough m := by
          intro n hn
          obtain ⟨hn₄, hn, he, hbad⟩ := mem_badThrough.mp hn
          exact mem_badThrough.mpr ⟨hn₄, hn.trans hlt.le, he, hbad⟩
        have hcard := card_sdiff_add_card_eq_card hsplit
        have hcardR : (((badThrough m) \ (badThrough (m / 2))).card : ℝ) +
            ((badThrough (m / 2)).card : ℝ) = ((badThrough m).card : ℝ) := by exact_mod_cast hcard
        have hexp : Real.exp (-saving a (Real.log (3 * ((m : ℝ) / 2)))) ≤ w :=
          Real.exp_le_exp.mpr (neg_le_neg (scaled_saving ha (min_le_left _ _) (by linarith) hL htN))
        have hroot : Real.sqrt ((m / 2 : ℕ) : ℝ) ≤ Real.sqrt ((m : ℝ) / 2) := by
          apply Real.sqrt_le_sqrt
          have hmul : 2 * (m / 2) ≤ m := by omega
          have hz : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmul
          linarith
        have hgeom := sqrt_half_le (m : ℝ) (by positivity)
        calc
          _ = (((badThrough m) \ (badThrough (m / 2))).card : ℝ) +
              ((badThrough (m / 2)).card : ℝ) := hcardR.symm
          _ ≤ Real.sqrt ((m : ℝ) / 2) * w + (Y + 4 * Real.sqrt ((m / 2 : ℕ) : ℝ) * w) := by
            exact add_le_add ((half_slice_bound hlocal m hN).trans
              (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _))) (ih _ hlt (hlt.le.trans hmX))
          _ ≤ (4 / 5 * Real.sqrt m) * w + (Y + 4 * (4 / 5 * Real.sqrt m) * w) := by
            exact add_le_add (mul_le_mul_of_nonneg_right hgeom hw)
              (add_le_add (le_refl Y) (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hroot.trans hgeom) (by norm_num : (0 : ℝ) ≤ 4)) hw))
          _ = _ := by ring
    calc
      _ ≤ Y + 4 * Real.sqrt (⌊X⌋₊ : ℝ) * w := hcounts _ le_rfl
      _ ≤ 2 * (1 + max 0 N₀) * (Real.sqrt X * w) + 4 * Real.sqrt X * w := by
        exact add_le_add (hY.trans (mul_le_mul_of_nonneg_left hquarter (by positivity)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt hfloor) (by norm_num : (0 : ℝ) ≤ 4)) hw)
      _ = (2 * (1 + max 0 N₀) + 4) * (Real.sqrt X * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le)
        (mul_nonneg (Real.sqrt_nonneg _) hw)
  · calc
      _ ≤ (⌊X⌋₊ : ℝ) := Nat.cast_le.mpr (badThrough_card_le _)
      _ ≤ X := hfloor
      _ ≤ Real.exp 16 * (X ^ (1 / 4 : ℝ)) := (le_of_not_ge hlarge).trans
        (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_rpow hX₁ (by norm_num)))
      _ ≤ Real.exp 16 * (Real.sqrt X * w) := mul_le_mul_of_nonneg_left hquarter (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (mul_nonneg (Real.sqrt_nonneg _) hw)

end

end KcFifthLog

namespace KcFifthLog

open Filter Finset FifthLogParameters
open scoped Pointwise

private theorem translation_filter (B : Finset ℤ) (a d y : ℤ) (m : ℕ) :
    B.filter (fun n => n - y ∈ progression a d m) = B ∩ progression (a + y) d m := by
  ext n
  simp only [progression, mem_filter, mem_inter, mem_image]
  constructor
  · rintro ⟨hn, k, hk, he⟩
    exact ⟨hn, k, hk, by omega⟩
  · rintro ⟨hn, k, hk, he⟩
    exact ⟨hn, k, hk, by omega⟩

private theorem tuple_concentration {B S J : Finset ℤ} (hB : B.Nonempty)
    {j : ℕ} (hj : 1 ≤ j) (hS : S ⊆ tupleSupport B j) {H p t : ℝ}
    (hp : 0 < p) (ht : 0 < t) (hw : ∀ s ∈ S, p / t ≤ tupleWeight B j s)
    (hJ : ∀ y : ℤ, ((B.filter (fun x => x - y ∈ J)).card : ℝ) ≤ H) (y : ℤ) :
    ((S.filter (fun x => x - y ∈ J)).card : ℝ) ≤ t * H / ((B.card : ℝ) * p) := by
  let R := S.filter (fun x => x - y ∈ J)
  let U := (tupleSupport B j).filter (fun x => x - y ∈ J)
  have hRU : R ⊆ U := fun x hx => by
    obtain ⟨hs, hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hS hs, hx⟩
  have hlow : (R.card : ℝ) * (p / t) ≤ ∑ x ∈ R, tupleWeight B j x := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun x hx => hw x (mem_filter.mp hx).1)
  have hmid := sum_le_sum_of_subset_of_nonneg hRU (fun x _ _ => tupleWeight_nonneg B j x)
  have hu : (∑ x ∈ U, tupleWeight B j x) ≤ H / (B.card : ℝ) :=
    tupleWeight_local_bound hB hj hJ y
  have hb : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have h := (le_div_iff₀ (div_pos hp ht)).mpr (hlow.trans (hmid.trans hu))
  convert h using 1
  field_simp [hb.ne', hp.ne', ht.ne']

set_option maxRecDepth 4000 in
/-- Combine the dyadic moment comparison, a progression in the iterated
difference set, and the order-one estimate on translates of that progression. -/
theorem dyadic_fifth_log {C : ℝ} (hC : 1 ≤ C) (hM : MomentBound C) :
    ∃ a N₀ : ℝ, 0 < a ∧ ∀ N : ℝ, N₀ ≤ N → ∀ B : Finset ℤ,
      (∀ n ∈ B, InWindow N n ∧ Missing n) →
      (B.card : ℝ) ≤ Real.sqrt N * Real.exp (-saving a (Real.log (3 * N))) := by
  classical
  let A : ℝ := 10 ^ 165
  have hA : 1 ≤ A := by dsimp [A]; norm_num
  obtain ⟨a, ha, hBudget⟩ := progression_budget hA 80 hC
  have hScale : Tendsto (fun N : ℝ => Real.log (3 * N)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr tendsto_id)
  have hevent := (hScale.eventually hBudget).and (hScale.eventually (moment_parameters ha hC))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hevent.and (eventually_ge_atTop (3 : ℝ)))
  refine ⟨a, N₀, ha, ?_⟩
  intro N hN B hB
  obtain ⟨⟨hbudget, hmom⟩, hN₃⟩ := hN₀ N hN
  let L := Real.log (3 * N)
  let u := saving a L
  let b : ℝ := B.card
  have hNpos : 0 < N := by linarith
  have hL : 0 < L := Real.log_pos (show 1 < 3 * N by linarith)
  by_contra! hbig
  have hb : 0 < b := (mul_pos (Real.sqrt_pos.mpr hNpos) (Real.exp_pos _)).trans hbig
  have hBne : B.Nonempty := card_pos.mp (Nat.cast_pos.mp hb)
  let P := tupleMoment B
  have hPL (j : ℕ) (hj : 1 ≤ j) :
      1 / (Real.sqrt (3 * N) * L * (C * L ^ 2) ^ j) ≤ P j := by
    dsimp [P]
    rw [tupleMoment_eq_energy]
    apply (le_div_iff₀ (by positivity : 0 < (B.card : ℝ) ^ (2 * j))).mpr
    simpa only [L, one_div, div_eq_mul_inv, one_mul, mul_comm] using
      interval_energy_lower hC hM hN₃ hBne hB hj
  obtain ⟨j, hj, hKlog, hbp⟩ := hmom N b P hNpos rfl hbig.le
    (tupleMoment_one hBne) (tupleMoment_pos hBne) (tupleMoment_antitone hBne) hPL
  let p := P j
  let K := p / P (2 * j)
  have hp : 0 < p := tupleMoment_pos hBne j
  have hp₂ : 0 < P (2 * j) := tupleMoment_pos hBne _
  have hK : 1 ≤ K := (le_div_iff₀ hp₂).mpr (by
    simpa only [one_mul] using tupleMoment_antitone hBne (show j ≤ 2 * j by omega))
  have hDpos : 0 < A * K ^ 80 := by positivity
  let D := A * K ^ 80
  let T := progressionLength 10 u
  let t : ℝ := 64 * K
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith only [hK]
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hK)
  obtain ⟨hT, hsize, hfinal⟩ := hbudget N K hNpos rfl hK hKlog
  have henergy : p / K ≤ convolutionEnergy (tupleSupport B j) (tupleWeight B j) := by
    rw [← tupleMoment_double j]
    change p / (p / P (2 * j)) ≤ P (2 * j)
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hp.ne']
  obtain ⟨S, hS, hSne, hScard, hSD, hweight⟩ := weighted_small_doubling (P := p)
    (fun x _ => tupleWeight_nonneg B j x) (tupleWeight_sum hBne j) rfl hp hK henergy
  have hp₁ : p ≤ 1 / b := (tupleMoment_antitone hBne hj).trans_eq (tupleMoment_one hBne)
  have hSsize : Real.sqrt N * Real.exp (-u) / D ≤ (S.card : ℝ) := calc
    _ ≤ b / D := div_le_div_of_nonneg_right hbig.le hDpos.le
    _ = 1 / (D * (1 / b)) := by field_simp [hb.ne', hDpos.ne']
    _ ≤ 1 / (D * p) := one_div_le_one_div_of_le (mul_pos hDpos hp)
      (mul_le_mul_of_nonneg_left hp₁ hDpos.le)
    _ ≤ _ := hScard
  obtain ⟨v, d, hd, hprog⟩ := KcFifthModel.integer_progression S hSne hD hSD (T := T) hT
    (fun r hr => (hsize r hr).trans_le hSsize)
  let m : ℕ := T + 1
  let J := progression v d m
  let H : ℝ := C * L ^ 3 * Real.sqrt (m : ℝ)
  have hPsub : J ⊆ 2 • S - 2 • S := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    simpa only [nsmul_eq_mul, mul_comm (k : ℤ) d] using
      hprog k (by have := mem_range.mp hk; omega)
  have hJ : ∀ y : ℤ, ((B.filter (fun x => x - y ∈ J)).card : ℝ) ≤ H := by
    intro y
    dsimp only [J]
    rw [translation_filter]
    exact progression_count hC hM hN₃ hB (v + y) d m (by unfold m; omega) hd
  have htranslate := translate_sum_bound S J hSne
    (tuple_concentration hBne hj hS hp ht hweight hJ) hD hSD hPsub
  rw [show J.card = m from progression_card v d m hd] at htranslate
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by unfold m; omega)
  have hms := Real.sqrt_pos.mpr hmpos
  have hinvp : 1 / (b * p) ≤ Real.exp (2 * u) := by
    change Real.exp (-2 * u) ≤ b * p at hbp
    rw [neg_mul, Real.exp_neg] at hbp
    simpa only [one_div, inv_inv] using
      one_div_le_one_div_of_le (inv_pos.mpr (Real.exp_pos (2 * u))) hbp
  have htr : (m : ℝ) ≤ (D ^ 5 * t * C * L ^ 3 * Real.exp (2 * u)) * Real.sqrt (m : ℝ) := calc
    _ ≤ D ^ 5 * (t * H / (b * p)) := htranslate
    _ = (D ^ 5 * t * H) * (1 / (b * p)) := by ring
    _ ≤ (D ^ 5 * t * H) * Real.exp (2 * u) :=
      mul_le_mul_of_nonneg_left hinvp (by dsimp [H]; positivity)
    _ = _ := by dsimp [H]; ring
  have hf : Real.sqrt (m : ℝ) ≤ D ^ 5 * t * C * L ^ 3 * Real.exp (2 * u) :=
    (mul_le_mul_iff_left₀ hms).mp (by simpa only [Real.mul_self_sqrt hmpos.le] using htr)
  have hslack : D ^ 5 * t ≤ D ^ 6 * t ^ 2 := by
    refine mul_le_mul (pow_le_pow_right₀ hD (by decide : 5 ≤ 6)) ?_ ht.le (by positivity)
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right ht₁ ht.le
  have hs' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hslack (zero_le_one.trans hC)) (by positivity : 0 ≤ L ^ 3))
    (Real.exp_pos (2 * u)).le
  exact (not_lt_of_ge (hf.trans hs')) (by simpa only [m, Nat.cast_add, Nat.cast_one] using hfinal)

end KcFifthLog
