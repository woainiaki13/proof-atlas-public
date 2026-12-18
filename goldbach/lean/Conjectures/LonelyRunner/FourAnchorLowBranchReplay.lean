import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.LonelyRunner.FourAnchorLowBranchReplay : (by
  classical
  exact
    let arc : ZMod 401 → ZMod 401 → Finset (ZMod 401) := fun v s =>
      Finset.univ.filter (fun x : ZMod 401 => (v * x - s).val < 41)
    let lo : (ZMod 401 → ℕ) → ℕ := fun f =>
      (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f
    let score : (Fin 11 → ZMod 401) → Finset (Fin 11) →
        (Fin 11 → ZMod 401) → ℕ := fun v A s =>
      let U := A.biUnion (fun i : Fin 11 => arc (v i) (s i))
      (41 * A.card - U.card) + (Finset.univ : Finset (Fin 11)).sum (fun r : Fin 11 =>
        if r ∈ A then 0 else lo (fun h : ZMod 401 => (U ∩ arc (v r) h).card))
    ∀ (v : Fin 11 → ZMod 401) (A : Finset (Fin 11)) (i j : Fin 11),
      (∀ r : Fin 11, v r ≠ 0) → A.card = 3 → i ∈ A → j ∉ A →
      (∀ s : Fin 11 → ZMod 401, score v A s ≤ score v (insert j A) s) ∧
      ((∀ s : Fin 11 → ZMod 401, s i = 0 →
        score v A s ≤ 50 → 51 ≤ score v (insert j A) s) →
      ∀ h : Fin 11 → ZMod 401, ∃ x : ZMod 401, ∀ r : Fin 11, x ∉ arc (v r) (h r))) := by
  classical
  intro arc lo score v A i j hv _ _ _
  let _ : Fact (Nat.Prime 401) := ⟨by decide +kernel⟩
  have size (a : ZMod 401) (ha : a ≠ 0) (s : ZMod 401) :
      (arc a s).card ≤ 41 := by
    have h : (arc a s).card ≤ (range 41).card := by
      apply card_le_card_of_injOn (fun x : ZMod 401 => (a * x - s).val)
      · exact fun _ hx => mem_range.mpr (mem_filter.mp hx).2
      · exact fun x _ y _ he => mul_left_cancel₀ ha (sub_left_inj.mp (ZMod.val_injective 401 he))
    simpa only [card_range] using h
  have mono (B : Finset (Fin 11)) (k : Fin 11) (s : Fin 11 → ZMod 401) :
      score v B s ≤ score v (insert k B) s := by
    by_cases h : k ∈ B
    · rw [insert_eq_of_mem h]
    let f (r : Fin 11) := arc (v r) (s r)
    let U := B.biUnion f
    let V := (insert k B).biUnion f
    have he : V = U ∪ f k := by rw [show V = _ from biUnion_insert, union_comm]
    have sub : U ⊆ V := he.symm ▸ subset_union_left
    let cost (C : Finset (Fin 11)) (W : Finset (ZMod 401)) (r : Fin 11) :=
      if r ∈ C then 0 else lo (fun t => (W ∩ arc (v r) t).card)
    have aux : ∑ r, cost B U r ≤
        (∑ r, cost (insert k B) V r) + (U ∩ f k).card := by
      calc
        _ ≤ ∑ r, (cost (insert k B) V r + if r = k then (U ∩ f k).card else 0) := by
          apply sum_le_sum
          intro r _
          by_cases hr : r = k
          · subst r
            simp only [cost, h, ite_false, mem_insert_self, ite_true, zero_add]
            exact inf'_le (fun t => (U ∩ arc (v k) t).card) (mem_univ (s k))
          by_cases hb : r ∈ B
          · simp [cost,hb]
          simp only [cost, mem_insert, hr, hb, or_self, ite_false, add_zero]
          apply le_inf'
          intro t ht
          exact (inf'_le (fun x => (U ∩ arc (v r) x).card) ht).trans
            (card_le_card (inter_subset_inter sub (Subset.refl _)))
        _ = _ := by rw [sum_add_distrib]; simp
    have hu : U.card ≤ 41 * B.card := by
      simpa [Nat.mul_comm] using card_biUnion_le_card_mul B f 41 (fun r _ => size _ (hv r) (s r))
    have eq := card_union_add_card_inter U (f k)
    rw [← he] at eq
    have hs : (f k).card ≤ 41 := size _ (hv k) (s k)
    change 41 * B.card - U.card + ∑ r, cost B U r ≤
      41 * (insert k B).card - V.card + ∑ r, cost (insert k B) V r
    rw [card_insert_of_notMem h]
    omega
  refine ⟨mono A j, ?_⟩
  intro low h
  by_contra no
  let z := (v i)⁻¹ * h i
  let s := fun r => h r - v r * z
  have si : s i = 0 := by simp [s,z,← mul_assoc,hv i]
  have all : univ.biUnion (fun r => arc (v r) (s r)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_contra hx
    apply no
    refine ⟨x+z, fun r hr => hx (mem_biUnion.mpr ⟨r,mem_univ _,?_⟩)⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [show v r*x - s r = v r*(x+z) - h r by unfold s; ring]
    exact (mem_filter.mp hr).2
  have endcost : score v univ s = 50 := by
    unfold score
    simp [all, ZMod.card]
  have more (C : Finset (Fin 11)) : score v (insert j A) s ≤ score v (C ∪ insert j A) s := by
    induction C using Finset.induction_on with
    | empty => simp
    | @insert k C _ ih =>
      rw [insert_union]
      exact ih.trans (mono _ k s)
  have he : score v (insert j A) s ≤ 50 := by simpa [endcost] using more univ
  exact (show ¬ (51 : ℕ) ≤ 50 by decide) ((low s si ((mono A j s).trans he)).trans he)
