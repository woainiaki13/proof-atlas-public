import Mathlib.Data.Finset.Powerset

open Finset

theorem Conjectures.Erdos.TuzaTriangleCliqueSupport : (by
  classical
  exact ∀ (α : Type) (C : Finset (Finset α)),
    C.Nonempty →
    (∀ t ∈ C, t.card = 3) →
    (∀ t ∈ C, ∀ u ∈ C, 2 ≤ (t ∩ u).card) →
    (∃ e : Finset α, e.card = 2 ∧ ∀ t ∈ C, e ⊆ t) ∨
    (∃! b : Finset α, b.card = 4 ∧ 3 ≤ C.card ∧
      (∀ t ∈ C, t ⊆ b) ∧
      (∀ e ∈ b.powersetCard 2, ∃ t ∈ C, e ⊆ t))) := by
  classical
  intro α C hC h3 hmeet
  by_cases common : ∃ e : Finset α, e.card = 2 ∧ ∀ t ∈ C, e ⊆ t
  · exact Or.inl common
  right
  have miss (e : Finset α) (he : e.card = 2) : ∃ t ∈ C, ¬ e ⊆ t := by
    by_contra h
    exact common ⟨e, he, fun t ht => Classical.byContradiction
      (fun hnt => h ⟨t, ht, hnt⟩)⟩
  obtain ⟨a, ha⟩ := hC
  obtain ⟨p, hp, hp2⟩ := exists_subset_card_eq (show 2 ≤ a.card by rw [h3 a ha]; decide)
  obtain ⟨b, hb, hpb⟩ := miss p hp2
  have hab : a ≠ b := fun h => hpb (h ▸ hp)
  have hi : (a ∩ b).card = 2 := by
    have hlt : (a ∩ b).card < a.card :=
      card_lt_card ⟨inter_subset_left, fun h => hpb (hp.trans (h.trans inter_subset_right))⟩
    rw [h3 a ha] at hlt
    exact le_antisymm (Nat.le_of_lt_succ hlt) (hmeet a ha b hb)
  let U := a ∪ b
  have haU : a ⊆ U := subset_union_left
  have hbU : b ⊆ U := subset_union_right
  have h4 : U.card = 4 := by
    have hn := card_union_add_card_inter a b
    rw [hi, h3 a ha, h3 b hb] at hn
    change (a ∪ b).card = 4
    omega
  obtain ⟨c, hc, hnc⟩ := miss (a ∩ b) hi
  have hcount : 3 ≤ C.card := by
    have hac : a ≠ c := fun h => hnc (inter_subset_left.trans h.subset)
    have hbc : b ≠ c := fun h => hnc (inter_subset_right.trans h.subset)
    have hsub : ({a,b,c} : Finset (Finset α)) ⊆ C := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have heq : ({a,b,c} : Finset (Finset α)).card = 3 :=
      card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
    exact heq.symm.le.trans (card_le_card hsub)
  have outside (t : Finset α) (ht : t ∈ C) (hn : ¬ t ⊆ U) :
      a ∩ b ⊆ t ∧ ∀ s ∈ C, s ⊆ U → a ∩ b ⊆ s := by
    have hlt : (t ∩ U).card < t.card :=
      card_lt_card ⟨inter_subset_left, fun h => hn (h.trans inter_subset_right)⟩
    rw [h3 t ht] at hlt
    have hinside (s : Finset α) (hs : s ∈ C) (hsU : s ⊆ U) : t ∩ U ⊆ s := by
      have heq : t ∩ s = t ∩ U := eq_of_subset_of_card_le
        (inter_subset_inter (Subset.refl t) hsU)
        ((Nat.le_of_lt_succ hlt).trans (hmeet t ht s hs))
      rw [← heq]
      exact inter_subset_right
    have hsub : t ∩ U ⊆ a ∩ b := subset_inter (hinside a ha haU) (hinside b hb hbU)
    have hrev : a ∩ b ⊆ t ∩ U := by
      apply Eq.subset
      symm
      apply eq_of_subset_of_card_le hsub
      rw [hi]
      exact (hmeet t ht a ha).trans
        (card_le_card (inter_subset_inter (Subset.refl t) haU))
    exact ⟨hrev.trans inter_subset_left, fun s hs hsU => hrev.trans (hinside s hs hsU)⟩
  have hcU : c ⊆ U := Classical.byContradiction fun hn => hnc (outside c hc hn).1
  have hall (t : Finset α) (ht : t ∈ C) : t ⊆ U :=
    Classical.byContradiction fun hn => hnc ((outside t ht hn).2 c hc hcU)
  refine ⟨U, ⟨h4, hcount, hall, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨heU, he2⟩ := mem_powersetCard.mp he
    have hdiff : (U \ e).card = 2 := by rw [card_sdiff_of_subset heU, h4, he2]
    obtain ⟨t, ht, hnt⟩ := miss (U \ e) hdiff
    refine ⟨t, ht, ?_⟩
    by_contra hn
    have hlt : t.card < (t ∪ e).card :=
      card_lt_card ⟨subset_union_left, fun h => hn (subset_union_right.trans h)⟩
    have heq : t ∪ e = U := by
      apply eq_of_subset_of_card_le (union_subset (hall t ht) heU)
      rw [h3 t ht] at hlt
      rw [h4]
      exact hlt
    apply hnt
    intro x hx
    obtain ⟨hxU, hxe⟩ := mem_sdiff.mp hx
    rw [← heq] at hxU
    exact (mem_union.mp hxU).resolve_right hxe
  · intro V hV
    exact (eq_of_subset_of_card_le (union_subset (hV.2.2.1 a ha) (hV.2.2.1 b hb))
      (hV.1.trans h4.symm).le).symm
