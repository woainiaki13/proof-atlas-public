import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Choose

open Finset

theorem Conjectures.Erdos.TuzaPairedBlockCover : (by
  classical
  exact ∀ (α : Type) (B : Finset (Finset α)) (M : Finset (Finset (Finset α))),
    (∀ b ∈ B, b.card = 4) →
    (∀ P ∈ M, P ⊆ B ∧ P.card = 2 ∧
      ∀ b ∈ P, ∀ c ∈ P, b ≠ c → 2 ≤ (b ∩ c).card) →
    (∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → Disjoint P Q) →
    ∃ U : Finset (Finset α),
      (∀ e ∈ U, e.card = 2 ∧ ∃ b ∈ B, e ⊆ b) ∧
      (∀ b ∈ B, ∀ t ∈ b.powersetCard 3, ∃ e ∈ U, e ⊆ t) ∧
      U.card + M.card ≤ 2 * B.card) := by
  classical
  intro α B M hB hM hdis
  let D := M.biUnion id
  have hDB : D ⊆ B := by
    intro b hb
    obtain ⟨P, hP, hbP⟩ := mem_biUnion.mp hb
    exact (hM P hP).1 hbP
  have hD : D.card = M.card * 2 := by
    have hd : (M : Set (Finset (Finset α))).PairwiseDisjoint id :=
      fun P hP Q hQ hne => hdis P hP Q hQ hne
    unfold D
    rw [card_biUnion hd]
    calc
      _ = ∑ _P ∈ M, (2 : ℕ) := sum_congr rfl fun P hP => (hM P hP).2.1
      _ = _ := by simp
  have paired (P : Finset (Finset α)) (hP : P ∈ M) :
      ∃ e : Finset α, e.card = 2 ∧ ∀ b ∈ P, e ⊆ b := by
    obtain ⟨_, h2, hi⟩ := hM P hP
    obtain ⟨b, c, hne, rfl⟩ := card_eq_two.mp h2
    obtain ⟨e, he, he2⟩ := exists_subset_card_eq (hi b (by simp) c (by simp) hne)
    refine ⟨e, he2, ?_⟩
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact he.trans inter_subset_left
    · exact he.trans inter_subset_right
  choose! g hg using paired
  have single (b : Finset α) (hb : b ∈ B) : ∃ e ⊆ b, e.card = 2 :=
    exists_subset_card_eq (by rw [hB b hb]; decide)
  choose! k hk using single
  let A := M.image g ∪ (B \ D).image k
  have valid (e : Finset α) (he : e ∈ A) : e.card = 2 ∧ ∃ b ∈ B, e ⊆ b := by
    rcases mem_union.mp he with h | h
    · obtain ⟨P, hP, rfl⟩ := mem_image.mp h
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < P.card by rw [(hM P hP).2.1]; decide)
      exact ⟨(hg P hP).1, b, (hM P hP).1 hb, (hg P hP).2 b hb⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
      have hB' := (mem_sdiff.mp hb).1
      exact ⟨(hk b hB').2, b, hB', (hk b hB').1⟩
  have hit (b : Finset α) (hb : b ∈ B) : ∃ e ∈ A, e ⊆ b := by
    by_cases hd : b ∈ D
    · obtain ⟨P, hP, hbP⟩ := mem_biUnion.mp hd
      exact ⟨g P, mem_union_left _ (mem_image_of_mem _ hP), (hg P hP).2 b hbP⟩
    · exact ⟨k b, mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hb, hd⟩)),
        (hk b hb).1⟩
  choose! f hf using hit
  let L := B.image fun b => b \ f b
  refine ⟨A ∪ L, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with ha | hl
    · exact valid e ha
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hl
      obtain ⟨hfA, hfb⟩ := hf b hb
      refine ⟨?_, b, hb, sdiff_subset⟩
      rw [card_sdiff_of_subset hfb, hB b hb, (valid _ hfA).1]
  · intro b hb t ht
    obtain ⟨hfA, hfb⟩ := hf b hb
    obtain ⟨htb, ht3⟩ := mem_powersetCard.mp ht
    by_cases h : f b ⊆ t
    · exact ⟨f b, mem_union_left _ hfA, h⟩
    refine ⟨b \ f b, mem_union_right _ (mem_image_of_mem _ hb), ?_⟩
    have hlt : t.card < (t ∪ f b).card :=
      card_lt_card ⟨subset_union_left, fun h' => h (subset_union_right.trans h')⟩
    have heq : t ∪ f b = b := by
      apply eq_of_subset_of_card_le (union_subset htb hfb)
      rw [ht3] at hlt
      rw [hB b hb]
      exact hlt
    intro x hx
    obtain ⟨hxb, hxf⟩ := mem_sdiff.mp hx
    rw [← heq] at hxb
    exact (mem_union.mp hxb).resolve_right hxf
  · have hA : A.card ≤ M.card + (B \ D).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have hL : L.card ≤ B.card := card_image_le
    have hU := card_union_le A L
    have hs := card_sdiff_add_card_eq_card hDB
    omega
