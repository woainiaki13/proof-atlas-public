import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

theorem Conjectures.Erdos.TuzaExposedBlockCount : (by
  classical
  exact ∀ (α : Type) (S B : Finset (Finset α)) (M : Finset (Finset (Finset α))),
    (∀ e ∈ S, e.card = 2) →
    (∀ b ∈ B, b.card = 4) →
    (∀ P ∈ M, P ⊆ B ∧ P.card = 2 ∧
      ∀ b ∈ P, ∀ c ∈ P, b ≠ c → 2 ≤ (b ∩ c).card) →
    (∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → Disjoint P Q) →
    (∀ b ∈ B, ∀ c ∈ B, b ≠ c → 2 ≤ (b ∩ c).card →
      ∃ P ∈ M, b ∈ P ∨ c ∈ P) →
    (∀ b ∈ B, ∀ R ∈ b.powersetCard 3,
      ∃ t : Finset α, t.card = 3 ∧ ¬ t ⊆ b ∧ 2 ≤ (R ∩ t).card ∧
        ((∃ e ∈ S, e ⊆ t) ∨ (∃ c ∈ B, t ⊆ c))) →
    B.card ≤ 2 * M.card + Nat.choose (2 * S.card + 6 * M.card) 2) := by
  classical
  intro α S B M hS hB hM _ hmax hw
  let D := M.biUnion id
  let V := S.biUnion id ∪ M.biUnion (fun P => P.biUnion id)
  have hD : D.card ≤ M.card * 2 :=
    card_biUnion_le_card_mul M id 2 (fun P hP => (hM P hP).2.1.le)
  have hV : V.card ≤ 2 * S.card + 6 * M.card := by
    have h1 := card_biUnion_le_card_mul S id 2 (fun e he => (hS e he).le)
    have h2 : (M.biUnion (fun P => P.biUnion id)).card ≤ M.card * 6 := by
      apply card_biUnion_le_card_mul
      intro P hP
      obtain ⟨hPB, h2, hmeet⟩ := hM P hP
      obtain ⟨b, c, hne, rfl⟩ := card_eq_two.mp h2
      have hb : b ∈ ({b,c} : Finset (Finset α)) := by simp
      have hc : c ∈ ({b,c} : Finset (Finset α)) := by simp
      have hi := hmeet b hb c hc hne
      have hu := card_union_add_card_inter b c
      rw [hB b (hPB hb), hB c (hPB hc)] at hu
      rw [biUnion_insert, singleton_biUnion]
      change (b ∪ c).card ≤ 6
      omega
    exact (card_union_le _ _).trans (Nat.add_le_add
      (h1.trans_eq (Nat.mul_comm _ _)) (h2.trans_eq (Nat.mul_comm _ _)))
  have neighbor {b c : Finset α} (hb : b ∈ B \ D) (hc : c ∈ B) (hne : b ≠ c)
      (hi : 2 ≤ (b ∩ c).card) : c ∈ D := by
    obtain ⟨hbB, hbD⟩ := mem_sdiff.mp hb
    obtain ⟨P, hP, h⟩ := hmax b hbB c hc hne hi
    rcases h with h | h
    · exact (hbD (mem_biUnion.mpr ⟨P, hP, h⟩)).elim
    · exact mem_biUnion.mpr ⟨P, hP, h⟩
  have exposed (b : Finset α) (hb : b ∈ B \ D) : 2 ≤ (b ∩ V).card := by
    by_contra h
    have hbB := (mem_sdiff.mp hb).1
    have h3 : 3 ≤ (b \ V).card := by
      have hh := card_inter_add_card_sdiff b V
      rw [hB b hbB] at hh
      omega
    obtain ⟨R, hR, hR3⟩ := exists_subset_card_eq h3
    have hRb : R ⊆ b := fun _ hx => (mem_sdiff.mp (hR hx)).1
    obtain ⟨t, ht, ht', hi, hw'⟩ := hw b hbB R (mem_powersetCard.mpr ⟨hRb, hR3⟩)
    have htV : 2 ≤ (t ∩ V).card := by
      rcases hw' with ⟨e, he, het⟩ | ⟨c, hc, htc⟩
      · have heV : e ⊆ V := fun x hx =>
          mem_union_left _ (mem_biUnion.mpr ⟨e, he, hx⟩)
        exact (hS e he).symm.le.trans (card_le_card (subset_inter het heV))
      · have hbc : b ≠ c := fun heq => ht' (heq.symm ▸ htc)
        have hcd := neighbor hb hc hbc (hi.trans (card_le_card (inter_subset_inter hRb htc)))
        obtain ⟨P, hP, hcP⟩ := mem_biUnion.mp hcd
        have htv : t ⊆ V := fun x hx => mem_union_right _ (mem_biUnion.mpr
          ⟨P, hP, mem_biUnion.mpr ⟨c, hcP, htc hx⟩⟩)
        rw [inter_eq_left.mpr htv, ht]
        decide
    have hrt : R ∩ t ⊆ t \ V := by
      intro x hx
      obtain ⟨hxR, hxt⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxt, (mem_sdiff.mp (hR hxR)).2⟩
    have h1 := card_le_card hrt
    have h2 := card_inter_add_card_sdiff t V
    omega
  have pick (b : ↥(B \ D)) : ∃ p : ↥(V.powersetCard 2), p.val ⊆ b.val := by
    obtain ⟨p, hp, hp2⟩ := exists_subset_card_eq (exposed b.val b.property)
    exact ⟨⟨p, mem_powersetCard.mpr ⟨hp.trans inter_subset_right, hp2⟩⟩,
      hp.trans inter_subset_left⟩
  let f := fun b => Classical.choose (pick b)
  have hf (b : ↥(B \ D)) : (f b).val ⊆ b.val := Classical.choose_spec (pick b)
  have inj : Function.Injective f := by
    intro b c hbc
    apply Subtype.ext
    by_contra hn
    have hp : (f b).val ⊆ b.val ∩ c.val := subset_inter (hf b) (hbc.symm ▸ hf c)
    have hi := card_le_card hp
    rw [(mem_powersetCard.mp (f b).property).2] at hi
    obtain ⟨hc, hnc⟩ := mem_sdiff.mp c.property
    exact hnc (neighbor b.property hc hn hi)
  have hu : (B \ D).card ≤ (V.powersetCard 2).card := card_le_card_of_injective inj
  rw [card_powersetCard] at hu
  have hU := hu.trans (Nat.choose_le_choose 2 hV)
  have hcount : B.card ≤ (B \ D).card + D.card := card_le_card_sdiff_add_card
  omega
