import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


theorem Conjectures.Vizing.FiniteRoleChecksForFourLabels : (by
  classical
  exact
    ∀ (n : ℕ),
    let V := Fin n
    let Λ := Fin 4
    let Node := Finset Λ × Finset Λ
    let Row := List V × Finset Λ × List Node × List (Λ × Λ)
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (T : Λ → Finset V) (raw : List Row),
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
    let recv (X T : Finset V) := hit X T ∨ covers X T
    let agrees (R O R' O' : Finset Λ) :=
      (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
      (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
      (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)
    let fee (S : Finset Λ) (B : Finset (Finset Λ × Finset Λ)) :=
      S.card + ∑ b ∈ B, (b.1.card - 1)
    let valid (T : Λ → Finset V) (M : ℕ) (S : Finset V → Finset Λ)
        (B : Finset V → Finset (Finset Λ × Finset Λ)) (E : Finset V → Finset (Λ × Λ)) :=
      ∀ X : Finset V,
        (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
          (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
        (∀ e ∈ E X, e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
        fee (S X) (B X) ≤ M * X.card ∧
        (∀ i, recv X (T i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
        (∀ i, hit X (T i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
        (∀ b ∈ B X, ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2) ∧
        (∀ e ∈ E X, e.1 ∈ S X ∧ ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ∧
        (∀ b ∈ B X, ∃ rank : Λ → Fin (Fintype.card Λ),
          ∀ Y : Finset V, ∀ e ∈ E Y, e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2)
    let small := (Finset.univ : Finset (Finset V)).filter fun X => X.card ≤ 3
    let key (r : Row) := r.1.toFinset
    let shape :=
      (∀ i, (T i).Nonempty) ∧ (raw.map key).Nodup ∧ (raw.map key).toFinset = small ∧
      (∀ r ∈ raw, r.1.Nodup ∧ r.2.2.1.Nodup ∧ r.2.2.2.Nodup)
    let matchesRow (X : Finset V) := raw.toFinset.filter fun r => key r = X
    let S (X : Finset V) : Finset Λ :=
      if X ∈ small then (matchesRow X).biUnion fun r => r.2.1 else Finset.univ
    let B (X : Finset V) : Finset Node :=
      if X ∈ small then (matchesRow X).biUnion fun r => r.2.2.1.toFinset else ∅
    let E (X : Finset V) : Finset (Λ × Λ) :=
      if X ∈ small then (matchesRow X).biUnion fun r => r.2.2.2.toFinset.image Prod.swap else ∅
    let mask (X : Finset V) (bad : Finset (Finset V)) :=
      ((Finset.univ.filter fun v => ¬ covered X v) \ bad.biUnion id).Nonempty
    let checkRow (X : Finset V) :=
      (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
        (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
      (∀ e ∈ E X, e.1 ≠ e.2 ∧ e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
      (∀ i, recv X (T i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
      (∀ i, hit X (T i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
      fee (S X) (B X) ≤ X.card ∧
      (∀ b ∈ B X, mask X (small.filter fun Y =>
        ¬ ((∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2))) ∧
      (∀ e ∈ E X, e.1 ∈ S X ∧ mask X (small.filter fun Y =>
        ¬ (e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1))) ∧
      (∀ b ∈ B X, ∃ rank : Λ → Fin 4, ∀ e ∈ small.biUnion E,
        e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2)
    let accepted := decide (shape ∧ ∀ X ∈ small, checkRow X)
    (accepted = true ↔ shape ∧ valid T 1 S B E) ∧
    (∀ X : Finset V, 4 ≤ X.card → S X = Finset.univ ∧ B X = ∅ ∧ E X = ∅)) := by
  classical
  intro n V Λ Node Row G _ T raw covered covers hit recv agrees fee valid small key shape
    matchesRow S B E mask checkRow accepted
  have big : ∀ X : Finset V, X ∉ small →
      S X = Finset.univ ∧ B X = ∅ ∧ E X = ∅ ∧ 4 ≤ X.card := by
    intro X hx
    have hh : ¬ X.card ≤ 3 := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp only [S,B,E,ite_eq_right hx,true_and]
    omega
  have hm : ∀ (X : Finset V) (P : Finset V → Prop) [DecidablePred (fun Y => ¬ P Y)],
      (∀ Y, Y ∉ small → P Y) →
      (mask X (small.filter (fun Y => ¬ P Y)) ↔ ∃ t, ¬ covered X t ∧ ∀ Y, t ∈ Y → P Y) := by
    intro X P _ hlarge
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨hcov,hnot⟩ := Finset.mem_sdiff.mp ht
      refine ⟨t, (Finset.mem_filter.mp hcov).2, ?_⟩
      intro Y hy
      by_cases h : Y ∈ small
      · exact Classical.byContradiction fun hp => hnot (Finset.mem_biUnion.mpr
          ⟨Y, Finset.mem_filter.mpr ⟨h,hp⟩, hy⟩)
      · exact hlarge Y h
    · rintro ⟨t,ht,h⟩
      refine ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,?_⟩⟩
      intro ha
      obtain ⟨Y,hY,hy⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp hY).2 (h Y hy)
  have hmB : ∀ (X : Finset V) (b : Node), b.2.Nonempty →
      (mask X (small.filter fun Y =>
        ¬ ((∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2)) ↔
      ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2) := by
    intro X b hb
    refine hm X (fun Y => (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2) ?_
    intro Y hy
    obtain ⟨i,hi⟩ := hb
    exact Or.inl ⟨i,hi,by rw [(big _ hy).1]; exact Finset.mem_univ _⟩
  have hmE : ∀ (X : Finset V) (e : Λ × Λ),
      (mask X (small.filter fun Y =>
        ¬ (e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1)) ↔
      ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) := by
    intro X e
    refine hm X (fun Y => e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ?_
    intro Y hy
    exact Or.inl (by rw [(big _ hy).1]; exact Finset.mem_univ _)
  refine ⟨?_,?_⟩
  · dsimp only [accepted]
    rw [decide_eq_true_eq]
    apply and_congr_right
    intro _
    constructor
    · intro h X
      by_cases hx : X ∈ small
      · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h X hx
        refine ⟨h1, fun e he => (h2 e he).2, by simpa using h5, h3, h4,
          fun b hb => (hmB X b (h1 b hb).1).mp (h6 b hb),
          fun e he => ⟨(h7 e he).1, (hmE X e).mp (h7 e he).2⟩, ?_⟩
        intro b hb
        obtain ⟨rank, hr⟩ := h8 b hb
        rw [show Fintype.card Λ = 4 from Fintype.card_fin 4]
        refine ⟨rank, ?_⟩
        intro Y e he
        by_cases hy : Y ∈ small
        · exact hr e (Finset.mem_biUnion.mpr ⟨Y,hy,he⟩)
        · rw [(big _ hy).2.2.1] at he
          exact False.elim (Finset.notMem_empty _ he)
      · obtain ⟨hs,hb,he,hc⟩ := big _ hx
        simp [hs,hb,he,fee,show Fintype.card Λ = 4 from Fintype.card_fin 4,hc]
    · intro h X _
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h X
      refine ⟨h1,?_,h4,h5, by simpa using h3,
        fun b hb => (hmB X b (h1 b hb).1).mpr (h6 b hb),
        fun e he => ⟨(h7 e he).1,(hmE X e).mpr (h7 e he).2⟩,?_⟩
      · intro e he
        exact ⟨fun hEq => (h2 e he).1 (hEq ▸ (h7 e he).1),h2 e he⟩
      · intro b hb
        rw [show Fintype.card Λ = 4 from Fintype.card_fin 4] at h8
        obtain ⟨rank,hr⟩ := h8 b hb
        refine ⟨rank,?_⟩
        intro e he
        obtain ⟨Y,_,hY⟩ := Finset.mem_biUnion.mp he
        exact hr Y e hY
  · intro X hx
    have hu : X ∉ small := fun h => by have := (Finset.mem_filter.mp h).2; omega
    exact ⟨(big _ hu).1,(big _ hu).2.1,(big _ hu).2.2.1⟩
