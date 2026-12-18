import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset

private theorem rowCoverBound : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let covers : SimpleGraph V → Finset V → Finset V → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minCover : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T g => IsLeast {k : ℕ | ∃ S : Finset V, S.card = k ∧ covers F S T} g
    let pack : SimpleGraph V → Finset V → Prop :=
      fun F P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ x, (x = u ∨ F.Adj x u) ∧ (x = v ∨ F.Adj x v)
    let maxPack : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T q => IsGreatest
        {k : ℕ | ∃ S : Finset V, S ⊆ T ∧ S.card = k ∧ pack F S} q
    (∀ (S : Finset V) (g p : ℕ), minCover G S g → maxPack G S p →
      2 * g ≤ S.card + p) ∧
    (∀ (Z B : Finset V) (g p : ℕ), minCover G Finset.univ g →
      maxPack G Finset.univ p →
      (∀ x, (∃ z ∈ Z, z = x ∨ G.Adj z x) ∨ x ∈ B) →
      2 * g ≤ 2 * Z.card + B.card + p)) := by
  classical
  intro V _ G covers minCover pack maxPack
  have work (S : Finset V) : ∃ X P : Finset V, covers G X S ∧ P ⊆ S ∧ pack G P ∧
      2 * X.card ≤ S.card + P.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
    by_cases h : pack G S
    · exact ⟨S,S,(fun v hv => ⟨v,hv,Or.inl rfl⟩),Subset.refl _,h,by omega⟩
    dsimp only [pack] at h
    push Not at h
    obtain ⟨u,hu,v,hv,ne,x,hx,hy⟩ := h
    have hv' := mem_erase.mpr ⟨Ne.symm ne,hv⟩
    have hs : (S.erase u).erase v ⊂ S :=
      ⟨Subset.trans (erase_subset _ _) (erase_subset _ _),
        fun g => (mem_erase.mp (g hv)).1 rfl⟩
    obtain ⟨X,P,hX,hP,hp,hc⟩ := ih _ hs
    refine ⟨insert x X,P,?_,Subset.trans hP hs.1,hp,?_⟩
    · intro a ha
      by_cases e : a = u
      · subst a
        exact ⟨x,mem_insert_self _ _,hx⟩
      by_cases f : a = v
      · subst a
        exact ⟨x,mem_insert_self _ _,hy⟩
      obtain ⟨y,hy',hya⟩ := hX a (mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,ha⟩⟩)
      exact ⟨y,mem_insert_of_mem hy',hya⟩
    · have he := card_erase_add_one hv'
      have hd := card_erase_add_one hu
      have hh := card_insert_le x X
      omega
  constructor
  · intro S g p hg hp
    obtain ⟨X,P,hX,hP,h,he⟩ := work S
    have a : g ≤ X.card := hg.2 ⟨X,rfl,hX⟩
    have b : P.card ≤ p := hp.2 ⟨P,hP,rfl,h⟩
    omega
  · intro Z B g p hg hp hcov
    obtain ⟨X,P,hX,hP,h,he⟩ := work B
    have b : P.card ≤ p := hp.2 ⟨P,subset_univ _,rfl,h⟩
    have a : g ≤ (Z ∪ X).card := by
      refine hg.2 ⟨Z ∪ X,rfl,?_⟩
      intro v _
      rcases hcov v with ⟨z,hz,hz'⟩|hv
      · exact ⟨z,mem_union_left _ hz,hz'⟩
      obtain ⟨x,hx,hx'⟩ := hX v hv
      exact ⟨x,mem_union_right _ hx,hx'⟩
    have c := card_union_le Z X
    omega

set_option maxHeartbeats 1400000 in

theorem Conjectures.Vizing.PackingRemainderBlockCounts : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    let coversG : SimpleGraph V → Finset V → Finset V → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let coversH : SimpleGraph W → Finset W → Finset W → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let coversP : SimpleGraph (V × W) → Finset (V × W) → Finset (V × W) → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minG : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T g => IsLeast {k : ℕ | ∃ S : Finset V, S.card = k ∧ coversG F S T} g
    let minH : SimpleGraph W → Finset W → ℕ → Prop :=
      fun F T g => IsLeast {k : ℕ | ∃ S : Finset W, S.card = k ∧ coversH F S T} g
    let blocks : SimpleGraph V → Finset V → Finset V →
        (V → Finset V) → Prop :=
      fun F T Q π =>
        Q.biUnion π = T ∧
        (∀ u ∈ Q, coversG F ({u} : Finset V) (π u)) ∧
        (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → Disjoint (π u) (π v))
    let packG : SimpleGraph V → Finset V → Prop :=
      fun F P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ x, (x = u ∨ F.Adj x u) ∧ (x = v ∨ F.Adj x v)
    let packH : SimpleGraph W → Finset W → Prop :=
      fun F P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ x, (x = u ∨ F.Adj x u) ∧ (x = v ∨ F.Adj x v)
    let maxH : SimpleGraph W → Finset W → ℕ → Prop :=
      fun F T q => IsGreatest
        {k : ℕ | ∃ S : Finset W, S ⊆ T ∧ S.card = k ∧ packH F S} q
    ∀ (P : Finset V) (D : Finset (V × W)) (h q s : ℕ),
      packG G P → minH H Finset.univ h → maxH H Finset.univ q →
      coversP (G.boxProd H) D Finset.univ →
      let rem : Finset V := Finset.univ.filter (fun x =>
        ¬ ∃ u ∈ P, u = x ∨ G.Adj u x)
      minG G rem s →
      ∀ (Q : Finset V) (π : V → Finset V), coversG G Q rem → Q.card = s →
        blocks G rem Q π →
        let b := (D.filter (fun z => z.1 ∉ P ∧ ∃ u ∈ P, G.Adj u z.1)).card
        let w := (D.filter (fun z => z.1 ∈ rem)).card
        let X : W → Finset V := fun y => Finset.univ.filter (fun x => (x, y) ∈ D)
        let A : V → Finset W := fun j => Finset.univ.filter (fun y =>
          ∃ x ∈ π j, x ∈ X y)
        let B : V → Finset W := fun j => Finset.univ.filter (fun y =>
          coversG G (X y) (π j))
        (∀ j ∈ Q, 2 * h ≤ 2 * (A j).card + (B j).card + q) ∧
        (∑ j ∈ Q, (A j).card) ≤ w ∧
        (∑ j ∈ Q, (B j).card) ≤ b + w ∧
        s * (2 * h) ≤ 3 * w + b + s * q) := by
  classical
  intro V W _ _ G H cg ch cp mg mh blocks pg ph maxH P D h q s _ hH hq hD rem hmin Q π _ hQ hb b w X A B
  have inside : ∀ j ∈ Q, ∀ x ∈ π j, x ∈ rem := by
    intro j hj x hx
    rw [← hb.1]
    exact mem_biUnion.mpr ⟨j,hj,hx⟩
  have each : ∀ j ∈ Q, 2*h ≤ 2*(A j).card + (B j).card + q := by
    intro j hj
    apply (rowCoverBound W H).2 _ _ h q hH hq
    intro y
    by_cases hy : cg G (X y) (π j)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,hy⟩)
    dsimp only [cg] at hy
    push Not at hy
    obtain ⟨x,hx,bad⟩ := hy
    obtain ⟨⟨a,t⟩,hat,he⟩ := hD (x,y) (mem_univ _)
    rcases he with eq | (⟨adj,eq⟩|⟨adj,eq⟩)
    · cases eq
      exact Or.inl ⟨_,mem_filter.mpr ⟨mem_univ _,x,hx,mem_filter.mpr ⟨mem_univ _,hat⟩⟩,Or.inl rfl⟩
    · change t = y at eq
      subst t
      exact ((bad a (mem_filter.mpr ⟨mem_univ _,hat⟩)).2 adj).elim
    · change a = x at eq
      subst a
      exact Or.inl ⟨t,mem_filter.mpr ⟨mem_univ _,x,hx,mem_filter.mpr ⟨mem_univ _,hat⟩⟩,Or.inr adj⟩
  have hA : (∑ j ∈ Q, (A j).card) ≤ w := by
    let R := fun j => D.filter (fun z => z.1 ∈ π j)
    have dis : Set.PairwiseDisjoint (↑Q : Set V) R := by
      intro i hi j hj ne
      exact disjoint_left.mpr fun z zi zj => disjoint_left.mp (hb.2.2 i hi j hj ne)
        (mem_filter.mp zi).2 (mem_filter.mp zj).2
    have sub : Q.biUnion R ⊆ D.filter (fun z => z.1 ∈ rem) := by
      intro z hz
      obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1,inside j hj _ (mem_filter.mp hz).2⟩
    have hh := card_le_card sub
    rw [card_biUnion dis] at hh
    apply le_trans _ hh
    apply sum_le_sum
    intro j _
    apply le_trans _ (card_image_le (f := Prod.snd) (s := R j))
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,hxy⟩ := (mem_filter.mp hy).2
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨(mem_filter.mp hxy).2,hx⟩,rfl⟩
  have hB : (∑ j ∈ Q, (B j).card) ≤ b+w := by
    let R := D.filter (fun z => z.1 ∉ P)
    have ub : R.card ≤ b+w := by
      have sub : R ⊆ D.filter (fun z => z.1 ∉ P ∧ ∃ u ∈ P, G.Adj u z.1) ∪
          D.filter (fun z => z.1 ∈ rem) := by
        intro z hz
        obtain ⟨hz,np⟩ := mem_filter.mp hz
        by_cases h : ∃ u ∈ P, G.Adj u z.1
        · exact mem_union_left _ (mem_filter.mpr ⟨hz,np,h⟩)
        refine mem_union_right _ (mem_filter.mpr ⟨hz,mem_filter.mpr ⟨mem_univ _,?_⟩⟩)
        rintro ⟨u,hu,eq|adj⟩
        · exact np (eq ▸ hu)
        exact h ⟨u,hu,adj⟩
      exact (card_le_card sub).trans (card_union_le _ _)
    apply le_trans _ ub
    have eq : (∑ j ∈ Q, (B j).card) = ∑ y : W, (Q.filter (fun j => y ∈ B j)).card := by
      simp only [B,mem_filter,mem_univ,true_and,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    rw [eq,card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (s := R)
      (fun x _ => mem_univ _)]
    apply sum_le_sum
    intro y _
    let J := Q.filter (fun j => y ∈ B j)
    let F := R.filter (fun z => z.2 = y)
    let Y := F.image Prod.fst
    have cov : cg G (Y ∪ (Q \ J)) rem := by
      intro x hx
      have nx := (mem_filter.mp hx).2
      rw [← hb.1] at hx
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      by_cases e : j ∈ J
      · obtain ⟨a,ha,hax⟩ := (mem_filter.mp (mem_filter.mp e).2).2 x hx
        have no : a ∉ P := fun h => nx ⟨a,h,hax⟩
        have ay : (a,y) ∈ F := mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).2,no⟩,rfl⟩
        exact ⟨a,mem_union_left _ (mem_image.mpr ⟨(a,y),ay,rfl⟩),hax⟩
      obtain ⟨a,ha,hax⟩ := hb.2.1 j hj x hx
      rw [mem_singleton] at ha
      subst a
      exact ⟨j,mem_union_right _ (mem_sdiff.mpr ⟨hj,e⟩),hax⟩
    have hc : s ≤ (Y ∪ (Q \ J)).card := hmin.2 ⟨_,rfl,cov⟩
    have := card_union_le Y (Q \ J)
    have := card_sdiff_add_card_eq_card (show J ⊆ Q from filter_subset _ _)
    have hc' : Y.card ≤ F.card := card_image_le
    change J.card ≤ F.card
    omega
  refine ⟨each,hA,hB,?_⟩
  have hh := sum_le_sum each
  rw [sum_const,smul_eq_mul,hQ,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    hQ,← Finset.mul_sum] at hh
  omega
