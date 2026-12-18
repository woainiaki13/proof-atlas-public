import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option maxHeartbeats 700000 in

theorem Conjectures.Vizing.PackingColumnNeighborhoodCounts : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    let coversH : SimpleGraph W → Finset W → Finset W → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let coversP : SimpleGraph (V × W) → Finset (V × W) → Finset (V × W) → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minH : SimpleGraph W → Finset W → ℕ → Prop :=
      fun F T g => IsLeast {k : ℕ | ∃ S : Finset W, S.card = k ∧ coversH F S T} g
    let packG : SimpleGraph V → Finset V → Prop :=
      fun F P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ x, (x = u ∨ F.Adj x u) ∧ (x = v ∨ F.Adj x v)
    let packH : SimpleGraph W → Finset W → Prop :=
      fun F P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ x, (x = u ∨ F.Adj x u) ∧ (x = v ∨ F.Adj x v)
    let maxH : SimpleGraph W → Finset W → ℕ → Prop :=
      fun F T q => IsGreatest
        {k : ℕ | ∃ S : Finset W, S ⊆ T ∧ S.card = k ∧ packH F S} q
    ∀ (P : Finset V) (D : Finset (V × W)) (h q : ℕ),
      packG G P → minH H Finset.univ h → maxH H Finset.univ q →
      coversP (G.boxProd H) D Finset.univ →
      let a := (D.filter (fun z => z.1 ∈ P)).card
      let b := (D.filter (fun z => z.1 ∉ P ∧ ∃ u ∈ P, G.Adj u z.1)).card
      P.card * h ≤ a + b ∧ P.card * (2 * h) ≤ 2 * a + b + P.card * q) := by
  classical
  intro V W _ _ G H ch cp mh pg ph mx P D h q p hm hq d a b
  have cover : ∀ S : Finset W, ∃ T : Finset W, ch H T S ∧ 2*T.card ≤ S.card + q := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : ph H S
      · have hle : S.card ≤ q := hq.2 ⟨S,Finset.subset_univ _,rfl,h⟩
        exact ⟨S,fun x g => ⟨x,g,Or.inl rfl⟩,by omega⟩
      dsimp only [ph] at h
      push Not at h
      obtain ⟨x,hx,y,hy,ne,v,vx,vy⟩ := h
      let P := ({x,y} : Finset W)
      have ps : P ⊆ S := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
      have sz : P.card = 2 := Finset.card_pair ne
      have cntp := Finset.card_sdiff_add_card_eq_card ps
      obtain ⟨T,hT,sT⟩ := ih (S \ P) ⟨Finset.sdiff_subset,by intro g;have := Finset.card_le_card g;omega⟩
      refine ⟨insert v T,?_,?_⟩
      · intro z hz
        by_cases g : z ∈ P
        · refine ⟨v,Finset.mem_insert_self _ _,?_⟩
          simp only [P,Finset.mem_insert,Finset.mem_singleton] at g
          rcases g with rfl|rfl
          · exact vx
          exact vy
        obtain ⟨w,hw,c⟩ := hT _ (Finset.mem_sdiff.mpr ⟨hz,g⟩)
        exact ⟨w,Finset.mem_insert_of_mem hw,c⟩
      have := Finset.card_insert_le v T
      omega
  let X (u : V) := D.filter (fun z => z.1 = u)
  let Y (u : V) := D.filter (fun z => z.1 ∉ P ∧ G.Adj u z.1)
  have ca : ∑ u ∈ P, (X u).card ≤ a := by
    have pair : (P : Set V).PairwiseDisjoint X := by
      intro i hi j hj ne
      exact Finset.disjoint_left.mpr fun z l r =>
        ne (((Finset.mem_filter.mp l).2).symm.trans (Finset.mem_filter.mp r).2)
    rw [← Finset.card_biUnion pair]
    apply Finset.card_le_card
    intro z g
    obtain ⟨u,hu,gu⟩ := Finset.mem_biUnion.mp g
    obtain ⟨hd,e⟩ := Finset.mem_filter.mp gu
    exact Finset.mem_filter.mpr ⟨hd,e.symm ▸ hu⟩
  have cb : ∑ u ∈ P, (Y u).card ≤ b := by
    have pair : (P : Set V).PairwiseDisjoint Y := by
      intro i hi j hj ne
      refine Finset.disjoint_left.mpr ?_
      intro z l r
      exact p i hi j hj ne ⟨z.1,Or.inr (Finset.mem_filter.mp l).2.2.symm,
        Or.inr (Finset.mem_filter.mp r).2.2.symm⟩
    rw [← Finset.card_biUnion pair]
    apply Finset.card_le_card
    intro z g
    obtain ⟨u,hu,gu⟩ := Finset.mem_biUnion.mp g
    obtain ⟨hd,e,f⟩ := Finset.mem_filter.mp gu
    exact Finset.mem_filter.mpr ⟨hd,e,u,hu,f⟩
  have each : ∀ u ∈ P, h ≤ (X u).card + (Y u).card ∧
      2*h ≤ 2*(X u).card + (Y u).card + q := by
    intro u hu
    let R := (Y u).image Prod.snd
    have lower : ∀ T : Finset W, ch H T R → h ≤ (X u).card + T.card := by
      intro T hT
      have c : h ≤ ((X u).image Prod.snd ∪ T).card := by
        apply hm.2
        refine ⟨_,rfl,?_⟩
        intro w _
        obtain ⟨⟨i,j⟩,g,eq⟩ := d (u,w) (Finset.mem_univ _)
        have localc : i = u → (j = w ∨ H.Adj j w) →
            ∃ z ∈ (X u).image Prod.snd ∪ T, z = w ∨ H.Adj z w := by
          intro hi hj
          exact ⟨j,Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(i,j),Finset.mem_filter.mpr ⟨g,hi⟩,rfl⟩),hj⟩
        rcases eq with eq|eq
        · exact localc (congrArg Prod.fst eq) (Or.inl (congrArg Prod.snd eq))
        rcases SimpleGraph.boxProd_adj.mp eq with ⟨e,f⟩|⟨e,f⟩
        · change G.Adj i u at e
          have ni : i ∉ P := fun hi => p i hi u hu e.ne ⟨i,Or.inl rfl,Or.inr e⟩
          have wr : w ∈ R := Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr
            ⟨g,ni,e.symm⟩,f⟩
          obtain ⟨z,hz,hj⟩ := hT _ wr
          exact ⟨z,Finset.mem_union_right _ hz,hj⟩
        exact localc f (Or.inr e)
      exact c.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        Finset.card_image_le _))
    have cr : R.card ≤ (Y u).card := Finset.card_image_le
    obtain ⟨T,hT,cT⟩ := cover R
    have c1 := lower R (fun x hx => ⟨x,hx,Or.inl rfl⟩)
    have c2 := lower T hT
    omega
  have lo := Finset.sum_le_sum (s := P) (fun i hi => (each i hi).1)
  have hi := Finset.sum_le_sum (s := P) (fun i hi => (each i hi).2)
  have dbl : (∑ x ∈ P, 2 * (X x).card) = (∑ x ∈ P, (X x).card) + ∑ x ∈ P, (X x).card := by
    simp only [two_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at lo hi
  omega
