import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option maxHeartbeats 1100000 in

theorem Conjectures.Vizing.ClusterRectangleProjectionBound : (by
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
    let blocks : SimpleGraph W → Finset W → Finset W →
        (W → Finset W) → Prop :=
      fun F T Q π =>
        Q.biUnion π = T ∧
        (∀ u ∈ Q, coversH F ({u} : Finset W) (π u)) ∧
        (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → Disjoint (π u) (π v))
    ∀ (c : ℕ) (C : Fin c → Finset V) (U : Finset V) (T Q : Finset W)
      (π : W → Finset W) (D : Finset (V × W)) (g h : ℕ),
      Finset.univ.biUnion C = U →
      (∀ i, (C i).Nonempty ∧ (∀ u ∈ C i, ∀ v ∈ C i, u ≠ v → G.Adj u v)) →
      (∀ i j, i ≠ j → Disjoint (C i) (C j) ∧
        ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v) →
      minG G U g → coversH H Q T → minH H T h → Q.card = h → blocks H T Q π →
      coversP (G.boxProd H) D (U ×ˢ T) →
      let Y : Fin c → Finset W := fun i => Finset.univ.filter (fun y =>
        (∃ t ∈ T, y = t ∨ H.Adj y t) ∧ ∃ x ∈ C i, (x, y) ∈ D)
      let Z : W → Finset V := fun j => Finset.univ.filter (fun x =>
        (∃ u ∈ U, x = u ∨ G.Adj x u) ∧ x ∉ U ∧ ∃ y ∈ π j, (x, y) ∈ D)
      let total : ℕ := (∑ i, (Y i).card) + ∑ j ∈ Q, (Z j).card
      g * h ≤ total ∧ total ≤ D.card) := by
  classical
  intro V W _ _ G H cg ch cp mg mh blocks c C U T Q π D g h cu hh hd hg _ ht qh hb dom Y Z total
  obtain ⟨qt,sp,dis⟩ := hb
  have inU : ∀ i, C i ⊆ U := by
    intro i x hx
    rw [← cu]
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  have inT : ∀ j ∈ Q, π j ⊆ T := by
    intro j hj y hy
    rw [← qt]
    exact Finset.mem_biUnion.mpr ⟨j,hj,hy⟩
  constructor
  · let good (i : Fin c) (j : W) := ch H (Y i) (π j)
    let I (j : W) := Finset.univ.filter (fun i => good i j)
    let J (i : Fin c) := Q.filter (good i)
    let pick (i : Fin c) := (hh i).1.choose
    have small : ∀ i, (J i).card ≤ (Y i).card := by
      intro i
      have ub : h ≤ (Y i ∪ (Q \ J i)).card := by
        apply ht.2
        refine ⟨_,rfl,?_⟩
        intro w hw
        rw [← qt] at hw
        obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hw
        by_cases k : good i j
        · obtain ⟨t,g,adj⟩ := k _ h
          exact ⟨t,Finset.mem_union_left _ g,adj⟩
        obtain ⟨t,g,adj⟩ := sp j hj _ h
        have t1 := Finset.mem_singleton.mp g
        subst t
        exact ⟨j,Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨hj,fun h => k (Finset.mem_filter.mp h).2⟩),adj⟩
      have w := Finset.card_union_le (Y i) (Q \ J i)
      have z := Finset.card_sdiff_add_card_eq_card (show J i ⊆ Q from Finset.filter_subset _ _)
      omega
    have large : ∀ j ∈ Q, g ≤ (I j).card + (Z j).card := by
      intro j hj
      have ub : g ≤ ((I j).image pick ∪ Z j).card := by
        apply hg.2
        refine ⟨_,rfl,?_⟩
        intro x hx
        have hxU := hx
        rw [← cu] at hx
        obtain ⟨i,hi,xi⟩ := Finset.mem_biUnion.mp hx
        by_cases k : good i j
        · refine ⟨pick i, Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨i,Finset.mem_filter.mpr ⟨hi,k⟩,rfl⟩),?_⟩
          exact eq_or_ne (pick i) x |>.imp_right ((hh i).2 _ (hh i).1.choose_spec _ xi)
        dsimp only [good,ch] at k
        push Not at k
        obtain ⟨w,hw,hw'⟩ := k
        have wT := inT j hj hw
        have fail : ∀ (a : V) (b : W), a ∈ C i → (a,b) ∈ D → (b = w ∨ H.Adj b w) → False := by
          intro a b ai ab adj
          have bY : b ∈ Y i := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,⟨w,wT,adj⟩,a,ai,ab⟩
          exact (not_or.mpr (hw' _ bY)) adj
        obtain ⟨⟨a,b⟩,ad,eq⟩ := dom (x,w) (Finset.mem_product.mpr ⟨hxU,wT⟩)
        rcases eq with e|e
        · have ae : a = x := congrArg Prod.fst e
          have be : b = w := congrArg Prod.snd e
          exact (fail a b (ae.symm ▸ xi) ad (Or.inl be)).elim
        rcases SimpleGraph.boxProd_adj.mp e with ⟨aa,be⟩|⟨ba,ae⟩
        · change G.Adj a x at aa
          change b = w at be
          subst b
          have nu : a ∉ U := by
            intro au
            rw [← cu] at au
            obtain ⟨l,_,al⟩ := Finset.mem_biUnion.mp au
            by_cases eq : l = i
            · subst l
              exact fail a w al ad (Or.inl rfl)
            exact (hd l i eq).2 a al x xi aa
          exact ⟨a, Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨x,hxU,Or.inr aa⟩,nu,w,hw,ad⟩), Or.inr aa⟩
        change a = x at ae
        exact (fail a b (ae.symm ▸ xi) ad (Or.inr ba)).elim
      exact ub.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        Finset.card_image_le _))
    have count : (∑ j ∈ Q, (I j).card) = ∑ i, (J i).card := by
      calc
        _ = ∑ j ∈ Q, ∑ i, if good i j then (1:ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.sum_filter]
          simp [I]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.sum_filter]
          simp [J]
    have a := Finset.sum_le_sum (s := Q) (fun j hj => large j hj)
    rw [Finset.sum_const,smul_eq_mul,qh,mul_comm h g,Finset.sum_add_distrib,count] at a
    exact a.trans (Nat.add_le_add_right (Finset.sum_le_sum (fun i _ => small i)) _)
  let X (i : Fin c) := D.filter (fun z => z.1 ∈ C i)
  let R (j : W) := D.filter (fun z => z.1 ∉ U ∧ z.2 ∈ π j)
  have sx : ∀ i, (Y i).card ≤ (X i).card := by
    intro i
    apply le_trans _ (Finset.card_image_le (f := Prod.snd) (s := X i))
    apply Finset.card_le_card
    intro w hw
    obtain ⟨x,hx,g⟩ := (Finset.mem_filter.mp hw).2.2
    exact Finset.mem_image.mpr ⟨(x,w),Finset.mem_filter.mpr ⟨g,hx⟩,rfl⟩
  have sr : ∀ j, (Z j).card ≤ (R j).card := by
    intro j
    apply le_trans _ (Finset.card_image_le (f := Prod.fst) (s := R j))
    apply Finset.card_le_card
    intro x hx
    obtain ⟨_,nu,w,hw,g⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨(x,w),Finset.mem_filter.mpr ⟨g,nu,hw⟩,rfl⟩
  have dx : ((Finset.univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint X := by
    intro i _ l _ ne
    exact Finset.disjoint_left.mpr fun z h g => Finset.disjoint_left.mp (hd i l ne).1
      (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp g).2
  have dr : (Q : Set W).PairwiseDisjoint R := by
    intro i hi l hl ne
    exact Finset.disjoint_left.mpr fun z h g => Finset.disjoint_left.mp (dis i hi l hl ne)
      (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).2.2
  have d : Disjoint (Finset.univ.biUnion X) (Q.biUnion R) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h g
    obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j,_,hr⟩ := Finset.mem_biUnion.mp g
    exact (Finset.mem_filter.mp hr).2.1 (inU i (Finset.mem_filter.mp hx).2)
  refine le_trans (Nat.add_le_add (Finset.sum_le_sum (s := Finset.univ) (fun i _ => sx i))
    (Finset.sum_le_sum (s := Q) (fun j _ => sr j))) ?_
  rw [← Finset.card_biUnion dx,← Finset.card_biUnion dr,← Finset.card_union_of_disjoint d]
  apply Finset.card_le_card
  intro z h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hi).1
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  exact (Finset.mem_filter.mp hi).1
