import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
set_option maxHeartbeats 700000 in

theorem Conjectures.Vizing.RedundantCenterRowReplacement : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    let NG := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let covG := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let covH := fun (S T : Finset W) => ∀ y ∈ T, ∃ h ∈ S, h = y ∨ H.Adj h y
    let packG := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (NG g) (NG x)
    let packH := fun Q : Finset W => ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y → Disjoint (NH h) (NH y)
    ∀ (k l u v : ℕ),
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Finset.univ} k →
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Finset.univ} l →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ packG S} u →
    IsGreatest {m : ℕ | ∃ S : Finset W, S.card = m ∧ packH S} v →
    let n := (k : ℝ) * (l : ℝ)
    let M := (D.card : ℝ)
    let d := M / n
    let p := (u : ℝ) / (k : ℝ)
    let q := (v : ℝ) / (l : ℝ)
    let t := 3 * d - 2
    let A := fun h : W => Finset.univ.filter (fun g : V => (g,h) ∈ D)
    let T := fun g : V => Finset.univ.filter (fun h : W => (g,h) ∈ D)
    let x := fun h : W => ((A h).card : ℝ)
    let y := fun g : V => ((T g).card : ℝ)
    let U := fun h : W => Finset.univ \ (A h).biUnion NG
    let E := fun h : W => (∑ j ∈ NH h, x j) - (k : ℝ)
    let J := fun h : W => E h + x h - (k : ℝ) + (u : ℝ)
    let Est := fun g : V => (∑ i ∈ NG g, y i) - (l : ℝ)
    let Sst := fun g : V => 2 * Est g + y g - (l : ℝ) + (v : ℝ)
    ∀ Q : Finset W,
    let B := Q.biUnion NH \ Q
    let Z := Finset.univ \ Q.biUnion NH
    ∀ (I : Finset W) (π : W → Finset W),
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Z} I.card →
    I.biUnion π = Z → (∀ i ∈ I, π i ⊆ NH i) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j)) →
    let Δ := (Q.card : ℝ) + (I.card : ℝ) - (l : ℝ)
    let X := fun i : W => (π i).biUnion A
    let F := fun i : W => Finset.univ \ (X i).biUnion NG
    let m := fun g : V => ((I.filter (fun i => g ∈ F i)).card : ℝ)
    let c := fun g : V => ((I.filter (fun i => g ∈ X i)).card : ℝ)
    let a := fun g : V => ((T g ∩ Q).card : ℝ)
    let b := fun g : V => ((T g ∩ B).card : ℝ)
    let z := fun g : V => ((T g ∩ Z).card : ℝ)
    let K := fun g : V => y g - a g - m g
    let L := fun g : V => z g - c g
    ∀ g : V,
    m g + c g ≤ (I.card : ℝ) ∧ 0 ≤ K g ∧ 0 ≤ L g ∧
    ∀ C : Finset W, C ⊆ Q \ T g →
      (∀ h ∈ C, covH (T g) (NH h)) →
      max 0 ((C.card : ℝ) - Δ) ≤ K g) := by
  classical
  intro V W _ _ _ _ G H D dom NG NH cg ch pg ph k l u v hk hl hu hv n M d p q t A T x y U E J
    Est Sst Q B Z I π opt hz hs hd Δ X F m c a b z K L g
  let R := I.filter (fun i => g ∈ F i)
  let S := I.filter (fun i => g ∈ X i)
  let Y := T g \ Q
  let P := Y ∪ (I \ R)
  have cost : P.card + R.card ≤ Y.card + I.card := by
    have g1 := Finset.card_union_le Y (I \ R)
    have g2 := Finset.card_sdiff_add_card_eq_card (show R ⊆ I from Finset.filter_subset _ _)
    dsimp only [P]
    omega
  have out : ∀ i ∈ I, ∀ w ∈ π i, w ∈ Z := by
    intro i hi w hw
    rw [← hz]
    exact Finset.mem_biUnion.mpr ⟨i,hi,hw⟩
  have small : ∀ w ∈ Z, ∀ j, (j = w ∨ H.Adj j w) → j ∉ Q := by
    intro w hw j h hj
    apply (Finset.mem_sdiff.mp hw).2
    refine Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact h.imp Eq.symm (fun e => e.symm)
  have pc : ch P Z := by
    intro w hw
    have g1 := hw
    rw [← hz] at g1
    obtain ⟨i,hi,wi⟩ := Finset.mem_biUnion.mp g1
    by_cases r : i ∈ R
    · obtain ⟨⟨e,j⟩,h,hx⟩ := dom (g,w)
      have ok : e = g → (j = w ∨ H.Adj j w) → ∃ y ∈ P, y = w ∨ H.Adj y w := by
        intro eq c
        subst e
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,small w hw _ c⟩),c⟩
      rcases hx with eq|adj
      · exact ok (congrArg Prod.fst eq) (Or.inl (congrArg Prod.snd eq))
      rcases SimpleGraph.boxProd_adj.mp adj with ⟨e1,e2⟩|⟨e1,e2⟩
      · change j = w at e2
        subst j
        have mem : e ∈ X i := Finset.mem_biUnion.mpr
          ⟨w,wi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
        exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp r).2).2
          (Finset.mem_biUnion.mpr ⟨e,mem,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,Or.inr e1.symm⟩⟩)).elim
      exact ok e2 (Or.inr e1)
    refine ⟨i,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,r⟩),?_⟩
    exact (Finset.mem_filter.mp (hs i hi wi)).2.imp Eq.symm (fun e => e.symm)
  have lim : I.card ≤ P.card := opt.2 ⟨P,rfl,pc⟩
  have exactY : Y.card + (T g ∩ Q).card = (T g).card := Finset.card_sdiff_add_card_inter _ _
  have mc : R.card + S.card ≤ I.card := by
    have dis : Disjoint R S := by
      refine Finset.disjoint_left.mpr ?_
      intro i hr hs
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).2).2
        (Finset.mem_biUnion.mpr ⟨g,(Finset.mem_filter.mp hs).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩⟩)
    rw [← Finset.card_union_of_disjoint dis]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have cz : S.card ≤ (T g ∩ Z).card := by
    have wit : ∀ i : W, ∃ w : W, i ∈ S → w ∈ π i ∧ w ∈ T g ∩ Z := by
      intro i
      by_cases si : i ∈ S
      · obtain ⟨ii,gi⟩ := Finset.mem_filter.mp si
        obtain ⟨w,wi,gw⟩ := Finset.mem_biUnion.mp gi
        exact ⟨w,fun _ => ⟨wi,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(Finset.mem_filter.mp gw).2⟩,out i ii w wi⟩⟩⟩
      exact ⟨i,fun h => (si h).elim⟩
    apply Finset.card_le_card_of_injOn (fun i => (wit i).choose)
    · exact fun i hi => ((wit i).choose_spec hi).2
    intro i hi j hj e
    by_contra ne
    have i1 := (Finset.mem_filter.mp (show i ∈ S from hi)).1
    have j1 := (Finset.mem_filter.mp (show j ∈ S from hj)).1
    change (wit i).choose = (wit j).choose at e
    exact Finset.disjoint_left.mp (hd i i1 j j1 ne) ((wit i).choose_spec hi).1
      (e.symm ▸ ((wit j).choose_spec hj).1)
  have kv : 0 ≤ K g := by
    have h : (R.card : ℝ) + ((T g ∩ Q).card : ℝ) ≤ (T g).card := by
      exact_mod_cast (show R.card + (T g ∩ Q).card ≤ (T g).card by omega)
    change 0 ≤ ((T g).card : ℝ) - ((T g ∩ Q).card : ℝ) - R.card
    linarith only [h]
  refine ⟨?_,kv,?_,?_⟩
  · change (R.card : ℝ) + (S.card : ℝ) ≤ (I.card : ℝ)
    exact_mod_cast mc
  · apply sub_nonneg.mpr
    change (S.card : ℝ) ≤ ((T g ∩ Z).card : ℝ)
    exact_mod_cast cz
  intro C hc hh
  apply max_le kv
  have sub : C ⊆ Q := Finset.Subset.trans hc Finset.sdiff_subset
  have lower : l ≤ (P ∪ (Q \ C)).card := by
    apply hl.2
    refine ⟨_,rfl,?_⟩
    intro w hw
    by_cases g1 : w ∈ Q.biUnion NH
    · obtain ⟨j,hj,wj⟩ := Finset.mem_biUnion.mp g1
      by_cases c : j ∈ C
      · obtain ⟨e,he,ew⟩ := hh j c w wj
        by_cases et : e ∈ Q
        · exact ⟨e,Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨et,fun g => (Finset.mem_sdiff.mp (hc g)).2 he⟩),ew⟩
        exact ⟨e,Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨he,et⟩)),ew⟩
      exact ⟨j,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj,c⟩),
        (Finset.mem_filter.mp wj).2.imp Eq.symm (fun e => e.symm)⟩
    obtain ⟨e,he,ew⟩ := pc _ (Finset.mem_sdiff.mpr ⟨hw,g1⟩)
    exact ⟨e,Finset.mem_union_left _ he,ew⟩
  have size := Finset.card_sdiff_add_card_eq_card sub
  have big := Finset.card_union_le P (Q \ C)
  have hnat : l + C.card + R.card + (T g ∩ Q).card ≤ Q.card + I.card + (T g).card := by omega
  have hre : (l : ℝ) + C.card + R.card + (T g ∩ Q).card ≤ (Q.card : ℝ) + I.card + (T g).card := by
    exact_mod_cast hnat
  change (C.card : ℝ) - ((Q.card : ℝ) + I.card - l) ≤
    ((T g).card : ℝ) - ((T g ∩ Q).card : ℝ) - R.card
  linarith only [hre]
