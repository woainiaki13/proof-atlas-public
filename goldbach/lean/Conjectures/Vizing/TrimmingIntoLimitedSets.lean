import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
set_option maxHeartbeats 600000 in

theorem Conjectures.Vizing.TrimmingIntoLimitedSets : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U : Finset V) (a u : ℕ),
    let N := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let cov := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let pack := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (N g) (N x)
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ cov S U} a →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ pack S} u →
    let trim := fun R : Finset V => R ⊆ U ∧
      ∃ C : Finset V, cov C (U \ R) ∧ 3*C.card ≤ (U \ R).card
    (∃ R : Finset V, trim R ∧ ∀ v : V, (R ∩ N v).card ≤ 2) ∧
    ∀ R : Finset V, trim R → U.card + 6*a ≤ R.card + 3*(U.card + u)) := by
  classical
  intro V _ G U a u N cov pack ha hu trim
  have patch : ∀ (S T C : Finset V) (v : V), T ⊆ N v → cov C (S \ T) →
      cov (insert v C) S := by
    intro S T C v sub h x hx
    by_cases g : x ∈ T
    · refine ⟨v,Finset.mem_insert_self _ _,?_⟩
      rcases (Finset.mem_filter.mp (sub g)).2 with e|e
      · exact Or.inl e.symm
      exact Or.inr e.symm
    obtain ⟨z,hz,e⟩ := h x (Finset.mem_sdiff.mpr ⟨hx,g⟩)
    exact ⟨z,Finset.mem_insert_of_mem hz,e⟩
  constructor
  · have work : ∀ S : Finset V, ∃ R C : Finset V, R ⊆ S ∧ cov C (S \ R) ∧
        3*C.card ≤ S.card - R.card ∧ ∀ v, (R ∩ N v).card ≤ 2 := by
      intro S
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        by_cases h : ∀ v, (S ∩ N v).card ≤ 2
        · exact ⟨S,∅,Finset.Subset.refl _,by intro x hx;simp at hx,by simp,h⟩
        push Not at h
        obtain ⟨v,hv⟩ := h
        let T := S ∩ N v
        have sub : T ⊆ S := Finset.inter_subset_left
        have ht : 2 < T.card := hv
        have cnt := Finset.card_sdiff_add_card_eq_card sub
        obtain ⟨R,C,s,c,d,b⟩ := ih (S \ T) (show _ from ⟨Finset.sdiff_subset,by intro g;have := Finset.card_le_card g;omega⟩)
        refine ⟨R,insert v C,Finset.Subset.trans s Finset.sdiff_subset,?_,?_,b⟩
        · apply patch (S \ R) T _ v Finset.inter_subset_right
          intro x hx
          obtain ⟨g1,g2⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨g3,g4⟩ := Finset.mem_sdiff.mp g1
          exact c x (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨g3,g2⟩,g4⟩)
        have h1 := Finset.card_le_card s
        have h2 := Finset.card_insert_le v C
        omega
    obtain ⟨R,C,sub,co,cc,b⟩ := work U
    exact ⟨R,⟨sub,C,co,by rwa [Finset.card_sdiff_of_subset sub]⟩,b⟩
  intro R hr
  obtain ⟨sub,C,co,cnt⟩ := hr
  have cover : ∀ S : Finset V, ∃ T : Finset V, cov T S ∧ 2*T.card ≤ S.card + u := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : pack S
      · have hle : S.card ≤ u := hu.2 ⟨S,rfl,h⟩
        exact ⟨S,fun x g => ⟨x,g,Or.inl rfl⟩,by omega⟩
      dsimp only [pack] at h
      push Not at h
      obtain ⟨x,hx,y,hy,ne,nd⟩ := h
      obtain ⟨v,vx,vy⟩ := Finset.not_disjoint_iff.mp nd
      have flip : ∀ z, v ∈ N z → z ∈ N v := by
        intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        rcases (Finset.mem_filter.mp hz).2 with e|e
        · exact Or.inl e.symm
        exact Or.inr e.symm
      let P := ({x,y} : Finset V)
      have ps : P ⊆ S := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
      have sz : P.card = 2 := Finset.card_pair ne
      have cntp := Finset.card_sdiff_add_card_eq_card ps
      obtain ⟨T,hT,sT⟩ := ih (S \ P) (show _ from ⟨Finset.sdiff_subset,by intro g;have := Finset.card_le_card g;omega⟩)
      refine ⟨insert v T,patch S P T v (Finset.insert_subset (flip x vx)
        (Finset.singleton_subset_iff.mpr (flip y vy))) hT,?_⟩
      have := Finset.card_insert_le v T
      omega
  obtain ⟨T,hT,sT⟩ := cover R
  have small : a ≤ (C ∪ T).card := by
    apply ha.2
    refine ⟨_,rfl,?_⟩
    intro x hx
    by_cases h : x ∈ R
    · obtain ⟨v,hv,e⟩ := hT x h
      exact ⟨v,Finset.mem_union_right _ hv,e⟩
    obtain ⟨v,hv,e⟩ := co x (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    exact ⟨v,Finset.mem_union_left _ hv,e⟩
  have := Finset.card_union_le C T
  have := Finset.card_sdiff_add_card_eq_card sub
  omega
