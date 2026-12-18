import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
set_option maxHeartbeats 800000 in

theorem Conjectures.Erdos.TuzaCompleteSpecifiedTriple : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (Q : Finset V),
    let Qedges := Q.powersetCard 2
    let residual := E.filter (fun e => e ∉ Qedges)
    let completed := E ∪ Qedges
    let triples := (Finset.univ : Finset V).powersetCard 3
    let triangles := fun (D : Finset (Finset V)) =>
      triples.filter (fun t => t.powersetCard 2 ⊆ D)
    let isPackingCover := fun (D P B : Finset (Finset V)) =>
      P ⊆ triangles D ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B ⊆ D ∧ (∀ t ∈ triangles D, ∃ e ∈ B, e ⊆ t)
    (∀ e ∈ E, e.card = 2) →
    Q.card = 3 →
    (triangles residual = ∅ ∨
      ∃ P₀ B₀ : Finset (Finset V),
        isPackingCover residual P₀ B₀ ∧ B₀.card + 1 ≤ 2 * P₀.card) →
    ∃ P B : Finset (Finset V), isPackingCover completed P B ∧ B.card ≤ 2 * P.card) := by
  classical
  intro V _ _ E Q Qedges residual completed triples triangles pc hE hQ h
  have hQQ : Qedges ⊆ completed := Finset.subset_union_right
  have hsz : Qedges.card = 3 := by dsimp [Qedges]; rw [Finset.card_powersetCard,hQ];decide
  have qt : Q ∈ triangles completed :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hQ⟩,hQQ⟩
  have red : ∀ t ∈ triangles completed, t ∈ triangles residual ∨ ∃ e ∈ Qedges, e ⊆ t := by
    intro t ht
    by_cases hh : ∃ e ∈ Qedges, e ⊆ t
    · exact Or.inr hh
    refine Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,?_⟩)
    intro e he
    have ne : e ∉ Qedges := fun he' => hh ⟨e,he',(Finset.mem_powersetCard.mp he).1⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp ((Finset.mem_filter.mp ht).2 he)).resolve_right ne,ne⟩
  have sz : ∀ t ∈ triangles completed, t.card = 3 :=
    fun _ ht => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
  rcases h with ht | ⟨P,B,⟨hp,hd,hb,hc⟩,hpb⟩
  · have cover : ∀ t ∈ triangles completed, ∃ e ∈ Qedges, e ⊆ t :=
      fun t h => (red t h).resolve_left (by simp [ht])
    by_cases htwo : ∃ t ∈ triangles completed, ∃ w ∈ triangles completed, (t ∩ w).card ≤ 1
    · obtain ⟨t,ht,w,hw,hz⟩ := htwo
      have ne : t ≠ w := by
        intro eq
        simp [eq,sz w hw] at hz
      refine ⟨{t,w},Qedges,⟨?_,?_,hQQ,cover⟩,by simp [hsz,Finset.card_insert_of_notMem,ne]⟩
      · exact Finset.insert_subset ht (Finset.singleton_subset_iff.mpr hw)
      · intro a ha b hb g
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        · contradiction
        · exact hz
        · rwa [Finset.inter_comm]
        · contradiction
    have high : ∀ t ∈ triangles completed, ∀ w ∈ triangles completed, 2 ≤ (t ∩ w).card := by
      intro t ht w hw
      exact Nat.le_of_not_gt (fun hh => htwo ⟨t,ht,w,hw,by omega⟩)
    have finish : ∀ B : Finset (Finset V), B.card ≤ 2 →
        (∀ t ∈ triangles completed, ∃ e ∈ B, e ⊆ t ∧ e.card = 2) →
        ∃ P B : Finset (Finset V), pc completed P B ∧ B.card ≤ 2 * P.card := by
      intro B hB g
      refine ⟨{Q}, B ∩ completed,⟨by simp [qt],by simp,Finset.inter_subset_right,?_⟩,?_⟩
      · intro t ht
        obtain ⟨e,he,et,c⟩ := g t ht
        exact ⟨e, Finset.mem_inter.mpr ⟨he,(Finset.mem_filter.mp ht).2
          (Finset.mem_powersetCard.mpr ⟨et,c⟩)⟩,et⟩
      simpa using (Finset.card_le_card (show B ∩ completed ⊆ B from Finset.inter_subset_left)).trans hB
    by_cases hall : ∀ t ∈ triangles completed, t = Q
    · obtain ⟨e,es,ec⟩ := Finset.exists_subset_card_eq (show 2 ≤ Q.card by omega)
      refine finish {e} (by simp) ?_
      intro t h
      exact ⟨e,by simp,hall _ h ▸ es,ec⟩
    push Not at hall
    obtain ⟨t,ht,ne⟩ := hall
    have ht3 := sz t ht
    let e := Q ∩ t
    let d := (Q ∪ t) \ e
    have ec : e.card = 2 := by
      have h1 : 2 ≤ e.card := high Q qt t ht
      have h2 : e.card < 3 := by
        by_contra! g
        exact ne ((Finset.eq_of_subset_of_card_le (show e ⊆ t from Finset.inter_subset_right)
          (by omega)).symm.trans (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)))
      omega
    have dc : d.card = 2 := by
      have g : (Q ∪ t).card + e.card = Q.card + t.card := Finset.card_union_add_card_inter _ _
      dsimp [d]
      rw [Finset.card_sdiff_of_subset (show e ⊆ Q ∪ t from
        Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left)]
      omega
    refine finish {e,d} (by have h := Finset.card_insert_le e {d};simpa using h) ?_
    intro w hw
    by_cases g : e ⊆ w
    · exact ⟨e,by simp,g,ec⟩
    have forced : ∀ z ∈ triangles completed, e ⊆ z → ∀ v ∈ z, v ∉ e → v ∈ w := by
      intro z hz he v hv vn
      by_contra no
      have c := sz z hz
      have cz : (z.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv,c]
      have f : e = z.erase v := Finset.eq_of_subset_of_card_le
        (fun u hu => Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,he hu⟩) (by omega)
      have g1 : z ∩ w = z.erase v := Finset.eq_of_subset_of_card_le
        (fun u hu => Finset.mem_erase.mpr ⟨fun eq => no (eq ▸ (Finset.mem_inter.mp hu).2),
          (Finset.mem_inter.mp hu).1⟩) (by rw [cz]; exact high z hz w hw)
      exact g (by rw [f,← g1];exact Finset.inter_subset_right)
    refine ⟨d,by simp,?_,dc⟩
    intro v hv
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hv
    exact (Finset.mem_union.mp a).elim
      (fun h => forced Q qt Finset.inter_subset_left _ h b)
      (fun h => forced t ht Finset.inter_subset_right _ h b)
  · have sub : residual ⊆ completed := fun _ h => Finset.mem_union_left _ (Finset.mem_filter.mp h).1
    have tiny : ∀ t ∈ P, (Q ∩ t).card ≤ 1 := by
      intro t ht
      by_contra! g
      obtain ⟨e,es,ec⟩ := Finset.exists_subset_card_eq (show 2 ≤ (Q ∩ t).card by omega)
      have hres := (Finset.mem_filter.mp (hp ht)).2
        (Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans es Finset.inter_subset_right,ec⟩)
      exact (Finset.mem_filter.mp hres).2
        (Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans es Finset.inter_subset_left,ec⟩)
    have nq : Q ∉ P := fun h => by have g := tiny _ h; simp [hQ] at g
    refine ⟨insert Q P, B ∪ Qedges, ⟨Finset.insert_subset qt ?_,?_,
      Finset.union_subset (Finset.Subset.trans hb sub) hQQ,?_⟩,?_⟩
    · intro t ht
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (hp ht)
      exact Finset.mem_filter.mpr ⟨h1,Finset.Subset.trans h2 sub⟩
    · intro t ht u hu ne
      rcases Finset.mem_insert.mp ht with rfl|hp1 <;> rcases Finset.mem_insert.mp hu with rfl|hp2
      · contradiction
      · exact tiny _ hp2
      · rw [Finset.inter_comm];exact tiny _ hp1
      · exact hd _ hp1 _ hp2 ne
    · intro t ht
      rcases red _ ht with h|⟨e,he,g⟩
      · obtain ⟨e,he,g⟩ := hc _ h
        exact ⟨e,Finset.mem_union_left _ he,g⟩
      exact ⟨e,Finset.mem_union_right _ he,g⟩
    rw [Finset.card_insert_of_notMem nq]
    have g := Finset.card_union_le B Qedges
    omega
