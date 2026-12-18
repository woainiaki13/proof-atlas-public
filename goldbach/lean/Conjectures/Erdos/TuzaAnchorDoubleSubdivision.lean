import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

set_option maxHeartbeats 700000 in
theorem Conjectures.Erdos.TuzaAnchorDoubleSubdivision : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E M : Finset (Finset V)) (C : Finset V) (x y a b : V),
    let supp := fun F : Finset (Finset V) => F.biUnion (fun e => e)
    let cert := fun (L M : Finset (Finset V)) (C : Finset V) =>
      M.Nonempty ∧ M ⊆ L ∧ C ⊆ supp L ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ L \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty)
    let F := (E.erase {x, y}) ∪ ({{x, a}, {a, b}, {b, y}} : Finset (Finset V))
    (∀ e ∈ E, e.card = 2) → ({x, y} : Finset V) ∈ E →
    ({x, y, a, b} : Finset V).card = 4 → a ∉ supp E → b ∉ supp E →
    cert E M C →
    ∃ (M' : Finset (Finset V)) (C' : Finset V),
      cert F M' C' ∧ M.erase {x, y} ⊆ M' ∧ C ⊆ C' ∧
      M'.card ≤ M.card + 1 ∧ M'.card + C.card = M.card + C'.card) := by
  classical
  intro V _ _ E M C x y a b supp cert F hE he hc ha hb h
  obtain ⟨hne, hm, hC, hcard, hd, ht⟩ := h
  have old : ∀ {u : V} {e}, e ∈ E → u ∈ e → u ∈ supp E :=
    fun {_ e} h g => Finset.mem_biUnion.mpr ⟨e,h,g⟩
  have xA : x ≠ a := fun h => ha (h ▸ old he (by simp : x ∈ ({x,y} : Finset V)))
  have xB : x ≠ b := fun h => hb (h ▸ old he (by simp : x ∈ ({x,y} : Finset V)))
  have yA : y ≠ a := fun h => ha (h ▸ old he (by simp : y ∈ ({x,y} : Finset V)))
  have yB : y ≠ b := fun h => hb (h ▸ old he (by simp : y ∈ ({x,y} : Finset V)))
  have xy : x ≠ y := by
    intro g
    have hz := hE _ he
    simp [g] at hz
  have ab : a ≠ b := by
    intro g
    simp [g,Finset.card_insert_of_notMem,xB,yB,xy] at hc
  have hxa : ({x,a} : Finset V) ∈ F := by simp [F]
  have hab : ({a,b} : Finset V) ∈ F := by simp [F]
  have hby : ({b,y} : Finset V) ∈ F := by simp [F]
  have new : ∀ {u : V} {e}, e ∈ F → u ∈ e → u ∈ supp F :=
    fun {_ e} h g => Finset.mem_biUnion.mpr ⟨e,h,g⟩
  have ca : a ∈ supp F := new hab (by simp)
  have cb : b ∈ supp F := new hab (by simp)
  have s : C ⊆ supp F := by
    intro u hu
    obtain ⟨e,hf,hue⟩ := Finset.mem_biUnion.mp (hC hu)
    by_cases hh : e = {x,y}
    · subst e
      simp only [Finset.mem_insert,Finset.mem_singleton] at hue
      rcases hue with rfl|rfl
      · exact new hxa (by simp)
      · exact new hby (by simp)
    exact new (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hh,hf⟩)) hue
  have hcs : ∀ {u : V}, u ∉ supp E → (insert u C).card = C.card + 1 :=
    fun {_} hu => Finset.card_insert_of_notMem fun h => hu (hC h)
  have mp : M.erase {x,y} ⊆ F := by
    intro e hi
    obtain ⟨g,hg⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨g,hm hg⟩)
  have oldcover : ∀ (M' : Finset (Finset V)) (C' : Finset V),
      M.erase {x,y} ⊆ M' → C ⊆ C' →
      (∀ u ∈ supp M', u ∈ supp E → u ∈ supp M) →
      ∀ e ∈ E.erase {x,y}, e ∉ M' → (e ∩ supp M').Nonempty → (e ∩ C').Nonempty := by
    intro M' C' gm gc g e ge neg hmeet
    obtain ⟨ne,hf⟩ := Finset.mem_erase.mp ge
    obtain ⟨u,hu⟩ := hmeet
    obtain ⟨hue,hum⟩ := Finset.mem_inter.mp hu
    have hnm : e ∉ M := fun h => neg (gm (Finset.mem_erase.mpr ⟨ne,h⟩))
    obtain ⟨v,hv⟩ := ht e (Finset.mem_sdiff.mpr ⟨hf,hnm⟩)
      ⟨u, Finset.mem_inter.mpr ⟨hue,g u hum (old hf hue)⟩⟩
    exact ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, gc (Finset.mem_inter.mp hv).2⟩⟩
  by_cases hxy : ({x,y} : Finset V) ∈ M
  · let R := M.erase {x,y}
    let N := insert ({x,a} : Finset V) (insert ({b,y} : Finset V) R)
    have hsub : R ⊆ N := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    have hR : ∀ e ∈ R, x ∉ e ∧ a ∉ e ∧ b ∉ e ∧ y ∉ e := by
      intro e h
      obtain ⟨ne,g⟩ := Finset.mem_erase.mp h
      have d := Finset.disjoint_left.mp (hd e g _ hxy ne)
      exact ⟨fun h => d h (by simp),fun h => ha (old (hm g) h),
        fun h => hb (old (hm g) h), fun h => d h (by simp)⟩
    have split : ({x,a} : Finset V) ≠ {b,y} := by
      intro eq
      have : x ∈ ({b,y} : Finset V) := eq ▸ (by simp : x ∈ ({x,a} : Finset V))
      simp [xB,xy] at this
    have cnt : N.card = M.card + 1 := by
      have h1 : ({x,a} : Finset V) ∉ R := fun h => (hR _ h).1 (by simp)
      have h2 : ({b,y} : Finset V) ∉ R := fun h => (hR _ h).2.2.1 (by simp)
      have mn := Finset.card_pos.mpr hne
      dsimp [N]
      rw [Finset.card_insert_of_notMem (by simp [split,h1]), Finset.card_insert_of_notMem h2]
      rw [show R.card = M.card - 1 from Finset.card_erase_of_mem hxy]
      omega
    have dxa : ∀ e ∈ R, Disjoint ({x,a} : Finset V) e := by
      intro e hg
      simp [(hR _ hg).1,(hR _ hg).2.1]
    have dby : ∀ e ∈ R, Disjoint ({b,y} : Finset V) e := by
      intro e hg
      simp [(hR _ hg).2.2.1,(hR _ hg).2.2.2]
    have dd : Disjoint ({x,a} : Finset V) {b,y} := by simp [Ne.symm xB, Ne.symm ab, Ne.symm xy, yA]
    refine ⟨N, insert a C, ⟨⟨_,Finset.mem_insert_self _ _⟩,Finset.insert_subset hxa
        (Finset.insert_subset hby mp), Finset.insert_subset ca s, by rw [cnt,hcs ha]; omega,
        ?_, ?_⟩,hsub,Finset.subset_insert _ _,cnt.le,by rw [cnt,hcs ha]; omega⟩
    · intro e h f g ne
      simp only [N,Finset.mem_insert] at h g
      rcases h with rfl|rfl|h <;> rcases g with rfl|rfl|g
      · contradiction
      · exact dd
      · exact dxa _ g
      · exact dd.symm
      · contradiction
      · exact dby _ g
      · exact (dxa _ h).symm
      · exact (dby _ h).symm
      · exact hd _ (Finset.mem_of_mem_erase h) _ (Finset.mem_of_mem_erase g) ne
    · intro e h hh
      obtain ⟨h,ne⟩ := Finset.mem_sdiff.mp h
      rcases Finset.mem_union.mp h with h|h
      · refine oldcover N _ hsub (Finset.subset_insert _ _) ?_ e h ne hh
        intro u hu ho
        obtain ⟨f,hf,huf⟩ := Finset.mem_biUnion.mp hu
        simp only [N,Finset.mem_insert] at hf
        rcases hf with rfl|rfl|hf
        · exact Finset.mem_biUnion.mpr ⟨_,hxy,by simp at huf ⊢; grind⟩
        · exact Finset.mem_biUnion.mpr ⟨_,hxy,by simp at huf ⊢; grind⟩
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_of_mem_erase hf,huf⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact (ne (by simp [N])).elim
      · exact ⟨a,by simp⟩
      · exact (ne (by simp [N])).elim
  have eq : M.erase {x,y} = M := Finset.erase_eq_of_notMem hxy
  rw [eq] at mp
  have hzA : a ∉ supp M := by
    intro h
    obtain ⟨e,he,g⟩ := Finset.mem_biUnion.mp h
    exact ha (old (hm he) g)
  have hzB : b ∉ supp M := by
    intro h
    obtain ⟨e,he,g⟩ := Finset.mem_biUnion.mp h
    exact hb (old (hm he) g)
  by_cases hhit : (({x,y} : Finset V) ∩ supp M).Nonempty
  · obtain ⟨u,gu⟩ := ht _ (Finset.mem_sdiff.mpr ⟨he,hxy⟩) hhit
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at gu
    obtain ⟨t,ht1,ht2,g1,g2⟩ : ∃ t, t ∉ supp E ∧ t ∈ supp F ∧
        (({x,a} : Finset V) ∩ insert t C).Nonempty ∧ (({b,y} : Finset V) ∩ insert t C).Nonempty := by
      rcases gu with ⟨g|g,hg⟩ <;> subst u
      · exact ⟨b,hb,cb,⟨x,by simp [hg]⟩,⟨b,by simp⟩⟩
      · exact ⟨a,ha,ca,⟨a,by simp⟩,⟨y,by simp [hg]⟩⟩
    let N := insert ({a,b} : Finset V) M
    have nm : ({a,b} : Finset V) ∉ M := fun h => ha (old (hm h) (by simp))
    have cnt : N.card = M.card + 1 := Finset.card_insert_of_notMem nm
    have hsub : M.erase {x,y} ⊆ N := by rw [eq]; exact Finset.subset_insert _ _
    have dis : ∀ e ∈ M, Disjoint ({a,b} : Finset V) e := by
      intro e g
      have na : a ∉ e := fun h => ha (old (hm g) h)
      have nb : b ∉ e := fun h => hb (old (hm g) h)
      simp [na,nb]
    refine ⟨N,insert t C, ⟨⟨_,Finset.mem_insert_self _ _⟩,Finset.insert_subset hab mp,
      Finset.insert_subset ht2 s, by rw [cnt,hcs ht1];omega,?_,?_⟩,
      hsub,Finset.subset_insert _ _,cnt.le,by rw [cnt,hcs ht1];omega⟩
    · intro e h f g ne
      rcases Finset.mem_insert.mp h with rfl|h <;> rcases Finset.mem_insert.mp g with rfl|g
      · contradiction
      · exact dis _ g
      · exact (dis _ h).symm
      · exact hd _ h _ g ne
    · intro e h hh
      obtain ⟨h,ne⟩ := Finset.mem_sdiff.mp h
      rcases Finset.mem_union.mp h with h|h
      · refine oldcover N _ hsub (Finset.subset_insert _ _) ?_ e h ne hh
        intro z hz ho
        obtain ⟨f,hf,huf⟩ := Finset.mem_biUnion.mp hz
        rcases Finset.mem_insert.mp hf with rfl|hf
        · simp at huf
          grind
        exact Finset.mem_biUnion.mpr ⟨_,hf,huf⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact g1
      · exact (ne (by simp [N])).elim
      · exact g2
  · refine ⟨M,C,⟨hne,mp,s,hcard,hd,?_⟩,eq.subset,Finset.Subset.refl _,by omega,rfl⟩
    intro e h hh
    obtain ⟨h,ne⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_union.mp h with h|h
    · exact ht e (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp h).2,ne⟩) hh
    obtain ⟨u,hu⟩ := hh
    obtain ⟨g,gm⟩ := Finset.mem_inter.mp hu
    apply False.elim
    apply hhit
    refine ⟨u, Finset.mem_inter.mpr ⟨?_,gm⟩⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> simp at g ⊢ <;> grind
