import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

theorem Conjectures.Erdos.E1191WindowDifferenceCapacity : (by
  classical
  exact ∀ (A B : Finset ℕ) (W : ℕ → Finset ℕ) (F : Finset (ℕ × ℕ)),
    let pairs := fun (S : Finset ℕ) => (S.product S).filter (fun z => z.1 < z.2)
    let lag := fun (z : ℕ × ℕ) => z.2 - z.1
    let old := (pairs B).image lag
    let n := fun i => (A ∩ W i).card
    let eligible := fun (e : ℕ × ℕ) =>
      ((((W e.1).product (W e.2)).filter (fun z => e.1 ≠ e.2 ∨ z.1 < z.2)).image
        (fun z => max z.1 z.2 - min z.1 z.2)) \ old
    B ⊆ A → Set.InjOn lag (pairs A : Set (ℕ × ℕ)) →
    (∀ i j : ℕ, i ≠ j → Disjoint (W i) (W j)) →
    (∀ e ∈ F, e.1 ≤ e.2 ∧ (Disjoint (W e.1) B ∨ Disjoint (W e.2) B)) →
    ∀ G : Finset (ℕ × ℕ), G ⊆ F →
      (∑ e ∈ G, if e.1 = e.2 then Nat.choose (n e.1) 2 else n e.1 * n e.2) ≤
        (G.biUnion eligible).card) := by
  classical
  intro A B W F pairs lag old n eligible hB hinj hd hf G hG
  let V (e : ℕ × ℕ) := ((A ∩ W e.1) ×ˢ (A ∩ W e.2)).filter
    (fun z => e.1 ≠ e.2 ∨ z.1 < z.2)
  let key (z : ℕ × ℕ) := (min z.1 z.2, max z.1 z.2)
  let dist (z : ℕ × ℕ) := max z.1 z.2 - min z.1 z.2
  have index {i j x : ℕ} (hx : x ∈ W i) (hy : x ∈ W j) : i = j := by
    by_contra h
    exact Finset.disjoint_left.mp (hd _ _ h) hx hy
  have sorted {e z : ℕ × ℕ} (hz : z ∈ V e) : key z ∈ pairs A := by
    simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hz
    obtain ⟨⟨⟨ha,hi⟩,⟨hb,hj⟩⟩,h⟩ := hz
    rcases lt_trichotomy z.1 z.2 with lt|eq|gt
    · simp [pairs, key, min_eq_left lt.le, max_eq_right lt.le,ha,hb,lt]
    · have : e.1 = e.2 := index (x := z.2) (eq ▸ hi) hj
      omega
    · simp [pairs, key, min_eq_right gt.le, max_eq_left gt.le,ha,hb,gt]
  have unique {e f z w : ℕ × ℕ} (he : e ∈ G) (hh : f ∈ G)
      (hz : z ∈ V e) (hw : w ∈ V f) (eq : dist z = dist w) : e = f ∧ z = w := by
    have hg := hinj (sorted hz) (sorted hw) eq
    simp only [key, Prod.mk.injEq] at hg
    simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hz hw
    have h₁ := (hf _ (hG he)).1
    have h₂ := (hf _ (hG hh)).1
    have h₃ := hz.2
    have h₄ := hw.2
    by_cases h : z.1 = w.1
    · have t : z.2 = w.2 := by omega
      have a : e.1 = f.1 := index (x := w.1) (h ▸ hz.1.1.2) hw.1.1.2
      have b : e.2 = f.2 := index (x := w.2) (t ▸ hz.1.2.2) hw.1.2.2
      exact ⟨Prod.ext a b, Prod.ext h t⟩
    · have s : z.1 = w.2 := by omega
      have t : z.2 = w.1 := by omega
      have a : e.1 = f.2 := index (x := w.2) (s ▸ hz.1.1.2) hw.1.2.2
      have b : e.2 = f.1 := index (x := w.1) (t ▸ hz.1.2.2) hw.1.1.2
      omega
  let T (e : ℕ × ℕ) := (V e).image dist
  have sep : (G : Set (ℕ × ℕ)).PairwiseDisjoint T := by
    intro e he f hh hne
    apply Finset.disjoint_left.mpr
    intro d a b
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp b
    exact hne (unique he hh hz hw eq.symm).1
  apply le_trans (b := (G.biUnion T).card)
  · rw [Finset.card_biUnion sep]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro e he
    have hi : Set.InjOn dist (V e : Set (ℕ × ℕ)) :=
      fun _ a _ b eq => (unique he he a b eq).2
    change _ = ((V e).image dist).card
    rw [Finset.card_image_of_injOn hi]
    by_cases eq : e.1 = e.2
    · simp [V, n, eq, Finset.card_product_filter_lt]
    · simp [V, n, eq]
  · apply Finset.card_le_card
    intro d h
    obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    have hk := sorted hz
    simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hz
    refine Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz.1.1.2,hz.1.2.2⟩,hz.2⟩, rfl⟩
    · intro ho
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp ho
      obtain ⟨hw,lt⟩ := Finset.mem_filter.mp hw
      obtain ⟨a,b⟩ := Finset.mem_product.mp hw
      have ha : w ∈ pairs A :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB a, hB b⟩,lt⟩
      have e' := hinj ha hk eq
      subst w
      simp only [key] at a b
      have t : z.1 ∈ B ∧ z.2 ∈ B := by
        rcases le_total z.1 z.2 with l|l
        · rw [min_eq_left l] at a
          rw [max_eq_right l] at b
          exact ⟨a,b⟩
        · rw [min_eq_right l] at a
          rw [max_eq_left l] at b
          exact ⟨b,a⟩
      rcases (hf _ (hG he)).2 with h|h
      · exact Finset.disjoint_left.mp h hz.1.1.2 t.1
      · exact Finset.disjoint_left.mp h hz.1.2.2 t.2
