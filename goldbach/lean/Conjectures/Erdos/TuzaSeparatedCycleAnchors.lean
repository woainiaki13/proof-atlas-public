import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pigeonhole

open scoped Fin.NatCast in
private theorem roiParity {n : ℕ} (shared : Finset (Fin (n+3))) (hs : shared.Nonempty)
    (hn : ∀ i ∈ shared, i+1 ∉ shared) :
    ∃ A K : Finset (Fin (n+3)), A.Nonempty ∧ (∀ i ∈ A, i+1 ∉ A) ∧
      K.card ≤ A.card ∧ shared ⊆ K ∧
      (∀ j : Fin (n+3), j ∈ A ∨ j ∈ K ∨ j+1 ∈ K) := by
  classical
  obtain ⟨b, hb⟩ := hs
  let f (k : ℕ) := b + (k : Fin (n+3))
  let I := Finset.range ((n+3)/2)
  let g (i : ℕ) := f (2*i)
  let a (i : ℕ) := g i + 1
  let pick (i : ℕ) := if g i ∈ shared then g i else g i + 1
  let A := I.image a
  let K := I.image pick
  have hzero : 0 ∈ I := Finset.mem_range.mpr (by omega)
  have hI (i : ℕ) (hi : i ∈ I) : 2*i+1 < n+3 := by
    have h : i < (n+3)/2 := Finset.mem_range.mp hi
    omega
  have h0 : f 0 = b := by dsimp only [f]; rw [Nat.cast_zero, add_zero]
  have hn3 : f (n+3) = b := by dsimp only [f]; rw [Fin.natCast_self, add_zero]
  have hsucc (k : ℕ) : f (k+1) = f k + 1 := by
    dsimp only [f]
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
  have hin (i j : ℕ) (hi : i < n+3) (hj : j < n+3) (h : f i = f j) : i = j := by
    have e : (i : Fin (n+3)) = (j : Fin (n+3)) := add_left_cancel h
    have ev := congrArg Fin.val e
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at ev
    exact ev
  have ha (i : ℕ) : a i = f (2*i+1) := (hsucc _).symm
  have hai : Set.InjOn a (I : Set ℕ) := by
    intro i hi j hj he
    rw [ha i, ha j] at he
    have := hin _ _ (hI i hi) (hI j hj) he
    omega
  have hbase : b ∈ K := by
    refine Finset.mem_image.mpr ⟨0, hzero, ?_⟩
    have h : g 0 = b := by simpa only [g, Nat.mul_zero] using h0
    simp only [pick, h, ite_eq_left hb]
  have casesJ (j : Fin (n+3)) : (∃ i ∈ I, j = g i ∨ j = a i) ∨ j+1 = b := by
    let k := (j-b).val
    have hlt : k < n+3 := (j-b).isLt
    have hfk : f k = j := by dsimp only [f,k]; rw [Fin.cast_val_eq_self, add_sub_cancel]
    by_cases h : k < 2*((n+3)/2)
    · left
      refine ⟨k/2, Finset.mem_range.mpr (by omega), ?_⟩
      rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with he | he
      · left
        exact hfk.symm.trans (congrArg f he)
      · right
        rw [ha]
        exact hfk.symm.trans (congrArg f he)
    · right
      rw [← hfk, ← hsucc, show k+1 = n+3 by omega, hn3]
  have hp (i : ℕ) (hi : i ∈ I) : pick i ∈ K := Finset.mem_image.mpr ⟨i, hi, rfl⟩
  refine ⟨A, K, ⟨a 0, Finset.mem_image.mpr ⟨0, hzero, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro u hu hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hv
    have h₁ := hI i hi
    have h₂ := hI j hj
    rw [ha j, ha i, ← hsucc] at he
    by_cases h : 2*i+1+1 < n+3
    · have := hin _ _ h₂ h he
      omega
    · rw [show 2*i+1+1 = n+3 by omega, hn3, ← h0] at he
      have := hin _ _ h₂ (by omega : 0 < n+3) he
      omega
  · exact Finset.card_image_le.trans (Finset.card_image_of_injOn hai).symm.le
  · intro j hj
    rcases casesJ j with ⟨i, hi, he|he⟩ | he
    · subst j
      simpa only [pick, ite_eq_left hj] using hp i hi
    · subst j
      have he' : g i ∉ shared := fun h => hn _ h hj
      simpa only [a, pick, ite_eq_right he'] using hp i hi
    · exact (hn j hj (he.symm ▸ hb)).elim
  · intro j
    rcases casesJ j with ⟨i, hi, he|he⟩ | he
    · subst j
      right
      by_cases h : g i ∈ shared
      · left
        simpa only [pick, ite_eq_left h] using hp i hi
      · right
        simpa only [pick, ite_eq_right h] using hp i hi
    · exact Or.inl (Finset.mem_image.mpr ⟨i, hi, he.symm⟩)
    · exact Or.inr (Or.inr (he.symm ▸ hbase))


private theorem tgCycle {V : Type} [Fintype V] [DecidableEq V] (D : Finset (Finset V))
    (hs : ∀ e ∈ D, e.card = 2) (hn : D.Nonempty)
    (hd : ∀ x ∈ D.biUnion (fun e => e), 2 ≤ (D.filter (fun e => x ∈ e)).card) :
    ∃ (n : ℕ) (f : Fin (n+3) → V), Function.Injective f ∧
      ∀ i, ({f i, f (i+1)} : Finset V) ∈ D := by
  classical
  let W := {p : V × V // ({p.1,p.2} : Finset V) ∈ D}
  have step : ∀ p : W, ∃ q : W, q.val.1 = p.val.2 ∧ q.val.2 ≠ p.val.1 := by
    intro p
    have h := hd p.val.2 (Finset.mem_biUnion.mpr ⟨_,p.property,by simp⟩)
    obtain ⟨e,he,f,hf,g⟩ := Finset.one_lt_card.mp h
    obtain ⟨z,hz,ne⟩ : ∃ z ∈ D.filter (fun e => p.val.2 ∈ e), z ≠ {p.val.1,p.val.2} := by
      by_cases H : e = {p.val.1,p.val.2}
      · exact ⟨f,hf,fun h => g (H.trans h.symm)⟩
      exact ⟨e,he,H⟩
    obtain ⟨d,i⟩ := Finset.mem_filter.mp hz
    obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp (hs _ d)
    simp only [Finset.mem_insert, Finset.mem_singleton] at i
    rcases i with h|h
    · subst a
      exact ⟨⟨(_,b),d⟩,rfl,fun h => ne (by change b = p.val.1 at h; rw [h,Finset.pair_comm])⟩
    · subst b
      exact ⟨⟨(p.val.2,a),by rw [Finset.pair_comm];exact d⟩,rfl,fun h => ne (by change a = p.val.1 at h; rw [h])⟩
  obtain ⟨e,he⟩ := hn
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp (hs _ he)
  let w : ℕ → W := Nat.rec (motive := fun _ => W) ⟨(a,b),he⟩ (fun _ p => (step p).choose)
  let g (i : ℕ) := (w i).val.1
  have succ (i : ℕ) : g (i+1) = (w i).val.2 := (step (w i)).choose_spec.1
  have edge (i : ℕ) : ({g i, g (i+1)} : Finset V) ∈ D := by rw [succ];exact (w i).property
  have back (i : ℕ) : g (i+2) ≠ g i := by rw [succ (i+1)]; exact (step (w i)).choose_spec.2
  let R (k : ℕ) := 0 < k ∧ ∃ i, g i = g (i+k)
  have rep (i j : ℕ) (h : i < j) (e : g i = g j) : R (j-i) :=
    ⟨by omega,i,by rwa [Nat.add_sub_of_le h.le]⟩
  have ex : ∃ k, R k := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite g
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨_,rep i j h e⟩
    exact ⟨_,rep j i h e.symm⟩
  obtain ⟨k,⟨hk,i,eq⟩,min⟩ : ∃ k, R k ∧ ∀ j, R j → k ≤ j :=
    ⟨Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
  have ke : 3 ≤ k := by
    have h1 : k ≠ 1 := by
      rintro rfl
      exact Finset.card_pair_eq_two_iff.mp (hs _ (edge i)) eq
    have h2 : k ≠ 2 := by rintro rfl;exact back i eq.symm
    omega
  obtain ⟨n,rfl⟩ : ∃ n, k = n+3 := ⟨k-3,by omega⟩
  let f (j : Fin (n+3)) := g (i+j.val)
  have sep (u v : Fin (n+3)) (h : u.val < v.val) (e : f u = f v) : False := by
    have hg := min _ (rep (i+u.val) (i+v.val) (by omega) e)
    omega
  refine ⟨n,f,?_,?_⟩
  · intro u v h
    apply Fin.ext
    exact le_antisymm (le_of_not_gt (fun g => sep _ _ g h.symm))
      (le_of_not_gt (fun g => sep _ _ g h))
  · intro j
    have stepj : (j+1).val = (j.val+1) % (n+3) := by
      rw [Fin.val_add]
      rfl
    dsimp only [f]
    rw [stepj]
    by_cases h : j.val+1 < n+3
    · rw [Nat.mod_eq_of_lt h,← Nat.add_assoc]
      exact edge _
    rw [show (j.val+1) % (n+3) = 0 by rw [show j.val+1 = n+3 by omega,Nat.mod_self]]
    have hh := edge (i+j.val)
    rw [Nat.add_assoc,show j.val+1 = n+3 by omega,← eq] at hh
    exact hh

set_option maxHeartbeats 600000 in

theorem Conjectures.Erdos.TuzaSeparatedCycleAnchors : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E D : Finset (Finset V)),
    let supp := fun F : Finset (Finset V) => F.biUnion (fun e => e)
    let deg := fun (F : Finset (Finset V)) (x : V) => (F.filter (fun e => x ∈ e)).card
    let high := fun F : Finset (Finset V) => (supp F).filter (fun x => 3 ≤ deg F x)
    let cert := fun (L M : Finset (Finset V)) (C : Finset V) =>
      M.Nonempty ∧ M ⊆ L ∧ C ⊆ supp L ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ L \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty)
    (∀ e ∈ E, e.card = 2) →
    D ⊆ E → D.Nonempty →
    (∀ x ∈ supp D, 2 ≤ deg D x) →
    (∀ e ∈ D, ¬ e ⊆ high E) →
    ∃ (M : Finset (Finset V)) (C : Finset V),
      cert E M C ∧ M ⊆ D ∧ C ⊆ supp D) := by
  classical
  intro V _ _ E D supp deg high cert hE hD hn hd he
  obtain ⟨n,f,fi,ed⟩ := tgCycle D (fun e h => hE e (hD h)) hn hd
  let H := Finset.univ.filter (fun i => f i ∈ high E)
  have hsep : ∀ i ∈ H, i+1 ∉ H := by
    intro i hi g
    apply he _ (ed i)
    exact Finset.insert_subset (Finset.mem_filter.mp hi).2
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp g).2)
  have nne : (1 : Fin (n+3)) ≠ 0 := by
    intro eq
    have h : (1:ℕ) = 0 := congrArg Fin.val eq
    contradiction
  have next (i : Fin (n+3)) : i+1 ≠ i := fun h => nne (add_left_cancel
    (h.trans (add_zero i).symm))
  have apart (i : Fin (n+3)) : i-1 ≠ i+1 := by
    intro h
    have g : (1:Fin (n+3)) + 1 = 0 := by
      apply add_left_cancel (a := i)
      rw [← add_assoc,← h,sub_add_cancel,add_zero]
    have g' := congrArg Fin.val g
    rw [Fin.val_add] at g'
    change (1+1) % (n+3) = 0 at g'
    rw [Nat.mod_eq_of_lt (by omega)] at g'
    omega
  obtain ⟨A,K,an,ag,ak,kh,ac⟩ : ∃ A K : Finset (Fin (n+3)),
      A.Nonempty ∧ (∀ i ∈ A, i+1 ∉ A) ∧ K.card ≤ A.card ∧ H ⊆ K ∧
      (∀ j, j ∈ A ∨ j ∈ K ∨ j+1 ∈ K) := by
    by_cases h : H.Nonempty
    · exact roiParity H h hsep
    obtain ⟨A,K,an,ag,ak,_,ac⟩ := roiParity (n := n) {0} (by simp) (by simp [nne])
    exact ⟨A,K,an,ag,ak,fun _ h' => (h ⟨_,h'⟩).elim,ac⟩
  let edge (i : Fin (n+3)) := ({f i,f (i+1)} : Finset V)
  let M := A.image edge
  let C := K.image f
  have sub : M ⊆ D := by
    intro e g
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp g
    exact ed i
  have csub : ∀ L, D ⊆ L → C ⊆ supp L := by
    intro L g x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨_,g (ed i),by simp⟩
  have dis : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (edge i) (edge j) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro x h g
    simp only [edge,Finset.mem_insert,Finset.mem_singleton] at h g
    rcases h with rfl|rfl <;> rcases g with g|g
    · exact ne (fi g)
    · exact ag j hj (fi g ▸ hi)
    · exact ag i hi ((fi g).symm ▸ hj)
    · exact ne (add_right_cancel (fi g))
  have cnt : M.card = A.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    by_contra ne
    have fm : f i ∈ edge i := by simp [edge]
    exact Finset.disjoint_left.mp (dis i hi j hj ne) fm (eq ▸ fm)
  refine ⟨M,C,⟨an.image edge,Finset.Subset.trans sub hD,csub E hD,
    Finset.card_image_le.trans (ak.trans cnt.ge),?_,?_⟩,sub,csub D (Finset.Subset.refl _)⟩
  · intro e h w g ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp g
    exact dis i hi j hj (fun eq => ne (congrArg edge eq))
  · intro e h g
    obtain ⟨he1,he2⟩ := Finset.mem_sdiff.mp h
    obtain ⟨x,gx⟩ := g
    obtain ⟨xe,xm⟩ := Finset.mem_inter.mp gx
    obtain ⟨z,hz,xz⟩ := Finset.mem_biUnion.mp xm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,rfl⟩ : ∃ j, f j = x := by
      simp only [edge,Finset.mem_insert,Finset.mem_singleton] at xz
      exact xz.elim (fun h => ⟨_,h.symm⟩) (fun h => ⟨_,h.symm⟩)
    by_cases gj : f j ∈ high E
    · exact ⟨f j,Finset.mem_inter.mpr ⟨xe,Finset.mem_image.mpr
        ⟨j,kh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gj⟩),rfl⟩⟩⟩
    have lo : deg E (f j) ≤ 2 := Nat.le_of_not_gt (fun h => gj (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨_,he1,xe⟩,h⟩))
    let Y := E.filter (fun e => f j ∈ e)
    have distinct : edge (j-1) ≠ edge j := by
      intro eq
      have v : f (j-1) ∈ edge j := eq ▸ (by simp [edge] : f (j-1) ∈ edge (j-1))
      simp only [edge,Finset.mem_insert,Finset.mem_singleton] at v
      rcases v with v|v
      · apply next j
        conv => lhs;arg 1;rw [← fi v]
        rw [sub_add_cancel]
      exact apart j (fi v)
    have s : ({edge (j-1),edge j} : Finset (Finset V)) ⊆ Y :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨hD (ed _),by simp [edge]⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hD (ed _),by simp [edge]⟩))
    have eq := Finset.eq_of_subset_of_card_le s (by rw [Finset.card_pair distinct];exact lo)
    have hmem : e ∈ ({edge (j-1),edge j} : Finset (Finset V)) :=
      eq.symm ▸ (show e ∈ Y from Finset.mem_filter.mpr ⟨he1,xe⟩)
    obtain ⟨u,rfl⟩ : ∃ u, edge u = e := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
      exact hmem.elim (fun h => ⟨_,h.symm⟩) (fun h => ⟨_,h.symm⟩)
    rcases ac u with U|U|U
    · exact (he2 (Finset.mem_image.mpr ⟨_,U,rfl⟩)).elim
    · exact ⟨f u,Finset.mem_inter.mpr ⟨by simp [edge],Finset.mem_image.mpr ⟨_,U,rfl⟩⟩⟩
    exact ⟨f (u+1),Finset.mem_inter.mpr ⟨by simp [edge],Finset.mem_image.mpr ⟨_,U,rfl⟩⟩⟩
