import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.Erdos.E1191BinaryLagResidueUpperTable : (by
  classical
  exact ∀ (Γ : Type) [Fintype Γ] [AddCommGroup Γ]
    (H : ℕ) (D : Finset ℕ) (weight : ℕ → ℕ) (tag : ℕ → Γ),
    let eligible := fun (j : ℕ) (r : Γ) (S : Finset ℕ) =>
      S ⊆ D ∧ (∀ d ∈ S, d ≤ j) ∧ S.sum tag = r
    let maxPresent := fun (a b : Option ℕ) =>
      match a, b with
      | some x, some y => some (max x y)
      | none, y => y
      | x, none => x
    D ⊆ Finset.Icc 1 H →
    ∃ upper : ℕ → Γ → Option ℕ,
      (∀ r : Γ, upper 0 r = if r = 0 then some 0 else none) ∧
      (∀ (j : ℕ) (r : Γ), j < H →
        upper (j + 1) r =
          maxPresent (upper j r)
            (if j + 1 ∈ D then
              (upper j (r - tag (j + 1))).map (fun c => c + weight (j + 1))
            else none)) ∧
      (∀ (j : ℕ) (r : Γ), j ≤ H →
        (upper j r = none ↔ ¬ (∃ S : Finset ℕ, eligible j r S))) ∧
      (∀ (j : ℕ) (r : Γ) (c : ℕ), j ≤ H → upper j r = some c →
        (∀ S : Finset ℕ, eligible j r S → S.sum weight ≤ c) ∧
          ∃ S : Finset ℕ, eligible j r S ∧ S.sum weight = c)) := by
  classical
  intro Γ _ _ H D weight tag eligible maxPresent hD
  let upper : ℕ → Γ → Option ℕ :=
    Nat.rec (motive := fun _ => Γ → Option ℕ)
      (fun r => if r = 0 then some 0 else none)
      (fun j u r => maxPresent (u r)
        (if j + 1 ∈ D then (u (r - tag (j + 1))).map (fun c => c + weight (j + 1))
        else none))
  let fits (a : Option ℕ) (k : ℕ) := ∃ c, a = some c ∧ k ≤ c
  have join (a b : Option ℕ) (k : ℕ) : fits (maxPresent a b) k ↔ fits a k ∨ fits b k := by
    cases a <;> cases b <;> simp [maxPresent, fits, le_max_iff]
  have spec (j : ℕ) (r : Γ) (k : ℕ) :
      fits (upper j r) k ↔ ∃ S, eligible j r S ∧ k ≤ S.sum weight := by
    induction j generalizing r k with
    | zero =>
      have emp (S : Finset ℕ) (hs : eligible 0 r S) : S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro d hd
        have h1 := (Finset.mem_Icc.mp (hD (hs.1 hd))).1
        have := hs.2.1 d hd
        omega
      constructor
      · intro h
        refine ⟨∅, ?_⟩
        by_cases hr : r = 0 <;> simp [upper, fits, eligible, hr] at h ⊢
        exact h
      · rintro ⟨S, hs, hk⟩
        have e := emp S hs
        subst S
        have er : r = 0 := hs.2.2.symm.trans (Finset.sum_empty)
        simpa [upper, fits, er] using hk
    | succ j ih =>
      change fits (maxPresent (upper j r) (if j + 1 ∈ D then
          (upper j (r - tag (j + 1))).map (fun c => c + weight (j + 1)) else none)) k ↔ _
      rw [join, ih]
      constructor
      · rintro (⟨S,hs,hk⟩ | hb)
        · exact ⟨S,⟨hs.1,fun d hd => (hs.2.1 d hd).trans (Nat.le_succ _),hs.2.2⟩,hk⟩
        · split at hb
          next hd =>
            rcases hb with ⟨c,hc,hk⟩
            obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
            obtain ⟨S, hs, hu'⟩ := (ih _ u).mp ⟨u, hu, le_rfl⟩
            have ha : j + 1 ∉ S := fun he => (Nat.not_succ_le_self j) (hs.2.1 _ he)
            refine ⟨insert (j+1) S, ⟨Finset.insert_subset_iff.mpr ⟨hd,hs.1⟩, ?_, ?_⟩, ?_⟩
            · intro d h
              rcases Finset.mem_insert.mp h with rfl|h
              · exact le_rfl
              · exact (hs.2.1 d h).trans (Nat.le_succ _)
            · rw [Finset.sum_insert ha, hs.2.2, add_comm, sub_add_cancel]
            · rw [Finset.sum_insert ha, add_comm]
              exact hk.trans (Nat.add_le_add_right hu' _)
          next => simp [fits] at hb
      · rintro ⟨S,hs,hk⟩
        by_cases h : j+1 ∈ S
        · right
          rw [if_pos (hs.1 h)]
          have he : eligible j (r - tag (j+1)) (S.erase (j+1)) := by
            refine ⟨(Finset.erase_subset _ _).trans hs.1, ?_, ?_⟩
            · intro d hd
              obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hd
              have := hs.2.1 d hmem
              omega
            · exact eq_sub_iff_add_eq.mpr ((Finset.sum_erase_add _ _ h).trans hs.2.2)
          obtain ⟨c,hc,hge⟩ := (ih _ _).mpr ⟨_,he,le_rfl⟩
          refine ⟨c + weight (j+1), by rw [hc]; rfl, ?_⟩
          rw [← Finset.sum_erase_add S weight h] at hk
          exact hk.trans (Nat.add_le_add_right hge _)
        · left
          refine ⟨S,⟨hs.1, ?_,hs.2.2⟩,hk⟩
          intro d hd
          have := hs.2.1 d hd
          have hne : d ≠ j+1 := fun he => h (he ▸ hd)
          omega
  refine ⟨upper, fun _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro j r _
    constructor
    · rintro he ⟨S,hs⟩
      have := (spec j r 0).mpr ⟨S,hs,Nat.zero_le _⟩
      simp [fits,he] at this
    · intro hn
      cases he : upper j r with
      | none => rfl
      | some c =>
        obtain ⟨S,hs,_⟩ := (spec j r c).mp ⟨_,he,le_rfl⟩
        exact (hn ⟨S,hs⟩).elim
  · intro j r c _ hc
    have top (S : Finset ℕ) (hs : eligible j r S) : S.sum weight ≤ c := by
      have := (spec j r (S.sum weight)).mpr ⟨S,hs,le_rfl⟩
      simpa [fits,hc] using this
    obtain ⟨S,hs,hk⟩ := (spec j r c).mp ⟨_,hc,le_rfl⟩
    exact ⟨top,S,hs,le_antisymm (top S hs) hk⟩
