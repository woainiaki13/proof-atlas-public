import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

theorem Conjectures.Erdos.E1191JointResiduePrefixObstruction : (by
  classical
  exact ∀ (Γ : Type) [Fintype Γ] [AddCommGroup Γ]
    (U X H K : ℕ) (B : Finset ℕ) (quota weight : ℕ → ℕ) (tag : ℕ → Γ)
    (lower : ℕ → Finset ℕ → ℕ → Γ → Option ℕ)
    (upper : ℕ → Γ → Option ℕ),
    let pairs := fun (S : Finset ℕ) =>
      (S.product S).filter (fun z => z.1 < z.2)
    let lag := fun (z : ℕ × ℕ) => z.2 - z.1
    let old := (pairs B).image lag
    let available := (Finset.Icc 1 H).filter (fun d => d ∉ old)
    let recent := fun (t : ℕ) (S : Finset ℕ) => S.filter (fun a => t < a + H)
    U ≤ X →
    B ⊆ Finset.Icc 1 U →
    (∀ t : ℕ, U ≤ t → t ≤ X → quota t ≤ K) →
    (∃ t : ℕ, U ≤ t ∧ t ≤ X ∧ quota t = K) →
    (quota U = 0 → lower U (recent U B) 0 0 = some 0) →
    (∀ (t k : ℕ) (R : Finset ℕ) (r : Γ) (c : ℕ),
      U ≤ t → t < X → quota (t + 1) ≤ k → lower t R k r = some c →
      ∃ c' : ℕ, lower (t + 1) (recent (t + 1) R) k r = some c' ∧ c' ≤ c) →
    (∀ (t k : ℕ) (R : Finset ℕ) (r : Γ) (c : ℕ),
      U ≤ t → t < X → k < K → quota (t + 1) ≤ k + 1 →
      (∀ b ∈ B, t + 1 - b ∉ old) →
      (∀ a ∈ R, t + 1 - a ∈ available) →
      lower t R k r = some c →
      ∃ c' : ℕ,
        lower (t + 1) (recent (t + 1) (insert (t + 1) R)) (k + 1)
            (r + R.sum (fun a => tag (t + 1 - a))) = some c' ∧
          c' ≤ c + R.sum (fun a => weight (t + 1 - a))) →
    upper 0 0 = some 0 →
    (∀ (j : ℕ) (r : Γ) (c : ℕ), j < H → upper j r = some c →
      ∃ c' : ℕ, upper (j + 1) r = some c' ∧ c ≤ c') →
    (∀ (j : ℕ) (r : Γ) (c : ℕ), j < H → j + 1 ∈ available →
      upper j r = some c →
      ∃ c' : ℕ, upper (j + 1) (r + tag (j + 1)) = some c' ∧ c + weight (j + 1) ≤ c') →
    (∀ (R : Finset ℕ) (r : Γ) (a b : ℕ),
      lower X R K r = some a → upper H r = some b → b < a) →
    ¬ (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 X ∧
      A.filter (fun a => a ≤ U) = B ∧ Set.InjOn lag (pairs A : Set (ℕ × ℕ)) ∧
      ∀ t : ℕ, U ≤ t → t ≤ X → quota t ≤
        (A.filter (fun a => U < a ∧ a ≤ t)).card)) := by
  classical
  intro Γ _ _ U X H K B quota weight tag lower upper pairs lag old available recent
    hUX hB hq hhit h0 hskip hadd i0 iskip iadd hgap hex
  obtain ⟨A,_,hbase,hsid,hquota⟩ := hex
  have sub : B ⊆ A := by rw [← hbase]; exact Finset.filter_subset _ _
  have fresh (y : ℕ) (hy : y ∈ A) (hyu : U < y) (x : ℕ) (hx : x ∈ A)
      (hxy : x < y) : y - x ∉ old := by
    intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    obtain ⟨hz,hlt⟩ := Finset.mem_filter.mp hz
    obtain ⟨a,b⟩ := Finset.mem_product.mp hz
    have ha : z ∈ pairs A :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨sub a,sub b⟩,hlt⟩
    have hb : (x,y) ∈ pairs A :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩
    have eq := hsid ha hb he
    subst z
    exact (not_lt.mpr (Finset.mem_Icc.mp (hB b)).2) hyu
  have high (j : ℕ) (hj : j ≤ H) (S : Finset ℕ) (hS : S ⊆ available)
      (hs : ∀ d ∈ S, d ≤ j) :
      ∃ b, upper j (S.sum tag) = some b ∧ S.sum weight ≤ b := by
    induction j generalizing S with
    | zero =>
      have e : S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro d hd
        have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS hd)).1).1
        have hi := hs _ hd
        omega
      subst S
      exact ⟨0,by simpa using i0, by simp⟩
    | succ j ih =>
      by_cases h : j+1 ∈ S
      · have hle (d : ℕ) (hd : d ∈ S.erase (j+1)) : d ≤ j := by
          obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hd
          have := hs _ hm
          omega
        obtain ⟨c,hc,he⟩ := ih (by omega) _ ((Finset.erase_subset _ _).trans hS) hle
        obtain ⟨b,hb,hbe⟩ := iadd _ _ _ hj (hS h) hc
        rw [Finset.sum_erase_add _ _ h] at hb
        refine ⟨b,hb,?_⟩
        rw [← Finset.sum_erase_add S weight h]
        exact (Nat.add_le_add_right he _).trans hbe
      · have hle (d : ℕ) (hd : d ∈ S) : d ≤ j := by
          have ne : d ≠ j+1 := fun e => h (e ▸ hd)
          have := hs _ hd
          omega
        obtain ⟨c,hc,he⟩ := ih (by omega) S hS hle
        obtain ⟨b,hb,hbe⟩ := iskip _ _ _ hj hc
        exact ⟨b,hb,he.trans hbe⟩
  let C (t : ℕ) := A.filter (fun a => U < a ∧ a ≤ t)
  have low (t : ℕ) (ht : U ≤ t) (htX : t ≤ X) :
      ∃ (R S : Finset ℕ) (a : ℕ),
        (∀ x ∈ R, x ∈ A ∧ x ≤ t ∧ t < x + H) ∧
        S ⊆ available ∧
        (∀ d ∈ S, ∃ z ∈ pairs A, lag z = d ∧ z.2 ≤ t) ∧
        lower t R (min K (C t).card) (S.sum tag) = some a ∧ a ≤ S.sum weight := by
    induction t, ht using Nat.le_induction with
    | base =>
      have e : C U = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        exact (Finset.mem_filter.mp hx).2.2.not_gt (Finset.mem_filter.mp hx).2.1
      have hu : quota U ≤ (C U).card := hquota U le_rfl hUX
      rw [e,Finset.card_empty] at hu
      refine ⟨recent U B, ∅, 0, ?_, Finset.empty_subset _, by simp, ?_, by simp⟩
      · intro x hx
        obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
        exact ⟨sub a,(Finset.mem_Icc.mp (hB a)).2,b⟩
      · simpa [e] using h0 (Nat.eq_zero_of_le_zero hu)
    | succ t ht ih =>
      obtain ⟨R,S,a,hr,hS,hs,ha,hwa⟩ := ih (by omega)
      have hq' : quota (t+1) ≤ (C (t+1)).card := hquota _ (by omega) htX
      have hqk := hq (t+1) (by omega) htX
      by_cases grow : (C t).card < K ∧ t+1 ∈ A
      · obtain ⟨hg,hy⟩ := grow
        have e : C (t+1) = insert (t+1) (C t) := by
          ext x
          simp only [C,Finset.mem_filter,Finset.mem_insert]
          constructor
          · rintro ⟨hx, hu, hl⟩
            by_cases h : x = t+1
            · exact Or.inl h
            · exact Or.inr ⟨hx,hu,by omega⟩
          · rintro (rfl|⟨hx,hu,hl⟩)
            · exact ⟨hy,by omega,le_rfl⟩
            · exact ⟨hx,hu,by omega⟩
        have no : t+1 ∉ C t :=
          fun h => (Nat.not_succ_le_self _) (Finset.mem_filter.mp h).2.2
        rw [e,Finset.card_insert_of_notMem no] at hq' ⊢
        rw [min_eq_right hg.le] at ha
        rw [min_eq_right hg]
        have hv (x : ℕ) (hx : x ∈ R) : t+1-x ∈ available := by
          obtain ⟨hxa,hxt,hxh⟩ := hr x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
            fresh _ hy (by omega) _ hxa (by omega)⟩
        obtain ⟨b,hb,hwb⟩ := hadd t _ R _ _ ht htX hg hq'
          (fun x hx => fresh _ hy (by omega) _ (sub hx)
            (by have := (Finset.mem_Icc.mp (hB hx)).2; omega)) hv ha
        let d (x : ℕ) := t+1-x
        have hin : Set.InjOn d (R : Set ℕ) := by
          intro x hx y hy e
          have xt := (hr _ hx).2.1
          have yt := (hr _ hy).2.1
          dsimp [d] at e
          omega
        have pair (x : ℕ) (hx : x ∈ R) : (x,t+1) ∈ pairs A :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hr _ hx).1,hy⟩,
            Nat.lt_succ_of_le (hr _ hx).2.1⟩
        have sep : Disjoint S (R.image d) := by
          apply Finset.disjoint_left.mpr
          intro l hl hi
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨z,hz,he,hzt⟩ := hs _ hl
          have eq := hsid hz (pair _ hx) he
          subst z
          exact Nat.not_succ_le_self _ hzt
        refine ⟨recent (t+1) (insert (t+1) R), S ∪ R.image d, b, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨ha,hh⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_insert.mp ha with rfl|hm
          · exact ⟨hy,le_rfl,hh⟩
          · exact ⟨(hr _ hm).1,(hr _ hm).2.1.trans (Nat.le_succ _),hh⟩
        · intro l hl
          rcases Finset.mem_union.mp hl with hm|hm
          · exact hS hm
          · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
            exact hv _ hx
        · intro l hl
          rcases Finset.mem_union.mp hl with hm|hm
          · obtain ⟨z,hz,he,hzt⟩ := hs _ hm
            exact ⟨z,hz,he,hzt.trans (Nat.le_succ _)⟩
          · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
            exact ⟨_,pair _ hx,rfl,le_rfl⟩
        · rw [Finset.sum_union sep,Finset.sum_image hin]
          exact hb
        · rw [Finset.sum_union sep,Finset.sum_image hin]
          exact hwb.trans (Nat.add_le_add_right hwa _)
      · have eq : min K (C (t+1)).card = min K (C t).card := by
          by_cases h : (C t).card < K
          · have no : t+1 ∉ A := fun hw => grow ⟨h,hw⟩
            have e : C (t+1) = C t := by
              ext x
              simp only [C,Finset.mem_filter]
              have : x ∈ A → x ≠ t+1 := fun hx he => no (he ▸ hx)
              constructor
              · rintro ⟨hx,hu,ht'⟩
                exact ⟨hx,hu,by have := this hx; omega⟩
              · rintro ⟨hx,hu,ht'⟩
                exact ⟨hx,hu,by omega⟩
            rw [e]
          · have bt : C t ⊆ C (t+1) := by
              intro x hx
              obtain ⟨hx,hu,ht'⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hx,hu,by omega⟩
            have := Finset.card_le_card bt
            omega
        obtain ⟨b,hb,hwb⟩ := hskip t _ R _ _ ht htX
          (eq ▸ (le_min hqk hq')) ha
        rw [eq]
        refine ⟨recent (t+1) R,S,b,?_,hS,?_,hb,hwb.trans hwa⟩
        · intro x hx
          obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hx
          exact ⟨(hr _ hm).1,(hr _ hm).2.1.trans (Nat.le_succ _),hh⟩
        · intro l hl
          obtain ⟨z,hz,he,hzt⟩ := hs _ hl
          exact ⟨z,hz,he,hzt.trans (Nat.le_succ _)⟩
  obtain ⟨t,ht,hx,hk⟩ := hhit
  have le : C t ⊆ C X := by
    intro x ha
    obtain ⟨hm,hu,hl⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hm,hu,hl.trans hx⟩
  have hK : K ≤ (C X).card := hk ▸ (hquota t ht hx).trans (Finset.card_le_card le)
  obtain ⟨R,S,a,_,hs,_,ha,hwa⟩ := low X hUX le_rfl
  rw [min_eq_left hK] at ha
  obtain ⟨b,hb,hwb⟩ := high H le_rfl S hs
    (fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hs hd)).1).2)
  exact (hwa.trans hwb).not_gt (hgap R _ _ _ ha hb)
