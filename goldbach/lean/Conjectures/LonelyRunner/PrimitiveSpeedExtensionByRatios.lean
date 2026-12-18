import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

theorem Conjectures.LonelyRunner.PrimitiveSpeedExtensionByRatios : (by
  classical
  exact
    let normSet : Finset ℕ → Finset ℕ := fun T => T.image (fun x => x / T.gcd id)
    let ok : Finset (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Prop := fun E a b c =>
      let g := Nat.gcd (Nat.gcd a b) c
      a+b = c ∨ (a/g,b/g,c/g) ∈ E
    let legal : Finset (ℕ × ℕ × ℕ) → ℕ → Finset ℕ → Prop := fun E k T =>
      T.card = k ∧ (∀ v ∈ T, 0 < v) ∧ T.gcd id = 1 ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → ok E a b c
    ∀ E : Finset (ℕ × ℕ × ℕ),
      (∀ e ∈ E, 0 < e.1 ∧ e.1 < e.2.1 ∧ e.2.1 < e.2.2 ∧
        Nat.gcd (Nat.gcd e.1 e.2.1) e.2.2 = 1 ∧ e.1 + e.2.1 ≠ e.2.2) →
      let seed : Finset (ℕ × ℕ × ℕ) → Finset ℕ → Prop := fun F S =>
        ∃ e ∈ F, S = {e.1,e.2.1,e.2.2}
      let ratio : ℕ → ℕ → ℕ → ℕ → Prop := fun x y r s =>
        x*r = (x+y)*s ∨ x*r = (y-x)*s ∨
        ∃ e ∈ E, ∃ u v w : ℕ, u < v ∧ ({u,v,w} : Finset ℕ) = {e.1,e.2.1,e.2.2} ∧
          v*x = u*y ∧ u*r = w*s
      ∀ k : ℕ, 3 ≤ k → ∀ T : Finset ℕ,
        (legal E (k+1) T ↔
          (∃ S : Finset ℕ, (if k = 3 then seed E S else legal E k S) ∧
            ∀ x ∈ S, ∀ y ∈ S, x < y →
              ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ratio x y r s ∧
                let B := S.image (fun v => s*v)
                let C := insert (x*r) B
                x*r ∉ B ∧ T = normSet C ∧
                ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c →
                  (a = x*r ∨ b = x*r ∨ c = x*r) → ok E a b c))) := by
  classical
  intro normSet ok legal E hE seed ratio k hk T
  have generic (a b : ℕ) : GCDMonoid.gcd a b = Nat.gcd a b := rfl
  let scale (s : ℕ) (R : Finset ℕ) := R.image (fun v => s*v)
  let good (V : Finset ℕ) :=
    ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a < b → b < c → ok E a b c
  have sc (s : ℕ) (hs : 0 < s) (V : Finset ℕ) : (scale s V).card = V.card :=
    Finset.card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left hs e)
  have sg (s : ℕ) (V : Finset ℕ) : (scale s V).gcd id = s * V.gcd id := by
    unfold scale
    rw [Finset.gcd_image]
    change (V.gcd fun x => s * id x) = _
    rw [Finset.gcd_mul_left]
    simp
  have so (s : ℕ) (hs : 0 < s) (x y z : ℕ) :
      ok E (s*x) (s*y) (s*z) ↔ ok E x y z := by
    simp only [ok,Nat.gcd_mul_left,← Nat.mul_add,Nat.mul_right_inj hs.ne',Nat.mul_div_mul_left _ _ hs]
  have sgood (s : ℕ) (hs : 0 < s) (V : Finset ℕ) : good (scale s V) ↔ good V := by
    constructor
    · intro h x hx y hy z hz l r
      exact (so s hs x y z).mp (h _ (Finset.mem_image_of_mem _ hx) _
        (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hz)
        (Nat.mul_lt_mul_of_pos_left l hs) (Nat.mul_lt_mul_of_pos_left r hs))
    · intro h x hx y hy z hz l r
      obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hz
      exact (so s hs x y z).mpr (h _ hx' _ hy' _ hz'
        (Nat.lt_of_mul_lt_mul_left l) (Nat.lt_of_mul_lt_mul_left r))
  have norm (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (hn : 0 < V.card) (hg : good V) :
      0 < V.gcd id ∧ scale (V.gcd id) (normSet V) = V ∧ legal E V.card (normSet V) := by
    let g := V.gcd id
    have dvd (v : ℕ) (hv : v ∈ V) : g ∣ v := Finset.gcd_dvd hv
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hn
    have h : 0 < g := Nat.pos_of_dvd_of_pos (dvd _ hv) (hp _ hv)
    have e : scale g (normSet V) = V := by
      ext x
      constructor
      · intro hx
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
        rwa [Nat.mul_div_cancel' (dvd _ hw)]
      · intro hx
        exact Finset.mem_image.mpr ⟨x/g,Finset.mem_image_of_mem _ hx,Nat.mul_div_cancel' (dvd x hx)⟩
    have gg := sg g (normSet V)
    rw [e] at gg
    refine ⟨h,e,(sc g h _).symm.trans (congrArg Finset.card e),?_,?_,(sgood g h _).mp (e.symm ▸ hg)⟩
    · intro x hx
      have mem : g*x ∈ scale g (normSet V) := Finset.mem_image_of_mem _ hx
      rw [e] at mem
      by_contra! h0
      rw [show x = 0 by omega,Nat.mul_zero] at mem
      exact (Nat.lt_irrefl _) (hp _ mem)
    · exact Nat.eq_of_mul_eq_mul_left h (gg.symm.trans (Nat.mul_one _).symm)
  have sn (s : ℕ) (hs : 0 < s) (V : Finset ℕ) (hg : V.gcd id = 1) :
      normSet (scale s V) = V := by
    unfold normSet
    rw [sg,hg,mul_one]
    unfold scale
    simp [Finset.image_image,Function.comp_def,Nat.mul_div_cancel_left _ hs]
  have ratioOk (V : Finset ℕ) (hg : good V) (x y z s : ℕ)
      (hs : 0 < s) (hxy : x < y) (hx : s*x ∈ V) (hy : s*y ∈ V) (hz : z ∈ V)
      (hnx : z ≠ s*x) (hny : z ≠ s*y) : ratio x y z (s*x) := by
    have l := Nat.mul_lt_mul_of_pos_left hxy hs
    have aux (g : ℕ) (hp : 0 < g) (dx : g ∣ s*x) (dy : g ∣ s*y) (dz : g ∣ z)
        (e : ℕ × ℕ × ℕ) (he : e ∈ E)
        (set : ({s*x/g,s*y/g,z/g} : Finset ℕ) = {e.1,e.2.1,e.2.2}) :
        ratio x y z (s*x) := by
      have ex := Nat.mul_div_cancel' dx
      have ey := Nat.mul_div_cancel' dy
      have ez := Nat.mul_div_cancel' dz
      refine Or.inr (Or.inr ⟨e,he,s*x/g,s*y/g,z/g,?_,set,?_,?_⟩)
      · have ht : g * (s*x/g) < g * (s*y/g) := by rw [ex,ey]; exact l
        exact Nat.lt_of_mul_lt_mul_left ht
      · apply Nat.eq_of_mul_eq_mul_left hp
        rw [← Nat.mul_assoc,← Nat.mul_assoc,ex,ey]
        ring
      · apply Nat.eq_of_mul_eq_mul_left hp
        rw [← Nat.mul_assoc,← Nat.mul_assoc,ex,ez]
        ring
    have tri (a b c : ℕ) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
        (ab : a < b) (bc : b < c) :
        a+b=c ∨ ∃ g : ℕ, 0 < g ∧ g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ (a/g,b/g,c/g) ∈ E := by
      rcases hg a ha b hb c hc ab bc with he|he
      · exact Or.inl he
      let g := Nat.gcd (Nat.gcd a b) c
      have hu : g ∣ Nat.gcd a b := Nat.gcd_dvd_left _ _
      have hv : g ∣ c := Nat.gcd_dvd_right _ _
      exact Or.inr ⟨g,Nat.pos_of_dvd_of_pos hv (by omega),hu.trans (Nat.gcd_dvd_left _ _),
        hu.trans (Nat.gcd_dvd_right _ _),hv,he⟩
    rcases lt_or_gt_of_ne hnx with x1|x1
    · rcases tri _ _ _ hz hx hy x1 l with he|⟨g,hp,dz,dx,dy,he⟩
      · refine Or.inr (Or.inl ?_)
        have e : z = s*(y-x) := by rw [Nat.mul_sub_left_distrib]; omega
        rw [e]
        ring
      · exact aux g hp dx dy dz _ he (by ext; simp; tauto)
    · rcases lt_or_gt_of_ne hny with y1|y1
      · rcases tri _ _ _ hx hz hy x1 y1 with he|⟨g,hp,dx,dz,dy,he⟩
        · refine Or.inr (Or.inl ?_)
          have e : z = s*(y-x) := by rw [Nat.mul_sub_left_distrib]; omega
          rw [e]
          ring
        · exact aux g hp dx dy dz _ he (by ext; simp; tauto)
      · rcases tri _ _ _ hx hy hz l y1 with he|⟨g,hp,dx,dy,dz,he⟩
        · exact Or.inl (by rw [← he]; ring)
        · exact aux g hp dx dy dz _ he rfl
  constructor
  · rintro ⟨hT,hp,hg,ht⟩
    have pick : ∃ z ∈ T, k = 3 → seed E (normSet (T.erase z)) := by
      by_cases h : k = 3
      · subst k
        let f : Fin 4 ↪o ℕ := T.orderEmbOfFin hT
        have mem (i : Fin 4) : f i ∈ T := Finset.orderEmbOfFin_mem T hT i
        have l : f 0 < f 1 := f.strictMono (by decide)
        have r : f 1 < f 2 := f.strictMono (by decide)
        have u : f 2 < f 3 := f.strictMono (by decide)
        have aux (z c : ℕ) (hz : z ∈ T) (hc : c ∈ T) (h1 : f 1 < c) (h2 : f 1 < z)
            (h3 : z ≠ c) (hne : f 0 + f 1 ≠ c) : seed E (normSet (T.erase z)) := by
          have es : T.erase z = {f 0,f 1,c} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              simp only [Finset.mem_insert,Finset.mem_singleton] at hx
              rcases hx with rfl|rfl|rfl
              · exact Finset.mem_erase.mpr ⟨by omega,mem _⟩
              · exact Finset.mem_erase.mpr ⟨by omega,mem _⟩
              · exact Finset.mem_erase.mpr ⟨by omega,hc⟩
            · rw [Finset.card_erase_of_mem hz,hT]
              simp [l.ne,h1.ne,(l.trans h1).ne]
          have hb := ht _ (mem 0) _ (mem 1) c hc l h1
          rcases hb with he|he
          · exact (hne he).elim
          · refine ⟨_,he,?_⟩
            rw [es]
            simp [normSet, generic, Nat.gcd_assoc]
        by_cases h2 : f 0 + f 1 = f 2
        · exact ⟨f 2,mem _,fun _ => aux _ _ (mem 2) (mem 3) (r.trans u) r u.ne (by omega)⟩
        · exact ⟨f 3,mem _,fun _ => aux _ _ (mem 3) (mem 2) r (r.trans u) u.ne' h2⟩
      · obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
        exact ⟨z,hz,fun e => (h e).elim⟩
    obtain ⟨z,hz,hseed⟩ := pick
    let R := T.erase z
    let g := R.gcd id
    let S := normSet R
    have cr : R.card = k := by unfold R; rw [Finset.card_erase_of_mem hz,hT]; omega
    have sub : R ⊆ T := Finset.erase_subset _ _
    have rg : good R := fun _ a _ b _ c => ht _ (sub a) _ (sub b) _ (sub c)
    obtain ⟨gp,sg',sl⟩ := norm R (fun v hv => hp _ (sub hv)) (by omega) rg
    rw [cr] at sl
    refine ⟨S,?_,?_⟩
    · split
      · exact hseed (by assumption)
      · exact sl
    intro x hx y hy hxy
    have x0 := sl.2.1 _ hx
    have a : g*x ∈ R := sg' ▸ (show g*x ∈ scale g S from Finset.mem_image_of_mem _ hx)
    have b : g*y ∈ R := sg' ▸ (show g*y ∈ scale g S from Finset.mem_image_of_mem _ hy)
    have ro := ratioOk T ht x y z g gp hxy (sub a) (sub b) hz
      (Finset.mem_erase.mp a).1.symm (Finset.mem_erase.mp b).1.symm
    have scaleB : scale (g*x) S = scale x R := by
      apply Finset.ext
      intro w
      have e : scale x R = scale x (scale g S) := congrArg (scale x) sg'.symm
      rw [e]
      simp only [scale,Finset.image_image]
      simp only [Finset.mem_image,Function.comp_apply]
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u,hu,by ring⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u,hu,by ring⟩
    have eqC : insert (x*z) (scale (g*x) S) = scale x T := by
      rw [scaleB]
      change insert (x*z) ((T.erase z).image _) = _
      rw [← Finset.image_insert,Finset.insert_erase hz]
    refine ⟨z,g*x,hp _ hz,Nat.mul_pos gp x0,ro,?_,?_,?_⟩
    · change x*z ∉ scale (g*x) S
      rw [scaleB]
      intro h
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
      exact (Finset.mem_erase.mp hv).1 (Nat.eq_of_mul_eq_mul_left x0 he)
    · exact ((congrArg normSet eqC).trans (sn x x0 T hg)).symm
    · have hc : good (insert (x*z) (scale (g*x) S)) := by rw [eqC]; exact (sgood _ x0 _).mpr ht
      exact fun a ha b hb c hc' l r _ => hc a ha b hb c hc' l r
  · rintro ⟨S,hS,H⟩
    have ls : legal E k S := by
      split at hS
      next h =>
        subst k
        obtain ⟨e,he,rfl⟩ := hS
        obtain ⟨hp,l,r,hg,_⟩ := hE e he
        refine ⟨by simp [l.ne,r.ne,(l.trans r).ne],?_,?_,?_⟩
        · intro x hx
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx
          omega
        · simpa [generic, Nat.gcd_assoc] using hg
        · intro a ha b hb c hc l' r'
          simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
          rw [show a = e.1 by omega,show b = e.2.1 by omega,show c = e.2.2 by omega]
          exact Or.inr (by simp [hg,he])
      next => exact hS
    let f := S.orderEmbOfFin ls.1
    let x : Fin k := ⟨0, by omega⟩
    let y : Fin k := ⟨1, by omega⟩
    have mx : f x ∈ S := Finset.orderEmbOfFin_mem _ _ _
    have my : f y ∈ S := Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨r,s,hr,hs,_,hn,he,ho⟩ := H _ mx _ my (f.strictMono (show x < y by exact Nat.zero_lt_one))
    let B := scale s S
    let C := insert (f x * r) B
    have cb : C.card = k+1 := by
      unfold C B
      rw [Finset.card_insert_of_notMem hn,sc _ hs,ls.1]
    have cp (v : ℕ) (hv : v ∈ C) : 0 < v := by
      rcases Finset.mem_insert.mp hv with eq|hm
      · rw [eq]
        exact Nat.mul_pos (ls.2.1 _ mx) hr
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
        exact Nat.mul_pos hs (ls.2.1 _ hu)
    have cg : good C := by
      intro a ha b hb c hc l r'
      by_cases h : a = f x * r ∨ b = f x * r ∨ c = f x * r
      · exact ho _ ha _ hb _ hc l r' h
      push Not at h
      exact (sgood _ hs _).mpr ls.2.2.2 _ ((Finset.mem_insert.mp ha).resolve_left h.1)
        _ ((Finset.mem_insert.mp hb).resolve_left h.2.1)
        _ ((Finset.mem_insert.mp hc).resolve_left h.2.2) l r'
    have res := (norm C cp (by omega) cg).2.2
    rw [cb] at res
    rw [he]
    exact res
