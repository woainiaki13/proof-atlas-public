import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

theorem Conjectures.Erdos.E1191ThreeWindowLagMoment : (by
  classical
  exact ∀ (A B P Q R : Finset ℕ),
    let pairs := fun (S : Finset ℕ) => (S.product S).filter (fun z => z.1 < z.2)
    let lag := fun (z : ℕ × ℕ) => z.2 - z.1
    let old := (pairs B).image lag
    let eligible := fun (X Y : Finset ℕ) => ((X.product Y).image lag) \ old
    let n := fun (X : Finset ℕ) => (A ∩ X).card
    B ⊆ A → Set.InjOn lag (pairs A : Set (ℕ × ℕ)) →
    Disjoint P B → Disjoint Q B → Disjoint R B →
    (∀ p ∈ P, ∀ q ∈ Q, p < q) → (∀ q ∈ Q, ∀ r ∈ R, q < r) →
    (∀ p ∈ P, ∀ r ∈ R, p < r) →
    ∃ L M N : Finset ℕ,
      L ⊆ eligible P Q ∧ M ⊆ eligible Q R ∧ N ⊆ eligible P R ∧
      L.card = n P * n Q ∧ M.card = n Q * n R ∧ N.card = n P * n R ∧
      Disjoint L M ∧ Disjoint L N ∧ Disjoint M N ∧
      n R * L.sum id + n P * M.sum id = n Q * N.sum id) := by
  classical
  intro A B P Q R pairs lag old eligible n hB H hP hQ _ hPQ hQR hPR
  let V (X Y : Finset ℕ) := (A ∩ X).product (A ∩ Y)
  let D (X Y : Finset ℕ) := (V X Y).image lag
  let w (X : Finset ℕ) := (A ∩ X).sum id
  have mem {X Y : Finset ℕ} (h : ∀ p ∈ X, ∀ q ∈ Y, p < q)
      {z : ℕ × ℕ} (hz : z ∈ V X Y) : z ∈ pairs A := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    obtain ⟨a,x⟩ := Finset.mem_inter.mp hx
    obtain ⟨b,y⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a,b⟩, h _ x _ y⟩
  have info {X Y : Finset ℕ} (hd : Disjoint X B) (h : ∀ p ∈ X, ∀ q ∈ Y, p < q) :
      D X Y ⊆ eligible X Y ∧ (D X Y).card = n X * n Y ∧
        (D X Y).sum id + n Y * w X = n X * w Y := by
    have hinj : Set.InjOn lag (V X Y : Set (ℕ × ℕ)) :=
      fun _ a _ b => H (mem h a) (mem h b)
    refine ⟨?_, (Finset.card_image_of_injOn hinj).trans (Finset.card_product _ _), ?_⟩
    · intro d hm
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
      have hzx := (Finset.mem_inter.mp hx).2
      have hzy := (Finset.mem_inter.mp hy).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨z, Finset.mem_product.mpr ⟨hzx,hzy⟩, rfl⟩, ?_⟩
      intro ho
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp ho
      obtain ⟨hb,hlt⟩ := Finset.mem_filter.mp hv
      obtain ⟨a,b⟩ := Finset.mem_product.mp hb
      have ha : v ∈ pairs A :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB a, hB b⟩, hlt⟩
      have eq := H ha (mem h hz) he
      subst v
      exact Finset.disjoint_left.mp hd hzx a
    · have H1 : (V X Y).sum Prod.fst = n Y * w X := by
        simp [V,n,w,Finset.sum_product,Finset.mul_sum]
      have H2 : (V X Y).sum Prod.snd = n X * w Y := by
        simp [V,n,w,Finset.sum_product]
      rw [← H1, ← H2, Finset.sum_image hinj, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z hz =>
        Nat.sub_add_cancel ((Finset.mem_filter.mp (mem h hz)).2.le)
  obtain ⟨l,lc,ls⟩ := info hP hPQ
  obtain ⟨m,mc,ms⟩ := info hQ hQR
  obtain ⟨r,rc,rs⟩ := info hP hPR
  have dj {X Y U V' : Finset ℕ} (h : ∀ p ∈ X, ∀ q ∈ Y, p < q)
      (k : ∀ p ∈ U, ∀ q ∈ V', p < q) (hd : ∀ z, z ∈ V X Y → z ∈ V U V' → False) :
      Disjoint (D X Y) (D U V') := by
    apply Finset.disjoint_left.mpr
    intro d a b
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp b
    exact hd z hz ((H (mem k hv) (mem h hz) he) ▸ hv)
  refine ⟨_,_,_,l,m,r,lc,mc,rc,dj hPQ hQR ?_,dj hPQ hPR ?_,dj hQR hPR ?_,?_⟩
  · intro z a b
    exact lt_irrefl _ (hPQ _ (Finset.mem_inter.mp (Finset.mem_product.mp a).1).2
      _ (Finset.mem_inter.mp (Finset.mem_product.mp b).1).2)
  · intro z a b
    exact lt_irrefl _ (hQR _ (Finset.mem_inter.mp (Finset.mem_product.mp a).2).2
      _ (Finset.mem_inter.mp (Finset.mem_product.mp b).2).2)
  · intro z a b
    exact lt_irrefl _ (hPQ _ (Finset.mem_inter.mp (Finset.mem_product.mp b).1).2
      _ (Finset.mem_inter.mp (Finset.mem_product.mp a).1).2)
  · have e1 := congrArg (fun z => n R * z) ls
    have e2 := congrArg (fun z => n P * z) ms
    have e3 := congrArg (fun z => n Q * z) rs
    ring_nf at e1 e2 e3 ⊢
    omega
