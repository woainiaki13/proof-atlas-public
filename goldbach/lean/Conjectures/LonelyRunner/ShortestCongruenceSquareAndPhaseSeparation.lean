import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

private theorem shortDvd (c : ℕ) (hc : 0 < c) (k : ℤ) (hk : -(c:ℤ) < k)
    (hk' : k < 2*c) (hd : (c:ℤ) ∣ k) : k = 0 ∨ k = c := by
  obtain ⟨n,rfl⟩ := hd
  have hc' : (0:ℤ) < c := by exact_mod_cast hc
  have h : 0 ≤ n := by
    by_contra! h
    have e := mul_le_mul_of_nonneg_left (show n ≤ -1 by omega) hc'.le
    linarith
  have h' : n < 2 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h hc'.le]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp


theorem Conjectures.LonelyRunner.ShortestCongruenceSquareAndPhaseSeparation : (by
  classical
  exact
    let hit : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c h =>
      ∃ j ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (c : ℤ) ∣ (h : ℤ)*a + j*b ∨ (c : ℤ) ∣ (h : ℤ)*b + j*a
    let rad : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      (((Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c)).min).untopD 0
    let prim : ℕ → ℕ → ℕ → Prop := fun a b c =>
      0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1
    ∀ a b c : ℕ, prim a b c → a+b ≠ c →
      let A := rad a b c
      let phase : ℕ → ℕ → ℝ → ℝ := fun v j x =>
        Int.fract ((v : ℝ)*(x+j)/c + 1/20) - 1/20
      2 ≤ A ∧ A*A ≤ c ∧ hit a b c A ∧
      (∀ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) → (c : ℤ) ∣ r*a+s*b →
        A ≤ max r.natAbs s.natAbs) ∧
      ∀ (x : ℝ) (i j : ℕ), i < c → j < c → i ≠ j →
        ∃ r s : ℤ, (r : ℝ) = c*(phase b i x - phase b j x) ∧
          (s : ℝ) = c*(phase a j x - phase a i x) ∧
          (c : ℤ) ∣ r*a+s*b ∧ A ≤ max r.natAbs s.natAbs) := by
  classical
  intro hit rad prim a b c h hne A phase
  obtain ⟨ha,hab,hbc,hg⟩ := h
  have hc : 0 < c := by omega
  have one : ¬ hit a b c 1 := by
    rintro ⟨j,hj,he⟩
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
    rcases (show j = -1 ∨ j = 0 ∨ j = 1 by omega) with rfl|rfl|rfl <;>
      rcases he with d|d <;> simp only [Nat.cast_one, neg_mul, one_mul, zero_mul, add_zero] at d <;>
      have he := shortDvd c hc _ (by omega) (by omega) d <;> omega
  have ofrel (r s : ℤ) (nz : r ≠ 0 ∨ s ≠ 0) (hd : (c:ℤ) ∣ r*a+s*b) :
      2 ≤ max r.natAbs s.natAbs ∧ hit a b c (max r.natAbs s.natAbs) := by
    let k := max r.natAbs s.natAbs
    have neg : (c:ℤ) ∣ (-r)*a+(-s)*b := by
      rw [neg_mul,neg_mul,← neg_add]
      exact dvd_neg.mpr hd
    have hk : hit a b c k := by
      have e : r = k ∨ -r = k ∨ s = k ∨ -s = k := by unfold k; omega
      rcases e with e|e|e|e
      · rw [e] at hd
        exact ⟨s,Finset.mem_Icc.mpr (by unfold k; omega),Or.inl hd⟩
      · rw [e] at neg
        exact ⟨-s,Finset.mem_Icc.mpr (by unfold k; omega),Or.inl neg⟩
      · rw [e,add_comm] at hd
        exact ⟨r,Finset.mem_Icc.mpr (by unfold k; omega),Or.inr hd⟩
      · rw [e,add_comm] at neg
        exact ⟨-r,Finset.mem_Icc.mpr (by unfold k; omega),Or.inr neg⟩
    refine ⟨?_,hk⟩
    have h1 : k ≠ 1 := fun e => one (e ▸ hk)
    unfold k at h1
    omega
  let T := (Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c)
  have ne : T.Nonempty := by
    have : NeZero c := ⟨hc.ne'⟩
    let t := Nat.sqrt c
    let f := fun z : Fin (t+1) × Fin (t+1) =>
      (z.1.val : ZMod c) * a + (z.2.val : ZMod c) * b
    have card : Fintype.card (ZMod c) < Fintype.card (Fin (t+1) × Fin (t+1)) := by
      rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
      exact Nat.sqrt_lt.mp (Nat.lt_succ_self t)
    obtain ⟨x,y,xy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
    let r := (x.1.val : ℤ) - y.1.val
    let s := (x.2.val : ℤ) - y.2.val
    have hn : r ≠ 0 ∨ s ≠ 0 := by
      by_contra! h
      dsimp [r,s] at h
      exact xy (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    have hd : (c:ℤ) ∣ r*a+s*b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      dsimp [r,s]
      push_cast
      dsimp [f] at he
      rw [sub_mul,sub_mul,sub_add_sub_comm,he,sub_self]
    obtain ⟨h1,h2⟩ := ofrel r s hn hd
    have ht : max r.natAbs s.natAbs ≤ t := by dsimp [r,s]; omega
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,ht⟩,h2⟩⟩
  have eA : A = T.min' ne := by
    change T.min.untopD 0 = _
    rw [← Finset.coe_min' ne]
    rfl
  have hA : A ∈ T := eA.symm ▸ Finset.min'_mem T ne
  obtain ⟨hA,hA'⟩ := Finset.mem_filter.mp hA
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hA
  have least (r s : ℤ) (hn : r ≠ 0 ∨ s ≠ 0) (hd : (c:ℤ) ∣ r*a+s*b) :
      A ≤ max r.natAbs s.natAbs := by
    by_cases h : max r.natAbs s.natAbs ≤ Nat.sqrt c
    · obtain ⟨h1,h2⟩ := ofrel r s hn hd
      rw [eA]
      exact Finset.min'_le T _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h⟩,h2⟩)
    · omega
  refine ⟨lo,Nat.le_sqrt.mp hi,hA',least,?_⟩
  intro x i j hi hj ij
  let k (v d : ℕ) : ℤ := ⌊(v:ℝ)*(x+d)/c + 1/20⌋
  let D (v i j : ℕ) : ℤ := (v:ℤ)*(i-j : ℤ) - c * (k v i - k v j)
  have e (v i j : ℕ) : (D v i j:ℝ) = c*(phase v i x - phase v j x) := by
    have nz : (c:ℝ) ≠ 0 := by positivity
    change (D v i j : ℝ) = (c:ℝ) *
      ((((v:ℝ)*(x+i)/c + 1/20) - (k v i:ℝ) - 1/20) -
       (((v:ℝ)*(x+j)/c + 1/20) - (k v j:ℝ) - 1/20))
    unfold D
    rw [Int.cast_sub, Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_sub,
        Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
    field_simp
    ring
  have hd : (c:ℤ) ∣ D b i j * a + D a j i * b := by
    refine ⟨-(k b i-k b j)*a - (k a j-k a i)*b,?_⟩
    unfold D
    ring
  refine ⟨D b i j,D a j i,e _ _ _,e _ _ _,hd,least _ _ ?_ hd⟩
  by_contra! he
  obtain ⟨hb,ha'⟩ := he
  have db : (c:ℤ) ∣ (b:ℤ)*(i-j : ℤ) := ⟨k b i-k b j,sub_eq_zero.mp hb⟩
  have da : (c:ℤ) ∣ (a:ℤ)*(i-j : ℤ) := by
    refine ⟨-(k a j-k a i),?_⟩
    have h' := sub_eq_zero.mp (show (a:ℤ)*(j-i : ℤ) - c*(k a j-k a i)=0 from ha')
    linarith
  have combine (u v : ℕ) (hu : (c:ℤ) ∣ (u:ℤ)*(i-j : ℤ)) (hv : (c:ℤ) ∣ (v:ℤ)*(i-j : ℤ)) :
      (c:ℤ) ∣ (Nat.gcd u v:ℤ)*(i-j : ℤ) := by
    rw [Nat.gcd_eq_gcd_ab,add_mul,mul_right_comm (u:ℤ),mul_right_comm (v:ℤ)]
    exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)
  have d := combine _ c (combine _ _ da db) (dvd_mul_right _ _)
  rw [hg,Nat.cast_one,one_mul] at d
  have := shortDvd c hc _ (by omega) (by omega) d
  omega
