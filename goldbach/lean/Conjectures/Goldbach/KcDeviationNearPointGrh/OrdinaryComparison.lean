import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.DiscreteParseval
import Conjectures.Goldbach.RamanujanCoprimeMoebius
import Conjectures.Erdos.P12
import Conjectures.Goldbach.KcDeviationNearPointGrh.OrdinaryComparisonCore

-- Adapted from KcDeviationNearPointComparison at cb78c99bae6782ad5439398f0709a99313d0ddd2.


namespace KcNearPointOrdinary

-- @@ arith

/-- primorial of n, so that Vz z is arith_P of floor z -/
def arith_P (n : ℕ) : ℕ := ∏ p ∈ (Finset.range (n + 1)).filter (fun p : ℕ => Nat.Prime p), p

theorem arith_Vz_eq (z : ℝ) : Vz z = arith_P (Nat.floor z) := rfl

theorem arith_P_pos (n : ℕ) : 0 < arith_P n :=
  Finset.prod_pos (fun p hp => (Finset.mem_filter.1 hp).2.pos)

theorem arith_P_succ_prime (n : ℕ) (hp : Nat.Prime (n + 1)) :
    arith_P (n + 1) = (n + 1) * arith_P n := by
  unfold arith_P
  rw [show Finset.range (n + 1 + 1) = insert (n + 1) (Finset.range (n + 1)) from Finset.range_add_one]
  rw [Finset.filter_insert, if_pos hp, Finset.prod_insert]
  intro h
  exact Finset.notMem_range_self (Finset.mem_filter.1 h).1

theorem arith_P_succ_not (n : ℕ) (hp : ¬ Nat.Prime (n + 1)) : arith_P (n + 1) = arith_P n := by
  unfold arith_P
  rw [show Finset.range (n + 1 + 1) = insert (n + 1) (Finset.range (n + 1)) from Finset.range_add_one]
  rw [Finset.filter_insert, if_neg hp]

theorem arith_P_coprime (n : ℕ) (hp : Nat.Prime (n + 1)) : Nat.Coprime (n + 1) (arith_P n) := by
  apply Nat.Coprime.prod_right
  intro p hp'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp'
  rw [Nat.coprime_primes hp h2]
  have := Finset.mem_range.1 h1
  omega

theorem arith_P_two : arith_P 2 = 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, arith_P_succ_prime 1 Nat.prime_two,
    show (1 : ℕ) = 0 + 1 from rfl, arith_P_succ_not 0 Nat.not_prime_one]
  rfl

theorem arith_kap_nat : ∀ n : ℕ, ((arith_P n : ℝ) / (Nat.totient (arith_P n) : ℝ)) ^ 2 ≤
    4 * ((2 * ((n - 1) / 2) + 1 : ℕ) : ℝ)
  | 0 => by
    have : arith_P 0 = 1 := rfl
    rw [this]
    norm_num
  | n + 1 => by
    have ih := arith_kap_nat n
    by_cases hp : Nat.Prime (n + 1)
    · rcases hp.eq_two_or_odd' with h2 | hodd
      · have hn : n = 1 := by omega
        subst hn
        rw [arith_P_two]
        norm_num
      · rcases hodd with ⟨k, hk⟩
        have hn2 : 2 ≤ n := by
          have := hp.two_le
          omega
        have hL1 : 2 * ((n - 1) / 2) + 1 = n - 1 := by omega
        have hL2 : 2 * ((n + 1 - 1) / 2) + 1 = n + 1 := by omega
        rw [hL1] at ih
        rw [hL2, arith_P_succ_prime n hp, Nat.totient_mul (arith_P_coprime n hp),
          Nat.totient_prime hp]
        have htot : 0 < (Nat.totient (arith_P n) : ℝ) := by
          exact_mod_cast Nat.totient_pos.2 (arith_P_pos n)
        have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          simp
        rw [hc1] at ih
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub]
        set r := (arith_P n : ℝ) / (Nat.totient (arith_P n) : ℝ) with hr
        have e : (((n + 1) * arith_P n : ℕ) : ℝ) / ((n * Nat.totient (arith_P n) : ℕ) : ℝ) =
            ((n : ℝ) + 1) / (n : ℝ) * r := by
          rw [hr]
          push_cast
          field_simp
        rw [e, mul_pow]
        have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
        have key : (((n : ℝ) + 1) / (n : ℝ)) ^ 2 * (4 * ((n : ℝ) - 1)) ≤ 4 * (((n + 1 : ℕ) : ℝ)) := by
          push_cast
          rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        calc (((n : ℝ) + 1) / (n : ℝ)) ^ 2 * r ^ 2 ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ 2 * (4 * ((n : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ ≤ _ := key
    · rw [arith_P_succ_not n hp]
      refine le_trans ih ?_
      have : 2 * ((n - 1) / 2) + 1 ≤ 2 * ((n + 1 - 1) / 2) + 1 := by omega
      have : ((2 * ((n - 1) / 2) + 1 : ℕ) : ℝ) ≤ ((2 * ((n + 1 - 1) / 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith

/-- the Euler factor q / phi q ^ 3 at a prime -/
noncomputable def arith_a (p : ℕ) : ℝ := (p : ℝ) / ((p - 1 : ℕ) : ℝ) ^ 3

theorem arith_a_nonneg (p : ℕ) : 0 ≤ arith_a p := by
  unfold arith_a
  positivity

theorem arith_f_eq (q : ℕ) (hq : Squarefree q) :
    (q : ℝ) / (Nat.totient q : ℝ) ^ 3 = ∏ p ∈ q.primeFactors, arith_a p := by
  have h1 := Nat.prod_primeFactors_of_squarefree hq
  have h2 := Nat.totient_mul_prod_primeFactors q
  rw [h1] at h2
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have h3 : Nat.totient q = ∏ p ∈ q.primeFactors, (p - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hq0
    rw [mul_comm]
    exact h2
  have c1 : ((q : ℕ) : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, h1]
  have c2 : ((Nat.totient q : ℕ) : ℝ) = ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    rw [h3, Nat.cast_prod]
  rw [c2, c1, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  rfl

theorem arith_a_le (p : ℕ) (hp : 2 ≤ p) :
    arith_a p ≤ 8 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  unfold arith_a
  have hx : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [hc]
  have h0 : (p : ℝ) ≠ 0 := by positivity
  have h1 : (p : ℝ) - 1 ≠ 0 := by
    intro h
    linarith
  have key : 8 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) - (p : ℝ) / ((p : ℝ) - 1) ^ 3 =
      (8 * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2) / ((p : ℝ) * ((p : ℝ) - 1) ^ 3) := by
    field_simp
  have hpos : 0 ≤ (8 * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2) / ((p : ℝ) * ((p : ℝ) - 1) ^ 3) := by
    apply div_nonneg
    · nlinarith
    · have : 0 ≤ (p : ℝ) - 1 := by linarith
      positivity
  linarith

theorem arith_tel (M : ℕ) (hM : 1 ≤ M) : ∀ m : ℕ,
    ∑ k ∈ Finset.Ioc M (M + m), 1 / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / (M : ℝ) - 1 / ((M + m : ℕ) : ℝ)
  | 0 => by rw [Nat.add_zero, Finset.Ioc_self, Finset.sum_empty, sub_self]
  | m + 1 => by
    rw [show M + (m + 1) = M + m + 1 from rfl, Finset.sum_Ioc_succ_top (by omega), arith_tel M hM m]
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : (1 : ℝ) ≤ ((M + m : ℕ) : ℝ) := by
      have : 1 ≤ M + m := by omega
      exact_mod_cast this
    push_cast at h2 ⊢
    have e1 : (M : ℝ) + (m : ℝ) ≠ 0 := by
      intro h
      linarith
    have e2 : (M : ℝ) + (m : ℝ) + 1 ≠ 0 := by
      intro h
      linarith
    have e3 : (M : ℝ) + (m : ℝ) + 1 - 1 ≠ 0 := by
      intro h
      linarith
    field_simp
    ring

theorem arith_sum_a (S : Finset ℕ) (M Q : ℕ) (hM : 1 ≤ M)
    (hS : ∀ p ∈ S, M < p ∧ p ≤ Q) : ∑ p ∈ S, arith_a p ≤ 8 / (M : ℝ) := by
  have hsub : S ⊆ Finset.Ioc M (M + Q) := by
    intro p hp
    have := hS p hp
    rw [Finset.mem_Ioc]
    omega
  have hnn : ∀ k ∈ Finset.Ioc M (M + Q), 0 ≤ 8 * (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
    intro k hk
    have := (Finset.mem_Ioc.1 hk).1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    have : 0 ≤ (k : ℝ) - 1 := by linarith
    positivity
  calc ∑ p ∈ S, arith_a p ≤ ∑ p ∈ S, 8 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply Finset.sum_le_sum
        intro p hp
        exact arith_a_le p (by have := hS p hp; omega)
    _ ≤ ∑ k ∈ Finset.Ioc M (M + Q), 8 * (1 / ((k : ℝ) * ((k : ℝ) - 1))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)
    _ = 8 * (1 / (M : ℝ) - 1 / ((M + Q : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, arith_tel M hM Q]
    _ ≤ 8 / (M : ℝ) := by
        have : 0 ≤ 1 / ((M + Q : ℕ) : ℝ) := by positivity
        have e : 8 / (M : ℝ) = 8 * (1 / (M : ℝ)) := by ring
        rw [e]
        linarith

theorem arith_prod_le_exp (S : Finset ℕ) :
    ∏ p ∈ S, (1 + arith_a p) ≤ Real.exp (∑ p ∈ S, arith_a p) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p _
    have := arith_a_nonneg p
    linarith
  · intro p _
    have := Real.add_one_le_exp (arith_a p)
    linarith

theorem arith_convex_interval (H : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ s t u : ℕ, s ≤ t → t ≤ u → P s → P u → P t) :
    ∃ a0 b0 : ℕ, 1 ≤ a0 ∧ b0 ≤ H ∧ (Finset.Icc 1 H).filter P = Finset.Icc a0 b0 := by
  by_cases hne : ((Finset.Icc 1 H).filter P).Nonempty
  · have ha := Finset.min'_mem _ hne
    have hb := Finset.max'_mem _ hne
    rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
    refine ⟨((Finset.Icc 1 H).filter P).min' hne, ((Finset.Icc 1 H).filter P).max' hne,
      ha.1.1, hb.1.2, ?_⟩
    ext t
    constructor
    · intro ht
      rw [Finset.mem_Icc]
      exact ⟨Finset.min'_le _ _ ht, Finset.le_max' _ _ ht⟩
    · intro ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_trans ha.1.1 ht.1, le_trans ht.2 hb.1.2⟩, ?_⟩
      exact hP _ t _ ht.1 ht.2 ha.2 hb.2
  · refine ⟨1, 0, le_refl _, Nat.zero_le _, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    rfl

theorem arith_dev_aux (z : ℝ) (S : Finset ℕ) (g : ℕ → ℝ) :
    (∑ t ∈ S, pw t * g t) - ((Vz z : ℝ) / (Nat.totient (Vz z) : ℝ)) *
      (∑ t ∈ S.filter (fun t => Nat.Coprime t (Vz z)), g t) = ∑ t ∈ S, Fw z t * g t := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold Fw kap
  split_ifs <;> ring

theorem arith_dev_aux2 (z : ℝ) (P : ℕ → Prop) [DecidablePred P] (H a0 b0 : ℕ)
    (hS : (Finset.Icc 1 H).filter P = Finset.Icc a0 b0) (g : ℕ → ℝ) :
    (∑ t ∈ (Finset.Icc 1 H).filter P, pw t * g t) - ((Vz z : ℝ) / (Nat.totient (Vz z) : ℝ)) *
      (∑ t ∈ (Finset.Icc 1 H).filter (fun t => P t ∧ Nat.Coprime t (Vz z)), g t) =
      ∑ t ∈ Finset.Icc a0 b0, Fw z t * g t := by
  rw [← Finset.filter_filter, hS]
  exact arith_dev_aux z _ g


theorem qset_sum : ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ) (Q : ℕ), 2 ≤ z →
    (∑ q ∈ Qset z Q, (q : ℝ) / (Nat.totient q : ℝ) ^ 3) ≤ C / z := by
  classical
  refine ⟨16 * Real.exp 16, by positivity, ?_⟩
  intro z Q hz
  have hN2 : 2 ≤ Nat.floor z := Nat.le_floor (by norm_num; linarith)
  have hzN : z < (Nat.floor z : ℝ) + 1 := Nat.lt_floor_add_one z
  set N := Nat.floor z with hN
  set P := (Finset.range (Q + 1)).filter (fun p : ℕ => Nat.Prime p) with hP
  set Pz := (Finset.range (N + 1)).filter (fun p : ℕ => Nat.Prime p) with hPz
  have hVz : Vz z = ∏ p ∈ Pz, p := rfl
  have step1 : ∑ q ∈ Qset z Q, (q : ℝ) / (Nat.totient q : ℝ) ^ 3 ≤
      ∑ s ∈ P.powerset.filter (fun s => ¬ s ⊆ Pz), ∏ p ∈ s, arith_a p := by
    have e1 : ∑ q ∈ Qset z Q, (q : ℝ) / (Nat.totient q : ℝ) ^ 3 =
        ∑ q ∈ Qset z Q, ∏ p ∈ q.primeFactors, arith_a p := by
      apply Finset.sum_congr rfl
      intro q hq
      unfold Qset at hq
      rw [Finset.mem_filter] at hq
      exact arith_f_eq q hq.2.1
    rw [e1, ← Finset.sum_image (f := fun s => ∏ p ∈ s, arith_a p) (g := Nat.primeFactors)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        rw [Finset.mem_image] at hs
        obtain ⟨q, hq, rfl⟩ := hs
        unfold Qset at hq
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        rw [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_range]
          have := Nat.le_of_mem_primeFactors hp
          exact ⟨by omega, Nat.prime_of_mem_primeFactors hp⟩
        · intro hsub
          apply hq.2.2
          rw [hVz, ← Nat.prod_primeFactors_of_squarefree hq.2.1]
          exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
      · intro s _ _
        exact Finset.prod_nonneg (fun p _ => arith_a_nonneg p)
    · intro x hx y hy hxy
      have hx' := Finset.mem_coe.1 hx
      have hy' := Finset.mem_coe.1 hy
      unfold Qset at hx' hy'
      rw [Finset.mem_filter] at hx' hy'
      have hxy' : x.primeFactors = y.primeFactors := hxy
      rw [← Nat.prod_primeFactors_of_squarefree hx'.2.1, ← Nat.prod_primeFactors_of_squarefree hy'.2.1,
        hxy']
  have hsplit := Finset.sum_filter_add_sum_filter_not P.powerset (fun s => s ⊆ Pz)
    (fun s => ∏ p ∈ s, arith_a p)
  have hfil : P.powerset.filter (fun s => s ⊆ Pz) = (P ∩ Pz).powerset := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
  rw [hfil, ← Finset.prod_one_add, ← Finset.prod_one_add] at hsplit
  have hprod := Finset.prod_sdiff (f := fun p => 1 + arith_a p) (Finset.inter_subset_left : P ∩ Pz ⊆ P)
  set R := P \ (P ∩ Pz) with hR
  set X := ∏ p ∈ R, (1 + arith_a p) with hX
  set Y := ∏ p ∈ P ∩ Pz, (1 + arith_a p) with hY
  have hT : ∑ s ∈ P.powerset.filter (fun s => ¬ s ⊆ Pz), ∏ p ∈ s, arith_a p = (X - 1) * Y := by
    have : ∏ p ∈ P, (1 + arith_a p) = X * Y := hprod.symm
    rw [this] at hsplit
    linarith
  have hB : ∑ p ∈ R, arith_a p ≤ 8 / (N : ℝ) := by
    apply arith_sum_a R N Q (by omega)
    intro p hp
    rw [hR, Finset.mem_sdiff, Finset.mem_inter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hp1' := Finset.mem_filter.1 hp1
    rw [Finset.mem_range] at hp1'
    have : ¬ p ∈ Pz := fun h => hp2 ⟨hp1, h⟩
    rw [hPz, Finset.mem_filter, Finset.mem_range] at this
    constructor
    · by_contra hc
      exact this ⟨by omega, hp1'.2⟩
    · omega
  have hA : ∑ p ∈ P ∩ Pz, arith_a p ≤ 8 / ((1 : ℕ) : ℝ) := by
    apply arith_sum_a (P ∩ Pz) 1 Q (le_refl _)
    intro p hp
    have hp1 := Finset.mem_filter.1 (Finset.mem_inter.1 hp).1
    rw [Finset.mem_range] at hp1
    have := hp1.2.two_le
    constructor <;> omega
  have hB0 : 0 ≤ ∑ p ∈ R, arith_a p := Finset.sum_nonneg (fun p _ => arith_a_nonneg p)
  have hY0 : 0 ≤ Y := Finset.prod_nonneg (fun p _ => by have := arith_a_nonneg p; linarith)
  have hXe : X ≤ Real.exp (∑ p ∈ R, arith_a p) := arith_prod_le_exp R
  have hYe : Y ≤ Real.exp 8 := by
    refine le_trans (arith_prod_le_exp (P ∩ Pz)) (Real.exp_le_exp.2 ?_)
    simpa using hA
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hB8 : ∑ p ∈ R, arith_a p ≤ 8 := by
    refine le_trans hB ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  set B := ∑ p ∈ R, arith_a p with hBdef
  have hexpB : Real.exp B - 1 ≤ B * Real.exp 8 := by
    have h := Real.add_one_le_exp (-B)
    have e : Real.exp (-B) * Real.exp B = 1 := by
      rw [← Real.exp_add]
      simp
    have h8 : Real.exp B ≤ Real.exp 8 := Real.exp_le_exp.2 hB8
    have hpos := Real.exp_pos B
    nlinarith
  have hX1 : X - 1 ≤ 8 / (N : ℝ) * Real.exp 8 := by
    have := mul_le_mul_of_nonneg_right hB (Real.exp_pos 8).le
    linarith
  have hfin : (X - 1) * Y ≤ 8 / (N : ℝ) * Real.exp 8 * Real.exp 8 :=
    mul_le_mul hX1 hYe hY0 (by positivity)
  have hNz : 8 / (N : ℝ) ≤ 16 / z := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have e16 : Real.exp 8 * Real.exp 8 = Real.exp 16 := by
    rw [← Real.exp_add]
    norm_num
  calc ∑ q ∈ Qset z Q, (q : ℝ) / (Nat.totient q : ℝ) ^ 3 ≤ (X - 1) * Y := hT ▸ step1
    _ ≤ 8 / (N : ℝ) * Real.exp 8 * Real.exp 8 := hfin
    _ = 8 / (N : ℝ) * Real.exp 16 := by rw [mul_assoc, e16]
    _ ≤ 16 / z * Real.exp 16 := mul_le_mul_of_nonneg_right hNz (Real.exp_pos 16).le
    _ = 16 * Real.exp 16 / z := by ring

theorem kap_le : ∀ z : ℝ, 2 ≤ z → kap z ≤ 2 * Real.sqrt z := by
  intro z hz
  have hN1 : 1 ≤ Nat.floor z := Nat.le_floor (by norm_num; linarith)
  have hk := arith_kap_nat (Nat.floor z)
  have hkap : kap z = (arith_P (Nat.floor z) : ℝ) / (Nat.totient (arith_P (Nat.floor z)) : ℝ) := rfl
  rw [← hkap] at hk
  have hL : 2 * ((Nat.floor z - 1) / 2) + 1 ≤ Nat.floor z := by omega
  have hL' : ((2 * ((Nat.floor z - 1) / 2) + 1 : ℕ) : ℝ) ≤ z :=
    le_trans (by exact_mod_cast hL) (Nat.floor_le (by linarith))
  have hk4 : kap z ^ 2 ≤ 4 * z := by linarith
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ z by linarith)
  have hs0 := Real.sqrt_nonneg z
  nlinarith [sq_nonneg (kap z - 2 * Real.sqrt z), sq_nonneg (kap z + 2 * Real.sqrt z)]

theorem z_le_V : ∀ z : ℝ, 2 ≤ z → z ≤ 2 * (Vz z : ℝ) + 1 := by
  intro z hz
  have hn2 : 2 ≤ Nat.floor z := Nat.le_floor (by norm_num; linarith)
  have hzN : z < (Nat.floor z : ℝ) + 1 := Nat.lt_floor_add_one z
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.floor z / 2) (by omega)
  have hmem : p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩
  have hdvd : p ∣ Vz z := Finset.dvd_prod_of_mem _ hmem
  have hV : p ≤ Vz z := Nat.le_of_dvd (arith_P_pos _) hdvd
  have h2p : Nat.floor z ≤ 2 * p := by omega
  have h1 : (Nat.floor z : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast h2p
  have h2 : (p : ℝ) ≤ (Vz z : ℝ) := by exact_mod_cast hV
  linarith

theorem dev_interval : ∀ (z lo hi : ℝ) (lc rc : Bool) (H : ℕ), ∃ a0 b0 : ℕ, 1 ≤ a0 ∧ b0 ≤ H ∧
    ∀ n : ℕ,
    ((∑ t ∈ ((Finset.Icc 1 H).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))), pw t * pw (n - t)) -
      (((Vz z : ℝ) / (Nat.totient (Vz z) : ℝ)) *
        (∑ t ∈ ((Finset.Icc 1 H).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
          (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t (Vz z)))), pw (n - t))) =
      devM z a0 b0 n) ∧
    ((∑ t ∈ ((Finset.Icc 1 H).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))), pw t * pw (n + t)) -
      (((Vz z : ℝ) / (Nat.totient (Vz z) : ℝ)) *
        (∑ t ∈ ((Finset.Icc 1 H).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
          (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t (Vz z)))), pw (n + t))) =
      devP z a0 b0 n) := by
  intro z lo hi lc rc H
  obtain ⟨a0, b0, h1, h2, hS⟩ := arith_convex_interval H
    (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))) (by
      intro s t u hst htu hs hu
      have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
      have htu' : (t : ℝ) ≤ (u : ℝ) := by exact_mod_cast htu
      obtain ⟨hs1, _⟩ := hs
      obtain ⟨_, hu2⟩ := hu
      refine ⟨?_, ?_⟩
      · cases lc
        · simp only [Bool.false_eq_true, ite_false] at hs1 ⊢
          linarith
        · simp only [ite_true] at hs1 ⊢
          linarith
      · cases rc
        · simp only [Bool.false_eq_true, ite_false] at hu2 ⊢
          linarith
        · simp only [ite_true] at hu2 ⊢
          linarith)
  refine ⟨a0, b0, h1, h2, fun n => ⟨?_, ?_⟩⟩
  · exact arith_dev_aux2 z _ H a0 b0 hS (fun t => pw (n - t))
  · exact arith_dev_aux2 z _ H a0 b0 hS (fun t => pw (n + t))

-- @@ fhat

theorem fhat_eK_int (t : ℕ) (x : ℝ) (k : ℤ) : eK ((t : ℝ) * (x + k)) = eK ((t : ℝ) * x) := by
  unfold eK
  have e : ((2 * Real.pi * ((t : ℝ) * (x + k)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * ((t : ℝ) * x) : ℝ) : ℂ) * Complex.I +
        (((t : ℤ) * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem fhat_Spre_per (b : ℕ) (x : ℝ) (k : ℤ) : Spre b (x + k) = Spre b x := by
  simp only [Spre, fhat_eK_int]

theorem fhat_model_per (V a0 b0 : ℕ) (x : ℝ) (k : ℤ) : model V a0 b0 (x + k) = model V a0 b0 x := by
  simp only [model, fhat_eK_int]

theorem fhat_Kexp_per (a0 b0 : ℕ) (x : ℝ) (k : ℤ) : Kexp a0 b0 (x + k) = Kexp a0 b0 x := by
  simp only [Kexp, fhat_eK_int]

theorem fhat_Vpos (z : ℝ) : 0 < Vz z := by
  unfold Vz
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

theorem fhat_reduce (a : ℤ) (q : ℕ) (hq : 1 ≤ q) : ∃ q' a' : ℕ, ∃ k : ℤ, 1 ≤ q' ∧ q' ≤ q ∧
    a' < q' ∧ Nat.Coprime a' q' ∧ (a : ℝ) / (q : ℝ) = (a' : ℝ) / (q' : ℝ) + (k : ℝ) := by
  set r : ℚ := (a : ℚ) / (q : ℚ) with hr
  have hden : r.den ≤ q := by
    have e : r = Rat.divInt a q := by rw [hr, Rat.divInt_eq_div]; push_cast; rfl
    have hd := Rat.den_dvd a q
    rw [← e] at hd
    exact Nat.le_of_dvd (by omega) (by exact_mod_cast hd)
  have hpos : 0 < r.den := r.den_pos
  have hdz : (0 : ℤ) < (r.den : ℤ) := by exact_mod_cast hpos
  have h1 : Int.emod r.num (r.den : ℤ) < (r.den : ℤ) := Int.emod_lt_of_pos r.num hdz
  have h2 : 0 ≤ Int.emod r.num (r.den : ℤ) := Int.emod_nonneg r.num hdz.ne'
  refine ⟨r.den, ((Int.emod r.num r.den)).toNat, r.num / r.den, hpos, hden, by omega, ?_, ?_⟩
  · have hg : Int.gcd ((Int.emod r.num (r.den : ℤ))) (r.den : ℤ) = 1 := by
      change Int.gcd (HMod.hMod r.num (r.den : ℤ)) (r.den : ℤ) = 1
      rw [Int.gcd_emod]
      exact r.reduced
    have e : (((Int.emod r.num (r.den : ℤ))).toNat : ℤ) = (Int.emod r.num (r.den : ℤ)) := Int.toNat_of_nonneg h2
    rw [← e] at hg
    exact hg
  · have hcast : ((a : ℝ) / (q : ℝ)) = ((r : ℚ) : ℝ) := by rw [hr]; push_cast; rfl
    rw [hcast, Rat.cast_def]
    have e : ((((Int.emod r.num (r.den : ℤ))).toNat : ℕ) : ℝ) = (((Int.emod r.num (r.den : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h2
    rw [e]
    have key : (r.num : ℝ) = (((Int.emod r.num (r.den : ℤ)) : ℤ) : ℝ) + (r.den : ℝ) * ((r.num / (r.den : ℤ) : ℤ) : ℝ) := by
      have h5 : ((r.num : ℤ) : ℝ) = (((r.den : ℤ) * (r.num / (r.den : ℤ)) + (Int.emod r.num (r.den : ℤ)) : ℤ) : ℝ) :=
        congrArg (fun n : ℤ => (n : ℝ)) (Int.mul_ediv_add_emod r.num (r.den : ℤ)).symm
      push_cast at h5
      linarith
    rw [key]
    have : (r.den : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

theorem fhat_far (V q' a' : ℕ) (m : ℤ) (hq : 1 ≤ q') (hc : Nat.Coprime a' q') (hd : ¬ q' ∣ V) :
    1 / (q' : ℝ) ≤ |(V : ℝ) * ((a' : ℝ) / (q' : ℝ)) - (m : ℝ)| := by
  have hqr : (0 : ℝ) < q' := by exact_mod_cast hq
  have hne : (V : ℤ) * a' - m * q' ≠ 0 := by
    intro h0
    apply hd
    have h3 : (q' : ℤ) ∣ ((V * a' : ℕ) : ℤ) := ⟨m, by push_cast; linarith⟩
    have h4 : q' ∣ V * a' := Int.natCast_dvd_natCast.mp h3
    exact (Nat.Coprime.symm hc).dvd_of_dvd_mul_right h4
  have h1 : (1 : ℝ) ≤ |((((V : ℤ) * a' - m * q' : ℤ)) : ℝ)| := by
    have : (1 : ℤ) ≤ |(V : ℤ) * a' - m * q'| := Int.one_le_abs hne
    rw [← Int.cast_abs]
    exact_mod_cast this
  have e : (V : ℝ) * ((a' : ℝ) / (q' : ℝ)) - (m : ℝ) = (((V : ℤ) * a' - m * q' : ℤ) : ℝ) / q' := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hqr]
  exact div_le_div_of_nonneg_right h1 hqr.le

theorem fhat_master (K : ℝ) (hK : 0 < K) : ∃ h1 : ℝ, ∀ h : ℝ, h1 ≤ h →
    2 ≤ Real.log h ∧ K * Real.log h ^ 64 ≤ Real.sqrt h := by
  have hO := (isLittleO_log_rpow_rpow_atTop (64 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by positivity : (0 : ℝ) < 1 / K)
  have hev : ∀ᶠ h : ℝ in Filter.atTop, 2 ≤ Real.log h ∧ K * Real.log h ^ 64 ≤ Real.sqrt h := by
    filter_upwards [hO, Real.tendsto_log_atTop.eventually_ge_atTop 2,
      Filter.eventually_ge_atTop (0 : ℝ)] with h hh hl h0
    refine ⟨hl, ?_⟩
    have e1 : Real.log h ^ (64 : ℝ) = Real.log h ^ (64 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log h) 64
    rw [e1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hh
    have := mul_le_mul_of_nonneg_left hh hK.le
    rw [← mul_assoc, mul_one_div_cancel hK.ne', one_mul] at this
    exact this
  exact Filter.eventually_atTop.mp hev

theorem fhat_T (C L s h : ℝ) (q b : ℕ) (β : ℝ) (hC : 0 < C) (hL : 2 ≤ L) (hs : 2 ≤ s)
    (hhs : h = s * s) (hLh : Real.log h = L) (hq : 1 ≤ q) (hqL : (q : ℝ) ≤ L ^ 30)
    (hL30 : L ^ 30 ≤ h) (hb : (b : ℝ) ≤ h) (hβ : |β| ≤ L ^ 30 / h) :
    Real.log (q : ℝ) + (Nat.totient q : ℝ) *
        (C * Real.sqrt ((b : ℝ) + 1) * Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) ^ 2) *
        (1 + 2 * Real.pi * (b : ℝ) * |β|) ≤ (1 + 162 * C) * L ^ 62 * s := by
  have hh4 : 4 ≤ h := by nlinarith
  have hhpos : 0 < h := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hlq : Real.log (q : ℝ) ≤ L ^ 30 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < q); linarith
  have hphi : (Nat.totient q : ℝ) ≤ L ^ 30 := le_trans (by exact_mod_cast Nat.totient_le q) hqL
  have hsq : Real.sqrt ((b : ℝ) + 1) ≤ 2 * s := by
    have : Real.sqrt ((2 * s) ^ 2) = 2 * s := Real.sqrt_sq (by linarith)
    rw [← this]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) := by
    apply Real.log_nonneg; nlinarith
  have hlog : Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) ≤ 3 * L := by
    have e : 3 * L = Real.log (h ^ 3) := by rw [Real.log_pow, hLh]; push_cast; ring
    rw [e]
    apply Real.log_le_log (by positivity)
    have h1 : 2 * (q : ℝ) * ((b : ℝ) + 2) ≤ 2 * h * (h + 2) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : 0 ≤ h ^ 2 - 2 * h - 4 := by nlinarith
    nlinarith [mul_nonneg hhpos.le h2]
  have hbβ : (b : ℝ) * |β| ≤ L ^ 30 := by
    calc (b : ℝ) * |β| ≤ h * (L ^ 30 / h) :=
          mul_le_mul hb hβ (abs_nonneg _) hhpos.le
      _ = L ^ 30 := by field_simp
  have hpi := Real.pi_le_four
  have hfac : 1 + 2 * Real.pi * (b : ℝ) * |β| ≤ 9 * L ^ 30 := by
    have hL30' : 1 ≤ L ^ 30 := one_le_pow₀ hL1
    have : 2 * Real.pi * (b : ℝ) * |β| ≤ 8 * L ^ 30 := by
      have := mul_le_mul (by linarith : 2 * Real.pi ≤ 8) hbβ (by positivity) (by norm_num)
      linarith [this]
    linarith
  have hlog2 : Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) ^ 2 ≤ (3 * L) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlog 2
  have hA : C * Real.sqrt ((b : ℝ) + 1) * Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) ^ 2 ≤
      C * (2 * s) * (3 * L) ^ 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hsq hC.le) hlog2 (by positivity) (by positivity)
  have hB : (Nat.totient q : ℝ) *
        (C * Real.sqrt ((b : ℝ) + 1) * Real.log (2 * (q : ℝ) * ((b : ℝ) + 2)) ^ 2) *
        (1 + 2 * Real.pi * (b : ℝ) * |β|) ≤ L ^ 30 * (C * (2 * s) * (3 * L) ^ 2) * (9 * L ^ 30) := by
    apply mul_le_mul (mul_le_mul hphi hA (by positivity) (by positivity)) hfac
      (by positivity) (by positivity)
  have e : L ^ 30 * (C * (2 * s) * (3 * L) ^ 2) * (9 * L ^ 30) = 162 * C * L ^ 62 * s := by ring
  have hL3062 : L ^ 30 ≤ L ^ 62 * s := by
    have : L ^ 30 ≤ L ^ 62 := pow_le_pow_right₀ hL1 (by norm_num)
    have h62 : 0 ≤ L ^ 62 := by positivity
    exact le_trans this (le_mul_of_one_le_right h62 (by linarith))
  rw [e] at hB
  have e2 : (1 + 162 * C) * L ^ 62 * s = L ^ 62 * s + 162 * C * L ^ 62 * s := by ring
  rw [e2]
  linarith


theorem fhat_split : ∀ (z : ℝ) (a0 b0 : ℕ) (α : ℝ), 1 ≤ a0 → a0 ≤ b0 + 1 →
    fhat z a0 b0 α = Spre b0 α - Spre (a0 - 1) α - (kap z : ℂ) * model (Vz z) a0 b0 α ∧
    Kexp a0 b0 α = K1 b0 α - K1 (a0 - 1) α := by
  intro z a0 b0 α ha0 hab
  have hI : Finset.Icc a0 b0 = Finset.Ioc (a0 - 1) b0 := by
    rw [← Finset.Icc_add_one_left_eq_Ioc, Nat.sub_add_cancel ha0]
  refine ⟨?_, ?_⟩
  · have hS : Spre b0 α - Spre (a0 - 1) α =
        ∑ t ∈ Finset.Icc a0 b0, (pw t : ℂ) * eK ((t : ℝ) * α) := by
      unfold Spre
      rw [Nat.sub_add_cancel ha0, ← Finset.sum_range_add_sum_Ico _ hab,
        Finset.Ico_add_one_right_eq_Icc]
      ring
    have hM : (kap z : ℂ) * model (Vz z) a0 b0 α = ∑ t ∈ Finset.Icc a0 b0,
        (((if Nat.Coprime t (Vz z) then kap z else 0 : ℝ)) : ℂ) * eK ((t : ℝ) * α) := by
      unfold model
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      split_ifs <;> simp
    rw [hS, hM, ← Finset.sum_sub_distrib]
    unfold fhat Fw
    refine Finset.sum_congr rfl (fun t _ => ?_)
    push_cast; ring
  · unfold Kexp K1
    have h1 : ∀ b, Finset.Icc 1 b = Finset.Ioc 0 b := fun b => Finset.Icc_add_one_left_eq_Ioc 0 b
    rw [hI, h1, h1, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (a0 - 1)) (by omega : a0 - 1 ≤ b0)]
    ring

theorem fhat_bound : ∃ h0 : ℝ, 0 < h0 ∧ ∀ (h z : ℝ) (a0 b0 : ℕ) (α : ℝ), h0 ≤ h → 2 ≤ z →
    (Vz z : ℝ) ≤ Real.log h → 1 ≤ a0 → b0 ≤ Nat.floor h →
    ‖fhat z a0 b0 α‖ ^ 2 ≤
      2 * (∑ q ∈ Qset z (Qcut h), ∑ a ∈ Finset.range q,
        ‖Kexp a0 b0 (α - (a : ℝ) / (q : ℝ))‖ ^ 2 / (Nat.totient q : ℝ) ^ 2) +
      2 * (h / Real.log h ^ 2) ^ 2 := by
  obtain ⟨C, hC, hmaj⟩ := lam_major
  obtain ⟨hm0, hm0pos, hmin⟩ := lam_minor
  obtain ⟨h1, hh1⟩ := fhat_master (400 * C + 400) (by positivity)
  refine ⟨max hm0 h1, lt_of_lt_of_le hm0pos (le_max_left _ _), ?_⟩
  intro h z a0 b0 α hh hz hV ha0 hb0
  have hhm : hm0 ≤ h := le_trans (le_max_left _ _) hh
  obtain ⟨hL2, hK⟩ := hh1 h (le_trans (le_max_right _ _) hh)
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log h := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt h := ⟨_, rfl⟩
  rw [← hLdef] at hL2 hK hV ⊢
  rw [← hsdef] at hK
  have hL1 : 1 ≤ L := by linarith
  have hL64 : 1 ≤ L ^ 64 := one_le_pow₀ hL1
  have hKL : 400 ≤ 400 * C + 400 := by linarith
  have hs : 400 ≤ s := by
    have := mul_le_mul hKL hL64 (by norm_num) (by positivity)
    linarith
  have hpos : 0 < h := by
    have : 0 < Real.sqrt h := by rw [← hsdef]; linarith
    exact Real.sqrt_pos.mp this
  have hhs : h = s * s := by rw [hsdef]; exact (Real.mul_self_sqrt hpos.le).symm
  have hQle : ((Qcut h : ℕ) : ℝ) ≤ L ^ 30 := by
    unfold Qcut; rw [← hLdef]; exact Nat.floor_le (by positivity)
  have hQge : L ^ 30 - 1 ≤ ((Qcut h : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (L ^ 30)
    unfold Qcut; rw [← hLdef]; linarith
  have hLs : L ^ 64 ≤ s := by
    have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ L ^ 64) (by linarith : (1 : ℝ) ≤ 400 * C + 400)
    linarith
  have hss : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hL30h : L ^ 30 ≤ h := by
    have : L ^ 30 ≤ L ^ 64 := pow_le_pow_right₀ hL1 (by norm_num)
    rw [hhs]; linarith
  have hL61h : 2 * L ^ 61 ≤ h := by
    have : L ^ 61 ≤ L ^ 64 := pow_le_pow_right₀ hL1 (by norm_num)
    rw [hhs]; linarith
  have hDnn : 0 ≤ (∑ q ∈ Qset z (Qcut h), ∑ a ∈ Finset.range q,
        ‖Kexp a0 b0 (α - (a : ℝ) / (q : ℝ))‖ ^ 2 / (Nat.totient q : ℝ) ^ 2) := by
    apply Finset.sum_nonneg; intro q _; apply Finset.sum_nonneg; intro a _; positivity
  have hEpos : 0 < h / L ^ 2 := by positivity
  -- the key estimate: K L^62 s <= h / L^2
  have hKE : (400 * C + 400) * L ^ 62 * s ≤ h / L ^ 2 := by
    rw [le_div_iff₀ (by positivity), hhs]
    have e : (400 * C + 400) * L ^ 62 * s * L ^ 2 = ((400 * C + 400) * L ^ 64) * s := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hK (by linarith)
  suffices hX : ∃ X : ℂ, ‖X‖ ^ 2 ≤ (∑ q ∈ Qset z (Qcut h), ∑ a ∈ Finset.range q,
        ‖Kexp a0 b0 (α - (a : ℝ) / (q : ℝ))‖ ^ 2 / (Nat.totient q : ℝ) ^ 2) ∧
      ‖fhat z a0 b0 α - X‖ ≤ h / L ^ 2 by
    obtain ⟨X, hX1, hX2⟩ := hX
    have h3 : ‖fhat z a0 b0 α‖ ≤ ‖X‖ + h / L ^ 2 := by
      have := norm_sub_norm_le (fhat z a0 b0 α) X; linarith
    have h4 : ‖fhat z a0 b0 α‖ ^ 2 ≤ (‖X‖ + h / L ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 := sq_nonneg (‖X‖ - h / L ^ 2)
    have e : (‖X‖ + h / L ^ 2) ^ 2 + (‖X‖ - h / L ^ 2) ^ 2 = 2 * ‖X‖ ^ 2 + 2 * (h / L ^ 2) ^ 2 := by
      ring
    linarith
  by_cases hab : a0 ≤ b0 + 1
  swap
  · refine ⟨0, by simpa using hDnn, ?_⟩
    have : fhat z a0 b0 α = 0 := by
      unfold fhat
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [this, sub_zero, norm_zero]; exact hEpos.le
  have hsplit := (fhat_split z a0 b0 α ha0 hab).1
  have hb0h : (b0 : ℝ) ≤ h := le_trans (Nat.cast_le.mpr hb0) (Nat.floor_le hpos.le)
  have ha0h : a0 - 1 ≤ Nat.floor h := by omega
  have ha0h' : ((a0 - 1 : ℕ) : ℝ) ≤ h := le_trans (Nat.cast_le.mpr ha0h) (Nat.floor_le hpos.le)
  have hVpos := fhat_Vpos z
  have hVr : (0 : ℝ) < (Vz z : ℝ) := by exact_mod_cast hVpos
  by_cases hm : ∀ q ∈ Finset.Icc 1 (Qcut h), ∀ a : ℤ, (Qcut h : ℝ) / h < |α - (a : ℝ) / (q : ℝ)|
  · -- minor arcs
    refine ⟨0, by simpa using hDnn, ?_⟩
    rw [sub_zero, hsplit]
    have e1 := hmin h b0 α hhm hb0 hm
    have e2 := hmin h (a0 - 1) α hhm ha0h hm
    rw [← hLdef] at e1 e2
    have hVQ : Vz z ∈ Finset.Icc 1 (Qcut h) := by
      rw [Finset.mem_Icc]
      refine ⟨hVpos, ?_⟩
      unfold Qcut
      apply Nat.le_floor
      rw [← hLdef]
      exact le_trans hV (le_trans (le_of_eq (pow_one L).symm) (pow_le_pow_right₀ hL1 (by norm_num)))
    have hQpos : (0 : ℝ) < (Qcut h : ℝ) := by
      have := (Finset.mem_Icc.mp hVQ)
      exact_mod_cast lt_of_lt_of_le hVpos this.2
    have hδ : 0 < (Vz z : ℝ) * (Qcut h : ℝ) / h := by positivity
    have e3 := model_far z a0 b0 α ((Vz z : ℝ) * (Qcut h : ℝ) / h) hz hδ (by
      intro k
      have hk := hm _ hVQ k
      have e : (Vz z : ℝ) * α - (k : ℝ) = (Vz z : ℝ) * (α - (k : ℝ) / (Vz z : ℝ)) := by
        field_simp
      rw [e, abs_mul, abs_of_pos hVr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hk.le hVr.le)
    have e4 : (Vz z : ℝ) / ((Vz z : ℝ) * (Qcut h : ℝ) / h) = h / (Qcut h : ℝ) := by
      field_simp
    rw [e4] at e3
    have hQ2 : 2 * L ^ 2 ≤ (Qcut h : ℝ) := by
      have : 4 * L ^ 2 ≤ L ^ 30 := by
        have h28 : 4 ≤ L ^ 28 := by
          calc (4 : ℝ) ≤ 2 ^ 28 := by norm_num
            _ ≤ L ^ 28 := pow_le_pow_left₀ (by norm_num) hL2 28
        have e : L ^ 30 = L ^ 28 * L ^ 2 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right h28 (sq_nonneg L)
      have hL2sq : (4 : ℝ) ≤ L ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 2
        norm_num at this; linarith
      linarith
    have e5 : h / (Qcut h : ℝ) ≤ h / (2 * L ^ 2) :=
      div_le_div_of_nonneg_left hpos.le (by positivity) hQ2
    have hn : ‖Spre b0 α - Spre (a0 - 1) α - (kap z : ℂ) * model (Vz z) a0 b0 α‖ ≤
        ‖Spre b0 α‖ + ‖Spre (a0 - 1) α‖ + ‖(kap z : ℂ) * model (Vz z) a0 b0 α‖ := by
      have := norm_sub_le (Spre b0 α - Spre (a0 - 1) α) ((kap z : ℂ) * model (Vz z) a0 b0 α)
      have := norm_sub_le (Spre b0 α) (Spre (a0 - 1) α)
      linarith
    have f1 : h / (8 * L ^ 2) = (h / L ^ 2) / 8 := by field_simp
    have f2 : h / (2 * L ^ 2) = (h / L ^ 2) / 2 := by field_simp
    rw [f1] at e1 e2
    rw [f2] at e5
    linarith
  · -- major arcs
    push Not at hm
    obtain ⟨q, hqI, a, ha⟩ := hm
    rw [Finset.mem_Icc] at hqI
    obtain ⟨q', a', k0, hq'1, hq'q, ha'q, hcop, hred⟩ := fhat_reduce a q hqI.1
    obtain ⟨β, hβdef⟩ : ∃ β, β = α - (a : ℝ) / (q : ℝ) := ⟨_, rfl⟩
    have hβb : |β| ≤ (Qcut h : ℝ) / h := by rw [hβdef]; exact ha
    have hαeq : α = ((a' : ℝ) / (q' : ℝ) + β) + (k0 : ℝ) := by rw [hβdef, hred]; ring
    have hq'Q : (q' : ℝ) ≤ L ^ 30 :=
      le_trans (by exact_mod_cast le_trans hq'q hqI.2) hQle
    have hβL : |β| ≤ L ^ 30 / h := le_trans hβb (div_le_div_of_nonneg_right hQle hpos.le)
    have hs2 : 2 ≤ s := by linarith
    have hLh : Real.log h = L := hLdef.symm
    have hT1 := fhat_T C L s h q' b0 β hC hL2 hs2 hhs hLh hq'1 hq'Q hL30h hb0h hβL
    have hT2 := fhat_T C L s h q' (a0 - 1) β hC hL2 hs2 hhs hLh hq'1 hq'Q hL30h ha0h' hβL
    have m1 := hmaj b0 q' a' β hq'1 hcop
    have m2 := hmaj (a0 - 1) q' a' β hq'1 hcop
    have hS1 : Spre b0 α = Spre b0 ((a' : ℝ) / (q' : ℝ) + β) := by
      rw [hαeq, fhat_Spre_per]
    have hS2 : Spre (a0 - 1) α = Spre (a0 - 1) ((a' : ℝ) / (q' : ℝ) + β) := by
      rw [hαeq, fhat_Spre_per]
    have hMd : model (Vz z) a0 b0 α = model (Vz z) a0 b0 ((a' : ℝ) / (q' : ℝ) + β) := by
      rw [hαeq, fhat_model_per]
    have hKe := (fhat_split z a0 b0 β ha0 hab).2
    obtain ⟨mu, hmu⟩ : ∃ mu : ℂ, mu = (ArithmeticFunction.moebius q' : ℂ) / (Nat.totient q' : ℂ) :=
      ⟨_, rfl⟩
    rw [← hmu] at m1 m2
    have hprime : ‖(Spre b0 α - Spre (a0 - 1) α) - mu * Kexp a0 b0 β‖ ≤
        2 * ((1 + 162 * C) * L ^ 62 * s) := by
      rw [hS1, hS2, hKe]
      have e : Spre b0 ((a' : ℝ) / (q' : ℝ) + β) - Spre (a0 - 1) ((a' : ℝ) / (q' : ℝ) + β) -
          mu * (K1 b0 β - K1 (a0 - 1) β) =
          (Spre b0 ((a' : ℝ) / (q' : ℝ) + β) - mu * K1 b0 β) -
          (Spre (a0 - 1) ((a' : ℝ) / (q' : ℝ) + β) - mu * K1 (a0 - 1) β) := by ring
      rw [e]
      have := norm_sub_le (Spre b0 ((a' : ℝ) / (q' : ℝ) + β) - mu * K1 b0 β)
        (Spre (a0 - 1) ((a' : ℝ) / (q' : ℝ) + β) - mu * K1 (a0 - 1) β)
      linarith
    have hb0β : (b0 : ℝ) * |β| ≤ L ^ 30 := by
      calc (b0 : ℝ) * |β| ≤ h * (L ^ 30 / h) :=
            mul_le_mul hb0h hβL (abs_nonneg _) hpos.le
        _ = L ^ 30 := by field_simp
    have hL31 : L ^ 31 ≤ L ^ 62 * s := by
      have : L ^ 31 ≤ L ^ 62 := pow_le_pow_right₀ hL1 (by norm_num)
      have h62 : 0 ≤ L ^ 62 := by positivity
      exact le_trans this (le_mul_of_one_le_right h62 (by linarith))
    have hL30p : 0 ≤ L ^ 30 := by positivity
    have hK2 : 2 * ((1 + 162 * C) * L ^ 62 * s) + 10 * (L ^ 62 * s) ≤
        (400 * C + 400) * L ^ 62 * s := by
      have : 0 ≤ L ^ 62 * s := by positivity
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 76 * C + 388) this
      linarith
    by_cases hdv : q' ∣ Vz z
    · refine ⟨0, by simpa using hDnn, ?_⟩
      have md := model_div z q' a' a0 b0 β hz hq'1 hdv hcop
      rw [← hmu] at md
      have hmd : (Vz z : ℝ) * (2 + 2 * Real.pi * (b0 : ℝ) * |β|) ≤ 10 * (L ^ 62 * s) := by
        have hpi := Real.pi_le_four
        have : 2 * Real.pi * (b0 : ℝ) * |β| ≤ 8 * L ^ 30 := by
          have := mul_le_mul (by linarith : 2 * Real.pi ≤ 8) hb0β (by positivity) (by norm_num)
          linarith [this]
        have h2 : (Vz z : ℝ) * (2 + 2 * Real.pi * (b0 : ℝ) * |β|) ≤ L * (2 + 8 * L ^ 30) :=
          mul_le_mul hV (by linarith) (by positivity) (by linarith)
        have h3 : L * (2 + 8 * L ^ 30) ≤ 10 * L ^ 31 := by
          have : 1 ≤ L ^ 30 := one_le_pow₀ hL1
          have e : L ^ 31 = L * L ^ 30 := by ring
          rw [e]
          have e2 : L * (2 + 8 * L ^ 30) = 2 * L + 8 * (L * L ^ 30) := by ring
          have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ L) this
          linarith
        linarith
      rw [sub_zero, hsplit, hMd]
      have e : Spre b0 α - Spre (a0 - 1) α - (kap z : ℂ) * model (Vz z) a0 b0 ((a' : ℝ) / (q' : ℝ) + β) =
          ((Spre b0 α - Spre (a0 - 1) α) - mu * Kexp a0 b0 β) -
          ((kap z : ℂ) * model (Vz z) a0 b0 ((a' : ℝ) / (q' : ℝ) + β) - mu * Kexp a0 b0 β) := by ring
      rw [e]
      have := norm_sub_le ((Spre b0 α - Spre (a0 - 1) α) - mu * Kexp a0 b0 β)
        ((kap z : ℂ) * model (Vz z) a0 b0 ((a' : ℝ) / (q' : ℝ) + β) - mu * Kexp a0 b0 β)
      linarith
    · have hq'r : (0 : ℝ) < q' := by exact_mod_cast hq'1
      have hfar := model_far z a0 b0 α (1 / (2 * (q' : ℝ))) hz (by positivity) (by
        intro k
        have h1 := fhat_far (Vz z) q' a' (k - (Vz z : ℤ) * k0) hq'1 hcop hdv
        have e : (Vz z : ℝ) * α - (k : ℝ) = ((Vz z : ℝ) * ((a' : ℝ) / (q' : ℝ)) -
            (((k - (Vz z : ℤ) * k0 : ℤ)) : ℝ)) + (Vz z : ℝ) * β := by
          rw [hαeq]; push_cast; ring
        rw [e]
        have h2 : |(Vz z : ℝ) * β| ≤ 1 / (2 * (q' : ℝ)) := by
          rw [abs_mul, abs_of_pos hVr]
          have h5 : (Vz z : ℝ) * |β| ≤ L * (L ^ 30 / h) :=
            mul_le_mul hV hβL (abs_nonneg _) (by linarith)
          have h6 : L * (L ^ 30 / h) ≤ 1 / (2 * (q' : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hpos (by positivity)]
            have : L * L ^ 30 * (2 * (q' : ℝ)) ≤ L * L ^ 30 * (2 * L ^ 30) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have e : L * L ^ 30 * (2 * L ^ 30) = 2 * L ^ 61 := by ring
            linarith
          linarith
        have h3 := abs_sub_abs_le_abs_sub ((Vz z : ℝ) * ((a' : ℝ) / (q' : ℝ)) -
            (((k - (Vz z : ℤ) * k0 : ℤ)) : ℝ)) (-((Vz z : ℝ) * β))
        rw [abs_neg, sub_neg_eq_add] at h3
        have e7 : 1 / (q' : ℝ) = 1 / (2 * (q' : ℝ)) + 1 / (2 * (q' : ℝ)) := by field_simp; ring
        linarith)
      have e8 : (Vz z : ℝ) / (1 / (2 * (q' : ℝ))) ≤ 10 * (L ^ 62 * s) := by
        rw [div_div_eq_mul_div, div_one]
        have : (Vz z : ℝ) * (2 * (q' : ℝ)) ≤ L * (2 * L ^ 30) :=
          mul_le_mul hV (by linarith) (by positivity) (by linarith)
        have e : L * (2 * L ^ 30) = 2 * L ^ 31 := by ring
        have : 0 ≤ L ^ 62 * s := by positivity
        linarith
      refine ⟨mu * Kexp a0 b0 β, ?_, ?_⟩
      · by_cases hmz : ArithmeticFunction.moebius q' = 0
        · rw [hmu, hmz]; simpa using hDnn
        have hsq : Squarefree q' := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmz
        have hmem : q' ∈ Qset z (Qcut h) := by
          unfold Qset
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hq'1, le_trans hq'q hqI.2⟩, hsq, hdv⟩
        have hKk : Kexp a0 b0 β = Kexp a0 b0 (α - (a' : ℝ) / (q' : ℝ)) := by
          have e : α - (a' : ℝ) / (q' : ℝ) = β + (k0 : ℝ) := by rw [hαeq]; ring
          rw [e, fhat_Kexp_per]
        have hnorm : ‖mu * Kexp a0 b0 β‖ ^ 2 ≤
            ‖Kexp a0 b0 (α - (a' : ℝ) / (q' : ℝ))‖ ^ 2 / (Nat.totient q' : ℝ) ^ 2 := by
          rw [← hKk, hmu, norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
          have hμ : |((ArithmeticFunction.moebius q' : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hφ : (0 : ℝ) < (Nat.totient q' : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (by omega)
          rw [mul_pow, div_pow, div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have h0 : |((ArithmeticFunction.moebius q' : ℤ) : ℝ)| ^ 2 ≤ 1 :=
            pow_le_one₀ (abs_nonneg _) hμ
          exact mul_le_of_le_one_left (sq_nonneg _) h0
        refine le_trans hnorm (le_trans ?_ (Finset.single_le_sum (f := fun q => ∑ a ∈ Finset.range q,
          ‖Kexp a0 b0 (α - (a : ℝ) / (q : ℝ))‖ ^ 2 / (Nat.totient q : ℝ) ^ 2) ?_ hmem))
        · exact Finset.single_le_sum (f := fun a : ℕ =>
            ‖Kexp a0 b0 (α - (a : ℝ) / (q' : ℝ))‖ ^ 2 / (Nat.totient q' : ℝ) ^ 2)
            (fun a _ => by positivity) (Finset.mem_range.mpr ha'q)
        · intro q _; apply Finset.sum_nonneg; intro a _; positivity
      · rw [hsplit]
        have e : Spre b0 α - Spre (a0 - 1) α - (kap z : ℂ) * model (Vz z) a0 b0 α - mu * Kexp a0 b0 β =
            ((Spre b0 α - Spre (a0 - 1) α) - mu * Kexp a0 b0 β) -
            (kap z : ℂ) * model (Vz z) a0 b0 α := by ring
        rw [e]
        have := norm_sub_le ((Spre b0 α - Spre (a0 - 1) α) - mu * Kexp a0 b0 β)
          ((kap z : ℂ) * model (Vz z) a0 b0 α)
        linarith

-- @@ moment

theorem moment_pw_nonneg (m : ℕ) : 0 ≤ pw m := by
  unfold pw
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · exact le_refl _

theorem moment_sub_sum (N : ℕ) (S : Finset ℕ) (f g : ℕ → ℝ) (hS : S ⊆ Finset.range N)
    (hg : ∀ m, g m = if m ∈ S then f m else 0) :
    ∑ m ∈ Finset.range N, g m ^ 2 = ∑ m ∈ S, f m ^ 2 := by
  rw [← Finset.sum_subset hS]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [hg, if_pos hm]
  · intro m _ hm
    rw [hg, if_neg hm]
    ring

theorem moment_classes (N q lo hi : ℕ) (g : ℕ → ℝ) (hS : Finset.Icc lo hi ⊆ Finset.range N)
    (hg : ∀ m, g m = if m ∈ Finset.Icc lo hi then pw m else 0) :
    ∑ r ∈ Finset.range q, (∑ m ∈ (Finset.range N).filter (fun m => (Nat.mod m q) = r), |g m|) ^ 2 =
    ∑ r ∈ Finset.range q, (∑ m ∈ (Finset.Icc lo hi).filter (fun m => (Nat.mod m q) = r), pw m) ^ 2 := by
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  rw [← Finset.sum_subset (Finset.filter_subset_filter _ hS)]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [hg, if_pos (Finset.mem_filter.mp hm).1, abs_of_nonneg (moment_pw_nonneg m)]
  · intro m hm hm'
    have hn : m ∉ Finset.Icc lo hi := fun h => hm' (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hm).2⟩)
    rw [hg, if_neg hn, abs_zero]

theorem moment_dft_u (z : ℝ) (a0 b0 N : ℕ) (u : ℕ → ℝ) (hN : b0 < N)
    (hu : ∀ t, u t = if t ∈ Finset.Icc a0 b0 then Fw z t else 0) (j : ℕ) :
    dft N u j = fhat z a0 b0 ((j : ℝ) / (N : ℝ)) := by
  have hsub : Finset.Icc a0 b0 ⊆ Finset.range N := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  unfold dft fhat
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro t ht
    rw [hu, if_pos ht, mul_div_assoc]
  · intro t _ ht
    rw [hu, if_neg ht]
    simp

theorem moment_convM (z : ℝ) (a0 b0 N lo hi n : ℕ) (u g : ℕ → ℝ)
    (hu : ∀ t, u t = if t ∈ Finset.Icc a0 b0 then Fw z t else 0)
    (hg : ∀ m, g m = if m ∈ Finset.Icc lo hi then pw m else 0)
    (hbn : b0 ≤ n) (hnN : n < N) (hlo : lo + b0 ≤ n) (hhi : n ≤ hi) :
    devM z a0 b0 n = ∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + N - t) N)) := by
  have hsub : Finset.Icc a0 b0 ⊆ Finset.range N := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · unfold devM
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_Icc.mp ht
    have e1 : (Nat.mod (n + N - t) N) = n - t := by
      calc
        Nat.mod (n + N - t) N = Nat.mod ((n - t) + N) N :=
          congrArg (fun m : ℕ => Nat.mod m N) (by omega)
        _ = Nat.mod (n - t) N := Nat.add_mod_right _ _
        _ = n - t := Nat.mod_eq_of_lt (by omega)
    rw [hu, if_pos ht, e1, hg, if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  · intro t _ ht
    rw [hu, if_neg ht, zero_mul]

theorem moment_convP (z : ℝ) (a0 b0 N lo hi n : ℕ) (u g : ℕ → ℝ)
    (hu : ∀ t, u t = if t ∈ Finset.Icc a0 b0 then Fw z t else 0)
    (hg : ∀ m, g m = if m ∈ Finset.Icc lo hi then pw m else 0)
    (hiN : hi < N) (hlo : lo ≤ n) (hhi : n + b0 ≤ hi) :
    devP z a0 b0 n = ∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + t) N)) := by
  have hsub : Finset.Icc a0 b0 ⊆ Finset.range N := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · unfold devP
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_Icc.mp ht
    have e1 : (Nat.mod (n + t) N) = n + t := Nat.mod_eq_of_lt (by omega)
    rw [hu, if_pos ht, e1, hg, if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  · intro t _ ht
    rw [hu, if_neg ht, zero_mul]

theorem moment_swap (J Q : Finset ℕ) (R : ℕ → Finset ℕ) (k : ℕ → ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (G : ℕ → ℝ) (E N : ℝ) :
    N * ∑ j ∈ J, (2 * (∑ q ∈ Q, ∑ a ∈ R q, k j q a / c q) + E) * G j =
      2 * ∑ q ∈ Q, (1 / c q) * (N * ∑ j ∈ J, (∑ a ∈ R q, k j q a) * G j) +
        E * (N * ∑ j ∈ J, G j) := by
  have eA : ∀ j, (2 * (∑ q ∈ Q, ∑ a ∈ R q, k j q a / c q) + E) * G j =
      2 * ∑ q ∈ Q, (1 / c q) * ((∑ a ∈ R q, k j q a) * G j) + E * G j := by
    intro j
    rw [add_mul, mul_assoc, Finset.sum_mul]
    congr 2
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_div]
    ring
  have eB : ∀ q, (1 / c q) * (N * ∑ j ∈ J, (∑ a ∈ R q, k j q a) * G j) =
      N * ∑ j ∈ J, (1 / c q) * ((∑ a ∈ R q, k j q a) * G j) := by
    intro q
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have eC : ∑ q ∈ Q, (1 / c q) * (N * ∑ j ∈ J, (∑ a ∈ R q, k j q a) * G j) =
      N * ∑ j ∈ J, ∑ q ∈ Q, (1 / c q) * ((∑ a ∈ R q, k j q a) * G j) := by
    rw [Finset.sum_congr rfl (fun q _ => eB q), ← Finset.mul_sum, Finset.sum_comm]
  rw [eC, Finset.sum_congr rfl (fun j _ => eA j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring


theorem second_moment : ∀ ε : ℝ, 0 < ε → ∃ C h0 : ℝ, 1 ≤ C ∧ 0 < h0 ∧ ∀ (M h z : ℝ), h0 ≤ h →
    M ^ ε ≤ h → h ≤ M / 10 → 2 ≤ z → (Vz z : ℝ) ≤ Real.log h →
    ∀ a0 b0 : ℕ, 1 ≤ a0 → b0 ≤ Nat.floor h →
    (∑ n ∈ NSet M h, devM z a0 b0 n ^ 2) ≤ C * h ^ 3 / z ∧
    (∑ n ∈ NSet M h, devP z a0 b0 n ^ 2) ≤ C * h ^ 3 / z := by
  intro ε hε
  obtain ⟨CW, hW, hCW, hhW, hWc⟩ := window_classes ε hε
  obtain ⟨CS, hS0, hCS, hhS, hWs⟩ := window_sq ε hε
  obtain ⟨hF, hhF, hFb⟩ := fhat_bound
  obtain ⟨CQ, hCQ, hQ⟩ := qset_sum
  have hCpos : 0 < 2 * CW * CQ := by positivity
  refine ⟨2 * CW * CQ + 6 * CS + 1, max (max hW hS0) (max hF (Real.exp 1)), by linarith,
    lt_of_lt_of_le hhW (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro M h z hh hMh hhM hz hV a0 b0 ha0 hb0
  have h1 : hW ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hh
  have h2 : hS0 ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hh
  have h3 : hF ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hh
  have h4 : Real.exp 1 ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hh
  have hpos : 0 < h := lt_of_lt_of_le (Real.exp_pos 1) h4
  have hL : 1 ≤ Real.log h := by
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hz0 : 0 < z := by linarith
  have hzL : z ≤ 3 * Real.log h := by
    have := z_le_V z hz
    linarith
  have hfl : Nat.floor h ≤ Nat.ceil (M - h) := by
    have a1 : (Nat.floor h : ℝ) ≤ h := Nat.floor_le hpos.le
    have a2 : M - h ≤ (Nat.ceil (M - h) : ℝ) := Nat.le_ceil _
    have a3 : h ≤ M - h := by linarith
    exact_mod_cast le_trans a1 (le_trans a3 a2)
  have hlo_eq : winLo M h = Nat.ceil (M - h) - Nat.floor h := rfl
  have hhi_eq : winHi M h = Nat.floor (M + h) + Nat.floor h := rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (Qcut h).factorial * (winHi M h + 1) := ⟨_, rfl⟩
  have hfac := Nat.factorial_pos (Qcut h)
  have hHiN : winHi M h < N := by
    rw [hN]
    nlinarith
  have hN1 : 1 ≤ N := by omega
  have hqN : ∀ q ∈ Qset z (Qcut h), q ∣ N := by
    intro q hq
    simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq
    rw [hN]
    exact Dvd.dvd.mul_right (Nat.dvd_factorial (by omega) hq.1.2) _
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ t, u t = if t ∈ Finset.Icc a0 b0 then Fw z t else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ m,
      g m = if m ∈ Finset.Icc (winLo M h) (winHi M h) then pw m else 0 := ⟨_, fun _ => rfl⟩
  have hbN : b0 < N := by omega
  have hwsub : Finset.Icc (winLo M h) (winHi M h) ⊆ Finset.range N := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  have hNS : NSet M h ⊆ Finset.range N := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    rw [Finset.mem_range]
    omega
  -- spectral bound
  have hSB : (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖dft N u j‖ ^ 2 * ‖dft N g j‖ ^ 2 ≤
      (2 * CW * CQ + 6 * CS + 1) * h ^ 3 / z := by
    have step1 : (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖dft N u j‖ ^ 2 * ‖dft N g j‖ ^ 2 ≤
        (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
          (2 * (∑ q ∈ Qset z (Qcut h), ∑ a ∈ Finset.range q,
            ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2 / (Nat.totient q : ℝ) ^ 2) +
            2 * (h / Real.log h ^ 2) ^ 2) * ‖dft N g j‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [moment_dft_u z a0 b0 N u hbN hu j]
      exact hFb h z a0 b0 _ h3 hz hV ha0 hb0
    rw [moment_swap (Finset.range N) (Qset z (Qcut h)) (fun q => Finset.range q)
      (fun j q a => ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2)
      (fun q => (Nat.totient q : ℝ) ^ 2) (fun j => ‖dft N g j‖ ^ 2)
      (2 * (h / Real.log h ^ 2) ^ 2) (1 / (N : ℝ))] at step1
    have hq : ∀ q ∈ Qset z (Qcut h), (1 / (Nat.totient q : ℝ) ^ 2) *
        ((1 / (N : ℝ)) * ∑ j ∈ Finset.range N, (∑ a ∈ Finset.range q,
          ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2) * ‖dft N g j‖ ^ 2) ≤
        CW * h ^ 3 * ((q : ℝ) / (Nat.totient q : ℝ) ^ 3) := by
      intro q hq
      have hq' := hq
      simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq'
      obtain ⟨⟨hq1, hqQ⟩, hsq, _⟩ := hq'
      have hφ : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have ha := arc_shift N q a0 b0 g hq1 (hqN q hq) hbN
      rw [moment_classes N q _ _ g hwsub hg] at ha
      have hcl := hWc M h h1 hMh hhM q hq1 hsq hqQ
      have hcard : ((Finset.Icc a0 b0).card : ℝ) ≤ h := by
        rw [Nat.card_Icc]
        have e1 : b0 + 1 - a0 ≤ b0 := by omega
        have e2 : ((b0 + 1 - a0 : ℕ) : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast e1
        have e3 : (b0 : ℝ) ≤ (Nat.floor h : ℝ) := by exact_mod_cast hb0
        linarith [Nat.floor_le hpos.le (a := h)]
      have hcl0 : 0 ≤ ∑ r ∈ Finset.range q,
          (∑ m ∈ (Finset.Icc (winLo M h) (winHi M h)).filter (fun m => (Nat.mod m q) = r), pw m) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hX := le_trans ha (mul_le_mul (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg q))
        hcl hcl0 (by positivity))
      calc (1 / (Nat.totient q : ℝ) ^ 2) * ((1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
            (∑ a ∈ Finset.range q,
              ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2) * ‖dft N g j‖ ^ 2)
          ≤ (1 / (Nat.totient q : ℝ) ^ 2) * (h * (q : ℝ) * (CW * h ^ 2 / (Nat.totient q : ℝ))) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = CW * h ^ 3 * ((q : ℝ) / (Nat.totient q : ℝ) ^ 3) := by
            field_simp
    have hsum : ∑ q ∈ Qset z (Qcut h), (1 / (Nat.totient q : ℝ) ^ 2) *
        ((1 / (N : ℝ)) * ∑ j ∈ Finset.range N, (∑ a ∈ Finset.range q,
          ‖Kexp a0 b0 ((j : ℝ) / (N : ℝ) - (a : ℝ) / (q : ℝ))‖ ^ 2) * ‖dft N g j‖ ^ 2) ≤
        CW * h ^ 3 * (CQ / z) := by
      refine le_trans (Finset.sum_le_sum hq) ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hQ z _ hz) (by positivity)
    have hP : (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ‖dft N g j‖ ^ 2 =
        ∑ m ∈ Finset.Icc (winLo M h) (winHi M h), pw m ^ 2 := by
      rw [parseval_l2 N g hN1]
      exact moment_sub_sum N _ pw g hwsub hg
    have hL3 : z ≤ 3 * Real.log h ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hL) (by positivity : (0 : ℝ) ≤ Real.log h ^ 2 + Real.log h)]
    have hE : 2 * (h / Real.log h ^ 2) ^ 2 *
        ∑ m ∈ Finset.Icc (winLo M h) (winHi M h), pw m ^ 2 ≤ 6 * CS * h ^ 3 / z := by
      have hLp : 0 < Real.log h := by linarith
      refine le_trans (mul_le_mul_of_nonneg_left (hWs M h h2 hMh hhM) (by positivity)) ?_
      have e : 2 * (h / Real.log h ^ 2) ^ 2 * (CS * h * Real.log h) =
          (2 * CS * h ^ 3) * (1 / Real.log h ^ 3) := by
        field_simp
      rw [e]
      have e2 : 1 / Real.log h ^ 3 ≤ 3 / z := by
        rw [div_le_div_iff₀ (by positivity) hz0]
        linarith
      calc (2 * CS * h ^ 3) * (1 / Real.log h ^ 3) ≤ (2 * CS * h ^ 3) * (3 / z) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = 6 * CS * h ^ 3 / z := by ring
    rw [hP] at step1
    have hh3 : 0 ≤ h ^ 3 / z := by positivity
    have eC : (2 * CW * CQ + 6 * CS + 1) * h ^ 3 / z =
        2 * (CW * h ^ 3 * (CQ / z)) + 6 * CS * h ^ 3 / z + h ^ 3 / z := by ring
    rw [eC]
    linarith
  constructor
  · have hM : (∑ n ∈ NSet M h, devM z a0 b0 n ^ 2) ≤
        ∑ n ∈ Finset.range N, (∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + N - t) N))) ^ 2 := by
      calc (∑ n ∈ NSet M h, devM z a0 b0 n ^ 2)
          = ∑ n ∈ NSet M h, (∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + N - t) N))) ^ 2 := by
            apply Finset.sum_congr rfl
            intro n hn
            have hn' := Finset.mem_Icc.mp hn
            rw [moment_convM z a0 b0 N (winLo M h) (winHi M h) n u g hu hg (by omega) (by omega)
              (by omega) (by omega)]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hNS (fun _ _ _ => sq_nonneg _)
    rw [parseval_conv N u g hN1] at hM
    exact le_trans hM hSB
  · have hM : (∑ n ∈ NSet M h, devP z a0 b0 n ^ 2) ≤
        ∑ n ∈ Finset.range N, (∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + t) N))) ^ 2 := by
      calc (∑ n ∈ NSet M h, devP z a0 b0 n ^ 2)
          = ∑ n ∈ NSet M h, (∑ t ∈ Finset.range N, u t * g ((Nat.mod (n + t) N))) ^ 2 := by
            apply Finset.sum_congr rfl
            intro n hn
            have hn' := Finset.mem_Icc.mp hn
            rw [moment_convP z a0 b0 N (winLo M h) (winHi M h) n u g hu hg hHiN (by omega)
              (by omega)]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hNS (fun _ _ _ => sq_nonneg _)
    rw [parseval_corr N u g hN1] at hM
    exact le_trans hM hSB

-- @@ count

theorem count_pw_nonneg (m : ℕ) : 0 ≤ pw m := by
  unfold pw
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · exact le_rfl

theorem count_log_aux (h : ℝ) (hh : 10000 ≤ h) :
    (2 * Real.log h + 1) * (1 + Real.sqrt h) ≤ h := by
  have hh0 : 0 ≤ h := by linarith
  set r := Real.sqrt h with hr
  set s := Real.sqrt r with hs
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = h := Real.sq_sqrt hh0
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0
  have hr100 : 100 ≤ r := by
    rw [hr]; apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have hs10 : 10 ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have hspos : 0 < s := by linarith
  have hlog : Real.log h = 4 * Real.log s := by
    rw [← hr2, ← hs2, ← pow_mul, Real.log_pow]; norm_num
  have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hspos
  rw [hlog, ← hr2, ← hs2]
  have h1 : (2 * (4 * Real.log s) + 1) ≤ 8 * s := by linarith
  have h2 : 0 ≤ 1 + s ^ 2 := by positivity
  calc (2 * (4 * Real.log s) + 1) * (1 + s ^ 2) ≤ 8 * s * (1 + s ^ 2) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ ≤ (s ^ 2) ^ 2 := by nlinarith [mul_pos hspos hspos, pow_pos hspos 3]

theorem count_num1 (CP C' u h r : ℝ) (hCP : 0 < CP) (hC : 64 * CP ≤ C') (hu : 1 ≤ u) (hh : 0 < h)
    (_hr : 0 ≤ r) (hsm : u ^ 7 * (1 + r) ≤ h) :
    2 * u ^ 6 * (CP * (h / u ^ 9 + 1 + r)) ≤ C' * h / u / 16 := by
  have hu0 : 0 < u := by linarith
  have hu9 : 0 < u ^ 9 := by positivity
  have e : 2 * u ^ 6 * (CP * (h / u ^ 9 + 1 + r)) =
      (2 * CP * h * u ^ 6 + 2 * CP * u ^ 8 * (u ^ 7 * (1 + r))) / u ^ 9 := by
    field_simp; ring
  rw [e, div_le_div_iff₀ hu9 (by positivity)]
  have hu68 : u ^ 6 ≤ u ^ 8 := pow_le_pow_right₀ hu (by norm_num)
  have hA : 2 * CP * h * u ^ 6 ≤ 2 * CP * h * u ^ 8 :=
    mul_le_mul_of_nonneg_left hu68 (by positivity)
  have hB : 2 * CP * u ^ 8 * (u ^ 7 * (1 + r)) ≤ 2 * CP * u ^ 8 * h :=
    mul_le_mul_of_nonneg_left hsm (by positivity)
  have hC2 : 4 * CP * h * u ^ 8 * (u * 16) ≤ C' * h * u ^ 9 := by
    have : 4 * CP * h * u ^ 8 * (u * 16) = (64 * CP) * (h * u ^ 9) := by ring
    have h3 : 64 * CP * (h * u ^ 9) ≤ C' * (h * u ^ 9) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    rw [this]; linarith
  have e2 : C' * h / u / 16 * u ^ 9 = C' * h * u ^ 8 / 16 := by field_simp
  have e3 : C' * h / u * u ^ 9 = C' * h * u ^ 8 := by field_simp
  nlinarith [hu9]

theorem count_num2 (CA C' u h z : ℝ) (K : ℕ) (hCA : 0 < CA) (hC1 : 1 ≤ C') (hC : 384 * CA ≤ C')
    (hu : 1 ≤ u) (hh : 0 < h) (hz : u ^ 12 = z) (hK : (K : ℝ) < u ^ 9 + 1) :
    ((K + 1 : ℕ) : ℝ) * (2 * ((CA * h ^ 3 / z) / (C' * h / u / 8) ^ 2)) ≤ C' * h / u := by
  have hu0 : 0 < u := by linarith
  have hC0 : 0 < C' := by linarith
  subst hz
  have hK3 : ((K + 1 : ℕ) : ℝ) ≤ 3 * u ^ 9 := by
    push_cast
    have : 1 ≤ u ^ 9 := one_le_pow₀ hu
    linarith
  have e : 2 * ((CA * h ^ 3 / u ^ 12) / (C' * h / u / 8) ^ 2) = 128 * CA * h / (C' ^ 2 * u ^ 10) := by
    field_simp; ring
  rw [e]
  have hC3 : 384 * CA ≤ C' ^ 3 := by
    have : C' ≤ C' ^ 3 := by nlinarith
    linarith
  calc ((K + 1 : ℕ) : ℝ) * (128 * CA * h / (C' ^ 2 * u ^ 10))
      ≤ 3 * u ^ 9 * (128 * CA * h / (C' ^ 2 * u ^ 10)) :=
        mul_le_mul_of_nonneg_right hK3 (by positivity)
    _ = (384 * CA) * h / (C' ^ 2 * u) := by field_simp; ring
    _ ≤ C' ^ 3 * h / (C' ^ 2 * u) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hC3 hh.le
    _ = C' * h / u := by field_simp

theorem count_diff (k H K : ℕ) (h u : ℝ) (hK : 0 < K) (hH : (H : ℝ) ≤ h) (hu : 0 < u)
    (hKu : u ^ 9 ≤ (K : ℝ)) :
    ((((k + 1) * H / K + 1 - (k * H / K + 1)) : ℕ) : ℝ) ≤ h / u ^ 9 + 1 := by
  set a := k * H / K with ha
  set b := (k + 1) * H / K with hb
  have hab : a ≤ b := Nat.div_le_div_right (Nat.mul_le_mul_right H (Nat.le_succ k))
  have e1 : b + 1 - (a + 1) = b - a := by omega
  rw [e1, Nat.cast_sub hab]
  have hbK : b * K ≤ (k + 1) * H := Nat.div_mul_le_self _ _
  have haK : k * H < (a + 1) * K := by
    have := Nat.div_add_mod (k * H) K
    have hm := Nat.mod_lt (k * H) hK
    rw [ha]; nlinarith
  have hbK' : (b : ℝ) * K ≤ ((k : ℝ) + 1) * H := by exact_mod_cast hbK
  have haK' : (k : ℝ) * H < ((a : ℝ) + 1) * K := by exact_mod_cast haK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hu9 : 0 < u ^ 9 := by positivity
  have key : ((b : ℝ) - a) * K < (h / u ^ 9 + 1) * K := by
    have h1 : h ≤ h / u ^ 9 * K := by
      have hh0 : 0 ≤ h := le_trans (Nat.cast_nonneg H) hH
      calc h = h / u ^ 9 * u ^ 9 := by field_simp
        _ ≤ h / u ^ 9 * K := mul_le_mul_of_nonneg_left hKu (by positivity)
    nlinarith
  exact (lt_of_mul_lt_mul_right key hK0.le).le

theorem count_sum_eq (A : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ t ∈ Finset.Icc 1 b, A t = ∑ t ∈ Finset.Icc 1 a, A t + ∑ t ∈ Finset.Ioc a b, A t := by
  rw [show (Finset.Icc 1 b) = Finset.Ioc 0 b from Finset.Icc_add_one_left_eq_Ioc 0 b,
    show (Finset.Icc 1 a) = Finset.Ioc 0 a from Finset.Icc_add_one_left_eq_Ioc 0 a]
  rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab]

theorem markov_count : ∀ (S : Finset ℕ) (X : ℕ → ℝ) (θ : ℝ), 0 < θ →
    ((S.filter (fun n => θ < |X n|)).card : ℝ) ≤ (∑ n ∈ S, X n ^ 2) / θ ^ 2 := by
  intro S X θ hθ
  rw [le_div_iff₀ (by positivity)]
  calc ((S.filter (fun n => θ < |X n|)).card : ℝ) * θ ^ 2
      = ∑ n ∈ S.filter (fun n => θ < |X n|), θ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S.filter (fun n => θ < |X n|), X n ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_filter] at hn
        rw [← sq_abs (X n)]
        exact pow_le_pow_left₀ hθ.le hn.2.le 2
    _ ≤ ∑ n ∈ S, X n ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ => sq_nonneg (X n))

theorem grid_cover : ∀ (H K : ℕ) (A B : ℕ → ℝ) (θ : ℝ), 1 ≤ K → (∀ t, 0 ≤ A t) → (∀ t, 0 ≤ B t) →
    (∀ k, k ≤ K → |∑ t ∈ Finset.Icc 1 (k * H / K), (A t - B t)| ≤ θ / 8) →
    (∀ k, k < K → (∑ t ∈ Finset.Ioc (k * H / K) ((k + 1) * H / K), B t) ≤ θ / 16) →
    ∀ a0 b0 : ℕ, 1 ≤ a0 → b0 ≤ H → |∑ t ∈ Finset.Icc a0 b0, (A t - B t)| ≤ θ := by
  intro H K A B θ hK hA hB hgrid hpiece a0 b0 ha0 hb0
  have hθ : 0 ≤ θ := by
    have := hgrid 0 (Nat.zero_le _)
    simp at this
    linarith
  have key : ∀ k, k ≤ K → ∀ b, b ≤ k * H / K →
      |∑ t ∈ Finset.Icc 1 b, (A t - B t)| ≤ 7 * θ / 16 := by
    intro k
    induction k with
    | zero =>
      intro _ b hb
      simp at hb
      subst hb
      simp
      linarith
    | succ k ih =>
      intro hk b hb
      by_cases hbk : b ≤ k * H / K
      · exact ih (by omega) b hbk
      · push Not at hbk
        have hab : k * H / K ≤ (k + 1) * H / K :=
          Nat.div_le_div_right (Nat.mul_le_mul_right H (Nat.le_succ k))
        have g0 := hgrid k (by omega)
        have g1 := hgrid (k + 1) hk
        have hp := hpiece k (by omega)
        rw [count_sum_eq _ (k * H / K) b hbk.le]
        rw [count_sum_eq _ (k * H / K) ((k + 1) * H / K) hab] at g1
        have d1 : ∑ t ∈ Finset.Ioc (k * H / K) b, (A t - B t) =
            ∑ t ∈ Finset.Ioc (k * H / K) b, A t - ∑ t ∈ Finset.Ioc (k * H / K) b, B t :=
          Finset.sum_sub_distrib _ _
        have d2 : ∑ t ∈ Finset.Ioc (k * H / K) ((k + 1) * H / K), (A t - B t) =
            ∑ t ∈ Finset.Ioc (k * H / K) ((k + 1) * H / K), A t -
              ∑ t ∈ Finset.Ioc (k * H / K) ((k + 1) * H / K), B t :=
          Finset.sum_sub_distrib _ _
        rw [d1]
        rw [d2] at g1
        have sub : Finset.Ioc (k * H / K) b ⊆ Finset.Ioc (k * H / K) ((k + 1) * H / K) :=
          Finset.Ioc_subset_Ioc_right hb
        have hA1 : ∑ t ∈ Finset.Ioc (k * H / K) b, A t ≤
            ∑ t ∈ Finset.Ioc (k * H / K) ((k + 1) * H / K), A t :=
          Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => hA t)
        have hB1 : ∑ t ∈ Finset.Ioc (k * H / K) b, B t ≤
            ∑ t ∈ Finset.Ioc (k * H / K) ((k + 1) * H / K), B t :=
          Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => hB t)
        have hA0 : 0 ≤ ∑ t ∈ Finset.Ioc (k * H / K) b, A t := Finset.sum_nonneg (fun t _ => hA t)
        have hB0 : 0 ≤ ∑ t ∈ Finset.Ioc (k * H / K) b, B t := Finset.sum_nonneg (fun t _ => hB t)
        rw [abs_le] at g0 g1 ⊢
        constructor <;> linarith [g0.1, g0.2, g1.1, g1.2]
  have hKH : K * H / K = H := Nat.mul_div_cancel_left H (by omega)
  by_cases hab : a0 ≤ b0
  · have e : ∑ t ∈ Finset.Icc a0 b0, (A t - B t) =
        ∑ t ∈ Finset.Icc 1 b0, (A t - B t) - ∑ t ∈ Finset.Icc 1 (a0 - 1), (A t - B t) := by
      rw [count_sum_eq _ (a0 - 1) b0 (by omega)]
      have : Finset.Icc a0 b0 = Finset.Ioc (a0 - 1) b0 := by
        rw [← Finset.Icc_add_one_left_eq_Ioc]
        congr 1
        omega
      rw [this]
      ring
    rw [e]
    have k1 := key K le_rfl b0 (by omega)
    have k2 := key K le_rfl (a0 - 1) (by omega)
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  · rw [Finset.Icc_eq_empty (by omega)]
    simp
    exact hθ

theorem count_devM_eq (z : ℝ) (a0 b0 n : ℕ) : devM z a0 b0 n = ∑ t ∈ Finset.Icc a0 b0,
    (pw t * pw (n - t) - (if Nat.Coprime t (Vz z) then kap z else 0) * pw (n - t)) := by
  unfold devM Fw
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem count_devP_eq (z : ℝ) (a0 b0 n : ℕ) : devP z a0 b0 n = ∑ t ∈ Finset.Icc a0 b0,
    (pw t * pw (n + t) - (if Nat.Coprime t (Vz z) then kap z else 0) * pw (n + t)) := by
  unfold devP Fw
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem count_piece (z : ℝ) (f : ℕ → ℕ) (a b : ℕ) (hk : 0 ≤ kap z) :
    (∑ t ∈ Finset.Ioc a b, (if Nat.Coprime t (Vz z) then kap z else 0) * pw (f t)) ≤
      kap z * ∑ t ∈ Finset.Icc (a + 1) b, pw (f t) := by
  rw [Finset.Icc_add_one_left_eq_Ioc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_right _ (count_pw_nonneg _)
  split_ifs
  · exact le_rfl
  · exact hk

open Classical in
theorem exception_count : ∀ ε : ℝ, 0 < ε → ∃ C h0 : ℝ, 1 ≤ C ∧ 0 < h0 ∧ ∀ (M h z : ℝ), h0 ≤ h →
    M ^ ε ≤ h → h ≤ M / 10 → 2 ≤ z → (Vz z : ℝ) ≤ Real.log h → ∀ C' : ℝ, C ≤ C' →
    (((NSet M h).filter (fun n => ∃ a0 b0 : ℕ, 1 ≤ a0 ∧ b0 ≤ Nat.floor h ∧
      (C' * h * z ^ (-(1 / 12 : ℝ)) < |devM z a0 b0 n| ∨
        C' * h * z ^ (-(1 / 12 : ℝ)) < |devP z a0 b0 n|))).card : ℝ) ≤
      C' * h * z ^ (-(1 / 12 : ℝ)) := by
  intro ε hε
  obtain ⟨CP, hP0, hCP, hhP, hP⟩ := short_window ε hε
  obtain ⟨CA, hA0, hCA, hhA, hA⟩ := second_moment ε hε
  have hCA0 : 0 < CA := by linarith
  refine ⟨max 1 (max (64 * CP) (384 * CA)), max (max hP0 hA0) 10000, le_max_left _ _,
    lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro M h z hh hMh hhM hz hV C' hC'
  have hhP' : hP0 ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hh
  have hhA' : hA0 ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hh
  have hh4 : 10000 ≤ h := le_trans (le_max_right _ _) hh
  have hpos : 0 < h := by linarith
  have hC1 : 1 ≤ C' := le_trans (le_max_left _ _) hC'
  have hCPle : 64 * CP ≤ C' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC'
  have hCAle : 384 * CA ≤ C' := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC'
  have hz0 : 0 < z := by linarith
  set u := z ^ ((1 : ℝ) / 12) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow (by linarith) (by norm_num)
  have hu0 : 0 < u := by linarith
  have hz12 : u ^ 12 = z := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  have hzneg : z ^ (-(1 / 12 : ℝ)) = 1 / u := by
    rw [Real.rpow_neg hz0.le, hu]; exact (one_div _).symm
  rw [hzneg]
  have hθe : C' * h * (1 / u) = C' * h / u := by ring
  rw [hθe]
  set θ := C' * h / u with hθ
  have hθpos : 0 < θ := by positivity
  set H := Nat.floor h with hH
  have hHh : (H : ℝ) ≤ h := Nat.floor_le hpos.le
  have hu9 : 0 < u ^ 9 := by positivity
  set K := Nat.ceil (u ^ 9) with hK
  have hKge : u ^ 9 ≤ (K : ℝ) := Nat.le_ceil _
  have hKlt : (K : ℝ) < u ^ 9 + 1 := Nat.ceil_lt_add_one hu9.le
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le hu9 hKge
    exact_mod_cast this
  have hzlog : z ≤ 2 * Real.log h + 1 := by have := z_le_V z hz; linarith
  have hsmall := count_log_aux h hh4
  have hu7 : u ^ 7 ≤ z := by rw [← hz12]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hsq0 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg _
  have hsm : u ^ 7 * (1 + Real.sqrt h) ≤ h := by
    have : u ^ 7 * (1 + Real.sqrt h) ≤ (2 * Real.log h + 1) * (1 + Real.sqrt h) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hsqrt_z : Real.sqrt z = u ^ 6 := by
    rw [← hz12, show u ^ 12 = (u ^ 6) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hkap := kap_le z hz
  rw [hsqrt_z] at hkap
  have hkap0 : 0 ≤ kap z := by unfold kap; positivity
  have hbk : ∀ k, k ≤ K → k * H / K ≤ H := fun k hk =>
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right H hk)
  have hnum := count_num1 CP C' u h (Real.sqrt h) (by linarith) hCPle hu1 hpos hsq0 hsm
  have hpieceM : ∀ n ∈ NSet M h, ∀ k, k < K →
      (∑ t ∈ Finset.Ioc (k * H / K) ((k + 1) * H / K),
        (if Nat.Coprime t (Vz z) then kap z else 0) * pw (n - t)) ≤ θ / 16 ∧
      (∑ t ∈ Finset.Ioc (k * H / K) ((k + 1) * H / K),
        (if Nat.Coprime t (Vz z) then kap z else 0) * pw (n + t)) ≤ θ / 16 := by
    intro n hn k hk
    obtain ⟨w1, w2⟩ := hP M h hhP' hMh hhM n hn (k * H / K + 1) ((k + 1) * H / K) (Nat.le_add_left 1 _)
      (hbk (k + 1) hk)
    have hd := count_diff k H K h u (by omega) hHh hu0 hKge
    have bound : ∀ X : ℝ,
        X ≤ CP * ((((k + 1) * H / K + 1 - (k * H / K + 1) : ℕ) : ℝ) + Real.sqrt h) →
        kap z * X ≤ θ / 16 := by
      intro X hX
      have hX' : X ≤ CP * (h / u ^ 9 + 1 + Real.sqrt h) :=
        le_trans hX (mul_le_mul_of_nonneg_left (by linarith) hCP.le)
      have hnn : 0 ≤ CP * (h / u ^ 9 + 1 + Real.sqrt h) :=
        mul_nonneg hCP.le (by positivity)
      calc kap z * X ≤ kap z * (CP * (h / u ^ 9 + 1 + Real.sqrt h)) :=
            mul_le_mul_of_nonneg_left hX' hkap0
        _ ≤ 2 * u ^ 6 * (CP * (h / u ^ 9 + 1 + Real.sqrt h)) :=
            mul_le_mul_of_nonneg_right hkap hnn
        _ ≤ θ / 16 := hnum
    exact ⟨le_trans (count_piece z (fun t => n - t) _ _ hkap0) (bound _ w1),
      le_trans (count_piece z (fun t => n + t) _ _ hkap0) (bound _ w2)⟩
  have hBnn : ∀ (g : ℕ → ℕ) (t : ℕ),
      0 ≤ (if Nat.Coprime t (Vz z) then kap z else 0) * pw (g t) := by
    intro g t
    apply mul_nonneg _ (count_pw_nonneg _)
    split_ifs
    · exact hkap0
    · exact le_rfl
  set f1 : ℕ → Finset ℕ := fun k =>
    (NSet M h).filter (fun n => θ / 8 < |devM z 1 (k * H / K) n|) with hf1
  set f2 : ℕ → Finset ℕ := fun k =>
    (NSet M h).filter (fun n => θ / 8 < |devP z 1 (k * H / K) n|) with hf2
  have hsub : (NSet M h).filter (fun n => ∃ a0 b0 : ℕ, 1 ≤ a0 ∧ b0 ≤ H ∧
      (θ < |devM z a0 b0 n| ∨ θ < |devP z a0 b0 n|)) ⊆
      (Finset.range (K + 1)).biUnion (fun k => f1 k ∪ f2 k) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnN, a0, b0, ha0, hb0, hbad⟩ := hn
    by_contra hnot
    have hgood : ∀ k, k ≤ K → |devM z 1 (k * H / K) n| ≤ θ / 8 ∧
        |devP z 1 (k * H / K) n| ≤ θ / 8 := by
      intro k hk
      constructor
      · by_contra hc
        push Not at hc
        apply hnot
        rw [Finset.mem_biUnion]
        exact ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hnN, hc⟩)⟩
      · by_contra hc
        push Not at hc
        apply hnot
        rw [Finset.mem_biUnion]
        exact ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hnN, hc⟩)⟩
    have gM := grid_cover H K (fun t => pw t * pw (n - t))
      (fun t => (if Nat.Coprime t (Vz z) then kap z else 0) * pw (n - t)) θ hK1
      (fun t => mul_nonneg (count_pw_nonneg _) (count_pw_nonneg _))
      (fun t => hBnn (fun t => n - t) t)
      (fun k hk => by rw [← count_devM_eq]; exact (hgood k hk).1)
      (fun k hk => (hpieceM n hnN k hk).1) a0 b0 ha0 hb0
    have gP := grid_cover H K (fun t => pw t * pw (n + t))
      (fun t => (if Nat.Coprime t (Vz z) then kap z else 0) * pw (n + t)) θ hK1
      (fun t => mul_nonneg (count_pw_nonneg _) (count_pw_nonneg _))
      (fun t => hBnn (fun t => n + t) t)
      (fun k hk => by rw [← count_devP_eq]; exact (hgood k hk).2)
      (fun k hk => (hpieceM n hnN k hk).2) a0 b0 ha0 hb0
    rw [← count_devM_eq] at gM
    rw [← count_devP_eq] at gP
    rcases hbad with h1 | h1 <;> linarith
  set X := (CA * h ^ 3 / z) / (θ / 8) ^ 2 with hX
  have hcard1 : ∀ k ∈ Finset.range (K + 1), ((f1 k).card : ℝ) ≤ X := by
    intro k hk
    have hkK : k ≤ K := by rw [Finset.mem_range] at hk; omega
    refine le_trans (markov_count (NSet M h) (fun n => devM z 1 (k * H / K) n) (θ / 8)
      (by positivity)) ?_
    exact div_le_div_of_nonneg_right
      (hA M h z hhA' hMh hhM hz hV 1 (k * H / K) le_rfl (hbk k hkK)).1 (by positivity)
  have hcard2 : ∀ k ∈ Finset.range (K + 1), ((f2 k).card : ℝ) ≤ X := by
    intro k hk
    have hkK : k ≤ K := by rw [Finset.mem_range] at hk; omega
    refine le_trans (markov_count (NSet M h) (fun n => devP z 1 (k * H / K) n) (θ / 8)
      (by positivity)) ?_
    exact div_le_div_of_nonneg_right
      (hA M h z hhA' hMh hhM hz hV 1 (k * H / K) le_rfl (hbk k hkK)).2 (by positivity)
  have hN : ((Finset.filter (fun n => ∃ a0 b0 : ℕ, 1 ≤ a0 ∧ b0 ≤ H ∧
      (θ < |devM z a0 b0 n| ∨ θ < |devP z a0 b0 n|)) (NSet M h)).card) ≤
      ∑ k ∈ Finset.range (K + 1), ((f1 k).card + (f2 k).card) :=
    le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le
      (Finset.sum_le_sum (fun k _ => Finset.card_union_le _ _)))
  have hN' : ((Finset.filter (fun n => ∃ a0 b0 : ℕ, 1 ≤ a0 ∧ b0 ≤ H ∧
      (θ < |devM z a0 b0 n| ∨ θ < |devP z a0 b0 n|)) (NSet M h)).card : ℝ) ≤
      ∑ k ∈ Finset.range (K + 1), (((f1 k).card : ℝ) + (f2 k).card) := by
    exact_mod_cast hN
  refine le_trans hN' (le_trans (Finset.sum_le_sum (fun k hk =>
    (add_le_add (hcard1 k hk) (hcard2 k hk) : _ ≤ X + X))) ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e : X + X = 2 * X := by ring
  rw [e, hX]
  exact count_num2 CA C' u h z K hCA0 hC1 hCAle hu1 hpos hz12 hKlt

end KcNearPointOrdinary

theorem KcNearPointOrdinary.bundled_comparison : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ (c C : ℝ), 0 < c ∧ 1 ≤ C ∧ ∀ (M h z : ℝ), C ≤ M → M ^ ε ≤ h → h ≤ M / 10 → 2 ≤ z → let V := (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p); (V : ℝ) ≤ Real.log h → let NS := Finset.Icc (Nat.ceil (M - h)) (Nat.floor (M + h)); (∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h → let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let TS' := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t V))); (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2) ≤ C * h ^ 3 / z ∧ (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2) ≤ C * h ^ 3 / z) ∧ ((NS.filter (fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let TS' := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t V))); (|(∑ t ∈ TS, w t * w (n - t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n - t)))| > C * h * z ^ (-c) ∨ |(∑ t ∈ TS, w t * w (n + t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n + t)))| > C * h * z ^ (-c))))).card : ℝ) ≤ C * h * z ^ (-c)) := by
  classical
  intro w d _hd ε hε _hε2
  obtain ⟨C1, h1, hC1, hh1, hA⟩ := KcNearPointOrdinary.second_moment ε hε
  obtain ⟨C2, h2, hC2, hh2, hB⟩ := KcNearPointOrdinary.exception_count ε hε
  have hh0 : 0 < max h1 h2 := lt_of_lt_of_le hh1 (le_max_left _ _)
  refine ⟨1 / 12, max (max C1 C2) ((max h1 h2) ^ ε⁻¹), by norm_num,
    le_trans hC1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro M h z hM hMh hhM hz V hV NS
  have hC1M : C1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hC2M : C2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM0 : 0 ≤ M := le_trans (le_trans zero_le_one hC1) hC1M
  have hpow : (max h1 h2) ^ ε⁻¹ ≤ M := le_trans (le_max_right _ _) hM
  have hbig : max h1 h2 ≤ h := by
    have e1 : ((max h1 h2) ^ ε⁻¹) ^ ε ≤ M ^ ε :=
      Real.rpow_le_rpow (Real.rpow_nonneg hh0.le _) hpow hε.le
    rw [Real.rpow_inv_rpow hh0.le hε.ne'] at e1
    exact le_trans e1 hMh
  have hbig1 : h1 ≤ h := le_trans (le_max_left _ _) hbig
  have hbig2 : h2 ≤ h := le_trans (le_max_right _ _) hbig
  have hVz : (KcNearPointOrdinary.Vz z : ℝ) ≤ Real.log h := hV
  have hCC : max (max C1 C2) ((max h1 h2) ^ ε⁻¹) = max (max C1 C2) ((max h1 h2) ^ ε⁻¹) := rfl
  refine ⟨?_, ?_⟩
  · intro lo hi lc rc _hlo _hlohi _hhi
    obtain ⟨a0, b0, ha0, hb0, hE⟩ := KcNearPointOrdinary.dev_interval z lo hi lc rc (Nat.floor h)
    obtain ⟨hA1, hA2⟩ := hA M h z hbig1 hMh hhM hz hVz a0 b0 ha0 hb0
    have hz0 : 0 < z := by linarith
    have hh3 : 0 ≤ h ^ 3 := by
      have : 0 < h := lt_of_lt_of_le hh1 hbig1
      positivity
    have hCmono : C1 * h ^ 3 / z ≤ max (max C1 C2) ((max h1 h2) ^ ε⁻¹) * h ^ 3 / z := by
      apply div_le_div_of_nonneg_right _ hz0.le
      exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hh3
    refine ⟨?_, ?_⟩
    · have e : (∑ n ∈ NS, ((∑ t ∈ ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))), w t * w (n - t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t V))), w (n - t)))) ^ 2) =
          ∑ n ∈ KcNearPointOrdinary.NSet M h, KcNearPointOrdinary.devM z a0 b0 n ^ 2 := by
        apply Finset.sum_congr rfl
        intro n _
        rw [← (hE n).1]
        rfl
      exact le_trans (le_of_eq e) (le_trans hA1 hCmono)
    · have e : (∑ n ∈ NS, ((∑ t ∈ ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))), w t * w (n + t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t V))), w (n + t)))) ^ 2) =
          ∑ n ∈ KcNearPointOrdinary.NSet M h, KcNearPointOrdinary.devP z a0 b0 n ^ 2 := by
        apply Finset.sum_congr rfl
        intro n _
        rw [← (hE n).2]
        rfl
      exact le_trans (le_of_eq e) (le_trans hA2 hCmono)
  · have hCB : C2 ≤ max (max C1 C2) ((max h1 h2) ^ ε⁻¹) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hcount := hB M h z hbig2 hMh hhM hz hVz _ hCB
    refine le_trans ?_ hcount
    exact_mod_cast Finset.card_le_card (by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      obtain ⟨hnNS, lo, hi, lc, rc, _hlo, _hlohi, _hhi, hbad⟩ := hn
      obtain ⟨a0, b0, ha0, hb0, hE⟩ := KcNearPointOrdinary.dev_interval z lo hi lc rc (Nat.floor h)
      refine ⟨hnNS, a0, b0, ha0, hb0, ?_⟩
      rw [← (hE n).1, ← (hE n).2]
      exact hbad)
