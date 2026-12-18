import Conjectures.Goldbach.KcDeviationNearPointGrh.SingularWheel

open Filter Finset
open KcNearPointWheel
open scoped BigOperators

namespace KcNearPointGrh

/- Adapted from KcDev.SingularWheel.lemma76_interval.
   The lower cutoff is independent of the growing wheel and of the interval length. -/
set_option maxHeartbeats 1000000 in
theorem ordinary_singular_tail :
    ∃ M0 : ℝ, 16 ≤ M0 ∧ ∀ M h : ℝ, M0 ≤ M → Real.sqrt M ≤ h → h ≤ M / 10 →
      ∀ z : ℕ, 8 ≤ z → (z : ℝ) ≤ Real.log (3 * M) →
      ∑ n ∈ (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter Even,
        S n * (sigmaZ z n + 1 / (z : ℝ)) ≤ 100 * Real.exp 18 * h / (z : ℝ) := by
  let θ : ℝ := 1 / 2
  have hθ0 : 0 < θ := by norm_num [θ]
  have hθ1 : θ < 1 := by norm_num [θ]
  have hδ0 : 0 < θ / 20 := by linarith
  have hδ1 : θ / 20 ≤ 1 := by linarith
  let Cprod : ℝ := Real.exp (9 + 2 * 9 / (θ / 20)) * (3 : ℝ) ^ (9 * (θ / 20))
  have hsub_pow : Tendsto (fun M : ℝ => Cprod * M ^ (9 * θ / 20) / M ^ θ) atTop (nhds 0) := by
    have ht : Tendsto (fun M : ℝ => Cprod * M ^ (-(11 * θ / 20))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 11 * θ / 20 by linarith)).const_mul Cprod
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    symm
    rw [mul_div_assoc, ← Real.rpow_sub hM]
    congr 2
    ring
  have log_fourth : Tendsto (fun M : ℝ => (1 + Real.log (3 * M)) ^ 4 / M ^ θ) atTop (nhds 0) := by
    have h1 : Tendsto (fun M : ℝ => Real.log M / M ^ (θ / 4)) atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < θ / 4 by linarith)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun M : ℝ => (1 + Real.log 3) / M ^ (θ / 4)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
    have hsum := (h2.add h1).pow 4
    simp only [zero_add, zero_pow (by norm_num : 4 ≠ 0)] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
    have hMpos : 0 < M := by linarith
    have hden : (M ^ (θ / 4)) ^ 4 = M ^ θ := by
      rw [← Real.rpow_natCast (M ^ (θ / 4)) 4, ← Real.rpow_mul hMpos.le]
      congr 1; ring
    rw [Real.log_mul (by norm_num) hMpos.ne', ← add_div, div_pow, hden]
    congr 2
    ring
  have hev1 := hsub_pow.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hev2 := log_fourth.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hev3 := (tendsto_rpow_atTop hθ0).eventually_ge_atTop (16 : ℝ)
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨max M1 16, le_max_right _ _, ?_⟩
  intro M h hM hroot hhM z hz hzlog
  obtain ⟨h1, h2, h3⟩ := hM1 M ((le_max_left _ _).trans hM)
  have hM16 : 16 ≤ M := (le_max_right _ _).trans hM
  have hMpos : 0 < M := by linarith
  have hscale : M ^ θ ≤ h := by simpa only [θ, ← Real.sqrt_eq_rpow] using hroot
  have hh16 : 16 ≤ h := h3.trans hscale
  have hhpos : 0 < h := by linarith
  have hlg0 : 0 ≤ Real.log (3 * M) := Real.log_nonneg (by linarith)
  have hfour : (1 + Real.log (3 * M)) ^ 4 ≤ h :=
    ((div_lt_one (Real.rpow_pos_of_pos hMpos θ)).mp h2).le.trans hscale
  have hz0 : 0 ≤ (z : ℝ) := by positivity
  have hpowz : (z : ℝ) ^ 2 ≤ (1 + Real.log (3 * M)) ^ 2 :=
    pow_le_pow_left₀ hz0 (by linarith) _
  have hlog_h' : (1 + Real.log (3 * M)) ^ 2 * (z : ℝ) ^ 2 ≤ h := by
    calc
      _ ≤ (1 + Real.log (3 * M)) ^ 2 * (1 + Real.log (3 * M)) ^ 2 :=
        mul_le_mul_of_nonneg_left hpowz (sq_nonneg _)
      _ = (1 + Real.log (3 * M)) ^ 4 := by ring
      _ ≤ h := hfour
  have hh2z : 2 * (z : ℝ) ≤ h := by
    have hz8 : (8 : ℝ) ≤ z := by exact_mod_cast hz
    have hzsq : 2 * (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
    have hle : (1 : ℝ) ≤ (1 + Real.log (3 * M)) ^ 2 := by nlinarith [sq_nonneg (Real.log (3*M))]
    exact hzsq.trans ((le_mul_of_one_le_left (sq_nonneg _) hle).trans hlog_h')
  let A := Nat.ceil M
  let B := Nat.floor (M + h)
  let I := Finset.Icc A B
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hMpos).ne'
  have hB2 : 2 ≤ B := Nat.le_floor (by norm_num; linarith)
  have hB_le : (B : ℝ) ≤ 3 * M := (Nat.floor_le (by linarith)).trans (by linarith)
  have hcard_le : (I.card : ℝ) ≤ 2 * h := by
    have hAB : (B : ℝ) ≤ M + h := Nat.floor_le (by linarith)
    have hMA : M ≤ (A : ℝ) := Nat.le_ceil M
    by_cases hle : A ≤ B
    · have hc : (I.card : ℝ) = (B : ℝ) + 1 - (A : ℝ) := by
        dsimp [I]
        rw [Nat.card_Icc]
        have : A ≤ B + 1 := by omega
        rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
      linarith
    · have hemp : I = ∅ := Finset.Icc_eq_empty hle
      simp [hemp]; linarith
  have hprod_le : ∏ p ∈ B.primesLE, (1 + (9 : ℝ) / (p : ℝ)) ≤ h := by
    have hp := prod_one_add_const_div_prime_le (c := 9) (δ := θ / 20) (by norm_num) hδ0 hδ1 hB2
    have hpow : (B : ℝ) ^ (9 * (θ / 20)) ≤ (3 * M) ^ (9 * (θ / 20)) :=
      Real.rpow_le_rpow (by positivity) hB_le (by positivity)
    rw [Real.mul_rpow (by norm_num) hMpos.le] at hpow
    have hstep : ∏ p ∈ B.primesLE, (1 + (9 : ℝ) / (p : ℝ)) ≤ Cprod * M ^ (9 * θ / 20) := by
      refine hp.trans ?_
      dsimp [Cprod]
      have heq : 9 * (θ / 20) = 9 * θ / 20 := by ring
      rw [heq] at hpow ⊢
      have hexp0 : 0 ≤ Real.exp (9 + 2 * 9 / (θ / 20)) := (Real.exp_pos _).le
      calc
        Real.exp (9 + 2 * 9 / (θ / 20)) * (B : ℝ) ^ (9 * θ / 20)
          ≤ Real.exp (9 + 2 * 9 / (θ / 20)) * ((3 : ℝ) ^ (9 * θ / 20) * M ^ (9 * θ / 20)) :=
            mul_le_mul_of_nonneg_left hpow hexp0
        _ = _ := by ring
    have hlt : Cprod * M ^ (9 * θ / 20) < h := lt_of_lt_of_le ((div_lt_one (Real.rpow_pos_of_pos hMpos θ)).mp h1) hscale
    linarith
  have hsing_sq : ∑ n ∈ I, (CentralSelberg.singular n) ^ 2 ≤ (2 * Real.exp 18 + 1) * h := by
    have hs := sum_Icc_singular_sq_le_general A B hA1
    have hmul : Real.exp 18 * (I.card : ℝ) ≤ Real.exp 18 * (2 * h) :=
      mul_le_mul_of_nonneg_left hcard_le (Real.exp_pos _).le
    change ∑ n ∈ I, (CentralSelberg.singular n) ^ 2 ≤ _ at hs
    linarith
  have hsig_sq : ∑ n ∈ I, (sigmaZ z n) ^ 2 ≤ 14 * h / ((z : ℝ) ^ 2) := by
    have hs := sum_Icc_sigmaZ_sq_le (A := A) (B := B) (by omega : 2 ≤ z) hA1
    change ∑ n ∈ I, (sigmaZ z n) ^ 2 ≤
      6 * (I.card : ℝ) / ((z : ℝ) ^ 2) + (1 + Real.log ((max 1 B : ℕ) : ℝ)) ^ 2 + 2 / (z : ℝ) at hs
    have hmaxB : ((max 1 B : ℕ) : ℝ) ≤ 3 * M := by
      rw [max_eq_right (by omega : 1 ≤ B)]
      exact hB_le
    have hlog_le : (1 + Real.log ((max 1 B : ℕ) : ℝ)) ^ 2 ≤ (1 + Real.log (3 * M)) ^ 2 := by
      apply pow_le_pow_left₀
      · have : (1 : ℝ) ≤ ((max 1 B : ℕ) : ℝ) := by exact_mod_cast (le_max_left 1 B)
        linarith [Real.log_nonneg this]
      · have hposB : (0 : ℝ) < ((max 1 B : ℕ) : ℝ) := by exact_mod_cast (show 0 < max 1 B by omega)
        have hlg := Real.log_le_log hposB hmaxB
        linarith
    have hlog_h : (1 + Real.log (3 * M)) ^ 2 ≤ h / ((z : ℝ) ^ 2) := by
      exact (le_div_iff₀ (by positivity)).mpr hlog_h'
    have hz_term : 2 / (z : ℝ) ≤ h / ((z : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcard6 : 6 * (I.card : ℝ) / ((z : ℝ) ^ 2) ≤ 12 * h / ((z : ℝ) ^ 2) := by
      have hnum : 6 * (I.card : ℝ) ≤ 12 * h := by linarith
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have h14 : 12 * h / ((z : ℝ) ^ 2) + h / ((z : ℝ) ^ 2) + h / ((z : ℝ) ^ 2) = 14 * h / ((z : ℝ) ^ 2) := by ring
    linarith
  have hS_sq : ∑ n ∈ I, (S n) ^ 2 ≤ 4 * (2 * Real.exp 18 + 1) * h := by
    calc
      ∑ n ∈ I, (S n) ^ 2
        ≤ ∑ n ∈ I, 4 * (CentralSelberg.singular n) ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [S_eq_two_C2_singular]
          have hC2sq : C2 ^ 2 ≤ 1 := by nlinarith [C2_pos, C2_le_one]
          have hsn : 0 ≤ (CentralSelberg.singular n) ^ 2 := sq_nonneg _
          have heq : (2 * C2 * CentralSelberg.singular n) ^ 2 = 4 * C2 ^ 2 * (CentralSelberg.singular n) ^ 2 := by ring
          rw [heq]
          nlinarith
      _ = 4 * ∑ n ∈ I, (CentralSelberg.singular n) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ 4 * ((2 * Real.exp 18 + 1) * h) := by gcongr
      _ = _ := by ring
  have hCS1 : (∑ n ∈ I, S n * sigmaZ z n) ^ 2 ≤
      (∑ n ∈ I, (S n) ^ 2) * (∑ n ∈ I, (sigmaZ z n) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq I S (sigmaZ z)
  have hCS2 : (∑ n ∈ I, S n * (1 : ℝ)) ^ 2 ≤
      (∑ n ∈ I, (S n) ^ 2) * (∑ _n ∈ I, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq I S (fun _ => 1)
  have he18 : (1 : ℝ) ≤ Real.exp 18 := Real.one_le_exp (by norm_num)
  have hprod1 : (∑ n ∈ I, S n * sigmaZ z n) ≤ 50 * Real.exp 18 * h / (z : ℝ) := by
    have hnonneg : 0 ≤ 50 * Real.exp 18 * h / (z : ℝ) := by positivity
    have hsq_le : (∑ n ∈ I, S n * sigmaZ z n) ^ 2 ≤ (50 * Real.exp 18 * h / (z : ℝ)) ^ 2 := by
      refine hCS1.trans ?_
      refine (mul_le_mul hS_sq hsig_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
      have hcoef : 4 * (2 * Real.exp 18 + 1) * 14 ≤ (50 * Real.exp 18) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp 18)]
      have hlhs : 4 * (2 * Real.exp 18 + 1) * h * (14 * h / (z : ℝ) ^ 2) =
          (4 * (2 * Real.exp 18 + 1) * 14) * (h ^ 2 / (z : ℝ) ^ 2) := by ring
      have hrhs : (50 * Real.exp 18 * h / (z : ℝ)) ^ 2 =
          (50 * Real.exp 18) ^ 2 * (h ^ 2 / (z : ℝ) ^ 2) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    nlinarith only [hsq_le, hnonneg]
  have hprod2 : (∑ n ∈ I, S n) ≤ 50 * Real.exp 18 * h := by
    have hnonneg : 0 ≤ 50 * Real.exp 18 * h := by positivity
    have hsq_le : (∑ n ∈ I, S n) ^ 2 ≤ (50 * Real.exp 18 * h) ^ 2 := by
      have hcard_eq : (∑ _n ∈ I, (1 : ℝ) ^ 2) = (I.card : ℝ) := by simp
      rw [hcard_eq] at hCS2
      have hsum1 : ∑ n ∈ I, S n * (1 : ℝ) = ∑ n ∈ I, S n := by simp
      rw [hsum1] at hCS2
      refine hCS2.trans ?_
      refine (mul_le_mul hS_sq hcard_le (Nat.cast_nonneg _) (by positivity)).trans ?_
      have hcoef : 4 * (2 * Real.exp 18 + 1) * 2 ≤ (50 * Real.exp 18) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp 18)]
      have hlhs : 4 * (2 * Real.exp 18 + 1) * h * (2 * h) = (4 * (2 * Real.exp 18 + 1) * 2) * h ^ 2 := by ring
      have hrhs : (50 * Real.exp 18 * h) ^ 2 = (50 * Real.exp 18) ^ 2 * h ^ 2 := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg h)
    nlinarith only [hsq_le, hnonneg]
  calc
    ∑ n ∈ I.filter Even, S n * (sigmaZ z n + 1 / (z : ℝ))
      ≤ ∑ n ∈ I, S n * (sigmaZ z n + 1 / (z : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro n _ _
        have hSn : 0 ≤ S n := by
          rw [S_eq_two_C2_singular]
          have := CentralSelberg.singular_one_le n
          have := C2_pos
          positivity
        have hsig0 : 0 ≤ sigmaZ z n := Finset.sum_nonneg fun _ _ => by positivity
        positivity
    _ = (∑ n ∈ I, S n * sigmaZ z n) + (∑ n ∈ I, S n) / (z : ℝ) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_one_div, Finset.sum_div]
    _ ≤ 50 * Real.exp 18 * h / (z : ℝ) + (50 * Real.exp 18 * h) / (z : ℝ) := by
        gcongr
    _ = 100 * Real.exp 18 * h / (z : ℝ) := by ring


end KcNearPointGrh

namespace KcNearPointGrh.SingularSamples

/- Progression and root interfaces adapted from KcDeviationSingularSeriesSquareAverage. -/
noncomputable def primes (Y : ℝ) : Finset ℕ :=
  (Finset.Icc (Nat.floor Y + 1) (Nat.floor (2 * Y))).filter (fun r : ℕ => Nat.Prime r)

def CountBound (K : ℝ) : Prop :=
  ∀ {Y : ℝ}, 2 ≤ Y → ∀ {q : ℕ}, Squarefree q → (q : ℝ) ≤ Y ^ (1 / 4 : ℝ) →
  ∀ a : ZMod q, (((primes Y).filter (fun r : ℕ => (r : ZMod q) = a)).card : ℝ) ≤
    K * (Y / ((q.totient : ℝ) * Real.log Y))

theorem card_primes_le {K : ℝ} (hK : CountBound K) {Y : ℝ} (hY : 2 ≤ Y) :
    ((primes Y).card : ℝ) ≤ K * (Y / Real.log Y) := by
  have h1 : (1 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h := hK hY (q := 1) squarefree_one (by simpa using h1) (1 : ZMod 1)
  have hfilter : (primes Y).filter (fun r : ℕ => (r : ZMod 1) = 1) = primes Y :=
    Finset.filter_true_of_mem (fun _ _ => Subsingleton.elim _ _)
  rwa [hfilter, Nat.totient_one, Nat.cast_one, one_mul] at h

def shifted (d M : ℕ) (ν : ℤ) (r : ℕ) : ℕ :=
  ((M : ℤ) + 2 * ν * (r : ℤ) ^ d).natAbs

private theorem card_pow_eq_prime {p d : ℕ} [NeZero p] (hp : p.Prime)
    (hd : 0 < d) (b : ZMod p) :
    (Finset.univ.filter (fun r : ZMod p => r ^ d = b)).card ≤ d := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Polynomial (ZMod p) := Polynomial.X ^ d - Polynomial.C b
  have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hd b
  have hsub : (Finset.univ.filter (fun r : ZMod p => r ^ d = b)).val ≤ P.roots := by
    apply Finset.val_le_iff_val_subset.mpr
    intro r hr
    rw [Polynomial.mem_roots hP]
    change P.eval r = 0
    simpa [P, sub_eq_zero] using (Finset.mem_filter.mp hr).2
  exact (Multiset.card_le_card hsub).trans (Polynomial.card_roots_X_pow_sub_C hd b)


theorem prime_fibre_count {K Y : ℝ} (hK : 0 ≤ K) (hcount : CountBound K)
    (hY : 2 ≤ Y) {d M p : ℕ} (hd : 0 < d) (hp : p.Prime) (hp2 : 2 < p)
    (hpY : (p : ℝ) ≤ Y ^ (1 / 4 : ℝ)) (ν : ℤ) (hν : ν = 1 ∨ ν = -1) :
    (((primes Y).filter (fun r => p ∣ shifted d M ν r)).card : ℝ) ≤
      (d : ℝ) * (K * (Y / (((p : ℝ) - 1) * Real.log Y))) := by
  classical
  have hodd : ¬ (2 ∣ p) := fun h => (by omega : p ≠ 2) (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
  let : NeZero p := ⟨hp.ne_zero⟩
  have hu2 : IsUnit (2 : ZMod p) := by
    exact (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
  have huν : IsUnit (ν : ZMod p) := by
    rcases hν with rfl | rfl <;> simp
  obtain ⟨u, hu⟩ : IsUnit ((2 : ZMod p) * (ν : ZMod p)) := hu2.mul huν
  let b : ZMod p := ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (-(M : ZMod p))
  let T := (Finset.univ : Finset (ZMod p)).filter (fun a => a ^ d = b)
  let R := primes Y
  let Rq := R.filter (fun r => p ∣ shifted d M ν r)
  let B (a : ZMod p) := R.filter (fun r : ℕ => (r : ZMod p) = a)
  have hmaps : ∀ r ∈ Rq, (r : ZMod p) ∈ T := by
    intro r hr
    have hdiv := (Finset.mem_filter.mp hr).2
    have heq : (M : ZMod p) + (u : ZMod p) * (r : ZMod p) ^ d = 0 := by
      rw [hu]
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ((M : ℤ) + 2 * ν * (r : ℤ) ^ d) p).mpr
        (Int.natCast_dvd.mpr hdiv)
      push_cast at hh
      exact hh
    have heq' : (u : ZMod p) * (r : ZMod p) ^ d = -(M : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_comm] using heq
    have hc : (r : ZMod p) ^ d = b := (Units.eq_inv_mul_iff_mul_eq u).2 heq'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have hsub : Rq ⊆ T.biUnion B := by
    intro r hr
    exact Finset.mem_biUnion.mpr ⟨(r : ZMod p), hmaps r hr,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, rfl⟩⟩
  have hT : T.card ≤ d := by
    exact card_pow_eq_prime hp hd b
  let U : ℝ := K * (Y / ((p.totient : ℝ) * Real.log Y))
  have hU0 : 0 ≤ U := by
    have hl : 0 < Real.log Y := Real.log_pos (by linarith)
    dsimp [U]
    positivity
  have hphi : (p.totient : ℝ) = (p : ℝ) - 1 := by rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [← hphi]
  change (Rq.card : ℝ) ≤ (d : ℝ) * U
  calc
    (Rq.card : ℝ) ≤ ((T.biUnion B).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ a ∈ T, ((B a).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := T) (t := B))
    _ ≤ ∑ _a ∈ T, U := Finset.sum_le_sum fun a _ => hcount hY hp.squarefree hpY a
    _ = (T.card : ℝ) * U := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hU0

theorem sigmaZ_truncated_mean {K Y : ℝ} (hK : 0 ≤ K) (hcount : CountBound K)
    (hY : 2 ≤ Y) {d M z : ℕ} (hd : 0 < d) (hz : 2 ≤ z) (ν : ℤ) (hν : ν = 1 ∨ ν = -1) :
    let Q := (Finset.Ioc z ⌊Y ^ (1/4:ℝ)⌋₊).filter Nat.Prime
    ∑ r ∈ primes Y,
      ∑ p ∈ Q, (if p ∣ shifted d M ν r then (1 : ℝ) / p else 0) ≤
      ((d : ℝ) * (K * (Y / Real.log Y))) * (2 / (z : ℝ)) := by
  classical
  intro Q
  let R := primes Y
  let G := (d : ℝ) * (K * (Y / Real.log Y))
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hGp : 0 ≤ G := by dsimp [G]; positivity
  have hterms : ∀ p ∈ Q, (1 / (p : ℝ)) * (((R.filter (fun r => p ∣ shifted d M ν r)).card : ℕ) : ℝ) ≤
      G * (1 / (((p : ℝ) - 1) ^ 2)) := by
    intro p hp
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpz, hpc⟩ := Finset.mem_Ioc.mp hi
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp1 : 0 < (p : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast hpr.one_lt)
    have hpc' : (p : ℝ) ≤ Y ^ (1 / 4 : ℝ) := (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).mp hpc
    have ht := prime_fibre_count (M := M) hK hcount hY hd hpr (by omega) hpc' ν hν
    calc
      _ ≤ (1 / (p : ℝ)) * ((d : ℝ) * (K * (Y / (((p : ℝ) - 1) * Real.log Y)))) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = G * ((1 / (p : ℝ)) * (1 / ((p : ℝ) - 1))) := by
        dsimp [G]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ G * ((1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1))) := by
        apply mul_le_mul_of_nonneg_left _ hGp
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hp1 (by linarith)) (by positivity)
      _ = _ := by
        field_simp [hp1.ne'] <;> ring
  rw [Finset.sum_comm]
  calc
    _ = ∑ p ∈ Q, (1 / (p : ℝ)) * (((R.filter (fun r => p ∣ shifted d M ν r)).card : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      simp [R, mul_comm]
    _ ≤ ∑ p ∈ Q, G * (1 / (((p : ℝ) - 1) ^ 2)) := Finset.sum_le_sum hterms
    _ = G * ∑ p ∈ Q, (1 / (((p : ℝ) - 1) ^ 2)) := (Finset.mul_sum ..).symm
    _ ≤ G * ∑ p ∈ Finset.Ioc z ⌊Y ^ (1/4:ℝ)⌋₊, (1 / (((p : ℝ) - 1) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hGp
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_sub_one_sq_Ioc_le hz) hGp

/- Pointwise complement to the prime progression estimate. -/
theorem prime_card_log_le (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hprod : (2 : ℕ) ^ n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hreal : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast hprod
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

theorem sigmaZ_cutoff (n z : ℕ) (hn : 0 < n) {E : ℝ} (hE : 0 < E) :
    let Q := (Finset.Ioc z ⌊E⌋₊).filter Nat.Prime
    sigmaZ z n ≤
      (∑ p ∈ Q, (if p ∣ n then (1 : ℝ) / p else 0)) +
      Real.log n / (Real.log 2 * E) := by
  classical
  intro Q
  let A := n.primeFactors.filter (fun p => z < p)
  let small := A.filter (fun p => p ≤ ⌊E⌋₊)
  let large := A.filter (fun p => ¬ p ≤ ⌊E⌋₊)
  have hsmall : (∑ p ∈ small, (1 : ℝ) / p) =
      ∑ p ∈ Q, (if p ∣ n then (1 : ℝ) / p else 0) := by
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp only [small, A, Q, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hpr,hdiv,hne⟩,hzp⟩,hpe⟩
      exact ⟨⟨⟨hzp,hpe⟩,hpr⟩,hdiv⟩
    · rintro ⟨⟨⟨hzp,hpe⟩,hpr⟩,hdiv⟩
      exact ⟨⟨⟨hpr,hdiv,hn.ne'⟩,hzp⟩,hpe⟩
  have hlarge : (∑ p ∈ large, (1 : ℝ) / p) ≤ Real.log n / (Real.log 2 * E) := by
    have hc : large.card ≤ n.primeFactors.card :=
      (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
    calc
      _ ≤ ∑ _p ∈ large, (1 : ℝ) / E := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpE : ⌊E⌋₊ < p := lt_of_not_ge (Finset.mem_filter.mp hp).2
        have hep : E < (p : ℝ) := (Nat.floor_lt hE.le).mp hpE
        exact one_div_le_one_div_of_le hE hep.le
      _ = (large.card : ℝ) / E := by simp [div_eq_mul_inv]
      _ ≤ (n.primeFactors.card : ℝ) / E := div_le_div_of_nonneg_right (by exact_mod_cast hc) hE.le
      _ ≤ (Real.log (n : ℝ) / Real.log 2) / E :=
        div_le_div_of_nonneg_right (prime_card_log_le n hn) hE.le
      _ = _ := div_div _ _ _
  change (∑ p ∈ A, (1 : ℝ) / p) ≤ _
  have hsum := Finset.sum_filter_add_sum_filter_not A (fun p => p ≤ ⌊E⌋₊) (fun p => (1 : ℝ) / p)
  change (∑ p ∈ small, (1 : ℝ) / p) + (∑ p ∈ large, (1 : ℝ) / p) = _ at hsum
  rw [← hsum, hsmall]
  exact add_le_add le_rfl hlarge

theorem sigmaZ_all_mean {K Y U : ℝ} (hK : 0 ≤ K) (hcount : CountBound K)
    (hY : 2 ≤ Y) {d M z : ℕ} (hd : 0 < d) (hz : 2 ≤ z) (ν : ℤ) (hν : ν = 1 ∨ ν = -1)
    (hU : ∀ r ∈ primes Y, 0 < shifted d M ν r ∧
      (shifted d M ν r : ℝ) ≤ U) (hU1 : 1 ≤ U) :
    ∑ r ∈ primes Y, sigmaZ z (shifted d M ν r) ≤
      (K * (Y / Real.log Y)) *
        (2 * (d : ℝ) / z + Real.log U / (Real.log 2 * Y ^ (1/4:ℝ))) := by
  classical
  let E := Y ^ (1/4:ℝ)
  let R := primes Y
  let Q := (Finset.Ioc z ⌊E⌋₊).filter Nat.Prime
  have hE : 0 < E := Real.rpow_pos_of_pos (by linarith) _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heach (r : ℕ) (hr : r ∈ R) :
      sigmaZ z (shifted d M ν r) ≤
      (∑ p ∈ Q, (if p ∣ shifted d M ν r then (1 : ℝ) / p else 0)) +
      Real.log U / (Real.log 2 * E) := by
    obtain ⟨hn, hnU⟩ := hU r hr
    exact (sigmaZ_cutoff _ z hn hE).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hn) hnU) (mul_nonneg hlog2.le hE.le)))
  calc
    _ ≤ ∑ r ∈ R, ((∑ p ∈ Q, (if p ∣ shifted d M ν r then (1 : ℝ) / p else 0)) +
      Real.log U / (Real.log 2 * E)) := Finset.sum_le_sum heach
    _ = (∑ r ∈ R, ∑ p ∈ Q, (if p ∣ shifted d M ν r then (1 : ℝ) / p else 0)) +
        (R.card : ℝ) * (Real.log U / (Real.log 2 * E)) := by simp [Finset.sum_add_distrib]
    _ ≤ _ := by
      have h1 := sigmaZ_truncated_mean (M := M) hK hcount hY hd hz ν hν
      have h2 := mul_le_mul_of_nonneg_right (card_primes_le hcount hY)
        (div_nonneg (Real.log_nonneg hU1) (mul_nonneg hlog2.le hE.le))
      change (∑ r ∈ R, ∑ p ∈ Q, (if p ∣ shifted d M ν r then (1 : ℝ) / p else 0)) ≤ _ at h1
      calc
        _ ≤ ((d : ℝ) * (K * (Y / Real.log Y))) * (2 / (z : ℝ)) +
            (K * (Y / Real.log Y)) * (Real.log U / (Real.log 2 * E)) := add_le_add h1 h2
        _ = _ := by ring

end KcNearPointGrh.SingularSamples