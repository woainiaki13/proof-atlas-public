import Conjectures.Goldbach.KcDeviationNearPointGrh.SiftedRestrictionCore
import Conjectures.Goldbach.KcDeviationNearPointGrh.R75Actual
import Conjectures.Goldbach.KcDeviationNearPointGrh.OrdinaryComparisonCore
import Conjectures.Goldbach.KcDeviationNearPointGrh.Reduction
import Conjectures.Goldbach.KcDeviationNearPointGrh.OrdinaryComparison
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.KcDeviationNearPointGrh.ProgressionTransfer
import Conjectures.Goldbach.KcDeviationNearPointGrh.ProgressionScale
import Conjectures.Goldbach.KcDeviationNearPointGrh.SingularSquareAverage
import Conjectures.Goldbach.KcDeviationNearPointGrh.Geometry
import Conjectures.Goldbach.KcDeviationNearPointGrh.SelbergWeightedMajorant
-- PrimeEnergy
open Finset Erdos12Proof KcNearPointOrdinary
open scoped BigOperators
namespace KcNearPrimeEnergy
theorem weight_sum {T : Finset ℕ} {N : ℕ} (hT : T ⊆ Finset.range (N+1)) :
    ∑ t ∈ T, pw t ≤ Real.log 4 * (N:ℝ) := by
  calc
    _ ≤ ∑ t ∈ Finset.range (N+1), pw t :=
      Finset.sum_le_sum_of_subset_of_nonneg hT (fun t _ _ => sieve_pw_nonneg t)
    _ = _ := lambda_sum_range_pw N
    _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)
theorem weight_energy {T : Finset ℕ} {N : ℕ} (hN : 1 ≤ N)
    (hT : T ⊆ Finset.range (N+1)) :
    ∑ t ∈ T, (pw t)^2 ≤ Real.log 4 * (N:ℝ) * Real.log N := by
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ ≤ ∑ t ∈ T, pw t * Real.log N := Finset.sum_le_sum fun t ht => by
      have htN : t ≤ N := by have := Finset.mem_range.mp (hT ht); omega
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (sieve_pw_le t N htN)
        (sieve_pw_nonneg t)
    _ = (∑ t ∈ T, pw t) * Real.log N := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_sum hT) hL
abbrev embed : ℕ ↪ ℤ := ⟨Int.ofNat,fun _ _ h => Int.ofNat.inj h⟩
theorem embed_apply (u : ℕ) : embed u = (u:ℤ) := rfl
theorem natural_moment {T : Finset ℕ} (b : ℕ → ℂ)
    {v D L B : ℝ} (k : ℕ) (hk : 1 ≤ k) (hv : 2 < v)
    (hD : roughSieveThreshold ≤ D) (hDk : D ≤ k) (hB : 0 ≤ B)
    (hinterval : ∀ n ∈ T, L ≤ (n:ℝ) ∧ (n:ℝ) ≤ L+k)
    (hsifted : ∀ n ∈ T, ∀ p ∈ primesThrough D, (n : ZMod p) ≠ 0)
    (hen : ∑ n ∈ T, ‖b n‖^2 ≤ B*k*Real.log D) :
    (∫ x : UnitAddCircle, ‖∑ n ∈ T, b n * fourier (n:ℤ) x‖^v ∂AddCircle.haarAddCircle) ≤
      restrictionMomentConstant v*(2*B/(fullSieveDensityConstant/8))^(v/2)*(k:ℝ)^(v-1) := by
  let S := T.map embed
  let b' := fun n : ℤ => b n.toNat
  have hI : ∀ n ∈ S, L ≤ (n:ℝ) ∧ (n:ℝ) ≤ L+k := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hn
    simpa only [embed_apply,Int.cast_natCast] using hinterval u hu
  have hS : ∀ n ∈ S, ∀ p ∈ primesThrough D, (n : ZMod p) ≠ 0 := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hn
    simpa only [embed_apply,Int.cast_natCast] using hsifted u hu
  have hE : coefficientEnergy S b' ≤ B*k*Real.log D := by
    simpa [coefficientEnergy,S,b',embed_apply] using hen
  have ht := KcNearContinuous.log_free_integral k hk hv hD hDk hB hI hS hE
  rw [← KcNearContinuous.lift_to_haar S b' v] at ht
  simpa [S,b',embed_apply] using ht
theorem low_poly {T : Finset ℕ} {N : ℕ} (hT : T ⊆ Finset.range (N+1))
    (x : UnitAddCircle) :
    ‖∑ n ∈ T, (pw n:ℂ)*fourier (n:ℤ) x‖ ≤ Real.log 4 * (N:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ n ∈ T, pw n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sieve_pw_nonneg _),
        show ‖fourier (n:ℤ) x‖=1 from Circle.norm_coe _,mul_one]
    _ ≤ _ := weight_sum hT
theorem low_rpow {k : ℕ} (hk : 1 ≤ k) {D v : ℝ} (hD : 0 ≤ D)
    (hDk : D ≤ (k:ℝ)^(1/8:ℝ)) (hv : 2 ≤ v)
    {T : Finset ℕ} (hT : T ⊆ Finset.range (⌊D⌋₊+1)) (x : UnitAddCircle) :
    ‖∑ n ∈ T, (pw n:ℂ)*fourier (n:ℤ) x‖^v ≤
      (Real.log 4)^v * (k:ℝ)^(v-1) := by
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl := (low_poly hT x).trans
    (mul_le_mul_of_nonneg_left ((Nat.floor_le hD).trans hDk) hlog)
  have hp := Real.rpow_le_rpow (norm_nonneg _) hl (show 0 ≤ v by linarith)
  have hkn : 0 ≤ (k:ℝ) := by positivity
  rw [Real.mul_rpow hlog (Real.rpow_nonneg hkn _),← Real.rpow_mul hkn] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hkr (by linarith))
    (Real.rpow_nonneg hlog _))
theorem prime_large_moment {T : Finset ℕ} {v L B : ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hv : 2 < v) (hB : 0 ≤ B) (hD : roughSieveThreshold ≤ (k:ℝ)^(1/8:ℝ))
    (hinterval : ∀ n ∈ T, L ≤ (n:ℝ) ∧ (n:ℝ) ≤ L+k)
    (hpr : ∀ n ∈ T, n.Prime ∧ (k:ℝ)^(1/8:ℝ) < (n:ℝ))
    (hen : ∑ n ∈ T, (pw n)^2 ≤ B*k*Real.log k) :
    (∫ x : UnitAddCircle, ‖∑ n ∈ T, (pw n:ℂ)*fourier (n:ℤ) x‖^v ∂AddCircle.haarAddCircle)
      ≤ restrictionMomentConstant v*(2*(8*B)/(fullSieveDensityConstant/8))^(v/2)*(k:ℝ)^(v-1) := by
  let D := (k:ℝ)^(1/8:ℝ)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hD0 : 0 < D := Real.rpow_pos_of_pos hk0 _
  have hdN : D ≤ (k:ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1/8:ℝ) ≤ 1)
    simpa only [Real.rpow_one] using h
  apply natural_moment (fun n => (pw n:ℂ)) k hk hv hD hdN (by positivity) hinterval
  · intro n hn p hp he
    obtain ⟨hpp,hpl⟩ := (mem_primesThrough hD0.le).mp hp
    have hdv : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp he
    rcases (Nat.dvd_prime (hpr n hn).1).mp hdv with h1 | h2
    · exact hpp.ne_one h1
    · subst p
      exact (not_le_of_gt (hpr n hn).2) hpl
  · simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sieve_pw_nonneg _)]
    apply hen.trans_eq
    rw [Real.log_rpow hk0]
    ring
theorem wheel_moment (v : ℝ) (hv : 2<v) :
    ∃ C : ℝ, 0 < C ∧ ∀ z k : ℕ, 2 ≤ z → 1 ≤ k → roughSieveThreshold ≤ z →
      z ≤ k → primorial z ≤ k → ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 k →
      (∀ n ∈ T, n.Coprime (primorial z)) →
      (∫ x : UnitAddCircle,
        ‖∑ n ∈ T, (((primorial z:ℝ)/(primorial z).totient:ℝ):ℂ)*fourier (n:ℤ) x‖^v
          ∂AddCircle.haarAddCircle) ≤ C * (k:ℝ)^(v-1) := by
  obtain ⟨W,hW,hkap⟩ := KcNearWheelEnergy.ratio_bound
  let C := restrictionMomentConstant v*(2*(2*W)/(fullSieveDensityConstant/8))^(v/2)
  refine ⟨C,mul_pos (restrictionMomentConstant_pos hv) (Real.rpow_pos_of_pos
    (div_pos (by positivity) (div_pos fullSieveDensityConstant_pos (by norm_num))) _),?_⟩
  intro z k hz hk hD hzk hVk T hT hco
  let V := primorial z
  let κ := (V:ℝ)/V.totient
  have hkR : (0:ℝ) ≤ k := by positivity
  have hκ : 0 ≤ κ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hi (n) (hn : n ∈ T) : (0:ℝ) ≤ n ∧ (n:ℝ) ≤ 0+k := by
    obtain ⟨_,hn'⟩ := Finset.mem_Icc.mp (hT hn)
    exact ⟨by positivity,by simpa using (Nat.cast_le (α:=ℝ)).mpr hn'⟩
  apply natural_moment (fun _ => (κ:ℂ)) k hk hv hD (by exact_mod_cast hzk) (by positivity) hi
  · intro n hn p hp he
    obtain ⟨hpp,hpl⟩ := (mem_primesThrough (by positivity)).mp hp
    have hpV : p ∣ V := hpp.dvd_primorial_iff.mpr (by exact_mod_cast hpl)
    have h1 := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff n p).mp he) hpV
    rw [(hco n hn).gcd_eq_one] at h1
    exact hpp.ne_one (Nat.dvd_one.mp h1)
  · have hsum := KcNearWheelEnergy.energy V k (primorial_pos z) hVk T hT
    have hsame : ∑ n ∈ T, ‖(κ:ℂ)‖^2 =
        ∑ n ∈ T, (if n.Coprime V then (V:ℝ)/V.totient else 0)^2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [hco n hn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hκ,κ,V]
    rw [hsame]
    refine hsum.trans ?_
    calc
      _ ≤ 2*(k:ℝ)*(W*Real.log z) :=
        mul_le_mul_of_nonneg_left (hkap z hz) (by positivity)
      _ = _ := by ring
end KcNearPrimeEnergy
-- UniformFourier
namespace KcNearPointOrdinary
private theorem totient_large_of_outside {z : ℝ} {q : ℕ} (hz : 2 ≤ z)
    (hsq : Squarefree q) (hd : ¬q ∣ Vz z) : z ≤ 2*(q.totient:ℝ) := by
  have hn : ¬ q.primeFactors ⊆ (Vz z).primeFactors := by
    intro hs
    exact hd (by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact (Nat.prod_primeFactors_dvd_iff (fhat_Vpos z).ne').mpr hs)
  obtain ⟨p,hp,hnp⟩ := Finset.not_subset.mp hn
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpq := Nat.dvd_of_mem_primeFactors hp
  have hnpd : ¬p ∣ primorial ⌊z⌋₊ := by
    intro hv
    exact hnp (Nat.mem_primeFactors.mpr ⟨hpp,hv,(fhat_Vpos z).ne'⟩)
  have hpz : z < (p:ℝ) :=
    (Nat.floor_lt (show 0 ≤ z by linarith)).mp (lt_of_not_ge (fun h => hnpd (hpp.dvd_primorial_iff.mpr h)))
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero))
    (Nat.totient_dvd_of_dvd hpq)
  rw [Nat.totient_prime hpp] at hl
  have hle : (p:ℝ)-1 ≤ q.totient := by exact_mod_cast (show (p:ℤ)-1 ≤ (q.totient:ℤ) by omega)
  linarith
-- Major and minor arc decompositions adapted from the proof of fhat_bound.
theorem uniform_fourier : ∃ h0 : ℝ, 0 < h0 ∧ ∀ (h z : ℝ) (a0 b0 : ℕ) (α : ℝ), h0 ≤ h → 2 ≤ z →
    (Vz z : ℝ) ≤ Real.log h → 1 ≤ a0 → b0 ≤ Nat.floor h →
    ‖fhat z a0 b0 α‖ ≤ 2*h/z + h / Real.log h ^ 2 := by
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
  have hDnn : 0 ≤ 2*h/z := by positivity
  have hEpos : 0 < h / L ^ 2 := by positivity
  -- the key estimate: K L^62 s <= h / L^2
  have hKE : (400 * C + 400) * L ^ 62 * s ≤ h / L ^ 2 := by
    rw [le_div_iff₀ (by positivity), hhs]
    have e : (400 * C + 400) * L ^ 62 * s * L ^ 2 = ((400 * C + 400) * L ^ 64) * s := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hK (by linarith)
  suffices hX : ∃ X : ℂ, ‖X‖ ≤ 2*h/z ∧ ‖fhat z a0 b0 α-X‖ ≤ h/L^2 by
    obtain ⟨X,hX1,hX2⟩ := hX
    linarith [norm_sub_norm_le (fhat z a0 b0 α) X]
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
        have hzphi := totient_large_of_outside hz hsq hdv
        have hφ : (0 : ℝ) < (Nat.totient q' : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hq'1
        have hμ : |((ArithmeticFunction.moebius q' : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hKer : ‖Kexp a0 b0 β‖ ≤ h := by
          apply (model_norm_sum_le (Finset.Icc a0 b0) (fun t => (t:ℝ)*β)).trans
          apply le_trans _ hb0h
          exact_mod_cast (show (Finset.Icc a0 b0).card ≤ b0 by rw [Nat.card_Icc]; omega)
        rw [hmu, norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
        calc
          _ ≤ (1/(q'.totient:ℝ))*h := mul_le_mul
            (div_le_div_of_nonneg_right hμ hφ.le) hKer (norm_nonneg _) (by positivity)
          _ ≤ 2*h/z := by
            rw [one_div_mul_eq_div, div_le_div_iff₀ hφ (by linarith : 0 < z)]
            calc
              h*z ≤ h*(2*(q'.totient:ℝ)) := mul_le_mul_of_nonneg_left hzphi hpos.le
              _ = _ := by ring
      · rw [hsplit]
        have e : Spre b0 α - Spre (a0 - 1) α - (kap z : ℂ) * model (Vz z) a0 b0 α - mu * Kexp a0 b0 β =
            ((Spre b0 α - Spre (a0 - 1) α) - mu * Kexp a0 b0 β) -
            (kap z : ℂ) * model (Vz z) a0 b0 α := by ring
        rw [e]
        have := norm_sub_le ((Spre b0 α - Spre (a0 - 1) α) - mu * Kexp a0 b0 β)
          ((kap z : ℂ) * model (Vz z) a0 b0 α)
        linarith
theorem uniform_cutoff_fourier :
    ∃ M0 h0 : ℝ, 0 < M0 ∧ 0 < h0 ∧
    ∀ (M h : ℝ), M0 ≤ M → h0 ≤ h → Real.sqrt M * Real.log M ≤ h → h ≤ M/10 →
      Real.exp 64 ≤ KcNearPointGRH.scale M h →
    ∀ (a b : ℕ) (α : ℝ), 1 ≤ a → b ≤ Nat.floor h →
      let z := KcNearPointGRH.cutoff M h
      ‖fhat (z:ℝ) a b α‖ ≤ 3*h/(z:ℝ) := by
  obtain ⟨H,hH,hu⟩ := uniform_fourier
  refine ⟨Real.exp 2,max H (Real.exp 4),Real.exp_pos _,hH.trans_le (le_max_left _ _),?_⟩
  intro M h hM hh hlow hhigh hψ a b α ha hb z
  have hHh : H ≤ h := (le_max_left _ _).trans hh
  have he : Real.exp 4 ≤ h := (le_max_right _ _).trans hh
  have hp : 0 < h := (Real.exp_pos _).trans_le he
  have hlog : 4 ≤ Real.log h := (Real.le_log_iff_exp_le hp).mpr he
  have hMpos : 0 < M := (Real.exp_pos _).trans_le hM
  obtain ⟨hz8,hV,hzM,hhM⟩ := KcNearPointGRH.cutoff_ranges hM hlow hhigh hψ
  have hz : (2:ℝ) ≤ z := by exact_mod_cast (show 2 ≤ z by dsimp [z]; omega)
  have hn : (0:ℝ) < z := by linarith
  have hlogM : Real.log M ≤ 2*Real.log h := by
    have ht := Real.log_le_log (Real.sqrt_pos.mpr hMpos) hhM
    rw [Real.log_sqrt hMpos.le] at ht
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)).trans_eq (by norm_num)
  have hLs : (z:ℝ) ≤ Real.log h ^ 2 := by
    rw [Real.log_mul (by norm_num) hMpos.ne'] at hzM
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ Real.log h by linarith)]
  have hV' : (Vz (z:ℝ):ℝ) ≤ Real.log h := by
    simpa [Vz,z,primorial] using hV
  have hh1 := hu h z a b α hHh hz hV' ha hb
  have hh2 := div_le_div_of_nonneg_left hp.le hn hLs
  calc
    _ ≤ 2*h/z+h/(Real.log h)^2 := hh1
    _ ≤ 2*h/z+h/z := add_le_add (le_refl _) hh2
    _ = _ := by ring
end KcNearPointOrdinary
-- SparseDual
open MeasureTheory Finset
open scoped BigOperators
namespace KcNearSparseDual
abbrev CircleT := AddCircle (1 : ℝ)
noncomputable def poly {ι : Type*} (I : Finset ι) (c : ι → ℂ) (k : ι → ℤ) (x : CircleT) : ℂ :=
  ∑ i ∈ I, c i * fourier (k i) x
private theorem wave {n : ℤ} (c : ℂ) :
    ∫ x : CircleT, c * fourier n x ∂AddCircle.haarAddCircle =
      if n = 0 then c else 0 := by
  have he := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at he
  rw [integral_const_mul, he]
  by_cases hn : n = 0
  · subst n; simp
  · simp [hn, eq_comm]
private theorem integrable_wave (n : ℤ) (c : ℂ) :
    Integrable (fun x : CircleT => c * fourier n x) AddCircle.haarAddCircle :=
  (continuous_const.mul (fourier n).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem pairing {ι κ ι₃ : Type*} (I : Finset ι) (J : Finset κ) (K : Finset ι₃)
    (c : ι → ℂ) (b : κ → ℂ) (e : ι₃ → ℂ)
    (f : ι → ℤ) (g : κ → ℤ) (h : ι₃ → ℤ) :
    ∫ x : CircleT, poly I c f x * poly J b g x * poly K e (fun j => -h j) x
      ∂AddCircle.haarAddCircle =
     ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K,
       if f i + g j = h k then c i * b j * e k else 0 := by
  classical
  have hp (x : CircleT) : poly I c f x * poly J b g x * poly K e (fun j => -h j) x =
      ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K,
        (c i * b j * e k) * fourier (f i + g j - h k) x := by
    unfold poly
    rw [Finset.sum_mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul_sum]
    refine sum_congr rfl fun j _ => ?_
    refine sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg, fourier_add, fourier_add]
    ring
  simp_rw [hp]
  rw [integral_finsetSum I (fun i _ => integrable_finsetSum J
    fun j _ => integrable_finsetSum K fun k _ =>
      integrable_wave (f i + g j - h k) (c i * b j * e k))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum J (fun j _ => integrable_finsetSum K fun k _ =>
    integrable_wave (f i + g j - h k) (c i * b j * e k))]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum K (fun k _ => integrable_wave (f i + g j - h k) (c i * b j * e k))]
  simp only [wave, sub_eq_zero]
noncomputable def phase (x : ℝ) : ℂ := if 0 ≤ x then 1 else -1
theorem norm_phase (x : ℝ) : ‖phase x‖ ≤ 1 := by
  unfold phase
  split <;> simp
theorem phase_mul (x : ℝ) : phase x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  by_cases hx : 0 ≤ x
  · simp [phase, hx, abs_of_nonneg hx]
  · simp [phase, hx, abs_of_neg (lt_of_not_ge hx)]
theorem weighted_errors_le {ι κ ι₃ : Type*} (I : Finset ι) (J : Finset κ) (K : Finset ι₃)
    (w : ι → ℝ) (b : κ → ℝ) (e : ι₃ → ℝ) (D : ι → ℝ)
    (f : ι → ℤ) (g : κ → ℤ) (h : ι₃ → ℤ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hD : ∀ i ∈ I, D i = ∑ j ∈ J, ∑ k ∈ K,
        if f i + g j = h k then b j * e k else 0) :
    (∑ i ∈ I, w i * |D i|) ≤
    ∫ x : CircleT, ‖poly I (fun i => phase (D i) * (w i : ℂ)) f x‖ *
      ‖poly J (fun j => (b j : ℂ)) g x‖ *
      ‖poly K (fun k => (e k : ℂ)) (fun k => -h k) x‖ ∂AddCircle.haarAddCircle := by
  classical
  let c := fun i => phase (D i) * (w i : ℂ)
  let B := fun x : CircleT => poly I c f x * poly J (fun j => (b j : ℂ)) g x *
    poly K (fun k => (e k : ℂ)) (fun k => -h k) x
  have he : (∫ x, B x ∂AddCircle.haarAddCircle) =
      (((∑ i ∈ I, w i * |D i|) : ℝ) : ℂ) := by
    rw [show (∫ x, B x ∂AddCircle.haarAddCircle) = _ from
      pairing I J K c (fun j => (b j : ℂ)) (fun k => (e k : ℂ)) f g h]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    have hd : ((D i : ℝ) : ℂ) = ∑ j ∈ J, ∑ k ∈ K,
        if f i + g j = h k then (b j : ℂ) * (e k : ℂ) else 0 := by
      rw [hD i hi]
      push_cast [apply_ite]
      all_goals
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hq : f i + g j = h k <;> simp [hq]
    rw [← phase_mul, hd]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    by_cases heq : f i + g j = h k <;> simp [heq, c] <;> ring
  have hn := norm_integral_le_integral_norm (μ := AddCircle.haarAddCircle) B
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (abs_nonneg _)))] at hn
  simpa only [B, c, norm_mul] using hn
theorem shifted_prime_rows {ι : Type*} (R : Finset ι) (T W : Finset ℕ)
    (n : ι → ℕ) (b e : ℕ → ℝ) (wt : ι → ℝ) (s : Bool)
    (hw : ∀ r ∈ R, 0 ≤ wt r)
    (ht : ∀ r ∈ R, ∀ t ∈ T, s = true → t ≤ n r)
    (hwin : ∀ r ∈ R, ∀ t ∈ T, (if s then n r-t else n r+t) ∈ W) :
    let E (r : ι) := ∑ t ∈ T, b t * e (if s then n r-t else n r+t)
    (∑ r ∈ R, wt r * |E r|) ≤
      ∫ x : CircleT, ‖poly R (fun r => phase (E r) * (wt r : ℂ)) (fun r => (n r:ℤ)) x‖ *
        ‖poly T (fun t => (b t:ℂ)) (fun t => if s then -(t:ℤ) else (t:ℤ)) x‖ *
        ‖poly W (fun k => (e k:ℂ)) (fun k => -(k:ℤ)) x‖ ∂AddCircle.haarAddCircle := by
  intro E
  apply weighted_errors_le R T W wt b e E (fun r => (n r:ℤ))
    (fun t => if s then -(t:ℤ) else (t:ℤ)) (fun k => (k:ℤ)) hw
  intro r hr
  apply Finset.sum_congr rfl
  intro t htT
  let k := if s then n r-t else n r+t
  have hk : k ∈ W := hwin r hr t htT
  have hen : (n r:ℤ) + (if s then -(t:ℤ) else (t:ℤ)) = (k:ℤ) := by
    cases s with
    | false => simp [k]
    | true => simp [k,Nat.cast_sub (ht r hr t htT rfl),sub_eq_add_neg]
  have heq (j : ℕ) : (n r:ℤ) + (if s then -(t:ℤ) else (t:ℤ)) = (j:ℤ) ↔ j=k := by
    rw [hen, Nat.cast_inj]; exact eq_comm
  simp_rw [heq]
  simp [hk,k]
theorem translate_phase {ι : Type*} (T : Finset ι) (c : ι → ℂ) (f : ι → ℤ)
    (k : ℤ) (x : CircleT) :
    ‖poly T c (fun i => k+f i) x‖ = ‖poly T c f x‖ := by
  have he : poly T c (fun i => k+f i) x = fourier k x * poly T c f x := by
    unfold poly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [fourier_add]
    ring
  rw [he,norm_mul,show ‖fourier k x‖=1 from Circle.norm_coe _,one_mul]
theorem flip_real_freq {ι : Type*} (T : Finset ι) (c : ι → ℝ) (f : ι → ℤ)
    (x : CircleT) :
    ‖poly T (fun i => (c i:ℂ)) (fun i => -f i) x‖ =
      ‖poly T (fun i => (c i:ℂ)) f x‖ := by
  have he : poly T (fun i => (c i:ℂ)) (fun i => -f i) x =
      (starRingEnd ℂ) (poly T (fun i => (c i:ℂ)) f x) := by
    unfold poly
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul,fourier_neg]
    simp
  rw [he]
  exact Complex.norm_conj _
end KcNearSparseDual
-- SparseHolder
open MeasureTheory
namespace KcNearSparseHolder
abbrev X := AddCircle (1 : ℝ)
noncomputable abbrev μ : Measure X := AddCircle.haarAddCircle
private theorem cint {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private theorem avg3 (F G H : X → ℝ) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a+b+c=1)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) (hH0 : ∀ x, 0 ≤ H x)
    (hF1 : ∫ x, F x ∂μ ≤ 1) (hG1 : ∫ x, G x ∂μ ≤ 1) (hH1 : ∫ x, H x ∂μ ≤ 1) :
    ∫ x, F x ^ a * G x ^ b * H x ^ c ∂μ ≤ 1 := by
  have h1 : Continuous (fun x => a * F x) := continuous_const.mul hF
  have h2 : Continuous (fun x => b * G x) := continuous_const.mul hG
  have h3 : Continuous (fun x => c * H x) := continuous_const.mul hH
  have hleft := ((hF.rpow_const (fun _ => Or.inr ha)).mul
    (hG.rpow_const (fun _ => Or.inr hb))).mul (hH.rpow_const (fun _ => Or.inr hc))
  calc
    _ ≤ ∫ x, a*F x + b*G x + c*H x ∂μ :=
      integral_mono (cint hleft) (cint ((h1.add h2).add h3))
        (fun x => Real.geom_mean_le_arith_mean3_weighted ha hb hc
          (hF0 x) (hG0 x) (hH0 x) habc)
    _ = a * (∫ x, F x ∂μ) + b * (∫ x, G x ∂μ) + c * (∫ x, H x ∂μ) := by
      have h12 : Integrable (fun x => a*F x+b*G x) μ := cint (h1.add h2)
      rw [integral_add h12 (cint h3),
        integral_add (cint h1) (cint h2), integral_const_mul, integral_const_mul,
        integral_const_mul]
    _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hF1 ha,
      mul_le_mul_of_nonneg_left hG1 hb, mul_le_mul_of_nonneg_left hH1 hc]
theorem fourier_triple (F G H : X → ℝ) {v m δ : ℝ} (hv : 0 < v) (hm : 0 < m)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs : (1-δ)/v + 1/v + 1/m = 1)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) (hH0 : ∀ x, 0 ≤ H x)
    {A B C E : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hE : 0 ≤ E)
    (hsup : ∀ x, F x ≤ E) (hFA : ∫ x, F x ^ v ∂μ ≤ A)
    (hGB : ∫ x, G x ^ v ∂μ ≤ B) (hHC : ∫ x, H x ^ m ∂μ ≤ C) :
    ∫ x, F x * G x * H x ∂μ ≤ E ^ δ * A ^ ((1-δ)/v) * B ^ (1/v) * C ^ (1/m) := by
  let a := (1-δ)/v
  let b := 1/v
  let c := 1/m
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hδ1) hv.le
  have hb : 0 ≤ b := (one_div_pos.mpr hv).le
  have hc : 0 ≤ c := (one_div_pos.mpr hm).le
  let F' := fun x => F x ^ v / A
  let G' := fun x => G x ^ v / B
  let H' := fun x => H x ^ m / C
  have fc : Continuous F' := (hF.rpow_const (fun _ => Or.inr hv.le)).div_const A
  have gc : Continuous G' := (hG.rpow_const (fun _ => Or.inr hv.le)).div_const B
  have ic : Continuous H' := (hH.rpow_const (fun _ => Or.inr hm.le)).div_const C
  have hpath := avg3 F' G' H' a b c ha hb hc hs fc gc ic
    (fun x => div_nonneg (Real.rpow_nonneg (hF0 x) _) hA.le)
    (fun x => div_nonneg (Real.rpow_nonneg (hG0 x) _) hB.le)
    (fun x => div_nonneg (Real.rpow_nonneg (hH0 x) _) hC.le)
    (by dsimp [F']; rw [integral_div]; exact (div_le_one hA).mpr hFA)
    (by dsimp [G']; rw [integral_div]; exact (div_le_one hB).mpr hGB)
    (by dsimp [H']; rw [integral_div]; exact (div_le_one hC).mpr hHC)
  let D := E ^ δ * A ^ a * B ^ b * C ^ c
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have rpa {t v' u S : ℝ} (ht : 0 ≤ t) (hS : 0 < S) :
      S ^ u * (t ^ v' / S) ^ u = t ^ (v' * u) := by
    rw [Real.div_rpow (Real.rpow_nonneg ht _) hS.le, Real.rpow_mul ht]
    field_simp [(Real.rpow_pos_of_pos hS u).ne']
  have hpt (x : X) : F x * G x * H x ≤ D * (F' x ^ a * G' x ^ b * H' x ^ c) := by
    have hf' : A ^ a * F' x ^ a = F x ^ (1-δ) := by
      dsimp only [F']
      rw [rpa (hF0 x) hA, show v*a=1-δ by dsimp [a]; field_simp]
    have hg' : B ^ b * G' x ^ b = G x := by
      dsimp only [G']
      rw [rpa (hG0 x) hB, show v*b=1 by dsimp [b]; field_simp, Real.rpow_one]
    have hh' : C ^ c * H' x ^ c = H x := by
      dsimp only [H']
      rw [rpa (hH0 x) hC, show m*c=1 by dsimp [c]; field_simp, Real.rpow_one]
    have heq : F x ^ δ * F x ^ (1-δ) = F x := by
      rw [← Real.rpow_add_of_nonneg (hF0 x) hδ (sub_nonneg.mpr hδ1),
        show δ+(1-δ)=1 by ring, Real.rpow_one]
    calc
      F x * G x * H x = F x ^ δ * (F x ^ (1-δ) * G x * H x) := by calc
        _ = (F x ^ δ * F x ^ (1-δ)) * G x * H x := by rw [heq]
        _ = _ := by ring
      _ ≤ E ^ δ * (F x ^ (1-δ) * G x * H x) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hF0 x) (hsup x) hδ)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hF0 x) _) (hG0 x)) (hH0 x))
      _ = _ := by calc
        _ = E ^ δ * ((A^a * F' x ^ a)*(B^b * G' x ^ b)*(C^c * H' x ^ c)) := by rw [hf', hg', hh']
        _ = _ := by dsimp [D]; ring
  have rightC := ((fc.rpow_const (fun _ => Or.inr ha)).mul
    (gc.rpow_const (fun _ => Or.inr hb))).mul (ic.rpow_const (fun _ => Or.inr hc))
  calc
    _ ≤ ∫ x, D * (F' x ^ a * G' x ^ b * H' x ^ c) ∂μ :=
      integral_mono (cint ((hF.mul hG).mul hH)) (cint (continuous_const.mul rightC)) hpt
    _ = D * ∫ x, F' x ^ a * G' x ^ b * H' x ^ c ∂μ := integral_const_mul _ _
    _ ≤ D := by simpa using mul_le_mul_of_nonneg_left hpath hD
theorem exponents {m : ℝ} (hm : 1 < m) :
    let v := 2+1/m
    let δ := (m+1)/m^2
    (1-δ)/v+1/v+1/m=1 := by
  dsimp
  have hmn : m ≠ 0 := by linarith
  have hden : 2*m+1 ≠ 0 := by linarith
  field_simp
  <;> nlinarith
theorem window_budget {h z Y m v δ L d : ℝ}
    (hh : 0 < h) (hz : 0 < z) (hY : 0 < Y) (hm : 0 < m) (hv : 0 < v)
    (hL : 0 < L) (hscale : h=L*Y^d) (hs : (1-δ)/v+1/v+1/m=1) :
    (h/z)^δ * (h^(v-1))^((1-δ)/v) * (h^(v-1))^(1/v) * (Y^(m-d))^(1/m)
      = h * Y * z^(-δ) * L^(1/m) := by
  have ha : δ + (v-1)*((1-δ)/v) + (v-1)*(1/v) = 1+1/m := by
    have he1 : v*((1-δ)/v + 1/v) = 2-δ := by field_simp <;> ring
    nlinarith [he1]
  have hb : (m-d)*(1/m) + d*(1/m) = 1 := by field_simp <;> ring
  rw [Real.div_rpow hh.le hz.le,
    ← Real.rpow_mul hh.le, ← Real.rpow_mul hh.le, ← Real.rpow_mul hY.le,
    Real.rpow_neg hz.le]
  calc
    _ = h^(δ + (v-1)*((1-δ)/v) + (v-1)*(1/v)) *
        (z^δ)⁻¹ * Y^((m-d)*(1/m)) := by
          rw [Real.rpow_add hh,Real.rpow_add hh]
          ring
    _ = h * h^(1/m) * (z^δ)⁻¹ * Y^((m-d)*(1/m)) := by rw [ha,Real.rpow_add hh,Real.rpow_one]
    _ = _ := by
      have hh' : h^(1/m) = L^(1/m)*Y^(d*(1/m)) := by
        rw [hscale,Real.mul_rpow hL.le (Real.rpow_nonneg hY.le _),← Real.rpow_mul hY.le]
      have hy' : Y^((m-d)*(1/m)) * Y^(d*(1/m)) = Y :=
        by rw [← Real.rpow_add hY,hb,Real.rpow_one]
      rw [hh']
      calc
        _ = h*(Y^((m-d)*(1/m))*Y^(d*(1/m)))*(z^δ)⁻¹*L^(1/m) := by ring
        _ = _ := by rw [hy']
theorem moments_of_sum_bound {f g j : X → ℂ} (v : ℝ) (hv : 0 ≤ v)
    (hf : Continuous f) (hg : Continuous g) (hj : Continuous j)
    (h : ∀ x, ‖j x‖ ≤ ‖f x‖+‖g x‖) :
    (∫ x, ‖j x‖ ^ v ∂μ) ≤
      (2:ℝ)^v * ((∫ x, ‖f x‖^v ∂μ) + ∫ x, ‖g x‖^v ∂μ) := by
  have hF := hf.norm.rpow_const (fun _ => Or.inr hv)
  have hG := hg.norm.rpow_const (fun _ => Or.inr hv)
  have hJ := hj.norm.rpow_const (fun _ => Or.inr hv)
  have hpoint (x : X) : ‖j x‖^v ≤ (2:ℝ)^v * (‖f x‖^v + ‖g x‖^v) := by
    have bound (a b n : ℝ) (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
        (hm : a ≤ b) (hs : n ≤ a+b) : n^v ≤ (2:ℝ)^v*(a^v+b^v) := by
      calc
        _ ≤ (2*b)^v := Real.rpow_le_rpow hn (by linarith) hv
        _ = (2:ℝ)^v*b^v := Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hb
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (by positivity)
    rcases le_total ‖f x‖ ‖g x‖ with hfg | hgf
    · exact bound _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hfg (h x)
    · simpa only [add_comm (‖g x‖^v)] using bound _ _ _ (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) hgf (by simpa [add_comm] using h x)
  calc
    _ ≤ ∫ x, (2:ℝ)^v*(‖f x‖^v+‖g x‖^v) ∂μ := integral_mono (cint hJ)
      (cint (continuous_const.mul (hF.add hG))) hpoint
    _ = _ := by rw [integral_const_mul,integral_add (cint hF) (cint hG)]
end KcNearSparseHolder
-- GridCost
namespace KcNearGridCost
theorem grid_count {z a : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) :
    let k := ⌈z^a⌉₊
    1 ≤ k ∧ z^a ≤ (k:ℝ) ∧ (k:ℝ)+1 ≤ 3*z^a := by
  intro k
  have hp := Real.one_le_rpow hz ha
  have hl : z^a ≤ (k:ℝ) := Nat.le_ceil _
  have hu : (k:ℝ) < z^a+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ z^a)
  refine ⟨?_,hl,by linarith⟩
  exact_mod_cast (show (1:ℝ) ≤ k by linarith)
theorem partial_cell {h z a C : ℝ} {k : ℕ}
    (hh : 1 ≤ Real.sqrt h) (hz : 1 ≤ z) (ha : 0 < a) (hC : 0 ≤ C)
    (hk : 1 ≤ k) (hzk : z^a ≤ (k:ℝ)) (hks : (k:ℝ) ≤ Real.sqrt h) :
    C*Real.log z*(h/k+1+Real.sqrt h) ≤ (6*C/a)*h*z^(-(a/2)) := by
  have hh0 : 0 ≤ h := by
    by_contra! nh
    rw [Real.sqrt_eq_zero_of_nonpos nh.le] at hh
    linarith
  have hp : 0 < z := by linarith
  have hkr : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hroot : Real.sqrt h ≤ h/k := by
    apply (le_div_iff₀ hkr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hks (Real.sqrt_nonneg h),Real.sq_sqrt hh0]
  have hb : h/k+1+Real.sqrt h ≤ 3*(h/k) := by linarith
  have hzpow := Real.rpow_pos_of_pos hp a
  have hrec := div_le_div_of_nonneg_left hh0 hzpow hzk
  have hlog := Real.log_le_rpow_div hp.le (by linarith : 0<a/2)
  have he : z^(a/2) / z^a = z^(-(a/2)) := by
    rw [← Real.rpow_sub hp]; congr 1; ring
  calc
    _ ≤ C * Real.log z * (3*(h/k)) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hC (Real.log_nonneg hz))
    _ ≤ C*(z^(a/2)/(a/2))*(3*(h/z^a)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hC)
        (mul_le_mul_of_nonneg_left hrec (by norm_num)) (by positivity) (by positivity)
    _ = 6*C/a*h*(z^(a/2)/z^a) := by field_simp; ring
    _ = _ := by rw [he]
theorem markov_cost {z h Y δ a c W : ℝ} {k : ℕ} (hz : 1≤z) (hh : 0<h)
    (hY : 1<Y) (hW : 0≤W) (hδ : a+c+c ≤ δ) (hk : (k:ℝ)+1 ≤ 3*z^a) :
    8*((k:ℝ)+1)*(W*h*Y*z^(-δ))/(Real.log Y*(h*z^(-c)))
        ≤ 24*W*(Y/Real.log Y)*z^(-c) := by
  have hp : 0<z := by linarith
  have hL := Real.log_pos hY
  have hrp : z^a*z^(-δ)/z^(-c) ≤ z^(-c) := by
    rw [← Real.rpow_add hp,← Real.rpow_sub hp]
    exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
  have hwpos : 0 ≤ W*h*Y*z^(-δ) := by positivity
  calc
    _ ≤ 8*(3*z^a)*(W*h*Y*z^(-δ))/(Real.log Y*(h*z^(-c))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk
        (by norm_num)) hwpos) (by positivity)
    _ = 24*W*(Y/Real.log Y)*(z^a*z^(-δ)/z^(-c)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrp (by positivity)
end KcNearGridCost
-- R75Application
open Finset MeasureTheory KcNearSparseDual
open scoped BigOperators
namespace KcNearR75
theorem poly_cont {ι : Type*} (T : Finset ι) (a : ι→ℂ) (f : ι→ℤ) :
    Continuous (poly T a f) := continuous_finsetSum _ fun i _ => continuous_const.mul (fourier (f i)).continuous
theorem r75_rpow_of_npow {R : Finset ℕ} {d s : ℕ} {Y C : ℝ} (hd : d ≤ 2*s)
    (h : ∀ ph : ℕ → ℂ, (∀ r ∈ R, ‖ph r‖ ≤ 1) →
      (∫ x : CircleT, ‖∑ r ∈ R, (ph r*(Real.log r:ℂ))*fourier (2*(r:ℤ)^d) x‖^(2*s)
        ∂AddCircle.haarAddCircle) ≤ C*Y^(2*s-d)) :
    ∀ ph : ℕ → ℂ, (∀ r ∈ R, ‖ph r‖ ≤ 1) →
      (∫ x : CircleT, ‖∑ r ∈ R, (ph r*(Real.log r:ℂ))*fourier (2*(r:ℤ)^d) x‖^((2*s:ℕ):ℝ)
        ∂AddCircle.haarAddCircle) ≤ C*Y^(((2*s:ℕ):ℝ)-(d:ℝ)) := by
  intro ph hph
  simpa only [← Nat.cast_sub hd,Real.rpow_natCast] using h ph hph
theorem prefix_bound (R I W : Finset ℕ) (M : ℤ) (d : ℕ) (s ν : Bool)
    (n : ℕ → ℕ) (b e : ℕ → ℝ) (v m δ : ℝ)
    {A B C E : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hE : 0 ≤ E)
    (hv : 0 < v) (hm : 0 < m) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hab : (1-δ)/v+1/v+1/m=1) (hrp : ∀ r ∈ R, 1 ≤ r)
    (hn : ∀ r ∈ R, (n r:ℤ) = M + (if ν then -(2*(r:ℤ)^d) else 2*(r:ℤ)^d))
    (ht : ∀ r ∈ R, ∀ t ∈ I, s=true → t ≤ n r)
    (hw : ∀ r ∈ R, ∀ t ∈ I, (if s then n r-t else n r+t) ∈ W)
    (hsup : ∀ x : CircleT, ‖poly I (fun i => (b i:ℂ)) (fun t => if s then -(t:ℤ) else (t:ℤ)) x‖ ≤ E)
    (hI : ∫ x : CircleT, ‖poly I (fun i => (b i:ℂ)) (fun t => if s then -(t:ℤ) else (t:ℤ)) x‖^v
      ∂AddCircle.haarAddCircle ≤ A)
    (hW : ∫ x : CircleT, ‖poly W (fun i => (e i:ℂ)) (fun t => -(t:ℤ)) x‖^v
      ∂AddCircle.haarAddCircle ≤ B)
    (hR75 : ∀ ph : ℕ→ℂ, (∀ r ∈ R, ‖ph r‖ ≤ 1) →
      ∫ x : CircleT, ‖∑ r ∈ R, (ph r*(Real.log r:ℂ))*fourier (2*(r:ℤ)^d) x‖^m
        ∂AddCircle.haarAddCircle ≤ C) :
    (∑ r ∈ R, Real.log r * |∑ t ∈ I, b t * e (if s then n r-t else n r+t)|) ≤
      E^δ * A^((1-δ)/v) * B^(1/v) * C^(1/m) := by
  classical
  let D := fun r => ∑ t ∈ I, b t * e (if s then n r-t else n r+t)
  let a := fun r : ℕ => (if 0 ≤ D r then Real.log r else -Real.log r)
  let c := fun r : ℕ => phase (D r)*(Real.log r:ℂ)
  let k := fun r : ℕ => 2*(r:ℤ)^d
  let f := fun x => ‖poly I (fun i => (b i:ℂ)) (fun t => if s then -(t:ℤ) else (t:ℤ)) x‖
  let g := fun x => ‖poly W (fun i => (e i:ℂ)) (fun t => -(t:ℤ)) x‖
  let j := fun x => ‖poly R c (fun r => (n r:ℤ)) x‖
  have cp (r) : c r = (a r:ℂ) := by dsimp [c,a,phase]; split <;> simp
  have hp (x) : j x = ‖poly R c k x‖ := by
    have hraw : poly R c (fun r => (n r:ℤ)) x =
        poly R c (fun r => M + (if ν then -(k r) else k r)) x := by
      apply Finset.sum_congr rfl
      intro r hr
      exact congrArg (fun k : ℤ => c r * fourier k x) (hn r hr)
    change ‖poly R c (fun r => (n r:ℤ)) x‖ = _
    rw [hraw,translate_phase R c _ M x]
    cases ν with
    | false => rfl
    | true =>
      change ‖poly R c (fun r => -k r) x‖ = _
      have hc : c = (fun r => (a r:ℂ)) := funext cp
      rw [hc]
      exact flip_real_freq R a k x
  have hJ : ∫ x, j x ^ m ∂AddCircle.haarAddCircle ≤ C := by
    simp_rw [hp]
    exact hR75 (fun r => phase (D r)) (fun r _ => norm_phase _)
  have hl := shifted_prime_rows R I W n b e (fun r => Real.log r) s
    (fun r hr => Real.log_nonneg (by exact_mod_cast hrp r hr)) ht hw
  have hh := KcNearSparseHolder.fourier_triple f g j hv hm hδ hδ1 hab
    (poly_cont _ _ _).norm (poly_cont _ _ _).norm (poly_cont _ _ _).norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hA hB hC hE hsup hI hW hJ
  refine hl.trans ((le_of_eq ?_).trans hh)
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only [f,g,j,c,D]; ring
end KcNearR75
-- SparseGrid
open Finset
open scoped BigOperators
namespace KcNearSparseGrid
theorem all_subintervals {ι : Type*} (R Bad : Finset ι)
    (H K : ℕ) (A B : ι → ℕ → ℝ) (w : ι → ℝ) (T L U : ℝ)
    (hBT : Bad ⊆ R) (hK : 1 ≤ K) (hT : 0 < T) (hL : 0 < L)
    (hw : ∀ r ∈ R, L ≤ w r)
    (hA : ∀ r ∈ R, ∀ t, 0 ≤ A r t) (hB : ∀ r ∈ R, ∀ t, 0 ≤ B r t)
    (hs : ∀ r ∈ Bad, ∃ a b : ℕ, 1 ≤ a ∧ b ≤ H ∧
      T < |∑ t ∈ Icc a b, (A r t - B r t)|)
    (hpiece : ∀ r ∈ R, ∀ k < K,
       (∑ t ∈ Ioc (k*H/K) ((k+1)*H/K), B r t) ≤ T/16)
    (hgrid : ∀ k ≤ K, ∑ r ∈ R,
      w r * |∑ t ∈ Icc 1 (k*H/K), (A r t-B r t)| ≤ U) :
    (Bad.card : ℝ) ≤ 8 * ((K:ℝ)+1) * U / (L*T) := by
  classical
  let F := fun (k : ℕ) (r : ι) => w r * |∑ t ∈ Icc 1 (k*H/K), (A r t-B r t)|
  have hF (k : ℕ) (r : ι) (hr : r ∈ R) : 0 ≤ F k r :=
    mul_nonneg (hL.le.trans (hw r hr)) (abs_nonneg _)
  have lower (r) (hr : r ∈ Bad) : L*(T/8) ≤ ∑ k ∈ range (K+1), F k r := by
    obtain ⟨a,b,ha,hb,hbad⟩ := hs r hr
    have hex : ∃ k ≤ K, T/8 < |∑ t ∈ Icc 1 (k*H/K), (A r t-B r t)| := by
      by_contra! hn
      exact (not_lt_of_ge (KcNearPointOrdinary.grid_cover H K (A r) (B r) T hK
        (hA r (hBT hr)) (hB r (hBT hr)) hn (hpiece r (hBT hr)) a b ha hb)) hbad
    obtain ⟨k,hk,hk'⟩ := hex
    exact (mul_le_mul (hw r (hBT hr)) hk'.le (by positivity) (hL.le.trans (hw r (hBT hr)))).trans
      (Finset.single_le_sum (fun i _ => hF i r (hBT hr)) (Finset.mem_range.mpr (by omega : k < K+1)))
  have htot : (Bad.card:ℝ)*(L*(T/8)) ≤ ((K:ℝ)+1)*U := by
    calc
      _ = ∑ r ∈ Bad, L*(T/8) := by simp [nsmul_eq_mul]
      _ ≤ ∑ r ∈ Bad, ∑ k ∈ range (K+1), F k r := Finset.sum_le_sum lower
      _ = ∑ k ∈ range (K+1), ∑ r ∈ Bad, F k r := Finset.sum_comm
      _ ≤ ∑ k ∈ range (K+1), ∑ r ∈ R, F k r := Finset.sum_le_sum fun k _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hBT (fun r hr _ => hF k r hr)
      _ ≤ ∑ k ∈ range (K+1), U := Finset.sum_le_sum (fun k hk => hgrid k (by
        have := Finset.mem_range.mp hk
        omega))
      _ = _ := by simp [nsmul_eq_mul]
  apply (le_div_iff₀ (mul_pos hL hT)).mpr
  linarith [show (Bad.card:ℝ)*(L*T) = 8*((Bad.card:ℝ)*(L*(T/8))) by ring]
theorem real_endpoints {ι : Type*} (R Bad : Finset ι) (h : ℝ) (K : ℕ)
    (A B : ι → ℕ → ℝ) (w : ι → ℝ) (T L U : ℝ)
    (hBT : Bad ⊆ R) (hK : 1 ≤ K) (hT : 0 < T) (hL : 0 < L)
    (hw : ∀ r ∈ R, L ≤ w r)
    (hA : ∀ r ∈ R, ∀ t, 0 ≤ A r t) (hB : ∀ r ∈ R, ∀ t, 0 ≤ B r t)
    (hs : ∀ r ∈ Bad, ∃ (lo hi : ℝ) (lc rc : Bool),
      T < |∑ t ∈ KcNearPointInterval.originalInterval h lo hi lc rc, (A r t-B r t)|)
    (hpiece : ∀ r ∈ R, ∀ k < K,
       (∑ t ∈ Ioc (k*⌊h⌋₊/K) ((k+1)*⌊h⌋₊/K), B r t) ≤ T/16)
    (hgrid : ∀ k ≤ K, ∑ r ∈ R,
      w r * |∑ t ∈ Icc 1 (k*⌊h⌋₊/K), (A r t-B r t)| ≤ U) :
    (Bad.card : ℝ) ≤ 8 * ((K:ℝ)+1) * U / (L*T) := by
  classical
  apply all_subintervals R Bad ⌊h⌋₊ K A B w T L U hBT hK hT hL hw hA hB _ hpiece hgrid
  intro r hr
  obtain ⟨lo,hi,lc,rc,hbad⟩ := hs r hr
  refine (KcNearPointOrdinary.arith_convex_interval ⌊h⌋₊ (KcNearGrh.inside lo hi lc rc) ?_).elim ?_
  · intro s t u hst htu hs hu
    have h1 : (s:ℝ) ≤ t := Nat.cast_le.mpr hst
    have h2 : (t:ℝ) ≤ u := Nat.cast_le.mpr htu
    obtain ⟨hs,_⟩ := hs
    obtain ⟨_,hu⟩ := hu
    constructor
    · cases lc <;> simp only [Bool.false_eq_true, if_false, if_true] at hs ⊢ <;> linarith
    · cases rc <;> simp only [Bool.false_eq_true, if_false, if_true] at hu ⊢ <;> linarith
  · rintro a ⟨b,ha,hb,he⟩
    exact ⟨a,b,ha,hb,by simpa only [KcNearPointInterval.originalInterval,he] using hbad⟩
end KcNearSparseGrid
-- SparseAssembly
namespace KcNearSparse
open Finset KcNearPointGRH KcNearPointInterval KcNearPointGeometry
open KcNearPointWheel KcNearPointGrh.SingularSamples KcNearPointGrh.SingularExceptions
open Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.SingleN2sSelberg
open scoped Classical
noncomputable section
def sign (s : Bool) : ℤ := if s then -1 else 1
def translated (s : Bool) (d M r : ℕ) := shifted d M (sign s) r
def errSum (s : Bool) (d M z r : ℕ) (h lo hi : ℝ) (lc rc : Bool) : ℝ :=
  ∑ t ∈ originalInterval h lo hi lc rc,
    (wt t - betaV z t) * wt (shift s (translated s d M r) t)
def comparisonExceptions (s : Bool) (d M z : ℕ) (h T : ℝ) : Finset ℕ :=
  (primes (shiftParameter d h)).filter fun r =>
    ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
      T < |errSum s d M z r h lo hi lc rc|
def SparseComparison (d : ℕ) (c A M0 : ℝ) : Prop :=
  ∀ (M : ℕ), M0 ≤ (M:ℝ) → Even M → ∀ h : ℝ,
    Real.sqrt M * Real.log M ≤ h → h ≤ (M:ℝ)/10 → Real.exp 64 ≤ scale M h →
    let z := cutoff M h
    let Y := shiftParameter d h
    ∀ s : Bool, ((comparisonExceptions s d M z h (A*h*(z:ℝ)^(-c))).card : ℝ) ≤
      A * (Y / Real.log Y) * (z:ℝ)^(-c)
private theorem primes_eq {Y : ℝ} (hY : 0 ≤ Y) :
    ((Finset.Icc 1 ⌊2*Y⌋₊).filter (fun r : ℕ => Y < (r:ℝ) ∧ (r:ℝ) ≤ 2*Y ∧ r.Prime)) =
      primes Y := by
  ext r
  have ha := Nat.floor_lt (n := r) hY
  have hb := Nat.le_floor_iff (n := r) (show 0 ≤ 2*Y by linarith)
  simp only [primes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_,hh⟩,hl,_,hp⟩
    exact ⟨⟨by have := ha.mpr hl; omega,hh⟩,hp⟩
  · rintro ⟨⟨hl,hh⟩,hp⟩
    exact ⟨⟨by omega,hh⟩,ha.mp (by omega),hb.mp hh,hp⟩
theorem bounded_cutoff {z : ℕ} {B c Y : ℝ} (hz : 1≤z) (hB : (z:ℝ)≤B)
    (hc : 0≤c) (hY : 1<Y) {T : Finset ℕ} (hT : T ⊆ primes Y) :
    (T.card:ℝ) ≤ ((2*Real.log 4)*B^c)*(Y/Real.log Y)*(z:ℝ)^(-c) := by
  have hY0 : 0≤Y := by linarith
  have hpr (r) (hr : r∈T) : Y<(r:ℝ) ∧ (r:ℝ)≤2*Y ∧ r.Prime := by
    have hm := hT hr
    rw [← primes_eq hY0] at hm
    exact (Finset.mem_filter.mp hm).2
  have hcard := dyadic_prime_card_le hY T hpr
  have hzp : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  have hQ : 0≤Y/Real.log Y := div_nonneg hY0 (Real.log_pos hY).le
  have hpow := Real.rpow_le_rpow hzp.le hB hc
  have h1 : 1 ≤ B^c*(z:ℝ)^(-c) := by
    rw [Real.rpow_neg hzp.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hzp c)).mpr hpow
  have hn : 0≤2*Real.log 4*(Y/Real.log Y) := by positivity
  refine hcard.trans ?_
  calc
    _ = (2*Real.log 4*(Y/Real.log Y))*1 := by ring
    _ ≤ (2*Real.log 4*(Y/Real.log Y))*(B^c*(z:ℝ)^(-c)) :=
      mul_le_mul_of_nonneg_left h1 hn
    _ = _ := by ring
private theorem shiftMinus (M d r : ℕ) (hb : 2*r^d ≤ M) :
    translated true d M r = M - 2*r^d := by
  change ((M:ℤ)+2*(-1)*(r:ℤ)^d).natAbs = M-2*r^d
  have e : (M:ℤ)+2*(-1)*(r:ℤ)^d = ((M-2*r^d:ℕ):ℤ) := by
    rw [Nat.cast_sub hb]
    push_cast
    ring
  rw [e] <;> rfl
private theorem shiftPlus (M d r : ℕ) :
    translated false d M r = M + 2*r^d := by
  change ((M:ℤ)+2*1*(r:ℤ)^d).natAbs = M+2*r^d
  have e : (M:ℤ)+2*1*(r:ℤ)^d = ((M+2*r^d:ℕ):ℤ) := by push_cast;ring
  rw [e] <;> rfl
theorem sample_geometry {d M r : ℕ} (hd : 0 < d) (he : Even M) {h : ℝ}
    (hM : 0 < M) (hh : 0 ≤ h) (hhM : h ≤ (M:ℝ)/10) (hr : r ∈ primes (shiftParameter d h)) :
    2*r^d < M ∧ ∀ s : Bool, 0 < translated s d M r ∧ Even (translated s d M r) ∧
      (M:ℝ)-h/4 ≤ translated s d M r ∧ (translated s d M r : ℝ) ≤ M+h := by
  have hrle : (r:ℝ) ≤ 2*shiftParameter d h := by
    apply (Nat.le_floor_iff' (Finset.mem_filter.mp hr).2.ne_zero).mp
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
  have hrq := shift_le_quarter hd hh hrle
  have hlt := shift_lt_centre hM hhM hrq
  have ⟨hnm,hem,hnp,hep,_⟩ := shift_properties he hlt
  refine ⟨hlt,?_⟩
  intro s
  cases s
  · rw [shiftPlus]
    refine ⟨hnp,hep,?_,?_⟩ <;> push_cast <;> linarith [show (0:ℝ) ≤ (r:ℝ)^d by positivity]
  · rw [shiftMinus _ _ _ hlt.le]
    refine ⟨hnm,hem,?_,?_⟩ <;> rw [Nat.cast_sub hlt.le] <;>
      push_cast <;> linarith [show (0:ℝ) ≤ (r:ℝ)^d by positivity]
theorem translated_int (s : Bool) {d M r : ℕ} (h : 2*r^d≤M) :
    (translated s d M r:ℤ) = (M:ℤ)+(if s then -(2*(r:ℤ)^d) else 2*(r:ℤ)^d) := by
  cases s
  · rw [shiftPlus]
    push_cast <;> simp [sub_eq_add_neg]
  · rw [shiftMinus _ _ _ h,Nat.cast_sub h]
    push_cast <;> simp [sub_eq_add_neg]
private theorem wt_frozen (n : ℕ) : KcNearPointGRH.primeWeight n = wt n := by
  by_cases hp : n.Prime <;> simp [KcNearPointGRH.primeWeight, wt, hp]
private theorem series_frozen (n : ℕ) : KcNearPointGRH.series n = KcNearPointWheel.S n := by
  have ht : KcNearPointGRH.twinFactor = KcNearPointWheel.twin := by
    funext p
    by_cases hp : p.Prime ∧ 2 < p <;>
      simp [KcNearPointGRH.twinFactor, KcNearPointWheel.twin, hp]
  simp only [KcNearPointGRH.series, KcNearPointWheel.S, KcNearPointWheel.C2, ht]
private theorem abs_four (u v l sh sw : ℝ) :
    |u-l*sh| ≤ |u-v| + |v-l*sw| + |l| * |sh-sw| := by
  have h1 := abs_sub_le u v (l*sw)
  have h2 := abs_sub_le u (l*sw) (l*sh)
  have he : |l*sw-l*sh| = |l| * |sh-sw| := by rw [←mul_sub, abs_mul,abs_sub_comm sw sh]
  linarith
private theorem row_triangle (s lc rc : Bool) (d M z r : ℕ) (h lo hi : ℝ) :
    let n := translated s d M r
    let R := originalInterval h lo hi lc rc
    |(∑ t ∈ R, wt t * wt (shift s n t)) - (hi-lo) * S n| ≤
      |errSum s d M z r h lo hi lc rc| +
      |(∑ t ∈ R, betaV z t * wt (shift s n t)) - (hi-lo)*SV z n| +
      |hi-lo| * |S n - SV z n| := by
  intro n R
  let U := ∑ t ∈ R, wt t * wt (shift s n t)
  let Vv := ∑ t ∈ R, betaV z t * wt (shift s n t)
  have he : errSum s d M z r h lo hi lc rc = U-Vv := by
    unfold errSum U Vv
    simp only [sub_mul, Finset.sum_sub_distrib]
    all_goals rfl
  rw [he]
  change |U-(hi-lo)*S n| ≤ |U-Vv| + |Vv-(hi-lo)*SV z n| + |hi-lo| * |S n-SV z n|
  exact abs_four U Vv (hi-lo) (S n) (SV z n)
private theorem card4 {α : Type*} [DecidableEq α] (R A B C D : Finset α)
    (hs : R ⊆ (A ∪ B) ∪ (C ∪ D)) :
    (R.card : ℝ) ≤ A.card + B.card + (C.card + D.card : ℝ) := by
  exact_mod_cast (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
set_option maxHeartbeats 650000 in
theorem shifts_of_sparse_comparison {d : ℕ} (hd : 2 ≤ d)
    {c A M1 : ℝ} (hc : 0 < c) (hc8 : c ≤ 1/8) (hA : 0 ≤ A)
    (hcmp : SparseComparison d c A M1) :
    ∃ D M0 : ℝ, 0 ≤ D ∧ 0 ≤ M0 ∧ ∀ (M : ℕ), M0 ≤ (M:ℝ) → Even M → ∀ h : ℝ,
      Real.sqrt (M:ℝ) * Real.log (M:ℝ) ≤ h → h ≤ (M:ℝ)/10 → Real.exp 64 ≤ scale M h →
      let z : ℝ := cutoff M h
      let Y := shiftParameter d h
      ((primeExceptions d M h (D*h*z^(-c))).card : ℝ) ≤ D*z^(-c)*Y/Real.log Y := by
  obtain ⟨W,hW,hw⟩ := normalized_pointwise_wheel
  obtain ⟨J,N,hJ,hN,hsg⟩ := verified_sample_singular_exception_count d hd
  let D := A + W + 1 + 2*(A+J)
  let K := ((2:ℝ)^((d:ℝ)+3))^4
  let M0 := max (max (max M1 N) 16) (max (Real.exp 2) K)
  have hD0 : 0 ≤ D := by dsimp [D]; linarith
  have hD1 : A+W+1 ≤ D := by dsimp [D]; linarith
  have hD2 : 2*(A+J) ≤ D := by dsimp [D]; linarith
  have h01 : M1 ≤ M0 := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h0N : N ≤ M0 := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h016 : 16 ≤ M0 := (le_max_right _ _).trans (le_max_left _ _)
  have h0e : Real.exp 2 ≤ M0 := (le_max_left _ _).trans (le_max_right _ _)
  have h0K : K ≤ M0 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,M0,hD0,by linarith,?_⟩
  intro M hM hev h hh hhM hpsi zR Y
  let z := cutoff (M:ℝ) h
  let R := primes Y
  let u := (z:ℝ)^(-c)
  have hM16 := h016.trans hM
  have hMe := h0e.trans hM
  have hMp : 0 < M := by exact_mod_cast (show (0:ℝ) < M by linarith)
  have hhh : 0 ≤ h := (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))).trans hh
  have ⟨hz8,_,hzM,_⟩ := cutoff_ranges hMe hh hhM hpsi
  have hzr : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by dsimp [z]; omega)
  have hu : 0 ≤ u := Real.rpow_nonneg (by positivity) _
  have ha8 : (z:ℝ)^(-(1/8):ℝ) ≤ u := Real.rpow_le_rpow_of_exponent_le hzr (by linarith)
  have ha1 : (z:ℝ)⁻¹ ≤ u := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hzr (by linarith)
  obtain ⟨hY2,hYlo,hYhi⟩ := dyadic_sample_range hd hMe (h0K.trans hM) hh hhM
  have hYpos : 0 ≤ Y := by change 2 ≤ Y at hY2; linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by change 2 ≤ Y at hY2; linarith)
  let Q := Y/Real.log Y
  have hQ0 : 0 ≤ Q := div_nonneg hYpos hlog.le
  let B := fun s : Bool => comparisonExceptions s d M z h (A*h*u)
  let F := fun s : Bool => R.filter (fun r => (z:ℝ)^(-(1/8):ℝ) <
    |S (translated s d M r) - SV z (translated s d M r)|)
  have subBounds (s : Bool) (r : ℕ) (hr : r ∈ R) := (sample_geometry (d:=d) (M:=M) (h:=h)
    (by omega) hev hMp hhh hhM hr).2 s
  have hB (s : Bool) : ((B s).card:ℝ) ≤ A*Q*u :=
    hcmp M (h01.trans hM) hev h hh hhM hpsi s
  have hF (s : Bool) : ((F s).card:ℝ) ≤ J*Q*u := by
    have h := hsg M hev (h0N.trans hM) Y hY2 hYlo hYhi z hz8 hzM (sign s)
      (by cases s <;> simp [sign]) (by
        intro r hr
        obtain ⟨hn,he,_,hn2⟩ := subBounds s r hr
        exact ⟨⟨hn,he⟩, by change (translated s d M r : ℝ) ≤ 2*(M:ℝ); linarith⟩)
    exact h.trans (mul_le_mul_of_nonneg_left ha8 (mul_nonneg hJ.le hQ0))
  have valid (s : Bool) (r : ℕ) (hr : r ∈ R) (hbr : r ∉ B s) (hfr : r ∉ F s)
      (lo hi : ℝ) (lc rc : Bool) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ h) :
      let n := translated s d M r
      |(∑ t ∈ originalInterval h lo hi lc rc, wt t * wt (shift s n t)) - (hi-lo) * S n| ≤ D*h*u := by
    intro n
    have h1 : |errSum s d M z r h lo hi lc rc| ≤ A*h*u := by
      apply le_of_not_gt
      intro eh
      exact hbr (Finset.mem_filter.mpr ⟨hr,lo,hi,lc,rc,hlo,hlh,hhi,eh⟩)
    have h2 : |S n - SV z n| ≤ u := by
      refine (le_of_not_gt (fun h' => hfr (Finset.mem_filter.mpr ⟨hr,h'⟩))).trans ha8
    obtain ⟨_,hnEven,hnMin,hnMax⟩ := subBounds s r hr
    have hhW := hw n M h lo hi s lc rc hM16 hh hhM hpsi hnMin hnMax hnEven hlo hlh hhi
    have h3 : |(∑ t ∈ originalInterval h lo hi lc rc, betaV z t * wt (shift s n t)) -
        (hi-lo)*SV z n| ≤ W*h*u := by
      apply hhW.trans
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ha1 (mul_nonneg (by linarith) hhh)
    have h4 : |hi-lo| * |S n - SV z n| ≤ h*u := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlh)]
      exact mul_le_mul (by linarith) h2 (abs_nonneg _) hhh
    refine (row_triangle s lc rc d M z r h lo hi).trans ((add_le_add (add_le_add h1 h3) h4).trans ?_)
    calc
      _ = (A+W+1)*h*u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD1 hhh) hu
  have hcover : primeExceptions d M h (D*h*u) ⊆ ((B true) ∪ (B false)) ∪ ((F true) ∪ (F false)) := by
    intro r hr
    change r ∈ _ at hr
    unfold primeExceptions at hr
    dsimp only at hr
    rw [primes_eq hYpos] at hr
    obtain ⟨hrR,hbad⟩ := Finset.mem_filter.mp hr
    have hlt := (sample_geometry (d:=d) (M:=M) (h:=h) (by omega) hev hMp hhh hhM hrR).1
    obtain ⟨lo,hi,lc,rc,hlo,hlh,hhi,hbad⟩ := hbad
    by_contra hnot
    simp only [Finset.mem_union,not_or] at hnot
    obtain ⟨⟨hb1,hb2⟩,hf1,hf2⟩ := hnot
    rcases hbad with hm | hp
    · have good := valid true r hrR hb1 hf1 lo hi lc rc hlo hlh hhi
      dsimp only at good
      rw [shiftMinus _ _ _ hlt.le] at good
      rw [minus_toNat] at hm
      apply not_lt_of_ge good
      have hI : smallPrimes h lo hi lc rc = originalInterval h lo hi lc rc := by
        ext t
        unfold smallPrimes originalInterval
        constructor
        · intro hx
          obtain ⟨hr,hi⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hr,hi⟩
        · intro hx
          obtain ⟨hr,hi⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hr,hi⟩
      rw [hI] at hm
      simpa only [wt_frozen, series_frozen, shift, Bool.false_eq_true, if_false, if_true] using hm
    · have good := valid false r hrR hb2 hf2 lo hi lc rc hlo hlh hhi
      dsimp only at good
      rw [shiftPlus] at good
      rw [plus_toNat] at hp
      apply not_lt_of_ge good
      have hI : smallPrimes h lo hi lc rc = originalInterval h lo hi lc rc := by
        ext t
        unfold smallPrimes originalInterval
        constructor
        · intro hx
          obtain ⟨hr,hi⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hr,hi⟩
        · intro hx
          obtain ⟨hr,hi⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hr,hi⟩
      rw [hI] at hp
      simpa only [wt_frozen, series_frozen, shift, Bool.false_eq_true, if_false, if_true] using hp
  calc
    _ ≤ ((B true).card : ℝ) + (B false).card + ((F true).card + ((F false).card : ℝ)) :=
      card4 _ _ _ _ _ hcover
    _ ≤ (A*Q*u+A*Q*u)+(J*Q*u+J*Q*u) := add_le_add (add_le_add (hB _) (hB _)) (add_le_add (hF _) (hF _))
    _ = (2*(A+J))*Q*u := by ring
    _ ≤ D*Q*u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD2 hQ0) hu
    _ = _ := by dsimp [Q,u,zR]; ring
end
end KcNearSparse
-- InclusiveEnergy
open Finset MeasureTheory Erdos12Proof KcNearPointOrdinary KcNearSparseDual
namespace KcNearInclusive
theorem poly_coe (T : Finset ℕ) (b : ℕ → ℝ) (x : ℝ) :
    poly T (fun n => (b n:ℂ)) (fun n => (n:ℤ)) (x:CircleT) =
      ∑ n ∈ T, (b n:ℂ) * eK ((n:ℝ)*x) := by
  apply Finset.sum_congr rfl
  intro n _
  apply congrArg ((b n:ℂ) * ·)
  rw [fourier_coe_apply, eK]
  congr 1
  push_cast
  ring
theorem cutoff_sup (s : Bool) {z a b : ℕ} {E : ℝ}
    (h : ∀ x : ℝ, ‖fhat (z:ℝ) a b x‖ ≤ E) (x : CircleT) :
    ‖poly (Icc a b) (fun n => (Fw (z:ℝ) n:ℂ))
      (fun n => if s then -(n:ℤ) else (n:ℤ)) x‖ ≤ E := by
  have hn : ‖poly (Icc a b) (fun n => (Fw (z:ℝ) n:ℂ))
      (fun n => if s then -(n:ℤ) else (n:ℤ)) x‖ =
      ‖poly (Icc a b) (fun n => (Fw (z:ℝ) n:ℂ)) (fun n => (n:ℤ)) x‖ := by
    cases s with
    | false => rfl
    | true => exact flip_real_freq _ _ _ _
  rw [hn]
  induction x using QuotientAddGroup.induction_on
  rename_i x
  simpa only [poly_coe,fhat] using h x
theorem prime_moment (T : Finset ℕ) {v L B : ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hv : 2 < v) (hB : 0 ≤ B) (hD : roughSieveThreshold ≤ (k:ℝ)^(1/8:ℝ))
    (hband : ∀ n ∈ T, L ≤ (n:ℝ) ∧ (n:ℝ) ≤ L+k)
    (hen : ∑ n ∈ T, (pw n)^2 ≤ B*k*Real.log k) :
    (∫ x : CircleT, ‖poly T (fun n => (pw n:ℂ)) (fun n => (n:ℤ)) x‖^v
        ∂AddCircle.haarAddCircle) ≤
      (2:ℝ)^v*((Real.log 4)^v + restrictionMomentConstant v *
          (2*(8*B)/(fullSieveDensityConstant/8))^(v/2)) * (k:ℝ)^(v-1) := by
  classical
  let D := (k:ℝ)^(1/8:ℝ)
  let S : Finset ℕ := T.filter Nat.Prime
  let A : Finset ℕ := S.filter (fun n : ℕ => (n:ℝ) ≤ D)
  let H : Finset ℕ := S.filter (fun n : ℕ => ¬(n:ℝ) ≤ D)
  let PF := fun U : Finset ℕ => poly U (fun n => (pw n:ℂ)) (fun n => (n:ℤ))
  have hD0 : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hAs : ∀ n : ℕ, n∈A → n ∈ T ∧ (n:ℝ) ≤ D := by
    intro n hn
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_filter.mp hs).1,hl⟩
  have hHs : ∀ n : ℕ, n∈H → n ∈ T ∧ n.Prime ∧ D < (n:ℝ) := by
    intro n hn
    obtain ⟨hs,hn'⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp hs).2,lt_of_not_ge hn'⟩
  have hAlo : A ⊆ range (⌊D⌋₊ + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hD0).mpr (hAs n hn).2))
  have low : (∫ x : CircleT, ‖PF A x‖^v ∂AddCircle.haarAddCircle) ≤
      (Real.log 4)^v*(k:ℝ)^(v-1) := by
    let C := (Real.log 4)^v*(k:ℝ)^(v-1)
    have hc := (KcNearR75.poly_cont A (fun n => (pw n:ℂ)) (fun n : ℕ => (n:ℤ))).norm.rpow_const
      (fun _ => Or.inr (show 0 ≤ v by linarith))
    calc
      _ ≤ ∫ _x : CircleT, C ∂AddCircle.haarAddCircle :=
        integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) (fun x => KcNearPrimeEnergy.low_rpow hk hD0 le_rfl hv.le hAlo x)
      _ = _ := by simp [C]
  have high := KcNearPrimeEnergy.prime_large_moment k hk hv hB hD
    (fun n hn => hband n (hHs n hn).1) (fun n hn => (hHs n hn).2)
    ((Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (hHs n hn).1)
      (fun n _ _ => sq_nonneg (pw n))).trans hen)
  have splitp (x : CircleT) : PF T x = PF A x + PF H x := by
    have e1 : PF S x = PF T x := by
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro n hn hnot
      have hnp : ¬n.Prime := fun h => hnot (Finset.mem_filter.mpr ⟨hn,h⟩)
      simp [pw,hnp]
    rw [← e1]
    exact (Finset.sum_filter_add_sum_filter_not S (fun n => (n:ℝ) ≤ D) _).symm
  have hm := KcNearSparseHolder.moments_of_sum_bound v (by linarith)
    (KcNearR75.poly_cont A _ _) (KcNearR75.poly_cont H _ _) (KcNearR75.poly_cont T _ _)
    (fun x => (congrArg norm (splitp x)).le.trans (norm_add_le _ _))
  exact hm.trans ((mul_le_mul_of_nonneg_left (add_le_add low high) (by positivity)).trans_eq (by ring))
theorem window_moment (v : ℝ) (hv : 2<v) :
    ∃ W h0 : ℝ, 0<W ∧ 0<h0 ∧ ∀ M h : ℝ, h0≤h → M^(1/2:ℝ)≤h → h≤M/10 →
      (∫ x : CircleT, ‖poly (Icc (winLo M h) (winHi M h)) (fun n => (pw n:ℂ))
        (fun n => (n:ℤ)) x‖^v ∂AddCircle.haarAddCircle) ≤ W*h^(v-1) := by
  obtain ⟨B,H,hB,hH,hW⟩ := window_sq (1/2) (by norm_num)
  let C := (2:ℝ)^v*((Real.log 4)^v+restrictionMomentConstant v*
    (2*(8*B)/(fullSieveDensityConstant/8))^(v/2))
  have hC : 0<C := by
    dsimp only [C]
    have := restrictionMomentConstant_pos hv
    have := fullSieveDensityConstant_pos
    positivity
  refine ⟨C*5^(v-1),max (max H 2) (roughSieveThreshold^8),by positivity,
    lt_of_lt_of_le hH ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro M h hh hMh hhM
  have hh2 : 2≤h := (le_max_right _ _).trans ((le_max_left _ _).trans hh)
  let k := ⌈4*h⌉₊
  have hk : 4*h ≤ (k:ℝ) := Nat.le_ceil _
  have hk1 : 1 ≤ k := by exact_mod_cast (show (1:ℝ)≤k by linarith)
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hk5 : (k:ℝ) ≤ 5*h := by
    have hs : (k:ℝ) < 4*h+1 := Nat.ceil_lt_add_one (by linarith : 0≤4*h)
    linarith
  have hD : roughSieveThreshold ≤ (k:ℝ)^(1/8:ℝ) := by
    have hd8 : roughSieveThreshold^8 ≤ (k:ℝ) := by
      have := (le_max_right _ _).trans hh
      linarith
    have hr := Real.rpow_le_rpow (pow_nonneg roughSieveThreshold_pos.le 8) hd8
      (by norm_num : (0:ℝ)≤1/8)
    have hr' : (roughSieveThreshold^8 : ℝ)^(1/8:ℝ) = roughSieveThreshold := by
      rw [← Real.rpow_natCast roughSieveThreshold 8,← Real.rpow_mul roughSieveThreshold_pos.le]
      norm_num
    rwa [hr'] at hr
  let T := Icc (winLo M h) (winHi M h)
  have hhpos : 0<h := by linarith
  have ⟨hwl,_,_,hwh⟩ := sieve_win M h hh2 (by linarith)
  have hI (n) (hn : n ∈ T) : M-2*h≤(n:ℝ) ∧ (n:ℝ)≤(M-2*h)+(k:ℝ) := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
    have hnr : (n:ℝ)≤(winHi M h:ℝ) := by exact_mod_cast h2
    exact ⟨hwl.trans (by exact_mod_cast h1),by linarith⟩
  have hlog : Real.log h ≤ Real.log k := Real.log_le_log hhpos (by linarith)
  have hE : ∑ n∈T, (pw n)^2 ≤ B*k*Real.log k := by
    exact (hW M h ((le_max_left _ _).trans ((le_max_left _ _).trans hh)) hMh hhM).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hB.le) hlog
        (Real.log_nonneg (by linarith)) (mul_nonneg hB.le hk0.le))
  have hm := prime_moment T k hk1 hv hB.le hD hI hE
  have hpow := Real.rpow_le_rpow hk0.le hk5 (by linarith : 0≤v-1)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤5) hhpos.le] at hpow
  exact hm.trans ((mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by ring))
theorem db_moment (v : ℝ) (hv : 2<v) :
    ∃ C : ℝ, 0<C ∧ ∀ (z k : ℕ), 2≤z → 1≤k → roughSieveThreshold≤z →
      roughSieveThreshold≤(k:ℝ)^(1/8:ℝ) → z≤k → primorial z≤k →
      ∀ T ⊆ Finset.Icc 1 k, (∫ x : CircleT,
        ‖poly T (fun n => (Fw (z:ℝ) n:ℂ)) (fun n => (n:ℤ)) x‖^v
        ∂AddCircle.haarAddCircle) ≤ C*(k:ℝ)^(v-1) := by
  classical
  obtain ⟨W,hW,hw⟩ := KcNearPrimeEnergy.wheel_moment v hv
  let L := Real.log 4
  have hL : 0<L := Real.log_pos (by norm_num)
  let P := (2:ℝ)^v*((Real.log 4)^v+restrictionMomentConstant v*
    (2*(8*L)/(fullSieveDensityConstant/8))^(v/2))
  have hP : 0<P := by
    dsimp only [P]
    have := restrictionMomentConstant_pos hv
    have := fullSieveDensityConstant_pos
    positivity
  refine ⟨(2:ℝ)^v*(P+W),by positivity,?_⟩
  intro z k hz hk hDz hD hzk hvk T hT
  let V := primorial z
  let κ := (V:ℝ)/V.totient
  let B := T.filter (fun n => n.Coprime V)
  let U := fun x : CircleT => poly T (fun n => (Fw (z:ℝ) n:ℂ)) (fun n => (n:ℤ)) x
  let Pf := fun x : CircleT => poly T (fun n => (pw n:ℂ)) (fun n => (n:ℤ)) x
  let Bf := fun x : CircleT => poly B (fun _ => (κ:ℂ)) (fun n => (n:ℤ)) x
  have ht (n) (hn : n∈T) : n≤k := (Finset.mem_Icc.mp (hT hn)).2
  have hE := KcNearPrimeEnergy.weight_energy hk (fun n hn => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (ht n hn)))
  have hprime : (∫ x : CircleT, ‖Pf x‖^v ∂AddCircle.haarAddCircle) ≤ P*(k:ℝ)^(v-1) :=
    prime_moment T k hk hv hL.le hD (L:=0) (fun n hn => ⟨by positivity,by
      simpa using ((Nat.cast_le (α:=ℝ)).mpr (ht n hn))⟩) hE
  have hbeta : (∫ x : CircleT, ‖Bf x‖^v ∂AddCircle.haarAddCircle) ≤ W*(k:ℝ)^(v-1) :=
    hw z k hz hk hDz hzk hvk B ((Finset.filter_subset ..).trans hT)
      (fun n hn => (Finset.mem_filter.mp hn).2)
  have hvz : Vz (z:ℝ) = V := by simp [Vz,V,primorial]
  have hy (x : CircleT) : U x = Pf x - Bf x := by
    dsimp only [U,Pf,Bf,poly]
    rw [show ∑ n ∈ B, (κ:ℂ)*fourier (n:ℤ) x =
        ∑ n ∈ T, (if n.Coprime V then (κ:ℂ) else 0)*fourier (n:ℤ) x by
      simp only [B,Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : n.Coprime V <;> simp [hn]]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hw : Fw (z:ℝ) n = pw n - (if n.Coprime V then κ else 0) := by
      unfold Fw kap
      rw [hvz] <;> split_ifs <;> first | rfl | contradiction
    have hi : ((if n.Coprime V then κ else 0:ℝ):ℂ) =
        (if n.Coprime V then (κ:ℂ) else 0) := by
      split_ifs <;> first | rfl | contradiction
    rw [hw, Complex.ofReal_sub, hi, sub_mul]
  have hm := KcNearSparseHolder.moments_of_sum_bound v (by linarith)
    (KcNearR75.poly_cont T _ _) (KcNearR75.poly_cont B _ _) (KcNearR75.poly_cont T _ _)
    (fun x => (congrArg norm (hy x)).le.trans (norm_sub_le _ _))
  exact hm.trans ((mul_le_mul_of_nonneg_left (add_le_add hprime hbeta) (by positivity)).trans_eq (by ring))
end KcNearInclusive
-- GridAssembly
open Finset KcNearPointGRH KcNearPointOrdinary
namespace KcNearGridAssembly
theorem grid_sqrt {M h a : ℝ} (hh : 1 ≤ h) (hsc : 1 ≤ scale M h)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hz : 1 ≤ cutoff M h) :
    (⌈(cutoff M h:ℝ)^a⌉₊:ℝ) ≤ Real.sqrt h := by
  let z := cutoff M h
  have hzreal : 1 ≤ (z:ℝ) := by exact_mod_cast hz
  have hup : (z:ℝ)^a ≤ (z:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hzreal ha1
  have hceil : ⌈(z:ℝ)^a⌉₊ ≤ z := Nat.ceil_le.mpr hup
  have hlo : 0 < scale M h := by linarith
  have hs : scale M h ≤ h := (min_le_right _ _).trans ((Real.log_le_sub_one_of_pos
    (by linarith : 0<h)).trans (by linarith))
  have hzlim : (z:ℝ) ≤ Real.log h/8 := by
    apply (Nat.floor_le (div_nonneg (Real.log_nonneg hsc) (by norm_num))).trans
    exact div_le_div_of_nonneg_right (Real.log_le_log hlo hs) (by norm_num)
  have hlog := Real.log_le_rpow_div (show 0 ≤ h by linarith) (by norm_num : (0:ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at hlog
  exact ((Nat.cast_le (α:=ℝ)).mpr hceil).trans (by linarith [Real.sqrt_nonneg h])
theorem exception_count {ι : Type*} (R Bad : Finset ι) (z k : ℕ) (h Y a c δ C W : ℝ)
    (A B : ι → ℕ → ℝ) (wt : ι → ℝ)
    (hBT : Bad ⊆ R) (hz : 1 ≤ (z:ℝ)) (hh : 0 < h) (hroot : 1 ≤ Real.sqrt h)
    (hY : 1<Y) (ha : 0 < a) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hac : c ≤ a/2) (hδ : a+c+c ≤ δ)
    (hk : k = ⌈(z:ℝ)^a⌉₊) (hks : (k:ℝ) ≤ Real.sqrt h)
    (hw : ∀ r ∈ R, Real.log Y ≤ wt r)
    (hA : ∀ r ∈ R, ∀ t, 0 ≤ A r t) (hB : ∀ r ∈ R, ∀ t, 0 ≤ B r t)
    (hbad : ∀ r ∈ Bad, ∃ (lo hi : ℝ) (lc rc : Bool),
        (1+96*C/a)*h*(z:ℝ)^(-c) <
          |∑ t ∈ KcNearPointInterval.originalInterval h lo hi lc rc, (A r t-B r t)|)
    (hpiece : ∀ r ∈ R, ∀ j < k,
        (∑ t ∈ Ioc (j*⌊h⌋₊/k) ((j+1)*⌊h⌋₊/k), B r t) ≤
          C*Real.log z*(h/k+1+Real.sqrt h))
    (hgrid : ∀ j ≤ k, ∑ r ∈ R, wt r * |∑ t ∈ Icc 1 (j*⌊h⌋₊/k),
        (A r t-B r t)| ≤ W*h*Y*(z:ℝ)^(-δ)) :
    (Bad.card:ℝ) ≤ 24*W*(Y/Real.log Y)*(z:ℝ)^(-c) := by
  let T := (1+96*C/a)*h*(z:ℝ)^(-c)
  have z0 : 0 < (z:ℝ) := by linarith
  have hu := KcNearGridCost.grid_count hz ha.le
  change 1 ≤ ⌈(z:ℝ)^a⌉₊ ∧ _ at hu
  rw [← hk] at hu
  obtain ⟨hk1,hzk,hku⟩ := hu
  have h0 : 0 < h*(z:ℝ)^(-c) := mul_pos hh (Real.rpow_pos_of_pos z0 _)
  have hcoeff : 0 ≤ 96*C/a := div_nonneg (by positivity) ha.le
  have hT : h*(z:ℝ)^(-c) ≤ T := by
    dsimp only [T]
    nlinarith [mul_nonneg hcoeff h0.le]
  have hp := KcNearGridCost.partial_cell hroot hz ha hC hk1 hzk hks
  have hle : (z:ℝ)^(-(a/2)) ≤ (z:ℝ)^(-c) :=
    Real.rpow_le_rpow_of_exponent_le hz (by linarith)
  have hpiece' : C*Real.log z*(h/k+1+Real.sqrt h) ≤ T/16 := by
    refine hp.trans ((mul_le_mul_of_nonneg_left hle (by positivity : 0≤6*C/a*h)).trans ?_)
    dsimp only [T]
    have hcomp : 16 * (6*C/a*h*(z:ℝ)^(-c)) = (96*C/a)*(h*(z:ℝ)^(-c)) := by ring
    nlinarith
  have hb := KcNearSparseGrid.real_endpoints R Bad h k A B wt T (Real.log Y)
    (W*h*Y*(z:ℝ)^(-δ)) hBT hk1 (h0.trans_le hT) (Real.log_pos hY)
    hw hA hB hbad (fun r hr j hj => (hpiece r hr j hj).trans hpiece') hgrid
  refine hb.trans ((div_le_div_of_nonneg_left (by positivity) (mul_pos (Real.log_pos hY) h0)
    (mul_le_mul_of_nonneg_left hT (Real.log_pos hY).le)).trans ?_)
  exact KcNearGridCost.markov_cost hz hh hY hW hδ hku
theorem step_size (j H k : ℕ) {h : ℝ} (hH : (H:ℝ)≤h) (hk : 1≤k) :
    (((j+1)*H/k+1-(j*H/k+1):ℕ):ℝ) ≤ h/k+1 := by
  have hk0 : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  let u := (k:ℝ)^(1/(9:ℝ))
  have hu : u^9 = (k:ℝ) := by
    dsimp [u]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hk0.le (by decide : (9:ℕ)≠0)
  have he := count_diff j H k h u (by omega) hH (Real.rpow_pos_of_pos hk0 _) hu.le
  rwa [hu] at he
theorem wheel_cell :
    ∃ C H0 : ℝ, 0<C ∧ 0<H0 ∧ ∀ M h : ℝ, H0≤h → M^(1/2:ℝ)≤h → h≤M/10 →
      ∀ z : ℕ, 2≤z → ∀ n ∈ NSet M h, ∀ s : Bool, ∀ k j : ℕ, 1≤k → j<k →
      (∑ t ∈ Finset.Ioc (j*⌊h⌋₊/k) ((j+1)*⌊h⌋₊/k),
        (if t.Coprime (primorial z) then (primorial z:ℝ)/(primorial z).totient else 0) *
          pw (if s then n-t else n+t)) ≤
        C*Real.log z*(h/k+1+Real.sqrt h) := by
  obtain ⟨A,H,hA,hH,h⟩ := short_window (1/2) (by norm_num)
  obtain ⟨B,hB,hkap⟩ := KcNearWheelEnergy.ratio_bound
  refine ⟨A*B,H,mul_pos hA hB,hH,?_⟩
  intro M x hxlow hMx hxM z hz n hn s k j hk hj
  let Hn := ⌊x⌋₊
  let a := j*Hn/k
  let b := (j+1)*Hn/k
  have hb : b≤Hn := by
    dsimp [b]
    calc
      _ ≤ k*Hn/k := Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
      _ = _ := Nat.mul_div_cancel_left _ (by omega)
  have h1 := h M x hxlow hMx hxM n hn (a+1) b (Nat.succ_pos a) hb
  let f := fun t => if s then n-t else n+t
  have hs : ∑ t∈Icc (a+1) b, pw (f t) ≤ A*(((b+1-(a+1):ℕ):ℝ)+Real.sqrt x) := by
    cases s
    · exact h1.2
    · exact h1.1
  have hlen := step_size j Hn k (Nat.floor_le (show 0≤x by linarith)) hk
  have hb0 : 0≤kap z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hβ : Vz (z:ℝ) = primorial z := by simp [Vz, primorial]
  have hratio : kap z ≤ B*Real.log z := by simpa [kap,hβ] using hkap z hz
  have hp := count_piece (z:ℝ) f a b hb0
  rw [hβ] at hp
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hx0 : 0≤x := by linarith
  have he : 0 ≤ A*(x/k+1+Real.sqrt x) := by positivity
  calc
    _ ≤ kap z * ∑ t∈Icc (a+1) b, pw (f t) := by simpa only [kap,hβ] using hp
    _ ≤ kap z * (A*(x/k+1+Real.sqrt x)) := mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_left (add_le_add hlen (le_refl (Real.sqrt x))) hA.le)) hb0
    _ ≤ (B*Real.log z)*(A*(x/k+1+Real.sqrt x)) := mul_le_mul_of_nonneg_right hratio he
    _ = _ := by ring
end KcNearGridAssembly
-- SparsePrefix
open Finset MeasureTheory KcNearSparseDual KcNearPointOrdinary KcNearPointGRH
open KcNearPointInterval KcNearSparse KcNearPointGrh.SingularSamples
namespace KcNearSparsePrefix
theorem evaluate {R : Finset ℕ} (n : ℕ → ℕ) (s : Bool) (d z a b M : ℕ)
    (h : ℝ) (hz : 2≤z) (hb : b≤⌊h⌋₊) (hh : 0≤h)
    (hr : ∀ r∈R, 1≤r) (hn : ∀ r∈R, n r ∈ NSet M h)
    (hna : ∀ r∈R, ⌊h⌋₊≤n r)
    (hf : ∀ r∈R, (n r:ℤ) = (M:ℤ)+(if s then -(2*(r:ℤ)^d) else 2*(r:ℤ)^d))
    {v m δ A B C E : ℝ} (hA : 0<A) (hB : 0<B) (hC : 0<C) (hE : 0≤E)
    (hv : 0<v) (hm : 0 < m) (hδ : 0≤δ) (hδ1 : δ≤1) (hab : (1-δ)/v+1/v+1/m=1)
    (hsup : ∀ x:ℝ, ‖fhat z a b x‖ ≤ E)
    (hI : (∫ x : CircleT, ‖poly (Icc a b) (fun i => (Fw z i:ℂ)) (fun t => (t:ℤ)) x‖^v
      ∂AddCircle.haarAddCircle) ≤ A)
    (hW : (∫ x : CircleT, ‖poly (Icc (winLo M h) (winHi M h)) (fun i => (pw i:ℂ))
      (fun t => (t:ℤ)) x‖^v ∂AddCircle.haarAddCircle) ≤ B)
    (hR75 : ∀ ph : ℕ→ℂ, (∀ r∈R, ‖ph r‖≤1) →
      (∫ x : CircleT, ‖∑ r∈R, (ph r*(Real.log r:ℂ))*fourier (2*(r:ℤ)^d) x‖^m
        ∂AddCircle.haarAddCircle) ≤ C) :
    (∑ r∈R, Real.log r * |∑ t∈Icc a b,
      (wt t - KcNearPointWheel.betaV z t) * wt (shift s (n r) t)|) ≤ E^δ*A^((1-δ)/v)*B^(1/v)*C^(1/m) := by
  let T := Icc a b
  let W := Icc (winLo M h) (winHi M h)
  have htn (r) (hrr : r∈R) (t) (htt : t∈T) : t≤n r :=
    ((Finset.mem_Icc.mp htt).2.trans hb).trans (hna r hrr)
  have hcov (r) (hrr : r∈R) (t) (htt : t∈T) : (if s then n r-t else n r+t)∈W := by
    obtain ⟨hnlo,hnhi⟩ := Finset.mem_Icc.mp (hn r hrr)
    have htp := (Finset.mem_Icc.mp htt).2.trans hb
    dsimp only [W,winLo,winHi]
    cases s <;> simp only [Bool.false_eq_true, if_false,if_true] <;>
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hI' : (∫ x : CircleT,
      ‖poly T (fun i => (Fw z i:ℂ)) (fun t => if s then -(t:ℤ) else (t:ℤ)) x‖^v
        ∂AddCircle.haarAddCircle) ≤ A := by
    cases s with
    | false => exact hI
    | true =>
      change (∫ x : CircleT, ‖poly T (fun i => (Fw z i:ℂ)) (fun t => -(t:ℤ)) x‖^v
        ∂AddCircle.haarAddCircle) ≤ A
      simpa only [flip_real_freq] using hI
  have hW' : (∫ x : CircleT, ‖poly W (fun i => (pw i:ℂ)) (fun t => -(t:ℤ)) x‖^v
      ∂AddCircle.haarAddCircle) ≤ B := by simpa only [flip_real_freq] using hW
  have hx := KcNearR75.prefix_bound R T W (M:ℤ) d s s n (Fw z) pw v m δ hA hB hC hE
    hv hm hδ hδ1 hab hr hf (fun r hrr t htt _ => htn r hrr t htt) hcov
    (KcNearInclusive.cutoff_sup s hsup) hI' hW' hR75
  have hzv : Vz (z:ℝ) = primorial z := by simp [Vz,primorial]
  have hw (t : ℕ) : pw t = wt t := by
    unfold pw wt
    split_ifs <;> first | rfl | contradiction
  have hf' (t : ℕ) : Fw (z:ℝ) t = wt t - KcNearPointWheel.betaV z t := by
    unfold Fw KcNearPointWheel.betaV KcNearPointWheel.V kap
    rw [hzv,hw] <;> split_ifs <;> first | rfl | contradiction
  have he' (r t : ℕ) : wt (if s then n r-t else n r+t) = wt (shift s (n r) t) := by
    cases s <;> rfl
  simpa only [T,hf',hw,he'] using hx
end KcNearSparsePrefix
-- SparseDispatch
open Finset KcNearPointGRH KcNearPointOrdinary KcNearPointInterval KcNearSparse
open KcNearPointGrh.SingularSamples KcNearPointGrh.SingularExceptions
namespace KcNearSparseDispatch
noncomputable section
open scoped Classical
def PrefixEstimate (d : ℕ) (δ W M0 Z0 : ℝ) : Prop :=
  ∀ M : ℕ, M0 ≤ (M:ℝ) → Even M → ∀ h : ℝ,
    Real.sqrt M*Real.log M ≤ h → h ≤ (M:ℝ)/10 → Real.exp 64 ≤ scale M h →
    let Y := shiftParameter d h
    let z := cutoff M h
    Z0 ≤ (z:ℝ) → ∀ s : Bool, ∀ b ≤ ⌊h⌋₊, (∑ r ∈ primes Y, Real.log r *
      |∑ t ∈ Icc 1 b, (wt t-KcNearPointWheel.betaV z t)*wt (shift s (translated s d M r) t)|)
        ≤ W*h*Y*(z:ℝ)^(-δ)
theorem all_intervals (d : ℕ) (hd : 2≤d) {a c δ W M0 Z0 : ℝ}
    (ha : 0<a) (ha1 : a≤1) (hc0 : 0≤c) (hc : c≤a/2) (haδ : a+c+c≤δ) (hW : 0≤W)
    (hpre : PrefixEstimate d δ W M0 Z0) :
    ∃ A N : ℝ, 0≤A ∧ 0≤N ∧ SparseComparison d c A N := by
  obtain ⟨C,H,hC,hH,hcell⟩ := KcNearGridAssembly.wheel_cell
  let L := (2*Real.log 4)*(max Z0 1)^c
  have hL : 0 ≤ L := mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  let A := 1+96*C/a+24*W+L
  let K := ((2:ℝ)^((d:ℝ)+3))^4
  let N := max (max M0 K) (max (Real.exp 2) ((max H 2)^2))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hN : Real.exp 2 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨A,N,hA,(Real.exp_pos _).le.trans hN,?_⟩
  intro M hMN hev h hh hhM hsc z Y s
  have hMe := hN.trans hMN
  have hM0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hMN
  have hMK : K≤(M:ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hMN
  have hMp : 0<(M:ℝ) := (Real.exp_pos _).trans_le hMe
  have hlog : 2≤Real.log M := (Real.le_log_iff_exp_le hMp).mpr hMe
  have hsqrth : Real.sqrt M ≤ h :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith)).trans hh
  have hMm : max H 2 ≤ Real.sqrt M :=
    (Real.le_sqrt (by linarith [le_max_right H (2:ℝ)]) hMp.le).mpr
        (((le_max_right _ _).trans (le_max_right _ _)).trans hMN)
  have hh2 : 2≤h := (le_max_right _ _).trans (hMm.trans hsqrth)
  have hHp : 0<h := by linarith
  have hHle : H≤h := (le_max_left _ _).trans (hMm.trans hsqrth)
  have ⟨hz8,hV,_,_⟩ := cutoff_ranges hMe hh hhM hsc
  have hz1 : 1≤z := by change 8≤z at hz8;omega
  have hz1R : 1≤(z:ℝ) := by exact_mod_cast hz1
  have hr : 1≤Real.sqrt h := by
    exact (Real.le_sqrt (by norm_num) hHp.le).mpr (by nlinarith)
  have ⟨hY2,_,_⟩ := dyadic_sample_range hd hMe hMK hh hhM
  have hY : 1<Y := by change 2≤Y at hY2;linarith
  by_cases hzlarge : Z0≤(z:ℝ)
  swap
  · let T := comparisonExceptions s d M z h (A*h*(z:ℝ)^(-c))
    have hb := bounded_cutoff hz1 ((lt_of_not_ge hzlarge).le.trans (le_max_left Z0 1)) hc0
      hY (T:=T) (Finset.filter_subset ..)
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (div_nonneg (by linarith) (Real.log_pos hY).le)) (Real.rpow_nonneg (by positivity) _))
    change L ≤ A
    dsimp only [A]
    have hpos : 0 ≤ 96*C/a := by positivity
    linarith
  let k := ⌈(z:ℝ)^a⌉₊
  have hks : (k:ℝ) ≤ Real.sqrt h := KcNearGridAssembly.grid_sqrt
    (by linarith) ((Real.one_le_exp (by norm_num)).trans hsc) ha.le ha1 hz1
  have hk := (KcNearGridCost.grid_count hz1R ha.le).1
  let R := primes Y
  let n := translated s d M
  let Bad := comparisonExceptions s d M z h (A*h*(z:ℝ)^(-c))
  let Ar := fun (r t : ℕ) => wt t * wt (shift s (n r) t)
  let Br := fun (r t : ℕ) => KcNearPointWheel.betaV z t * wt (shift s (n r) t)
  have hw0 (r : ℕ) : 0≤wt r := sieve_pw_nonneg r
  have hb0 (t : ℕ) : 0≤KcNearPointWheel.betaV z t := by
    unfold KcNearPointWheel.betaV
    split <;> positivity
  have row (r t : ℕ) : Ar r t-Br r t = (wt t-KcNearPointWheel.betaV z t)*wt (shift s (n r) t) := by
    dsimp only [Ar,Br]
    ring
  have hNatPos : 0<M := by exact_mod_cast hMp
  have hnR (r) (ht : r∈R) : n r ∈ NSet M h := by
    obtain ⟨_,_,hl,hu⟩ := (sample_geometry (d:=d) (M:=M) (h:=h) (by omega) hev hNatPos hHp.le hhM ht).2 s
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by change (M:ℝ)-h ≤ (n r:ℝ);linarith),
      Nat.le_floor hu⟩
  have hlr (r) (ht : r∈R) : Real.log Y ≤ Real.log r := by
    have hL := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
    have hrp : Y<(r:ℝ) := (Nat.floor_lt (by linarith : 0≤Y)).mp (by omega)
    exact Real.log_le_log (by linarith) hrp.le
  have hbad (r) (ht : r∈Bad) : ∃ (lo hi : ℝ) (lc rc : Bool),
      (1+96*C/a)*h*(z:ℝ)^(-c) <
        |∑ t∈originalInterval h lo hi lc rc, (Ar r t-Br r t)| := by
    obtain ⟨_,lo,hi,lc,rc,_,_,_,hx⟩ := Finset.mem_filter.mp ht
    refine ⟨lo,hi,lc,rc,?_⟩
    simp only [row]
    apply lt_of_le_of_lt _ hx
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [A];linarith) hHp.le)
      (Real.rpow_nonneg (by positivity) _)
  have hp (r) (hrr : r∈R) (j : ℕ) (hjk : j<k) :
      ∑ t∈Ioc (j*⌊h⌋₊/k) ((j+1)*⌊h⌋₊/k), Br r t ≤
      C*Real.log z*(h/k+1+Real.sqrt h) := by
    apply hcell M h hHle (by simpa only [Real.sqrt_eq_rpow] using hsqrth) hhM z
      (by omega) (n r) (hnR r hrr) s k j hk hjk
  have hg (j : ℕ) (hjk : j≤k) :
      ∑ r∈R, Real.log r * |∑ t∈Icc 1 (j*⌊h⌋₊/k), (Ar r t-Br r t)| ≤
        W*h*Y*(z:ℝ)^(-δ) := by
    simp only [row]
    apply hpre M hM0 hev h hh hhM hsc hzlarge s _
    calc
      _ ≤ k*⌊h⌋₊/k := Nat.div_le_div_right (Nat.mul_le_mul_right _ hjk)
      _ = _ := Nat.mul_div_cancel_left _ (by omega)
  have he := KcNearGridAssembly.exception_count R Bad z k h Y a c δ C W Ar Br (fun r => Real.log r)
    (Finset.filter_subset ..) hz1R hHp hr hY ha hC.le hW hc haδ rfl hks hlr
    (fun _ _ _ => mul_nonneg (hw0 _) (hw0 _)) (fun _ _ _ => mul_nonneg (hb0 _) (hw0 _))
    hbad hp hg
  refine he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (div_nonneg (by linarith) (Real.log_pos hY).le)) (Real.rpow_nonneg (by positivity) _))
  dsimp only [A]
  have hpos : 0 ≤ 96*C/a := by positivity
  linarith
end
end KcNearSparseDispatch
-- TrueR75
open Finset MeasureTheory KcNearPointGRH KcNearPointOrdinary KcNearPointInterval
open KcNearSparse KcNearSparseDual KcNearPointGrh.SingularSamples KcNearPointGrh.SingularExceptions
open Erdos12Proof
namespace KcNearTrueR75
def Input (d : ℕ) (m C : ℝ) : Prop :=
  ∀ Y : ℝ, 2 ≤ Y → ∀ ph : ℕ→ℂ, (∀ r ∈ primes Y, ‖ph r‖ ≤ 1) →
    (∫ x : CircleT, ‖∑ r ∈ primes Y, (ph r*(Real.log r:ℂ))*fourier (2*(r:ℤ)^d) x‖^m
      ∂AddCircle.haarAddCircle) ≤ C*Y^(m-(d:ℝ))
theorem input_of_eventual {d : ℕ} {m C Y0 : ℝ} (hm : 0 ≤ m) (hd : (d:ℝ) ≤ m)
    (h75 : ∀ Y : ℝ, Y0 ≤ Y → 2 ≤ Y → ∀ ph : ℕ→ℂ, (∀ r∈primes Y, ‖ph r‖ ≤ 1) →
      (∫ x : CircleT, ‖∑ r∈primes Y, (ph r*(Real.log r:ℂ))*fourier (2*(r:ℤ)^d) x‖^m
        ∂AddCircle.haarAddCircle) ≤ C*Y^(m-(d:ℝ))) :
    ∃ C' : ℝ, 0<C' ∧ Input d m C' := by
  classical
  let T : Finset ℕ := Icc 0 ⌊2*Y0⌋₊
  let B : ℝ := 1 + ∑ r∈T, |Real.log r|
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨max C (B^m), (Real.rpow_pos_of_pos hB m).trans_le (le_max_right _ _), ?_⟩
  intro Y hY ph hph
  have hp : 0<Y := by linarith
  have h1 : 1 ≤ Y^(m-(d:ℝ)) := Real.one_le_rpow (by linarith) (by linarith)
  by_cases hYY : Y0 ≤ Y
  · exact (h75 Y hYY hY ph hph).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp.le _))
  let F := fun x : CircleT => ∑ r∈primes Y, (ph r*(Real.log r:ℂ))*fourier (2*(r:ℤ)^d) x
  have hsub : primes Y ⊆ T := by
    intro r hr
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2.trans
      (Nat.floor_le_floor (by linarith : 2*Y ≤ 2*Y0))⟩
  have hf (x : CircleT) : ‖F x‖ ≤ B := by
    calc
      ‖F x‖ ≤ ∑ r∈primes Y, ‖(ph r*(Real.log r:ℂ))*fourier (2*(r:ℤ)^d) x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ r∈primes Y, |Real.log r| := Finset.sum_le_sum fun r hr => by
        rw [norm_mul,norm_mul,Complex.norm_real, Real.norm_eq_abs,
          show ‖fourier (2*(r:ℤ)^d) x‖=1 from Circle.norm_coe _,mul_one]
        exact mul_le_of_le_one_left (abs_nonneg _) (hph r hr)
      _ ≤ ∑ r∈T, |Real.log r| := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => abs_nonneg _)
      _ ≤ B := by dsimp only [B]; linarith
  have hFc : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (fourier (2*(i:ℤ)^d)).continuous
  have hi : Integrable (fun x => ‖F x‖^m) AddCircle.haarAddCircle :=
    (hFc.norm.rpow_const (fun _ => Or.inr hm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ _x : CircleT, B^m ∂AddCircle.haarAddCircle := integral_mono hi (integrable_const _)
      (fun x => Real.rpow_le_rpow (norm_nonneg (F x)) (hf x) hm)
    _ = B^m := by simp
    _ ≤ (max C (B^m))*Y^(m-(d:ℝ)) :=
      (le_max_right _ _).trans (le_mul_of_one_le_right
        ((Real.rpow_nonneg hB.le m).trans (le_max_right _ _)) h1)
theorem prime_shell_eq {Y : ℝ} (hY : 0 ≤ Y) :
    (((Icc 0 ⌊2*Y⌋₊).filter fun n : ℕ => Y<(n:ℝ) ∧ (n:ℝ) ≤ 2*Y).filter Nat.Prime) = primes Y := by
  ext r
  simp only [primes, Finset.mem_filter, Finset.mem_Icc]
  have ha := Nat.floor_lt (n:=r) hY
  have hb := Nat.le_floor_iff (n:=r) (show 0 ≤ 2*Y by linarith)
  constructor
  · rintro ⟨⟨⟨_,hh⟩,hl,_⟩,hp⟩
    exact ⟨⟨by have h := ha.mpr hl; omega,hh⟩,hp⟩
  · rintro ⟨⟨hl,hh⟩,hp⟩
    exact ⟨⟨⟨Nat.zero_le _,hh⟩,ha.mp (by omega),hb.mp hh⟩,hp⟩
theorem input_of_eventual_shell {d s : ℕ} (hd : d ≤ 2*s) {C Y0 : ℝ}
    (hs : ∀ Y : ℝ, Y0 ≤ Y → 2 ≤ Y →
      let T := (((Icc 0 ⌊2*Y⌋₊).filter fun n : ℕ => Y<(n:ℝ) ∧ (n:ℝ) ≤ 2*Y).filter Nat.Prime)
      ∀ ph : ℕ→ℂ, (∀ r∈T, ‖ph r‖ ≤ 1) →
      (∫ x : CircleT, ‖∑ r∈T, (ph r*(Real.log r:ℂ))*fourier (2*(r:ℤ)^d) x‖^(2*s)
        ∂AddCircle.haarAddCircle) ≤ C*Y^(2*s-d)) :
    ∃ C' : ℝ, 0<C' ∧ Input d ((2*s:ℕ):ℝ) C' := by
  apply input_of_eventual (Y0:=Y0) (C:=C) (by positivity) (by exact_mod_cast hd)
  intro Y hY0 hY
  apply KcNearR75.r75_rpow_of_npow hd
  have z := hs Y hY0 hY
  dsimp only at z
  rw [prime_shell_eq (by linarith : 0 ≤ Y)] at z
  exact z
theorem input_of_signal {d s : ℕ} (hd : d ≤ 2*s) {C Y0 : ℝ}
    (hs : ∀ Y : ℝ, Y0 ≤ Y → 2 ≤ Y → ∃ B : ℕ, 1 ≤ B ∧ (B:ℝ) ≤ Y ∧
      (∫ x : CircleT, ‖KcNearConcreteSelberg.signal Y B d x‖^(2*s)
        ∂AddCircle.haarAddCircle) ≤ C*Y^(2*s-d)) :
    ∃ C' : ℝ, 0<C' ∧ Input d ((2*s:ℕ):ℝ) C' := by
  apply input_of_eventual_shell (Y0:=Y0) (C:=C) hd
  intro Y hYY hY
  obtain ⟨B,hB,hBY,h⟩ := hs Y hYY hY
  exact KcNearConcreteSelberg.r75_of_signal Y B d s hB hBY C h
theorem hscale {h : ℝ} (hp : 0<h) (d : ℕ) (hd : 0<d) :
    h = ((2:ℝ)^((d:ℝ)+3))*(shiftParameter d h)^(d:ℝ) := by
  have hbr : 0 < (2:ℝ)^(-(d:ℝ)-3)*h := by positivity
  have hE : (1/(d:ℝ))*(d:ℝ)=1 := by
    field_simp [show (d:ℝ)≠0 by exact_mod_cast hd.ne']
  unfold shiftParameter
  rw [← Real.rpow_mul hbr.le,hE,Real.rpow_one]
  rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  ring_nf <;> norm_num
theorem prefix_from_R75 {d : ℕ} (hd : 2 ≤ d) {m v δ C : ℝ}
    (hC : 0<C) (hv : 2<v) (hm : 0 < m) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hab : (1-δ)/v+1/v+1/m=1) (h75 : Input d m C) :
    ∃ W M0 : ℝ, 0<W ∧ KcNearSparseDispatch.PrefixEstimate d δ W M0 roughSieveThreshold := by
  classical
  obtain ⟨U,hU,hu⟩ := KcNearInclusive.db_moment v hv
  obtain ⟨V,H0,hV,hH0,hvfar⟩ := KcNearInclusive.window_moment v hv
  obtain ⟨M1,H1,hM1,hH1,huni⟩ := uniform_cutoff_fourier
  let L := (2:ℝ)^((d:ℝ)+3)
  let W := (3:ℝ)^δ*U^((1-δ)/v)*V^(1/v)*C^(1/m)*L^(1/m)
  let H := max H0 (max H1 (roughSieveThreshold^8+3))
  let N := max (max M1 (Real.exp 2)) (max (L^4) ((max H 2)^2))
  have hL : 0<L := by dsimp [L]; positivity
  have hw : 0<W := by dsimp [W]; positivity
  refine ⟨W,N,hw,?_⟩
  intro M hM he h hmin hmax hsc Y z hDz s b hbb
  have hMe : Real.exp 2 ≤ (M:ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hMK : L^4 ≤ (M:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMsq : (max H 2)^2 ≤ (M:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hMp : 0 < (M:ℝ) := (Real.exp_pos _).trans_le hMe
  have hMp' : 0<M := by exact_mod_cast hMp
  have hlog : 2 ≤ Real.log M := (Real.le_log_iff_exp_le hMp).mpr hMe
  have hs : Real.sqrt M ≤ h :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith)).trans hmin
  have hHm : max H 2 ≤ Real.sqrt M := (Real.le_sqrt (by linarith [le_max_right H (2:ℝ)]) hMp.le).mpr hMsq
  have hH : H ≤ h := (le_max_left _ _).trans (hHm.trans hs)
  have hh2 : 2 ≤ h := (le_max_right _ _).trans (hHm.trans hs)
  have hh : 0<h := by linarith
  have hHigh : roughSieveThreshold^8+3 ≤ h :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  have ⟨hY2,_,_⟩ := dyadic_sample_range hd hMe hMK hmin hmax
  have hYp : 0<Y := by change 2 ≤ Y at hY2;linarith
  obtain ⟨hz8,hVK,_,_⟩ := cutoff_ranges hMe hmin hmax hsc
  let k := ⌊h⌋₊
  have hkr : (k:ℝ) ≤ h := Nat.floor_le hh.le
  have hkle : h < (k:ℝ)+1 := Nat.lt_floor_add_one h
  have hk1 : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  have hk0 : 0 < (k:ℝ) := by linarith
  have hz1 : 1 ≤ z := by change 8 ≤ z at hz8;omega
  have hz0 : 0<(z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have hzK : z ≤ k := by
    apply Nat.le_floor
    change (z:ℝ) ≤ h
    obtain ⟨_,_,hzM,_⟩ := cutoff_ranges hMe hmin hmax hsc
    have hg := KcNearGridAssembly.grid_sqrt (M:=(M:ℝ)) (h:=h) (a:=1) (by linarith)
      ((Real.one_le_exp (by norm_num)).trans hsc) (by norm_num) le_rfl hz1
    simp only [Real.rpow_one,Nat.ceil_natCast] at hg
    exact hg.trans (Real.sqrt_le_iff.mpr ⟨hh.le,by nlinarith⟩)
  have hVk : primorial z ≤ k := Nat.le_floor (hVK.trans ((Real.log_le_sub_one_of_pos hh).trans (by linarith)))
  have hD : roughSieveThreshold ≤ (k:ℝ)^(1/8:ℝ) := by
    have ht : roughSieveThreshold^8 ≤ (k:ℝ) := by linarith
    have ht' := Real.rpow_le_rpow (pow_nonneg roughSieveThreshold_pos.le 8) ht
      (by norm_num : (0:ℝ) ≤ 1/8)
    rwa [← Real.rpow_natCast roughSieveThreshold 8,← Real.rpow_mul roughSieveThreshold_pos.le,
      show ((8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at ht'
  let n := translated s d M
  let R := primes Y
  have geo (r) (hr : r∈R) := sample_geometry (d:=d) (M:=M) (h:=h)
    (by omega) he hMp' hh.le hmax hr
  have Hn (r) (hr : r∈R) : n r∈NSet M h := by
    obtain ⟨_,_,hl,hu⟩ := (geo r hr).2 s
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by change (M:ℝ)-h ≤ (n r:ℝ);linarith),Nat.le_floor hu⟩
  have Hkt (r) (hr : r∈R) : k ≤ n r := by
    obtain ⟨_,_,hl,_⟩ := (geo r hr).2 s
    exact_mod_cast (show (k:ℝ) ≤ (n r:ℝ) by change (M:ℝ)-h/4 ≤ (n r:ℝ) at hl;linarith)
  have HI := hu z k (by change 8 ≤ z at hz8;omega) hk1 hDz hD hzK hVk (Icc 1 b)
    (fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2.trans hbb⟩)
  have HF := hvfar M h ((le_max_left _ _).trans hH) (by simpa only [Real.sqrt_eq_rpow] using hs) hmax
  have hfs := huni M h (((le_max_left _ _).trans (le_max_left _ _)).trans hM)
    (((le_max_left _ _).trans (le_max_right _ _)).trans hH) hmin hmax hsc 1 b
  let E := (3:ℝ)*(h/z)
  let UA := U*h^(v-1)
  let VB := V*h^(v-1)
  let WC := C*Y^(m-(d:ℝ))
  have hF (x : ℝ) : ‖fhat z 1 b x‖ ≤ E := by
    simpa only [E, ← mul_div_assoc] using hfs x (by decide) hbb
  have heval := KcNearSparsePrefix.evaluate n s d z 1 b M h (by change 8 ≤ z at hz8;omega) hbb hh.le
    (fun r hr => (Finset.mem_filter.mp hr).2.one_le) Hn Hkt
    (fun r hr => translated_int s (geo r hr).1.le) (A:=UA) (B:=VB) (C:=WC)
    (E:=E) (by dsimp [UA]; positivity) (by dsimp [VB]; positivity) (by dsimp [WC]; positivity)
    (by dsimp [E]; positivity) (by linarith) hm hδ hδ1 hab hF
    (HI.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk0.le hkr (by linarith)) hU.le))
    HF (h75 Y hY2)
  refine heval.trans_eq ?_
  have hbu := KcNearSparseHolder.window_budget (d:=(d:ℝ)) hh hz0 hYp hm
    (by linarith : 0<v) hL (hscale hh d (by omega)) hab
  dsimp only [UA,VB,WC,E,W]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (div_nonneg hh.le hz0.le),
    Real.mul_rpow hU.le (Real.rpow_nonneg hh.le _),
    Real.mul_rpow hV.le (Real.rpow_nonneg hh.le _),
    Real.mul_rpow hC.le (Real.rpow_nonneg hYp.le _)]
  calc
    _ = (3^δ*U^((1-δ)/v)*V^(1/v)*C^(1/m)) *
      ((h/z)^δ * (h^(v-1))^((1-δ)/v) * (h^(v-1))^(1/v) *
        (Y^(m-(d:ℝ)))^(1/m)) := by ring
    _ = _ := by rw [hbu]; ring
theorem sparse_comparison_of_R75 {d : ℕ} (hd : 2 ≤ d) {m C : ℝ}
    (hm : 2 ≤ m) (hC : 0<C) (h75 : Input d m C) :
    ∃ c A M0 : ℝ, 0<c ∧ c ≤ 1/8 ∧ 0 ≤ A ∧ 0 ≤ M0 ∧ SparseComparison d c A M0 := by
  let v := 2+1/m
  let δ := (m+1)/m^2
  have hm0 : 0 < m := by linarith
  have hδ : 0<δ := div_pos (by linarith) (sq_pos_of_pos hm0)
  have hδ1 : δ ≤ 1 := (div_le_one (sq_pos_of_pos hm0)).mpr (by nlinarith)
  have hv : 2<v := by dsimp [v]; linarith [one_div_pos.mpr hm0]
  have hab := KcNearSparseHolder.exponents (show 1 < m by linarith)
  obtain ⟨W,N,hW,hpre⟩ := prefix_from_R75 hd hC hv hm0 hδ.le hδ1 hab h75
  obtain ⟨A,M0,hA,hM0,has⟩ := KcNearSparseDispatch.all_intervals d hd (a:=δ/4) (c:=δ/8)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hW.le hpre
  exact ⟨δ/8,A,M0,by linarith,by linarith,hA,hM0,has⟩
theorem shifts_of_signal {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ 2*s) {C Y0 : ℝ}
    (hS : ∀ Y : ℝ, Y0 ≤ Y → 2 ≤ Y → ∃ B : ℕ, 1 ≤ B ∧ (B:ℝ) ≤ Y ∧
      (∫ x : CircleT, ‖KcNearConcreteSelberg.signal Y B d x‖^(2*s)
        ∂AddCircle.haarAddCircle) ≤ C*Y^(2*s-d)) :
    ∃ c D N : ℝ, 0<c ∧ 0 ≤ D ∧ ∀ (M : ℕ), N ≤ (M:ℝ) → Even M → ∀ h : ℝ,
      Real.sqrt (M:ℝ)*Real.log (M:ℝ) ≤ h → h ≤ (M:ℝ)/10 → Real.exp 64 ≤ scale M h →
      let z : ℝ := cutoff M h
      let Y := shiftParameter d h
      ((primeExceptions d M h (D*h*z^(-c))).card : ℝ) ≤ D*z^(-c)*Y/Real.log Y := by
  obtain ⟨C',hC',h75⟩ := input_of_signal hs hS
  have hm : (2:ℝ) ≤ ((2*s:ℕ):ℝ) := by exact_mod_cast hd.trans hs
  obtain ⟨c,A,M0,hc,hc8,hA,_,hcmp⟩ := sparse_comparison_of_R75 hd hm hC' h75
  obtain ⟨D,N,hD,_,ht⟩ := shifts_of_sparse_comparison hd hc hc8 hA hcmp
  exact ⟨c,D,N,hc,hD,ht⟩
end KcNearTrueR75

namespace KcNearTrueR75

theorem sampled_shift_complete {d : ℕ} (hd : 2 ≤ d) :
    ∃ c D N : ℝ, 0<c ∧ 0 ≤ D ∧ ∀ (M : ℕ), N ≤ (M:ℝ) → Even M → ∀ h : ℝ,
      Real.sqrt (M:ℝ)*Real.log (M:ℝ) ≤ h → h ≤ (M:ℝ)/10 → Real.exp 64 ≤ scale M h →
      let z : ℝ := cutoff M h
      let Y := shiftParameter d h
      ((primeExceptions d M h (D*h*z^(-c))).card : ℝ) ≤ D*z^(-c)*Y/Real.log Y := by
  obtain ⟨s,Y,C,_,hds,_,_,hy⟩ := KcNearPointR75.r75 d hd
  have hd2 : d ≤ 2*s := by omega
  obtain ⟨C',hC',H⟩ := input_of_eventual_shell (s:=s) (Y0:=Y) (C:=C) hd2 (fun X hX _ => hy X hX)
  have hm : (2:ℝ) ≤ ((2*s:ℕ):ℝ) := by exact_mod_cast hd.trans hd2
  obtain ⟨c,A,M,hc,hcu,hA,_,hcmp⟩ := sparse_comparison_of_R75 hd hm hC' H
  obtain ⟨D,N,hD,_,hf⟩ := KcNearSparse.shifts_of_sparse_comparison hd hc hcu hA hcmp
  exact ⟨c,D,N,hc,hD,hf⟩

end KcNearTrueR75
