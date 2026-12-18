import Conjectures.Goldbach.KcDeviationNearPointGrh.SingularBridge

open Filter Finset
open KcNearPointWheel KcNearPointGrh.SingularSamples
open scoped BigOperators

namespace KcNearPointGrh.SingularExceptions

private theorem cut_bound {α : Type*} (R : Finset α) (f : α → ℝ)
    (h0 : ∀ r ∈ R, 0 ≤ f r) (t : ℝ) :
    ((R.filter (fun r => t < f r)).card : ℝ) * t ≤ ∑ r ∈ R, f r := by
  classical
  let T := R.filter (fun r => t < f r)
  calc
    _ = ∑ _r ∈ T, t := by simp [T]
    _ ≤ ∑ r ∈ T, f r := Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2.le)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r hr _ => h0 r hr)

set_option maxHeartbeats 500000 in
theorem finite_singular_exception_count {α : Type*} {z : ℕ} (hz : 8 ≤ z)
    (R : Finset α) (n : α → ℕ) (hn : ∀ r ∈ R, 0 < n r ∧ Even (n r))
    {Q K A B : ℝ} (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcard : (R.card : ℝ) ≤ K * Q)
    (hsig : ∑ r ∈ R, sigmaZ z (n r) ≤ A * Q / (z : ℝ))
    (hsq : ∑ r ∈ R, S (n r) ^ 2 ≤ B * Q) :
    (((R.filter (fun r => (z : ℝ) ^ (-(1/8) : ℝ) < |S (n r) - SV z (n r)|)).card : ℝ)) ≤
      (4 * K + A + B) * Q * (z : ℝ) ^ (-(1/8) : ℝ) := by
  classical
  let u := (z : ℝ) ^ (1/8 : ℝ)
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hz0 : (0 : ℝ) ≤ z := by positivity
  have hu1 : 1 ≤ u := Real.one_le_rpow hz1 (by norm_num)
  have hu : 0 < u := by linarith
  have hu8 : u ^ 8 = (z : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0]
    norm_num
  have hneg : (z : ℝ) ^ (-(1/8) : ℝ) = 1 / u := by
    rw [Real.rpow_neg hz0]
    exact (one_div u).symm
  rw [hneg]
  let Bad := R.filter (fun r => 1 / u < |S (n r) - SV z (n r)|)
  change (Bad.card : ℝ) ≤ _
  by_cases hlu : u ≤ 4
  · have hc : (Bad.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have hkq : 0 ≤ K * Q := mul_nonneg hK hQ
    rw [mul_one_div, le_div_iff₀ hu]
    calc
      (Bad.card : ℝ) * u ≤ (K * Q) * 4 := mul_le_mul (hc.trans hcard) hlu hu.le hkq
      _ ≤ (4 * K + A + B) * Q := by
        have h : 4*K ≤ 4*K+A+B := by linarith
        calc
          _ = (4*K)*Q := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h hQ
  · have h4 : 4 ≤ u := le_of_lt (lt_of_not_ge hlu)
    let T := R.filter (fun r => u ^ 2 < S (n r) ^ 2)
    let F := R.filter (fun r => 1 / u ^ 4 < sigmaZ z (n r))
    have hpow (a b : ℕ) (hab : a ≤ b) : u ^ a ≤ u ^ b := pow_le_pow_right₀ hu1 hab
    have hcover : Bad ⊆ T ∪ F := by
      intro r hr
      obtain ⟨hrR, hbad⟩ := Finset.mem_filter.mp hr
      by_contra hnot
      rw [Finset.mem_union] at hnot
      push Not at hnot
      have hnot1 : ¬ u^2 < S (n r)^2 := fun hh => hnot.1 (Finset.mem_filter.mpr ⟨hrR,hh⟩)
      have hnot2 : ¬ 1 / u^4 < sigmaZ z (n r) := fun hh => hnot.2 (Finset.mem_filter.mpr ⟨hrR,hh⟩)
      have hS : S (n r) ≤ u := by
        exact le_of_sq_le_sq (le_of_not_gt hnot1) hu.le
      have hs0 : 0 ≤ sigmaZ z (n r) := Finset.sum_nonneg (fun _ _ => by positivity)
      have hF : sigmaZ z (n r) ≤ 1 / u^4 := le_of_not_gt hnot2
      have hdom : 0 ≤ 4 * sigmaZ z (n r) + 8 / (z : ℝ) := by positivity
      have hzz : 1 / (z : ℝ) ≤ 1 / u ^ 4 := by
        rw [← hu8]
        exact one_div_le_one_div_of_le (pow_pos hu _) (hpow 4 8 (by decide))
      have hlin : 4 * sigmaZ z (n r) + 8 / (z : ℝ) ≤ 12 / u^4 := by
        simp only [div_eq_mul_inv, one_mul] at hF hzz ⊢
        linarith only [hF, hzz]
      have hterm : u * (12 / u^4) ≤ 1 / u := by
        have h12 : 12 ≤ u^2 := by nlinarith
        have hmul : 12*u^2 ≤ u^4 := by
          calc
            _ ≤ u^2*u^2 := mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
            _ = _ := by ring
        apply (le_div_iff₀ hu).2
        calc
          u * (12 / u ^ 4) * u = (12*u^2)/u^4 := by ring
          _ ≤ 1 := (div_le_one (pow_pos hu _)).2 hmul
      exact (not_lt_of_ge (((abs_SV_sub_S_le hz (hn r hrR).2 (hn r hrR).1).1.trans
        (mul_le_mul hS hlin hdom hu.le)).trans hterm)) hbad
    have hT1 : (T.card : ℝ) * u^2 ≤ B * Q :=
      (cut_bound R (fun r => S (n r)^2) (fun _ _ => sq_nonneg _) (u^2)).trans hsq
    have hT : (T.card : ℝ) ≤ B * Q / u := by
      refine (le_div_iff₀ hu).2 ?_
      exact (mul_le_mul_of_nonneg_left (by simpa using hpow 1 2 (by decide)) (Nat.cast_nonneg _)).trans hT1
    have hF1 : (F.card : ℝ) * (1 / u^4) ≤ A * Q / u^8 := by
      have h := cut_bound R (fun r => sigmaZ z (n r))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (1/u^4)
      exact h.trans (by simpa only [hu8] using hsig)
    have hF : (F.card : ℝ) ≤ A * Q / u := by
      apply (le_div_iff₀ hu).2
      have h1 : (F.card : ℝ) / u^4 ≤ A*Q/u^8 := by
        rw [mul_one_div] at hF1
        exact hF1
      have h2 : (F.card : ℝ) ≤ A*Q/u^8 * u^4 := (div_le_iff₀ (pow_pos hu _)).1 h1
      have h3 : (A*Q/u^8 * u^4) * u = A*Q/u^3 := by
        field_simp [hu.ne'] <;> ring
      calc
        _ ≤ (A*Q/u^8 * u^4) * u := mul_le_mul_of_nonneg_right h2 hu.le
        _ = A*Q/u^3 := h3
        _ ≤ A*Q/u := div_le_div_of_nonneg_left (mul_nonneg hA hQ) hu (by simpa using hpow 1 3 (by decide))
        _ ≤ A*Q := div_le_self (mul_nonneg hA hQ) hu1
    have hcards : (Bad.card : ℝ) ≤ (T.card : ℝ) + (F.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [mul_one_div]
    calc
      _ ≤ _ := hcards
      _ ≤ B * Q / u + A * Q / u := add_le_add hT hF
      _ = (A+B)*Q/u := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hQ) hu.le

private theorem log_li_le {Y : ℝ} (hY : 2 ≤ Y) :
    (∫ x : ℝ in Y..(2*Y), (1 / Real.log x)) ≤ Y / Real.log Y := by
  have hY1 : 1 < Y := by linarith
  have hYp : 0 < Y := by linarith
  have hends : Y ≤ 2*Y := by linarith
  have hc : IntervalIntegrable (fun _ : ℝ => 1 / Real.log Y) MeasureTheory.volume Y (2 * Y) :=
    continuous_const.intervalIntegrable _ _
  have hg : IntervalIntegrable (fun x : ℝ => 1 / Real.log x) MeasureTheory.volume Y (2 * Y) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hends]
    intro x hx
    have hx1 : 1 < x := hY1.trans_le hx.1
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos hx1).ne').continuousWithinAt
  have hh := intervalIntegral.integral_mono_on hends hg hc (fun x hx =>
    one_div_le_one_div_of_le (Real.log_pos hY1) (Real.log_le_log hYp hx.1))
  rw [intervalIntegral.integral_const, show 2 * Y - Y = Y by ring] at hh
  simpa [smul_eq_mul, div_eq_mul_inv] using hh

private theorem eventual_sigma_error (d : ℕ) (hd : 2 ≤ d) :
    ∃ A : ℝ, 3 ≤ A ∧ ∀ M Y : ℝ, A ≤ M → M ^ (1/(4*(d : ℝ))) ≤ Y →
      ∀ z : ℕ, 8 ≤ z → (z : ℝ) ≤ Real.log (3 * M) →
      Real.log (2 * M) / (Real.log 2 * Y ^ (1/4 : ℝ)) ≤ 1 / (z : ℝ) := by
  let a : ℝ := 1 / (16 * (d : ℝ))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha : 0 < a := by dsimp [a]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun M : ℝ => Real.log (3 * M) ^ 2 / M ^ a) atTop (nhds 0) := by
    have h1 : Tendsto (fun M : ℝ => Real.log M / M ^ (a / 2)) atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < a / 2 by linarith)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun M : ℝ => Real.log 3 / M ^ (a / 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
    have hsum := (h2.add h1).pow 2
    simp only [zero_add, zero_pow (by norm_num : 2 ≠ 0)] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
    have hMpos : 0 < M := by linarith
    have hden : (M ^ (a / 2)) ^ 2 = M ^ a := by
      rw [← Real.rpow_natCast (M ^ (a / 2)) 2, ← Real.rpow_mul hMpos.le]
      congr 1
      ring
    rw [Real.log_mul (by norm_num) hMpos.ne', ← add_div, div_pow, hden]
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hlog2))
  refine ⟨max L 3, le_max_right _ _, ?_⟩
  intro M Y hM hMY z hz hzM
  have hM3 : 3 ≤ M := (le_max_right _ _).trans hM
  have hMp : 0 < M := by linarith
  have hy : 0 < Y := (Real.rpow_pos_of_pos hMp _).trans_le hMY
  have he := hL M ((le_max_left _ _).trans hM)
  have hsq : Real.log (3*M)^2 ≤ Real.log 2 * M ^ a :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hMp a)).1 he.le
  have hE : M ^ a ≤ Y ^ (1/4 : ℝ) := by
    have he' := Real.rpow_le_rpow (x := M ^ (1 / (4*(d:ℝ)))) (by positivity) hMY (show (0:ℝ) ≤ 1/4 by norm_num)
    rw [← Real.rpow_mul hMp.le] at he'
    have hx : (1/(4*(d:ℝ))) * (1/4:ℝ) = a := by dsimp [a]; ring
    simpa only [hx] using he'
  have hlog_le := Real.log_le_log (show (0:ℝ) < 2*M by positivity) (show 2*M ≤ 3*M by linarith)
  have hmult : Real.log (2*M)*(z:ℝ) ≤ Real.log (3*M)^2 := by
    rw [sq]
    exact mul_le_mul hlog_le hzM (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  have hzpos : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  apply (div_le_div_iff₀ (mul_pos hlog2 (Real.rpow_pos_of_pos hy _)) hzpos).2
  rw [one_mul]
  exact hmult.trans (hsq.trans (mul_le_mul_of_nonneg_left hE hlog2.le))

def SquareEstimate (d : ℕ) : Prop :=
  ∃ B M0 : ℝ, 0 < B ∧ 3 ≤ M0 ∧
    ∀ M : ℕ, Even M → M0 ≤ (M : ℝ) →
    ∀ Y : ℝ, (M : ℝ) ^ (1 / (4*(d:ℝ))) ≤ Y → Y ≤ 3*(M:ℝ) →
    ∀ ν : ℤ, (ν = 1 ∨ ν = -1) →
    (∑ r ∈ primes Y, S (shifted d M ν r)^2) ≤ B * ∫ x in Y..(2*Y), (1 / Real.log x)

set_option maxHeartbeats 600000 in
theorem sample_singular_exception_count (d : ℕ) (hd : 2 ≤ d)
    (hAP : ∃ K : ℝ, 0 < K ∧ CountBound K) (hSquare : SquareEstimate d) :
    ∃ C M0 : ℝ, 0 < C ∧ 3 ≤ M0 ∧
    ∀ M : ℕ, Even M → M0 ≤ (M : ℝ) →
    ∀ Y : ℝ, 2 ≤ Y → (M : ℝ) ^ (1/(4*(d : ℝ))) ≤ Y → Y ≤ 3*(M:ℝ) →
    ∀ z : ℕ, 8 ≤ z → (z:ℝ) ≤ Real.log (3*(M:ℝ)) →
    ∀ ν : ℤ, (ν = 1 ∨ ν = -1) →
    (∀ r ∈ primes Y, (0 < shifted d M ν r ∧ Even (shifted d M ν r)) ∧
      (shifted d M ν r : ℝ) ≤ 2*(M:ℝ)) →
    ((((primes Y).filter (fun r =>
       (z:ℝ)^(-(1/8):ℝ) < |S (shifted d M ν r) - SV z (shifted d M ν r)|)).card : ℝ)) ≤
      C * (Y / Real.log Y) * (z:ℝ)^(-(1/8):ℝ) := by
  obtain ⟨K,hK,hcount⟩ := hAP
  obtain ⟨B,Mc,hB,hMc,hsq⟩ := hSquare
  obtain ⟨Mt,hMt,htail⟩ := eventual_sigma_error d hd
  let A : ℝ := K * (2 * (d : ℝ) + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨4*K+A+B,max Mc Mt,by positivity,hMc.trans (le_max_left _ _),?_⟩
  intro M he hM Y hY hMY hYM z hz hzM ν hν hn
  have hQ : 0 ≤ Y / Real.log Y := div_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hcard := card_primes_le hcount hY
  have hsq' := (hsq M he ((le_max_left _ _).trans hM) Y hMY hYM ν hν).trans
    (mul_le_mul_of_nonneg_left (log_li_le hY) hB.le)
  have hM3 : (3 : ℝ) ≤ M := hMc.trans ((le_max_left _ _).trans hM)
  have hU1 : (1 : ℝ) ≤ 2*(M:ℝ) := by linarith
  have hd0 : 0 < d := by omega
  have hsig := sigmaZ_all_mean (M := M) hK.le hcount hY hd0 (by omega : 2 ≤ z) ν hν
    (fun r hr => ⟨(hn r hr).1.1,(hn r hr).2⟩) hU1
  have herr := htail (M:ℝ) Y ((le_max_right _ _).trans hM) hMY z hz hzM
  have hsig' : (∑ r ∈ primes Y, sigmaZ z (shifted d M ν r)) ≤ A * (Y / Real.log Y) / (z:ℝ) := by
    refine hsig.trans ?_
    calc
      _ ≤ (K*(Y / Real.log Y)) * (2*(d:ℝ)/(z:ℝ) + 1/(z:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) (mul_nonneg hK.le hQ)
      _ = _ := by dsimp [A]; ring
  exact finite_singular_exception_count hz (primes Y) (shifted d M ν)
    (fun r hr => (hn r hr).1) hQ hK.le hA hB.le hcard hsig' hsq'

theorem dyadic_sample_range {d : ℕ} (hd : 2 ≤ d) {M h : ℝ}
    (hM : Real.exp 2 ≤ M) (hMW : ((2:ℝ)^((d:ℝ)+3))^4 ≤ M)
    (hlo : Real.sqrt M * Real.log M ≤ h) (hhi : h ≤ M / 10) :
    let Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ))
    2 ≤ Y ∧ M ^ (1/(4*(d:ℝ))) ≤ Y ∧ Y ≤ 3*M := by
  intro Y
  let W := (2 : ℝ) ^ ((d : ℝ) + 3)
  have hw : 0 < W := by dsimp [W]; positivity
  have hw1 : 1 ≤ W := by dsimp [W]; exact Real.one_le_rpow (by norm_num) (by positivity)
  have hMp := (Real.exp_pos (2 : ℝ)).trans_le hM
  have hM1 : 1 ≤ M := (Real.one_le_exp (by norm_num)).trans hM
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdp : (0:ℝ) < d := by linarith
  have hlog : 2 ≤ Real.log M := (Real.le_log_iff_exp_le hMp).2 hM
  have hh : M ^ (1/2 : ℝ) ≤ h := by
    rw [← Real.sqrt_eq_rpow]
    exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith)).trans hlo
  have hpow : W ≤ M ^ (1/4 : ℝ) := by
    have H := Real.rpow_le_rpow (pow_nonneg hw.le 4) hMW (show (0 : ℝ) ≤ 1/4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le] at H
    norm_num at H
    exact H
  have hprod : W * M^(1/4:ℝ) ≤ h := by
    calc
      _ ≤ M^(1/4:ℝ) * M^(1/4:ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = M^(1/2:ℝ) := by rw [← Real.rpow_add hMp]; norm_num
      _ ≤ _ := hh
  have hneg : (2 : ℝ) ^ (-(d : ℝ)-3) = 1/W := by
    rw [show -(d : ℝ)-3 = -((d:ℝ)+3) by ring, Real.rpow_neg (by norm_num)]
    exact (one_div W).symm
  have hbase : M ^ (1/4 : ℝ) ≤ h/W := (le_div_iff₀ hw).2 (by simpa [mul_comm] using hprod)
  have hb1 : 1 ≤ h/W := hw1.trans (hpow.trans hbase)
  have hY : Y = (h/W) ^ (1/(d:ℝ)) := by dsimp [Y]; rw [hneg, one_div, inv_mul_eq_div]
  have hYR : M ^ (1/(4*(d:ℝ))) ≤ Y := by
    have H := Real.rpow_le_rpow (Real.rpow_nonneg hMp.le _) hbase (one_div_nonneg.mpr hdp.le)
    rw [← Real.rpow_mul hMp.le] at H
    rw [show (1/4:ℝ)*(1/(d:ℝ)) = 1/(4*(d:ℝ)) by simp [one_div, mul_inv_rev, mul_comm]] at H
    exact H.trans (le_of_eq hY.symm)
  have hY2 : 2 ≤ Y := by
    have hW2 : (2:ℝ)^(d:ℝ) ≤ W := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have H := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (2:ℝ)^(d:ℝ)) (hW2.trans (hpow.trans hbase))
      (one_div_nonneg.mpr hdp.le)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hdp.ne', Real.rpow_one] at H
    exact H.trans (le_of_eq hY.symm)
  refine ⟨hY2,hYR,?_⟩
  rw [hY]
  have he : 1/(d:ℝ) ≤ (1:ℝ) := by
    exact (div_le_one hdp).2 hd1
  calc
    _ ≤ (h/W)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 he
    _ = h/W := Real.rpow_one _
    _ ≤ h := div_le_self (by linarith [Real.rpow_nonneg hMp.le (1/2:ℝ)]) hw1
    _ ≤ _ := by linarith
end KcNearPointGrh.SingularExceptions