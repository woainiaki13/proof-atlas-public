import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

open Set MeasureTheory

namespace KcNearPointOscillatory

-- First derivative test adapted from LinnikElevenHighRangeGrh at ed11bb4a.
private lemma norm_integral_cexp_monotone_deriv {a b m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ1 : ∀ w ∈ Icc a b, HasDerivAt ψ (ψ' w) w)
    (hψ2 : ∀ w ∈ Icc a b, HasDerivAt ψ' (ψ'' w) w)
    (hc'' : ContinuousOn ψ'' (Icc a b))
    (hsign1 : (∀ w ∈ Icc a b, m ≤ ψ' w) ∨ (∀ w ∈ Icc a b, ψ' w ≤ -m))
    (hsign2 : (∀ w ∈ Icc a b, 0 ≤ ψ'' w) ∨ (∀ w ∈ Icc a b, ψ'' w ≤ 0)) :
    ‖∫ w in a..b, Complex.exp (Complex.I * (ψ w : ℂ))‖ ≤ 2 / m := by
  have hne : ∀ w ∈ Icc a b, ψ' w ≠ 0 := fun w hw => by
    rcases hsign1 with hpos | hneg
    · linarith [hpos w hw]
    · linarith [hneg w hw]
  have habs_ge : ∀ w ∈ Icc a b, m ≤ |ψ' w| := fun w hw => by
    rcases hsign1 with hpos | hneg
    · rw [abs_of_pos (by linarith [hpos w hw])]; exact hpos w hw
    · rw [abs_of_neg (by linarith [hneg w hw])]; linarith [hneg w hw]
  have hψ'_cont : ContinuousOn ψ' (Icc a b) := fun w hw => (hψ2 w hw).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Icc a b) := fun w hw => (hψ1 w hw).continuousAt.continuousWithinAt
  let u : ℝ → ℂ := fun w => 1 / (Complex.I * (ψ' w : ℂ))
  let u' : ℝ → ℂ := fun w => -((ψ'' w : ℂ) / (Complex.I * (ψ' w : ℂ) ^ 2))
  let v : ℝ → ℂ := fun w => Complex.exp (Complex.I * (ψ w : ℂ))
  let v' : ℝ → ℂ := fun w => Complex.I * (ψ' w : ℂ) * Complex.exp (Complex.I * (ψ w : ℂ))
  have hu_d : ∀ w ∈ Set.uIcc a b, HasDerivAt u (u' w) w := fun w hw => by
    rw [Set.uIcc_of_le hab] at hw
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (ψ' t : ℂ)) (Complex.I * (ψ'' w : ℂ)) w :=
      ((hψ2 w hw).ofReal_comp).const_mul Complex.I
    have hneC : Complex.I * (ψ' w : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hne w hw))
    have h2 : HasDerivAt (fun t : ℝ => (Complex.I * (ψ' t : ℂ))⁻¹)
        (-(Complex.I * (ψ'' w : ℂ)) / (Complex.I * (ψ' w : ℂ)) ^ 2) w := h1.inv hneC
    have hu_eq : u = fun t => (Complex.I * (ψ' t : ℂ))⁻¹ := by ext t; dsimp [u]; rw [one_div]
    rw [hu_eq]
    refine h2.congr_deriv ?_
    dsimp [u']
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr (hne w hw)]
  have hv_d : ∀ w ∈ Set.uIcc a b, HasDerivAt v (v' w) w := fun w hw => by
    rw [Set.uIcc_of_le hab] at hw
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (ψ t : ℂ)) (Complex.I * (ψ' w : ℂ)) w :=
      ((hψ1 w hw).ofReal_comp).const_mul Complex.I
    exact h1.cexp.congr_deriv (by dsimp [v']; ring)
  have hu'_int : IntervalIntegrable u' volume a b := by
    have hc : ContinuousOn u' (Icc a b) := by
      dsimp only [u']
      refine (ContinuousOn.div (Complex.continuous_ofReal.comp_continuousOn hc'')
        (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hψ'_cont).pow 2))
        fun w hw => mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hne w hw)))).neg
    exact hc.intervalIntegrable_of_Icc hab
  have hv'_int : IntervalIntegrable v' volume a b := by
    have hc : ContinuousOn v' (Icc a b) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hψ'_cont)).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont)))
    exact hc.intervalIntegrable_of_Icc hab
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d hu'_int hv'_int
  have hlhs : (∫ w in a..b, u w * v' w) = ∫ w in a..b, Complex.exp (Complex.I * (ψ w : ℂ)) := by
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hab] at hw
    dsimp only [u, v']
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr (hne w hw)]
  rw [← hlhs, hibp]
  have hnorm_v : ∀ w : ℝ, ‖v w‖ = 1 := fun w => by
    dsimp [v]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_u : ∀ w ∈ Icc a b, ‖u w‖ = 1 / |ψ' w| := fun w _ => by
    dsimp [u]; rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbd_int : ‖∫ w in a..b, u' w * v w‖ ≤ abs (1 / |ψ' a| - 1 / |ψ' b|) := by
    have hint_uv : IntervalIntegrable (fun w => u' w * v w) volume a b := by
      have hc : ContinuousOn (fun w => u' w * v w) (Icc a b) := by
        have hc1 : ContinuousOn u' (Icc a b) := by
          dsimp only [u']
          exact (ContinuousOn.div (Complex.continuous_ofReal.comp_continuousOn hc'')
            (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hψ'_cont).pow 2))
            fun w hw => mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hne w hw)))).neg
        have hc2 : ContinuousOn v (Icc a b) :=
          Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont))
        exact hc1.mul hc2
      exact hc.intervalIntegrable_of_Icc hab
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hnorm_eq : (∫ w in a..b, ‖u' w * v w‖) = ∫ w in a..b, |ψ'' w| / ψ' w ^ 2 := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      rw [norm_mul, hnorm_v w, mul_one]
      dsimp only [u']
      rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq]
    have hftc : (∫ w in a..b, ψ'' w / ψ' w ^ 2) = 1 / ψ' a - 1 / ψ' b := by
      have hF : ∀ w ∈ Set.uIcc a b, HasDerivAt (fun t => -(1 / ψ' t)) (ψ'' w / ψ' w ^ 2) w := fun w hw => by
        rw [Set.uIcc_of_le hab] at hw
        have h1 : HasDerivAt (fun t => (ψ' t)⁻¹) (-(ψ'' w) / ψ' w ^ 2) w := (hψ2 w hw).inv (hne w hw)
        have heq : (fun t => -(1 / ψ' t)) = fun t => -((ψ' t)⁻¹) := by ext t; rw [one_div]
        rw [heq]; exact h1.neg.congr_deriv (by ring)
      have hint_q : IntervalIntegrable (fun w => ψ'' w / ψ' w ^ 2) volume a b :=
        (hc''.div (hψ'_cont.pow 2) fun w hw => pow_ne_zero 2 (hne w hw)).intervalIntegrable_of_Icc hab
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_q]; ring
    have habs_inv : |1 / ψ' a - 1 / ψ' b| = abs (1 / |ψ' a| - 1 / |ψ' b|) := by
      rcases hsign1 with hpos | hneg
      · have ha_eq : |ψ' a| = ψ' a := abs_of_pos (by linarith [hpos a ⟨le_rfl, hab⟩])
        have hb_eq : |ψ' b| = ψ' b := abs_of_pos (by linarith [hpos b ⟨hab, le_rfl⟩])
        rw [ha_eq, hb_eq]
      · have ha_eq : |ψ' a| = -ψ' a := abs_of_neg (by linarith [hneg a ⟨le_rfl, hab⟩])
        have hb_eq : |ψ' b| = -ψ' b := abs_of_neg (by linarith [hneg b ⟨hab, le_rfl⟩])
        rw [ha_eq, hb_eq, show 1 / -ψ' a - 1 / -ψ' b = -(1 / ψ' a - 1 / ψ' b) by ring, abs_neg]
    rcases hsign2 with hnn | hnp
    · have hcongr : (∫ w in a..b, |ψ'' w| / ψ' w ^ 2) = ∫ w in a..b, ψ'' w / ψ' w ^ 2 :=
        intervalIntegral.integral_congr fun w hw => by
          rw [Set.uIcc_of_le hab] at hw; rw [abs_of_nonneg (hnn w hw)]
      rw [hcongr, hftc, ← habs_inv]; exact le_abs_self _
    · have hcongr : (∫ w in a..b, |ψ'' w| / ψ' w ^ 2) = -(∫ w in a..b, ψ'' w / ψ' w ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun w hw => by
          rw [Set.uIcc_of_le hab] at hw; rw [abs_of_nonpos (hnp w hw)]; ring
      rw [hcongr, hftc, ← habs_inv]; exact neg_le_abs _
  have htri : ‖u b * v b - u a * v a - ∫ w in a..b, u' w * v w‖ ≤
      1 / |ψ' b| + 1 / |ψ' a| + abs (1 / |ψ' a| - 1 / |ψ' b|) := by
    have a1 := norm_sub_le (u b * v b - u a * v a) (∫ w in a..b, u' w * v w)
    have a2 := norm_sub_le (u b * v b) (u a * v a)
    rw [norm_mul, norm_mul, hnorm_v b, hnorm_v a, mul_one, mul_one,
      hnorm_u b ⟨hab, le_rfl⟩, hnorm_u a ⟨le_rfl, hab⟩] at a2
    linarith
  have hcancel : 1 / |ψ' b| + 1 / |ψ' a| + abs (1 / |ψ' a| - 1 / |ψ' b|) ≤ 2 / m := by
    have ha : 1 / |ψ' a| ≤ 1 / m := one_div_le_one_div_of_le hm (habs_ge a ⟨le_rfl, hab⟩)
    have hb : 1 / |ψ' b| ≤ 1 / m := one_div_le_one_div_of_le hm (habs_ge b ⟨hab, le_rfl⟩)
    rcases le_total (1 / |ψ' a|) (1 / |ψ' b|) with h | h
    · have habs : abs (1 / |ψ' a| - 1 / |ψ' b|) = -(1 / |ψ' a| - 1 / |ψ' b|) := abs_of_nonpos (by linarith)
      have h2m : 2 * (1 / m) = 2 / m := by ring
      rw [habs]; linarith
    · have habs : abs (1 / |ψ' a| - 1 / |ψ' b|) = 1 / |ψ' a| - 1 / |ψ' b| := abs_of_nonneg (by linarith)
      have h2m : 2 * (1 / m) = 2 / m := by ring
      rw [habs]; linarith
  exact htri.trans hcancel


theorem dyadic_power_integral {Y : ℝ} (hY : 0 < Y) (A : ℝ) (d : ℕ)
    (hd : 2 ≤ d) :
    ‖∫ x in Y..(2*Y), Complex.exp (Complex.I * ((A*x^d : ℝ) : ℂ))‖ ≤
      3*Y/(1 + |A| * Y^d) := by
  let f : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((A*x^d : ℝ) : ℂ))
  have hYY : Y ≤ 2*Y := by linarith
  have hn (x : ℝ) : ‖f x‖ = 1 := by
    dsimp only [f]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have htriv : ‖∫ x in Y..(2*Y), f x‖ ≤ Y := by
    refine (intervalIntegral.norm_integral_le_integral_norm hYY).trans ?_
    rw [show (∫ x in Y..(2*Y), ‖f x‖) = ∫ _x in Y..(2*Y), (1 : ℝ) from
      intervalIntegral.integral_congr (fun x _ => hn x),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]
    linarith
  change ‖∫ x in Y..(2*Y), f x‖ ≤ _
  by_cases hA : A = 0
  · subst A
    simpa using htriv.trans (show Y ≤ 3*Y by linarith)
  let m := |A| * Y^(d-1)
  have hm : 0 < m := by dsimp [m]; positivity
  let ψ : ℝ → ℝ := fun x => A*x^d
  let ψ' : ℝ → ℝ := fun x => (A*d)*x^(d-1)
  let ψ'' : ℝ → ℝ := fun x => ((A*d)*(d-1 : ℕ))*x^(d-1-1)
  have hψ1 (x : ℝ) : HasDerivAt ψ (ψ' x) x := by
    simpa [ψ, ψ', mul_assoc] using (hasDerivAt_pow d x).const_mul A
  have hψ2 (x : ℝ) : HasDerivAt ψ' (ψ'' x) x := by
    simpa [ψ', ψ'', mul_assoc] using
      (hasDerivAt_pow (d-1) x).const_mul (A*(d : ℝ))
  have hψc : ContinuousOn ψ'' (Icc Y (2*Y)) :=
    (continuous_const.mul (continuous_id.pow _)).continuousOn
  have hdom (x : ℝ) (hx : x ∈ Icc Y (2*Y)) :
      Y^(d-1) ≤ (d : ℝ)*x^(d-1) := by
    have hx0 : 0 ≤ x := hY.le.trans hx.1
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    calc
      Y^(d-1) ≤ x^(d-1) := pow_le_pow_left₀ hY.le hx.1 _
      _ ≤ (d : ℝ)*x^(d-1) := le_mul_of_one_le_left (by positivity) hdR
  have hsgn1 : (∀ x ∈ Icc Y (2*Y), m ≤ ψ' x) ∨
      (∀ x ∈ Icc Y (2*Y), ψ' x ≤ -m) := by
    rcases lt_or_gt_of_ne hA with hneg | hpos
    · right
      intro x hx
      dsimp [m, ψ']
      rw [abs_of_neg hneg]
      calc
        A * (d : ℝ) * x^(d-1) = A * ((d : ℝ)*x^(d-1)) := by ring
        _ ≤ A*Y^(d-1) := mul_le_mul_of_nonpos_left (hdom x hx) hneg.le
        _ = -(-A * Y^(d-1)) := by ring
    · left
      intro x hx
      dsimp [m, ψ']
      rw [abs_of_pos hpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdom x hx) hpos.le
  have hsgn2 : (∀ x ∈ Icc Y (2*Y), 0 ≤ ψ'' x) ∨
      (∀ x ∈ Icc Y (2*Y), ψ'' x ≤ 0) := by
    rcases le_total 0 A with hpos | hneg
    · left
      intro x hx
      have hx0 : 0 ≤ x := hY.le.trans hx.1
      dsimp [ψ'']
      positivity
    · right
      intro x hx
      have hx0 : 0 ≤ x := hY.le.trans hx.1
      dsimp [ψ'']
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)) (by positivity))
        (by positivity)
  have hvdc := norm_integral_cexp_monotone_deriv hYY hm
    (fun x _ => hψ1 x) (fun x _ => hψ2 x) hψc hsgn1 hsgn2
  change ‖∫ x in Y..(2*Y), f x‖ ≤ 2/m at hvdc
  have hscaled : ‖∫ x in Y..(2*Y), f x‖ * (|A| * Y^d) ≤ 2*Y := by
    have hpow : Y^d = Y^(d-1)*Y := by
      conv_lhs => rw [show d = (d-1)+1 by omega, pow_succ]
    rw [hpow]
    convert mul_le_mul_of_nonneg_right ((le_div_iff₀ hm).mp hvdc) hY.le using 1 <;> dsimp [m] <;> ring
  apply (le_div_iff₀ (by positivity : 0 < 1 + |A| * Y^d)).mpr
  rw [mul_add, mul_one]
  linarith

end KcNearPointOscillatory