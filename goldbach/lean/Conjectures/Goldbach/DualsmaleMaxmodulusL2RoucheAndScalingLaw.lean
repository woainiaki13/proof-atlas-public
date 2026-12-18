import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds

private theorem dualSmale_logRemainder {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z) + z‖ ≤ ‖z‖ ^ 2 / (2 * (1 - ‖z‖)) := by
  have hneg : ‖-z‖ < 1 := by simpa only [norm_neg] using hz
  convert Complex.norm_log_one_add_sub_self_le hneg using 1
  · rw [sub_eq_add_neg, ← sub_neg_eq_add]
  · rw [norm_neg]
    field_simp [ne_of_gt (sub_pos.mpr hz)]

private theorem dualSmale_logBound :
    ∀ (n : ℕ) (wt : Fin n → ℂ) (w : ℂ) (t : ℝ) (hn : 1 ≤ n), 0 ≤ t → t ≤ 1 → let d : ℕ := n + 1; let S2 : ℝ := (∑ j : Fin n, ‖wt j‖ ^ 2) / (d : ℝ); let Mw : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => ‖wt j‖); Mw * ‖w‖ * t < (d : ℝ) → ‖∑ j : Fin n, (Complex.log (1 - wt j * w * (t : ℂ) / (d : ℂ)) + wt j * w * (t : ℂ) / (d : ℂ))‖ ≤ S2 * (‖w‖ * t) ^ 2 / (2 * (d : ℝ) * (1 - Mw * ‖w‖ * t / (d : ℝ))) := by
  intro n wt w t hn ht _ d S2 Mw h
  have hd : (0 : ℝ) < d := by
    change (0 : ℝ) < ((n + 1 : ℕ) : ℝ)
    positivity
  let r := Mw * ‖w‖ * t / (d : ℝ)
  have hr : r < 1 := (div_lt_one hd).2 h
  let u := fun j : Fin n ↦ wt j * w * (t : ℂ) / (d : ℂ)
  have hu (j : Fin n) : ‖u j‖ = ‖wt j‖ * ‖w‖ * t / (d : ℝ) := by
    simp only [u, norm_div, norm_mul, Complex.norm_of_nonneg ht, Complex.norm_natCast]
  have hur (j : Fin n) : ‖u j‖ ≤ r := by
    have hj : ‖wt j‖ ≤ Mw := Finset.le_sup' (fun k ↦ ‖wt k‖) (Finset.mem_univ j)
    rw [hu]
    unfold r
    gcongr
  let c := (‖w‖ * t) ^ 2 / ((d : ℝ) ^ 2 * (2 * (1 - r)))
  change ‖∑ j, (Complex.log (1 - u j) + u j)‖ ≤
    S2 * (‖w‖ * t) ^ 2 / (2 * (d : ℝ) * (1 - r))
  calc
    ‖∑ j, (Complex.log (1 - u j) + u j)‖ ≤
        ∑ j, ‖Complex.log (1 - u j) + u j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖wt j‖ ^ 2 * c := by
      apply Finset.sum_le_sum
      intro j _
      calc
        ‖Complex.log (1 - u j) + u j‖ ≤ ‖u j‖ ^ 2 / (2 * (1 - ‖u j‖)) :=
          dualSmale_logRemainder ((hur j).trans_lt hr)
        _ ≤ ‖u j‖ ^ 2 / (2 * (1 - r)) := by
          exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos two_pos (sub_pos.mpr hr))
            (mul_le_mul_of_nonneg_left (sub_le_sub_left (hur j) 1) two_pos.le)
        _ = ‖wt j‖ ^ 2 * c := by
          rw [hu]
          unfold c
          field_simp [hd.ne', (sub_pos.mpr hr).ne']
    _ = S2 * (‖w‖ * t) ^ 2 / (2 * (d : ℝ) * (1 - r)) := by
      rw [← Finset.sum_mul]
      unfold c S2
      field_simp [hd.ne', (sub_pos.mpr hr).ne']

private theorem dualSmale_scaling :
    ∀ (n : ℕ) (ζ : Fin n → ℂ) (Λ : ℝ) (hn : 1 ≤ n), (∀ j, ζ j ≠ 0) → (∑ j : Fin n, (ζ j)⁻¹) ≠ 0 → 0 < Λ → let d : ℕ := n + 1; let αΛ : ℂ := ((Λ : ℂ) / (d : ℂ)) * ∑ j : Fin n, (ζ j)⁻¹; let zmax : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => ‖ζ j‖); (zmax / Λ < 1 / ‖αΛ‖ ↔ zmax * ‖((1 : ℂ) / (d : ℂ)) * ∑ j : Fin n, (ζ j)⁻¹‖ < 1) := by
  intro n ζ Λ hn _ hS hΛ d αΛ zmax
  let a : ℂ := ((1 : ℂ) / (d : ℂ)) * ∑ j, (ζ j)⁻¹
  have hd : (d : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (mul_ne_zero (div_ne_zero one_ne_zero hd) hS)
  have hscale : ‖αΛ‖ = Λ * ‖a‖ := by
    have heq : αΛ = (Λ : ℂ) * a := by
      unfold αΛ a
      ring
    rw [heq, norm_mul, Complex.norm_of_nonneg hΛ.le]
  change zmax / Λ < 1 / ‖αΛ‖ ↔ zmax * ‖a‖ < 1
  rw [hscale, lt_div_iff₀ (mul_pos hΛ ha)]
  rw [div_mul_eq_mul_div, mul_comm Λ ‖a‖, ← mul_assoc,
    mul_div_cancel_right₀ _ hΛ.ne']

open Set MeasureTheory
open scoped BigOperators Interval

private theorem dualSmale_expError {e : ℂ} {C t : ℝ}
    (hC : 0 ≤ C) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : ‖e‖ ≤ C / (1 + C) * t ^ 2) :
    ‖Complex.exp e - 1‖ ≤ C * t ^ 2 := by
  have hC' : 0 < 1 + C := by linarith
  have hE : 0 ≤ C / (1 + C) := by positivity
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hle : ‖e‖ ≤ C / (1 + C) :=
    he.trans (by simpa using mul_le_mul_of_nonneg_left ht2 hE)
  have hlt : ‖e‖ < 1 :=
    hle.trans_lt ((div_lt_one hC').mpr (by linarith))
  have hseries : ‖Complex.exp e - 1‖ ≤ Real.exp ‖e‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum e 1
  have hratio : ‖e‖ / (1 - ‖e‖) ≤ C * t ^ 2 := by
    apply (div_le_iff₀ (by linarith)).2
    have hv : ‖e‖ * (1 + C) ≤ C * t ^ 2 := by
      calc
        ‖e‖ * (1 + C) ≤ (C / (1 + C) * t ^ 2) * (1 + C) :=
          mul_le_mul_of_nonneg_right he hC'.le
        _ = C * t ^ 2 := by field_simp
    have hv' := mul_le_mul_of_nonneg_left ht2 (mul_nonneg (norm_nonneg e) hC)
    nlinarith
  calc
    ‖Complex.exp e - 1‖ ≤ Real.exp ‖e‖ - 1 := hseries
    _ ≤ 1 / (1 - ‖e‖) - 1 := sub_le_sub_right
      (Real.exp_bound_div_one_sub_of_interval (norm_nonneg _) hlt) _
    _ = ‖e‖ / (1 - ‖e‖) := by field_simp; ring
    _ ≤ C * t ^ 2 := hratio

private theorem dualSmale_rotated_exp_re (a : ℂ) (t : ℝ) :
    (Complex.exp ((a.im / 2 : ℝ) * Complex.I) * Complex.exp (-a * (t : ℂ))).re =
      Real.exp (-a.re * t) * Real.cos (a.im * (1 / 2 - t)) := by
  rw [← Complex.exp_add, Complex.exp_re]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
  congr 2
  ring

-- Rotate the exponential by half its phase on the integration interval.
-- The quadratic cosine bound and the tangent bound for exp give a cubic weight.
set_option maxHeartbeats 800000 in
private theorem dualSmale_projection {B C R : ℝ} {a : ℂ} {f : ℝ → ℂ}
    (hB : 0 < B) (hC : 0 ≤ C) (hR : 0 < R) (ha : ‖a‖ ≤ B)
    (hsmall : B ^ 2 / 8 + C ≤ 1) (hf : Continuous f)
    (herr : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f t - Complex.exp (-a * (t : ℂ))‖ ≤ Real.exp (-a.re * t) * (C * t ^ 2))
    (hbase : 1 < R * ∫ t in (0 : ℝ)..1, Real.exp (-B*t)*(1-C*t^2))
    (hfirst : 0 ≤ ∫ t in (0 : ℝ)..1,
      Real.exp (-B*t)*(t*(1-C*t^2)-B*(t-1/2)^2))
    (hsecond : 0 ≤ ∫ t in (0 : ℝ)..1,
      Real.exp (-B*t)*(t*(1-C*t^2)-2*B^2*t*(t-1/2)^2)) :
    1 < R * ‖∫ t in (0 : ℝ)..1, f t‖ := by
  let δ : ℝ := B - a.re
  let mix : ℝ := δ / (2 * B)
  let rot : ℂ := Complex.exp ((a.im / 2 : ℝ) * Complex.I)
  have hrot : ‖rot‖ = 1 := by simp [rot, Complex.norm_exp, Complex.mul_re]
  have hd : 0 ≤ δ := sub_nonneg.mpr ((Complex.re_le_norm _).trans ha)
  have hdl : δ ≤ 2 * B := by
    have h := Complex.abs_re_le_norm a
    have h' := (abs_le.mp (h.trans ha)).1
    dsimp [δ]
    linarith
  have hl : 0 ≤ mix := by dsimp [mix]; positivity
  have hl' : 0 ≤ 1 - mix := by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr hdl
  have hlam : (2 * B) * mix = δ := by
    dsimp [mix]
    field_simp
  let base : ℝ → ℝ := fun t => Real.exp (-B*t)*(1-C*t^2)
  let first : ℝ → ℝ := fun t => Real.exp (-B*t)*(t*(1-C*t^2)-B*(t-1/2)^2)
  let second : ℝ → ℝ := fun t => Real.exp (-B*t)*(t*(1-C*t^2)-2*B^2*t*(t-1/2)^2)
  let low : ℝ → ℝ := fun t => base t + δ * ((1-mix) * first t + mix * second t)
  have hbase_cont : Continuous base := by dsimp [base]; fun_prop
  have hfirst_cont : Continuous first := by dsimp [first]; fun_prop
  have hsecond_cont : Continuous second := by dsimp [second]; fun_prop
  have hrotf : Continuous fun t => (rot * f t).re :=
    Complex.continuous_re.comp (continuous_const.mul hf)
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      low t ≤ (rot * f t).re := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hp : (t - 1/2)^2 ≤ (1:ℝ)/4 := by
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hnorm : a.im ^ 2 ≤ B ^ 2 - a.re ^ 2 := by
      rw [← Complex.sq_norm_sub_sq_re]
      gcongr
    let bracket : ℝ := 1-C*t^2-(B^2-a.re^2)/2*(t-1/2)^2
    have hb0 : 0 ≤ bracket := by
      dsimp [bracket]
      have h1 := mul_le_mul_of_nonneg_left ht2 hC
      have h2 := mul_le_mul_of_nonneg_left hp (sq_nonneg B)
      have h3 := mul_nonneg (sq_nonneg a.re) (sq_nonneg (t-1/2))
      nlinarith only [h1, h2, h3, hsmall, show
        (B^2-a.re^2)/2*(t-1/2)^2 =
          (B^2*(t-1/2)^2 - a.re^2*(t-1/2)^2)/2 by ring]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := a.im * (1/2 - t))
    have hc : bracket ≤ Real.cos (a.im * (1/2-t)) - C*t^2 := by
      have h := mul_le_mul_of_nonneg_right hnorm (sq_nonneg (t-1/2))
      dsimp [bracket]
      nlinarith only [hcos, h, show
        (a.im*(1/2-t))^2 = a.im^2*(t-1/2)^2 by ring,
        show (B^2-a.re^2)/2*(t-1/2)^2 = (B^2-a.re^2)*(t-1/2)^2/2 by ring]
    have hreal : (rot * Complex.exp (-a*(t:ℂ))).re =
        Real.exp (-a.re*t)*Real.cos (a.im*(1/2-t)) :=
      dualSmale_rotated_exp_re a t
    have hproj : Real.exp (-a.re*t)*bracket ≤ (rot * f t).re := by
      have he := Complex.re_le_norm (rot * (Complex.exp (-a*(t:ℂ)) - f t))
      rw [mul_sub, Complex.sub_re, hreal] at he
      rw [← mul_sub, norm_mul, hrot, one_mul, norm_sub_rev] at he
      have he' := he.trans (herr t ht)
      calc
        _ ≤ Real.exp (-a.re*t) * (Real.cos (a.im*(1/2-t)) - C*t^2) :=
          mul_le_mul_of_nonneg_left hc (Real.exp_pos (-a.re*t)).le
        _ = Real.exp (-a.re*t) * Real.cos (a.im*(1/2-t)) -
            Real.exp (-a.re*t) * (C*t^2) := mul_sub _ _ _
        _ ≤ _ := sub_le_comm.mp he'
    have hlin : (1 + δ*t) * Real.exp (-B*t) ≤ Real.exp (-a.re*t) := by
      calc
        (1 + δ*t) * Real.exp (-B*t) ≤ Real.exp (δ*t) * Real.exp (-B*t) :=
          mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp (δ*t))
            (Real.exp_pos _).le
        _ = Real.exp (-a.re*t) := by rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
    have halg : low t ≤ (1+δ*t)*Real.exp (-B*t)*bracket := by
      have heq : (1+δ*t)*Real.exp (-B*t)*bracket - low t =
          Real.exp (-B*t) * (δ^2*δ*t*(t-1/2)^2/2) := by
        dsimp [low, base, first, second, bracket]
        have hx : a.re = B - δ := by dsimp [δ]; ring
        rw [hx]
        linear_combination (Real.exp (-B*t) * δ * (t-1/2)^2 * (B*t-1/2)) *
          hlam
      rw [← sub_nonneg, heq]
      have ht0 := ht.1
      positivity
    exact halg.trans ((mul_le_mul_of_nonneg_right hlin hb0).trans hproj)
  have hlo : IntervalIntegrable low volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [low]
    fun_prop
  have hint := intervalIntegral.integral_mono_on (by norm_num) hlo
    (hrotf.intervalIntegrable 0 1) hpoint
  have hex : (∫ t in (0:ℝ)..1, low t) =
      (∫ t in (0:ℝ)..1, base t) +
        δ*((1-mix)*(∫ t in (0:ℝ)..1, first t) + mix*(∫ t in (0:ℝ)..1, second t)) := by
    dsimp only [low]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] <;>
      apply Continuous.intervalIntegrable <;> fun_prop
  have hnormint : (∫ t in (0:ℝ)..1, (rot*f t).re) ≤ ‖∫ t in (0:ℝ)..1, f t‖ := by
    calc
      (∫ t in (0:ℝ)..1, (rot*f t).re) = (∫ t in (0:ℝ)..1, rot*f t).re := by
        exact Complex.reCLM.intervalIntegral_comp_comm
          ((continuous_const.mul hf).intervalIntegrable 0 1)
      _ ≤ ‖∫ t in (0:ℝ)..1, rot*f t‖ := Complex.re_le_norm _
      _ = ‖∫ t in (0:ℝ)..1, f t‖ := by
        rw [intervalIntegral.integral_const_mul, norm_mul, hrot, one_mul]
  rw [hex] at hint
  have hnonneg : 0 ≤ δ*((1-mix)*(∫ t in (0:ℝ)..1, first t) + mix*(∫ t in (0:ℝ)..1, second t)) :=
    mul_nonneg hd (add_nonneg (mul_nonneg hl' hfirst) (mul_nonneg hl hsecond))
  exact hbase.trans_le (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right hnonneg).trans (hint.trans hnormint)) hR.le)

private theorem dualSmale_productError {n : ℕ} (wt : Fin n → ℂ) (w : ℂ)
    {d M R C : ℝ} (hd : 0 < d) (hM : 0 ≤ M) (hR : 0 < R)
    (hC : 0 ≤ C) (hw : ‖w‖ = R) (hweight : ∀ j, ‖wt j‖ ≤ M)
    (hsq : (∑ j, ‖wt j‖ ^ 2) ≤ 2*d)
    (hbarrier : M*R < d) (hsize : R^2*(1+C) ≤ C*(d-M*R)) :
    let a : ℂ := (∑ j, wt j)*w/(d:ℂ)
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(∏ j, (1 - wt j*w*(t:ℂ)/(d:ℂ))) - Complex.exp (-a*(t:ℂ))‖ ≤
        Real.exp (-a.re*t)*(C*t^2) := by
  intro a t ht
  let u : Fin n → ℂ := fun j => wt j*w*(t:ℂ)/(d:ℂ)
  let e : ℂ := ∑ j, (Complex.log (1-u j) + u j)
  have hu (j : Fin n) : ‖u j‖ = ‖wt j‖ * (R*t/d) := by
    simp [u, hw, abs_of_nonneg ht.1, abs_of_pos hd, mul_div_assoc, mul_assoc]
  have hul (j : Fin n) : ‖u j‖ ≤ M*R/d := by
    rw [hu]
    calc
      ‖wt j‖*(R*t/d) ≤ M*(R*t/d) := mul_le_mul_of_nonneg_right (hweight j) (by have := ht.1; positivity)
      _ ≤ M*(R*1/d) := by gcongr; exact ht.2
      _ = M*R/d := by ring
  have hlt : M*R/d < 1 := (div_lt_one hd).mpr hbarrier
  have hden : 0 < 2*(1-M*R/d) := by linarith
  have hlog (j : Fin n) : ‖Complex.log (1-u j)+u j‖ ≤
      ‖wt j‖^2 * (R*t/d)^2 / (2*(1-M*R/d)) := by
    calc
      ‖Complex.log (1-u j)+u j‖ ≤ ‖u j‖^2 / (2*(1-‖u j‖)) :=
        dualSmale_logRemainder ((hul j).trans_lt hlt)
      _ ≤ ‖u j‖^2 / (2*(1-M*R/d)) := by gcongr; exact hul j
      _ = _ := by rw [hu, mul_pow]
  have hC' : 0 < 1+C := by linarith
  have hsize' : R^2/(d-M*R) ≤ C/(1+C) :=
    (div_le_div_iff₀ (sub_pos.mpr hbarrier) hC').mpr hsize
  have he : ‖e‖ ≤ C/(1+C)*t^2 := by
    calc
      ‖e‖ ≤ ∑ j, ‖Complex.log (1-u j)+u j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖wt j‖^2 * (R*t/d)^2 / (2*(1-M*R/d)) :=
        Finset.sum_le_sum (fun j _ => hlog j)
      _ = (∑ j, ‖wt j‖^2) * (R*t/d)^2 / (2*(1-M*R/d)) := by
        rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ (2*d)*(R*t/d)^2 / (2*(1-M*R/d)) := by gcongr
      _ = (R^2/(d-M*R))*t^2 := by
        field_simp [ne_of_gt hd, (sub_pos.mpr hbarrier).ne', (sub_pos.mpr hlt).ne']
      _ ≤ C/(1+C)*t^2 := mul_le_mul_of_nonneg_right hsize' (sq_nonneg _)
  have hu_sum : (∑ j, u j) = a*(t:ℂ) := by
    dsimp [u, a]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hp : (∏ j, (1-u j)) = Complex.exp (-a*(t:ℂ))*Complex.exp e := by
    have hnz (j : Fin n) : 1 - u j ≠ 0 := by
      intro hz
      have hu1 : u j = 1 := (sub_eq_zero.mp hz).symm
      simpa [hu1] using (hul j).trans_lt hlt
    calc
      (∏ j, (1-u j)) = ∏ j, Complex.exp (Complex.log (1-u j)) := by
        exact Finset.prod_congr rfl (fun j _ => (Complex.exp_log (hnz j)).symm)
      _ = Complex.exp (∑ j, Complex.log (1-u j)) := (Complex.exp_sum _ _).symm
      _ = Complex.exp (-a*(t:ℂ))*Complex.exp e := by
        rw [← Complex.exp_add]
        congr 1
        simp only [e, Finset.sum_add_distrib, hu_sum]
        ring
  change ‖(∏ j, (1-u j)) - Complex.exp (-a*(t:ℂ))‖ ≤ _
  rw [hp, ← mul_sub_one, norm_mul, Complex.norm_exp]
  have hreal : (-a*(t:ℂ)).re = -a.re*t := by simp [Complex.mul_re]
  rw [hreal]
  exact mul_le_mul_of_nonneg_left (dualSmale_expError hC ht he) (Real.exp_pos _).le

open MeasureTheory

private theorem dualSmale_integralExpCubic (B c₀ c₁ c₂ c₃ : ℝ) (hB : B ≠ 0) :
    (∫ t in (0 : ℝ)..1, Real.exp (-B * t) * (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) =
      (c₀ * B ^ 3 + c₁ * B ^ 2 + 2 * c₂ * B + 6 * c₃ -
        Real.exp (-B) * ((c₀ + c₁ + c₂ + c₃) * B ^ 3 +
          (c₁ + 2 * c₂ + 3 * c₃) * B ^ 2 + (2 * c₂ + 6 * c₃) * B + 6 * c₃)) / B ^ 4 := by
  let q₀ := c₀ * B ^ 3 + c₁ * B ^ 2 + 2 * c₂ * B + 6 * c₃
  let q₁ := c₁ * B ^ 3 + 2 * c₂ * B ^ 2 + 6 * c₃ * B
  let q₂ := c₂ * B ^ 3 + 3 * c₃ * B ^ 2
  let q₃ := c₃ * B ^ 3
  let F := fun t : ℝ ↦ -(Real.exp (-B * t) * (q₀ + q₁ * t + q₂ * t ^ 2 + q₃ * t ^ 3)) / B ^ 4
  have hd (t : ℝ) :
      HasDerivAt F (Real.exp (-B * t) * (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) t := by
    have hExp := (((hasDerivAt_id t).const_mul (-B)).exp)
    have hPoly := ((((hasDerivAt_const t q₀).add ((hasDerivAt_id t).const_mul q₁)).add
      (((hasDerivAt_id t).pow 2).const_mul q₂)).add (((hasDerivAt_id t).pow 3).const_mul q₃))
    have h := ((hExp.mul hPoly).neg).div_const (B ^ 4)
    convert h using 1
    · simp [F]
    · dsimp [q₀, q₁, q₂, q₃]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t ↦
      Real.exp (-B * t) * (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)).intervalIntegrable _ _)]
  simp [F, q₀, q₁, q₂, q₃]
  ring

private theorem dualSmale_expTaylorBound (x : ℝ) (hx : |x| / 17 ≤ 1 / 2) :
    |Real.exp x - ∑ m ∈ Finset.range 16, x ^ m / (m.factorial : ℝ)| ≤
      |x| ^ 16 / (Nat.factorial 16 : ℝ) * 2 := by
  have hxc : ‖(x : ℂ)‖ / (Nat.succ 16 : ℝ) ≤ 1 / 2 := by simpa [Complex.norm_real] using hx
  have hc := Complex.exp_bound' (n := 16) hxc
  have hcast :
      (Real.exp x : ℂ) - ∑ m ∈ Finset.range 16, (x : ℂ) ^ m / (m.factorial : ℂ) =
        ((Real.exp x - ∑ m ∈ Finset.range 16, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rwa [← Complex.ofReal_exp, hcast, Complex.norm_real, Complex.norm_real] at hc

private def dualSmale_numeric (R B C : ℝ) : Prop :=
    (1 < R * ∫ t in (0 : ℝ)..1, Real.exp (-B * t) * (1 - C * t ^ 2)) ∧
    (0 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-B * t) * (t * (1 - C * t ^ 2) - B * (t - 1 / 2) ^ 2)) ∧
    (0 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-B * t) *
      (t * (1 - C * t ^ 2) - 2 * B ^ 2 * t * (t - 1 / 2) ^ 2))

private theorem dualSmale_certificates_of_exp
    (R B C : ℝ) (hB : B ≠ 0)
    (h₁ : 1 < R * ((B ^ 3 - 2 * C * B -
      Real.exp (-B) * ((1 - C) * B ^ 3 - 2 * C * B ^ 2 - 2 * C * B)) / B ^ 4))
    (h₂ : 0 ≤ ((-B / 4) * B ^ 3 + (1 + B) * B ^ 2 - 2 * B ^ 2 - 6 * C -
      Real.exp (-B) * ((1 - B / 4 - C) * B ^ 3 +
        (1 - B - 3 * C) * B ^ 2 + (-2 * B - 6 * C) * B - 6 * C)) / B ^ 4)
    (h₃ : 0 ≤ ((1 - B ^ 2 / 2) * B ^ 2 + 4 * B ^ 3 + 6 * (-C - 2 * B ^ 2) -
      Real.exp (-B) * ((1 - B ^ 2 / 2 - C) * B ^ 3 +
        (1 - (5 / 2 : ℝ) * B ^ 2 - 3 * C) * B ^ 2 +
        (-8 * B ^ 2 - 6 * C) * B + 6 * (-C - 2 * B ^ 2))) / B ^ 4) : dualSmale_numeric R B C := by
  unfold dualSmale_numeric
  have hInt₁ := dualSmale_integralExpCubic B 1 0 (-C) 0 hB
  have hInt₂ := dualSmale_integralExpCubic B (-B / 4) (1 + B) (-B) (-C) hB
  have hInt₃ := dualSmale_integralExpCubic B 0 (1 - B ^ 2 / 2) (2 * B ^ 2) (-C - 2 * B ^ 2) hB
  constructor
  · convert h₁ using 1
    congr 1
    convert hInt₁ using 1
    · congr 1
      funext t
      ring
    · ring
  constructor
  · convert h₂ using 1
    have h := hInt₂
    convert h using 1
    · congr 1
      funext t
      ring
    · ring
  · convert h₃ using 1
    have h := hInt₃
    convert h using 1
    · congr 1
      funext t
      ring
    · ring

private theorem dualSmale_numeric24 : dualSmale_numeric (2) (1) (1 / 4) := by
  have happ := dualSmale_expTaylorBound (-(1)) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at happ
  obtain ⟨hl, hu⟩ := abs_le.mp happ
  have hbₗ : (3678 / 10000 : ℝ) ≤ Real.exp (-(1)) := by linarith only [hl]
  have hbᵤ : Real.exp (-(1)) ≤ (3680 / 10000 : ℝ) := by linarith only [hu]
  refine dualSmale_certificates_of_exp _ _ _ (by norm_num) ?_ ?_ ?_ <;>
    norm_num <;> linarith only [hbₗ, hbᵤ]

private theorem dualSmale_numeric42 : dualSmale_numeric (5 / 2) (7 / 4) (21 / 100) := by
  have happ := dualSmale_expTaylorBound (-(7 / 4)) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at happ
  obtain ⟨hl, hu⟩ := abs_le.mp happ
  have hbₗ : (1737 / 10000 : ℝ) ≤ Real.exp (-(7 / 4)) := by linarith only [hl]
  have hbᵤ : Real.exp (-(7 / 4)) ≤ (1739 / 10000 : ℝ) := by linarith only [hu]
  refine dualSmale_certificates_of_exp _ _ _ (by norm_num) ?_ ?_ ?_ <;>
    norm_num <;> linarith only [hbₗ, hbᵤ]

private theorem dualSmale_numeric90 : dualSmale_numeric (5 / 2) (17 / 8) (2 / 25) := by
  have happ := dualSmale_expTaylorBound (-(17 / 8)) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at happ
  obtain ⟨hl, hu⟩ := abs_le.mp happ
  have hbₗ : (1193 / 10000 : ℝ) ≤ Real.exp (-(17 / 8)) := by linarith only [hl]
  have hbᵤ : Real.exp (-(17 / 8)) ≤ (1196 / 10000 : ℝ) := by linarith only [hu]
  refine dualSmale_certificates_of_exp _ _ _ (by norm_num) ?_ ?_ ?_ <;>
    norm_num <;> linarith only [hbₗ, hbᵤ]

private theorem dualSmale_numeric160 : dualSmale_numeric (3) (27 / 10) (8 / 125) := by
  have happ := dualSmale_expTaylorBound (-(27 / 10)) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at happ
  obtain ⟨hl, hu⟩ := abs_le.mp happ
  have hbₗ : (671 / 10000 : ℝ) ≤ Real.exp (-(27 / 10)) := by linarith only [hl]
  have hbᵤ : Real.exp (-(27 / 10)) ≤ (674 / 10000 : ℝ) := by linarith only [hu]
  refine dualSmale_certificates_of_exp _ _ _ (by norm_num) ?_ ?_ ?_ <;>
    norm_num <;> linarith only [hbₗ, hbᵤ]

noncomputable section

open Polynomial Set Topology Metric
open scoped unitInterval

private def dualSmale_radial (u : ℝ) (hu : 0 < u) :
    C(I × {y : ℂ // u ≤ ‖y‖}, {y : ℂ // u ≤ ‖y‖}) := by
  let f (a : I × {y : ℂ // u ≤ ‖y‖}) : ℂ :=
    (((1 - (a.1 : ℝ)) * ‖(a.2 : ℂ)‖ + (a.1 : ℝ) * u) / ‖(a.2 : ℂ)‖) • (a.2 : ℂ)
  have hmass (a : I × {y : ℂ // u ≤ ‖y‖}) : u ≤ (1 - (a.1 : ℝ)) * ‖(a.2 : ℂ)‖ + (a.1 : ℝ) * u := by
    calc
      u = (1 - (a.1 : ℝ)) * u + (a.1 : ℝ) * u := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left a.2.2 (sub_nonneg.mpr a.1.2.2))
        (mul_le_mul_of_nonneg_left le_rfl a.1.2.1)
  refine ⟨fun a => ⟨f a, ?_⟩, ?_⟩
  · have hz : 0 < ‖(a.2 : ℂ)‖ := hu.trans_le a.2.2
    change u ≤ ‖f a‖
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hu.le.trans (hmass a)) hz.le),
      div_mul_cancel₀ _ hz.ne']
    exact hmass a
  · apply Continuous.subtype_mk
    dsimp only [f]
    have hc : Continuous fun a : I × {y : ℂ // u ≤ ‖y‖} => ‖(a.2 : ℂ)‖ := by fun_prop
    have hd : ∀ a : I × {y : ℂ // u ≤ ‖y‖}, ‖(a.2 : ℂ)‖ ≠ 0 :=
      fun a => (hu.trans_le a.2.2).ne'
    have hn : Continuous fun a : I × {y : ℂ // u ≤ ‖y‖} =>
        (1 - (a.1 : ℝ)) * ‖(a.2 : ℂ)‖ + (a.1 : ℝ) * u := by fun_prop
    exact (hn.div hc hd).smul (by fun_prop)

private theorem dualSmale_radial_zero (u : ℝ) (hu : 0 < u)
    (y : {y : ℂ // u ≤ ‖y‖}) :
    dualSmale_radial u hu (0, y) = y := by
  have hy : ‖(y : ℂ)‖ ≠ 0 := (hu.trans_le y.2).ne'
  apply Subtype.ext
  simp [dualSmale_radial, hy]

private theorem dualSmale_radial_one (u : ℝ) (hu : 0 < u)
    (y : {y : ℂ // u ≤ ‖y‖}) :
    ‖(dualSmale_radial u hu (1, y) : ℂ)‖ = u := by
  have hy : 0 < ‖(y : ℂ)‖ := hu.trans_le y.2
  change ‖(((1 - ((1 : I) : ℝ)) * ‖(y : ℂ)‖ + ((1 : I) : ℝ) * u) / ‖(y : ℂ)‖) • (y : ℂ)‖ = u
  rw [show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_mul, one_mul, zero_add, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hu.le hy.le), div_mul_cancel₀ _ hy.ne']

private theorem dualSmale_radial_fixed (u : ℝ) (hu : 0 < u)
    (y : {y : ℂ // u ≤ ‖y‖}) (hy : ‖(y : ℂ)‖ = u) (t : I) :
    dualSmale_radial u hu (t, y) = y := by
  apply Subtype.ext
  have he : (1 - (t : ℝ)) * ‖(y : ℂ)‖ + (t : ℝ) * u = ‖(y : ℂ)‖ := by rw [hy]; ring
  change (((1 - (t : ℝ)) * ‖(y : ℂ)‖ + (t : ℝ) * u) / ‖(y : ℂ)‖) • (y : ℂ) = (y : ℂ)
  rw [he, div_self (hu.trans_le y.2).ne', one_smul]

/- Lift the radial contraction of regular values and fix the polynomial sublevel set. -/
set_option maxHeartbeats 2000000 in
private theorem dualSmale_sublevelConnected (p : Polynomial ℂ) (u : ℝ) (hu : 0 < u)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < u) :
    IsPreconnected {z : ℂ | ‖p.eval z‖ ≤ u} := by
  classical
  let s : Set ℂ := {w | u ≤ ‖w‖}
  let E := p.eval ⁻¹' s
  let P : C(E, s) := (⟨p.eval, p.continuous⟩ : C(ℂ, ℂ)).restrictPreimage s
  have hcov : IsCoveringMap P := by
    apply IsCoveringMapOn.isCoveringMap_restrictPreimage
    refine p.isCoveringMapOn_eval.mono ?_
    rintro w hw ⟨z, hz, hzw⟩
    change u ≤ ‖w‖ at hw
    change p.eval z = w at hzw
    rw [← hzw] at hw
    exact (not_lt_of_ge hw) (hcrit z hz)
  let H : C(I × E, s) := (dualSmale_radial u hu).comp
    ((ContinuousMap.fst : C(I × E, I)).prodMk (P.comp (ContinuousMap.snd : C(I × E, E))))
  have hH0 (z : E) : H (0, z) = P ((ContinuousMap.id E) z) :=
    dualSmale_radial_zero u hu (P z)
  let L := hcov.liftHomotopy H (ContinuousMap.id E) hH0
  let R : C(E, ℂ) := (⟨Subtype.val, continuous_subtype_val⟩ : C(E, ℂ)).comp
    (L.comp ((ContinuousMap.const E (1 : I)).prodMk (ContinuousMap.id E)))
  have hRlevel (z : E) : ‖p.eval (R z)‖ = u := by
    change ‖(P (L (1, z)) : ℂ)‖ = u
    have he := congr_fun (hcov.liftHomotopy_lifts H (ContinuousMap.id E) hH0) (1, z)
    change P (L (1, z)) = H (1, z) at he
    rw [he]
    exact dualSmale_radial_one u hu (P z)
  have hRfix (z : E) (hz : ‖p.eval (z : ℂ)‖ = u) : R z = (z : ℂ) := by
    have hfixed : hcov.liftPath
        (H.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I z))) z (hH0 z) =
        ContinuousMap.const I z := by
      symm
      apply (hcov.eq_liftPath_iff' _).mpr
      refine ⟨?_, rfl⟩
      funext t
      exact (dualSmale_radial_fixed u hu (P z) hz t).symm
    exact congrArg (fun f : C(I, E) => (f 1 : ℂ)) hfixed
  let T (z : ℂ) := if hz : z ∈ E then R ⟨z, hz⟩ else z
  have hclosed : IsClosed E := isClosed_le continuous_const p.continuous.norm
  have hsubclosed : IsClosed {z : ℂ | ‖p.eval z‖ ≤ u} :=
    isClosed_le p.continuous.norm continuous_const
  have hcontOn : ContinuousOn T E := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert R.continuous using 1
    ext ⟨z, hz⟩
    simp [T, hz]
  have hfix (z : ℂ) (hz : ‖p.eval z‖ ≤ u) : T z = z := by
    dsimp only [T]
    split_ifs with he
    · exact hRfix ⟨z, he⟩ (le_antisymm hz he)
    · rfl
  have hsubset : closure Eᶜ ⊆ {z : ℂ | ‖p.eval z‖ ≤ u} :=
    closure_minimal (fun z hz => show ‖p.eval z‖ ≤ u from
      le_of_lt (lt_of_not_ge (show ¬u ≤ ‖p.eval z‖ from hz))) hsubclosed
  have hcont : Continuous T := by
    have hpiece : T = E.piecewise T id := by
      funext z
      by_cases hz : z ∈ E <;> simp [Set.piecewise, hz, T]
    rw [hpiece]
    refine continuous_piecewise (fun z hz => hfix z (hsubset ?_)) ?_ ?_
    · exact frontier_subset_closure (frontier_compl E ▸ hz)
    · rwa [hclosed.closure_eq]
    · exact continuous_id.continuousOn
  have hrange : range T = {z : ℂ | ‖p.eval z‖ ≤ u} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      dsimp only [T]
      split_ifs with hw
      · exact (hRlevel ⟨w, hw⟩).le
      · exact show ‖p.eval w‖ ≤ u from
          le_of_lt (lt_of_not_ge (show ¬u ≤ ‖p.eval w‖ from hw))
    · exact fun hz => ⟨z, hfix z hz⟩
  rw [← hrange]
  exact isPreconnected_range hcont

private theorem dualSmale_criticalAbove (p : Polynomial ℂ) (r : ℝ) (hr : 0 < r)
    (h0 : p.eval 0 = 0) (hout : ∃ z : ℂ, r < ‖z‖ ∧ p.derivative.eval z = 0)
    (hboundary : ∀ z : ℂ, ‖z‖ = r → 1 < ‖p.eval z‖) :
    ∃ z : ℂ, p.derivative.eval z = 0 ∧ 1 < ‖p.eval z‖ := by
  by_contra! hc
  obtain ⟨zmin, hzmin, hmin⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMinOn
    ⟨r, by simp [abs_of_pos hr]⟩ p.continuous.norm.continuousOn
  obtain ⟨u, hu, hum⟩ := exists_between (hboundary zmin (by simpa using hzmin))
  have hsep (z : ℂ) (hz : ‖z‖ = r) : u < ‖p.eval z‖ :=
    hum.trans_le (hmin (show z ∈ sphere 0 r by simpa using hz))
  obtain ⟨c, hcr, hcp⟩ := hout
  have hc' := (hc c hcp).trans hu.le
  have hs := dualSmale_sublevelConnected p u (zero_lt_one.trans hu)
    (fun z hz => (hc z hz).trans_lt hu)
  have hmem : r ∈ Icc ‖(0 : ℂ)‖ ‖c‖ := by simpa using (show 0 ≤ r ∧ r ≤ ‖c‖ from ⟨hr.le, hcr.le⟩)
  obtain ⟨z, hz, hz'⟩ := hs.intermediate_value
    (a := (0 : ℂ)) (b := c) (by simpa [h0] using (zero_lt_one.trans hu).le)
    hc' continuous_norm.continuousOn hmem
  exact (hsep z hz').not_ge hz

end

private noncomputable def dualSmale_primitive (q : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (q.natDegree + 1),
    Polynomial.C (q.coeff k / ((k + 1 : ℕ) : ℂ)) * Polynomial.X ^ (k + 1)

private theorem dualSmale_primitive_derivative (q : Polynomial ℂ) :
    (dualSmale_primitive q).derivative = q := by
  unfold dualSmale_primitive
  rw [map_sum]
  calc
    _ = ∑ k ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff k) * Polynomial.X ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, div_mul_cancel₀ _ (by
        exact_mod_cast Nat.succ_ne_zero k)]
    _ = q := (Polynomial.as_sum_range_C_mul_X_pow q).symm

private theorem dualSmale_primitive_eval_zero (q : Polynomial ℂ) :
    (dualSmale_primitive q).eval 0 = 0 := by
  simp [dualSmale_primitive, Polynomial.eval_finsetSum, pow_succ]

private theorem dualSmale_primitive_eval (q : Polynomial ℂ) (z : ℂ) :
    (dualSmale_primitive q).eval z = z * ∫ t in (0 : ℝ)..1, q.eval ((t : ℂ) * z) := by
  let p := dualSmale_primitive q
  have hp (x : ℂ) : HasDerivAt (fun x' : ℂ => p.eval (x' * z)) (q.eval (x * z) * z) x := by
    have hz : HasDerivAt (fun x' : ℂ => x' * z) z x := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id x).mul_const z
    simpa only [p, dualSmale_primitive_derivative, Function.comp_def] using (p.hasDerivAt (x * z)).comp x hz
  have hpr (t : ℝ) : HasDerivAt (fun x' : ℝ => p.eval ((x' : ℂ) * z))
      (z * q.eval ((t : ℂ) * z)) t := by
    simpa only [mul_comm z] using (hp (t : ℂ)).comp_ofReal
  have hc : Continuous (fun t : ℝ => z * q.eval ((t : ℂ) * z)) :=
    continuous_const.mul (q.differentiable.continuous.comp (Complex.continuous_ofReal.mul continuous_const))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hpr t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa [p, dualSmale_primitive_eval_zero] using hi.symm

private theorem dualSmale_regime {n d : ℕ} (ζ : Fin n → ℂ)
    (hζ : ∀ j, 0 < ‖ζ j‖ ∧ ‖ζ j‖ ≤ 1)
    (hout : ∃ j, ‖ζ j‖ = 1)
    {R B C M : ℝ} (hR : 0 < R) (hB : 0 < B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hα : ‖(∑ j, (ζ j)⁻¹) / (d:ℂ)‖ ≤ B/R)
    (hsq : (∑ j, ‖(ζ j)⁻¹‖ ^ 2) ≤ 2*(d:ℝ))
    (hwt : ∀ j, ‖(ζ j)⁻¹‖ ≤ M)
    (hRd : R < (d:ℝ)) (hMd : M*R < (d:ℝ))
    (hsize : R^2*(1+C) ≤ C*((d:ℝ)-M*R)) (hsmall : B^2/8+C ≤ 1)
    (hnum : dualSmale_numeric R B C) :
    ∃ k : Fin n, (1 : ℝ) <
      ‖(d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j))‖ := by
  classical
  have hd : 0 < (d : ℝ) := hR.trans hRd
  have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hz (j : Fin n) : ζ j ≠ 0 := norm_pos_iff.mp (hζ j).1
  let q : Polynomial ℂ :=
    ∏ j : Fin n, (1 - Polynomial.X * Polynomial.C ((ζ j)⁻¹ / (d:ℂ)))
  let p := dualSmale_primitive q
  have hq (w : ℂ) : q.eval w = ∏ j : Fin n, (1 - w*((ζ j)⁻¹/(d:ℂ))) := by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hpd : p.derivative = q := dualSmale_primitive_derivative q
  have heval (w : ℂ) :
      p.eval w = w * ∫ t in (0:ℝ)..1, ∏ j : Fin n, (1 - (ζ j)⁻¹*w*(t:ℂ)/(d:ℂ)) := by
    rw [show p.eval w = w * ∫ t in (0:ℝ)..1, q.eval ((t:ℂ)*w) from
      dualSmale_primitive_eval q w]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hq]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    ring
  have hpd₀ (k : Fin n) : p.derivative.eval ((d:ℂ)*ζ k) = 0 := by
    rw [hpd, hq]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    field_simp [hz k, hdc]
    exact sub_self 1
  obtain ⟨j₀, hj₀⟩ := hout
  have hout' : ∃ z : ℂ, R < ‖z‖ ∧ p.derivative.eval z = 0 := by
    refine ⟨(d:ℂ)*ζ j₀, ?_, hpd₀ j₀⟩
    simpa [norm_mul, hj₀, Complex.norm_natCast] using hRd
  have hboundary (w : ℂ) (hw : ‖w‖ = R) : 1 < ‖p.eval w‖ := by
    let a : ℂ := (∑ j, (ζ j)⁻¹) * w / (d:ℂ)
    let f : ℝ → ℂ := fun t => ∏ j : Fin n, (1 - (ζ j)⁻¹*w*(t:ℂ)/(d:ℂ))
    have ha : ‖a‖ ≤ B := by
      have ha' : a = ((∑ j, (ζ j)⁻¹) / (d:ℂ))*w := by dsimp [a]; ring
      rw [ha', norm_mul, hw]
      exact (le_div_iff₀ hR).mp hα
    have hf : Continuous f := by
      dsimp only [f]
      exact continuous_finsetProd _ (fun _ _ => continuous_const.sub
        ((continuous_const.mul Complex.continuous_ofReal).div_const _))
    have herr : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖f t - Complex.exp (-a*(t:ℂ))‖ ≤ Real.exp (-a.re*t)*(C*t^2) := by
      simpa only [Complex.ofReal_natCast] using
        dualSmale_productError (fun j => (ζ j)⁻¹) w hd hM hR hC hw hwt hsq hMd hsize
    obtain ⟨hbase, hfirst, hsecond⟩ := hnum
    rw [heval, norm_mul, hw]
    exact dualSmale_projection hB hC hR ha hsmall hf herr hbase hfirst hsecond
  obtain ⟨z, hzder, hzval⟩ := dualSmale_criticalAbove p R hR
    (dualSmale_primitive_eval_zero q) hout' hboundary
  rw [hpd, hq] at hzder
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hzder
  have hzk : z = (d:ℂ)*ζ k := by
    have hk' : z*((ζ k)⁻¹ / (d:ℂ)) = 1 := (sub_eq_zero.mp hk).symm
    calc
      z = (z*((ζ k)⁻¹/(d:ℂ)))*((d:ℂ)*ζ k) := by field_simp [hz k, hdc]
      _ = _ := by rw [hk', one_mul]
  refine ⟨k, hzval.trans_le ?_⟩
  rw [hzk, heval]
  have harg :
      (∫ t in (0:ℝ)..1, ∏ j : Fin n, (1 - (ζ j)⁻¹*((d:ℂ)*ζ k)*(t:ℂ)/(d:ℂ))) =
        ∫ t in (0:ℝ)..1, ∏ j : Fin n, (1 - (t:ℂ)*(ζ k/ζ j)) := by
    apply intervalIntegral.integral_congr
    intro t _
    refine Finset.prod_congr rfl (fun j _ => ?_)
    field_simp [hdc, hz j]
  rw [harg, mul_comm (d:ℂ) (ζ k), mul_assoc, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hζ k).2

private theorem dualSmale_closure (n : ℕ) (ζ : Fin n → ℂ) (hn : 1 ≤ n)
    (hζ : ∀ j, 0 < ‖ζ j‖ ∧ ‖ζ j‖ ≤ 1) (hout : ∃ j, ‖ζ j‖ = 1) :
    let d : ℕ := n + 1
    let α : ℂ := (∑ j : Fin n, (ζ j)⁻¹) / (d : ℂ)
    let S2 : ℝ := (∑ j : Fin n, ‖(ζ j)⁻¹‖ ^ 2) / (d : ℝ)
    let Mw : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => ‖(ζ j)⁻¹‖)
    ((24 ≤ d ∧ ‖α‖ ≤ (1 : ℝ) / 2 ∧ S2 ≤ 2 ∧ Mw ≤ 2) ∨
     (42 ≤ d ∧ ‖α‖ ≤ (7 : ℝ) / 10 ∧ S2 ≤ 2 ∧ Mw ≤ 2) ∨
     (90 ≤ d ∧ ‖α‖ ≤ (17 : ℝ) / 20 ∧ S2 ≤ 2 ∧ Mw ≤ 2) ∨
     (160 ≤ d ∧ ‖α‖ ≤ (9 : ℝ) / 10 ∧ S2 ≤ 2 ∧ Mw ≤ 3)) →
      ∃ k : Fin n, (1 : ℝ) <
        ‖(d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j))‖ := by
  intro d α S2 Mw h
  have hd : 0 < (d:ℝ) := by dsimp [d]; positivity
  have hsum : S2 ≤ 2 → (∑ j, ‖(ζ j)⁻¹‖ ^ 2) ≤ 2*(d:ℝ) :=
    (div_le_iff₀ hd).mp
  have hwt {M : ℝ} (hM : Mw ≤ M) (j : Fin n) : ‖(ζ j)⁻¹‖ ≤ M :=
    (Finset.le_sup' (fun j => ‖(ζ j)⁻¹‖) (Finset.mem_univ j)).trans hM
  rcases h with ⟨hd', ha, hs, hm⟩ | ⟨hd', ha, hs, hm⟩ | ⟨hd', ha, hs, hm⟩ | ⟨hd', ha, hs, hm⟩
  · have hrank : (24:ℝ) ≤ d := by exact_mod_cast hd'
    exact dualSmale_regime (d := d) ζ hζ hout (R := 2) (B := 1) (C := 1/4) (M := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ha (hsum hs) (hwt hm) (by linarith) (by linarith) (by linarith) (by norm_num)
      dualSmale_numeric24
  · have hrank : (42:ℝ) ≤ d := by exact_mod_cast hd'
    exact dualSmale_regime (d := d) ζ hζ hout (R := 5/2) (B := 7/4) (C := 21/100) (M := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ha.trans (by norm_num)) (hsum hs) (hwt hm) (by linarith) (by linarith)
      (by linarith) (by norm_num) dualSmale_numeric42
  · have hrank : (90:ℝ) ≤ d := by exact_mod_cast hd'
    exact dualSmale_regime (d := d) ζ hζ hout (R := 5/2) (B := 17/8) (C := 2/25) (M := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ha.trans (by norm_num)) (hsum hs) (hwt hm) (by linarith) (by linarith)
      (by linarith) (by norm_num) dualSmale_numeric90
  · have hrank : (160:ℝ) ≤ d := by exact_mod_cast hd'
    exact dualSmale_regime (d := d) ζ hζ hout (R := 3) (B := 27/10) (C := 8/125) (M := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ha.trans (by norm_num)) (hsum hs) (hwt hm) (by linarith) (by linarith)
      (by linarith) (by norm_num) dualSmale_numeric160

open scoped BigOperators
open Set MeasureTheory

private theorem dualSmale_finset_prod_sub_bound {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ j ∈ s, (1 - a j)) - 1‖ ≤ (∏ j ∈ s, (1 + ‖a j‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    let p : ℂ := ∏ k ∈ s, (1 - a k)
    let q : ℝ := ∏ k ∈ s, (1 + ‖a k‖)
    change ‖(1 - a j) * p - 1‖ ≤ (1 + ‖a j‖) * q - 1
    change ‖p - 1‖ ≤ q - 1 at ih
    have hp : ‖p‖ ≤ q := by
      calc
        ‖p‖ = ‖(p - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖p - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ q := by rw [norm_one]; linarith
    calc
      ‖(1 - a j) * p - 1‖ = ‖(p - 1) - a j * p‖ := by congr 1; ring
      _ ≤ ‖p - 1‖ + ‖a j * p‖ := norm_sub_le _ _
      _ ≤ (q - 1) + ‖a j‖ * q := by
        rw [norm_mul]
        exact add_le_add ih (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
      _ = (1 + ‖a j‖) * q - 1 := by ring

private theorem dualSmale_scaleGap_integral_lin :
    (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
    convert (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2) using 1
    · rfl
    · norm_num [id]
  have hc : Continuous (fun t : ℝ => 1 - t) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)]
  norm_num

private theorem dualSmale_scaleGap_integral_exp :
    (∫ t in (0 : ℝ)..1, (1 - t) * (Real.exp t - 1)) = Real.exp 1 - 5 / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => (2 - x) * Real.exp x - (x - x ^ 2 / 2))
      ((1 - t) * (Real.exp t - 1)) t := by
    convert (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).mul
      (Real.hasDerivAt_exp t)).sub
      ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)) using 1
    · rfl
    · simp only [id_eq, Pi.sub_apply]
      ring
  have hc : Continuous (fun t : ℝ => (1 - t) * (Real.exp t - 1)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)]
  norm_num
  ring

set_option maxHeartbeats 1000000 in
private theorem dualSmale_scaleGap :
    (∀ (n : ℕ) (ζ : Fin n → ℂ) (k₁ : Fin n) (Γ : ℝ), 2 ≤ n → 0 < Γ →
      ‖ζ k₁‖ = 1 → (∀ j : Fin n, j ≠ k₁ → Γ ≤ ‖ζ j‖) →
      let d : ℕ := n + 1
      let v1 : ℂ := (d : ℂ) * ∫ t in (0 : ℝ)..1,
        ∏ j : Fin n, (1 - (t : ℂ) * (ζ k₁ / ζ j))
      (d : ℝ) / 2 - (d : ℝ) * ∫ t in (0 : ℝ)..1,
        (1 - t) * ((1 + t / Γ) ^ (n - 1) - 1) ≤ ‖v1‖ ∧
        (4 ≤ d → (d : ℝ) ≤ Γ → (1 : ℝ) < ‖v1‖)) := by
  intro n ζ k₁ Γ hn hΓ hk hsep d v1
  let s : Finset (Fin n) := Finset.univ.erase k₁
  let f : ℝ → ℂ := fun t => ∏ j : Fin n, (1 - (t : ℂ) * (ζ k₁ / ζ j))
  let g : ℝ → ℂ := fun t => 1 - (t : ℂ)
  let b : ℝ → ℝ := fun t => (1 - t) * ((1 + t / Γ) ^ (n - 1) - 1)
  have hs : s.card = n - 1 := by simp [s]
  have hζ : ζ k₁ ≠ 0 := by
    intro hz
    simp [hz] at hk
  have hfc : Continuous f := by
    unfold f
    exact continuous_finsetProd _ (fun _ _ =>
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))
  have hgc : Continuous g := by
    exact continuous_const.sub Complex.continuous_ofReal
  have hbc : Continuous b := by
    exact (continuous_const.sub continuous_id).mul
      (((continuous_const.add (continuous_id.div_const Γ)).pow (n - 1)).sub continuous_const)
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖f t - g t‖ ≤ b t := by
    have hfactor : f t = g t * ∏ j ∈ s, (1 - (t : ℂ) * (ζ k₁ / ζ j)) := by
      unfold f s
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k₁), div_self hζ, mul_one, mul_comm]
    have hnrm (j : Fin n) (hj : j ∈ s) : ‖(t : ℂ) * (ζ k₁ / ζ j)‖ ≤ t / Γ := by
      have hj' : j ≠ k₁ := (Finset.mem_erase.mp hj).1
      rw [norm_mul, norm_div, hk, Complex.norm_real, Real.norm_of_nonneg ht.1]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left ht.1 hΓ (hsep j hj')
    have hg : ‖g t‖ = 1 - t := by
      unfold g
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hfactor, ← mul_sub_one, norm_mul, hg]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
    refine (dualSmale_finset_prod_sub_bound s _).trans (sub_le_sub_right ?_ 1)
    calc
      (∏ j ∈ s, (1 + ‖(t : ℂ) * (ζ k₁ / ζ j)‖)) ≤ ∏ _j ∈ s, (1 + t / Γ) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun j hj => add_le_add_right (hnrm j hj) 1)
      _ = (1 + t / Γ) ^ (n - 1) := by simp [hs]
  have hint : ‖(∫ t in (0 : ℝ)..1, f t) - (∫ t in (0 : ℝ)..1, g t)‖ ≤
      ∫ t in (0 : ℝ)..1, b t := by
    rw [← intervalIntegral.integral_sub (hfc.intervalIntegrable 0 1)
      (hgc.intervalIntegrable 0 1)]
    exact (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num)
        ((hfc.sub hgc).norm.intervalIntegrable 0 1) (hbc.intervalIntegrable 0 1) hbound)
  have hgnorm : ‖∫ t in (0 : ℝ)..1, g t‖ = 1 / 2 := by
    have hg' (t : ℝ) : g t = ((1 - t : ℝ) : ℂ) := by simp [g]
    simp_rw [hg', intervalIntegral.integral_ofReal, dualSmale_scaleGap_integral_lin]
    norm_num [Complex.norm_real]
  have htri := norm_sub_norm_le (∫ t in (0 : ℝ)..1, g t) (∫ t in (0 : ℝ)..1, f t)
  rw [hgnorm, norm_sub_rev] at htri
  have hfbound : (1 : ℝ) / 2 - (∫ t in (0 : ℝ)..1, b t) ≤
      ‖∫ t in (0 : ℝ)..1, f t‖ := by linarith
  have hv : ‖v1‖ = (d : ℝ) * ‖∫ t in (0 : ℝ)..1, f t‖ := by
    simp [v1, f]
  have hmain : (d : ℝ) / 2 - (d : ℝ) * (∫ t in (0 : ℝ)..1, b t) ≤ ‖v1‖ := by
    rw [hv]
    convert (mul_le_mul_of_nonneg_left hfbound (Nat.cast_nonneg d)) using 1
    ring
  refine ⟨hmain, fun hd hdΓ => ?_⟩
  have hdc : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hnc : ((n - 1 : ℕ) : ℝ) ≤ d := by
    exact_mod_cast (show n - 1 ≤ d by dsimp [d]; omega)
  have hpb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 + t / Γ) ^ (n - 1) ≤ Real.exp t := by
    have hpow : (1 + t / Γ) ^ (n - 1) ≤ (Real.exp (t / Γ)) ^ (n - 1) :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg ht.1 hΓ.le)) (by linarith [Real.add_one_le_exp (t / Γ)]) _
    have hq : ((n - 1 : ℕ) : ℝ) * (t / Γ) ≤ t := by
      rw [← mul_div_assoc, div_le_iff₀ hΓ]
      simpa only [mul_comm t (↑(n - 1 : ℕ) : ℝ)] using
        mul_le_mul_of_nonneg_left (hnc.trans hdΓ) ht.1
    exact hpow.trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hq)
  have hbi : (∫ t in (0 : ℝ)..1, b t) ≤ Real.exp 1 - 5 / 2 := by
    rw [← dualSmale_scaleGap_integral_exp]
    have hcont : Continuous (fun t : ℝ => (1 - t) * (Real.exp t - 1)) := by fun_prop
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hbc.intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
    intro t ht
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hpb t ht) 1) (sub_nonneg.mpr ht.2)
  have hpos : 0 ≤ 3 - Real.exp 1 := by linarith [Real.exp_one_lt_three]
  have hstrict : 1 < (4 : ℝ) * (3 - Real.exp 1) := by linarith [Real.exp_one_lt_d9]
  calc
    1 < 4 * (3 - Real.exp 1) := hstrict
    _ ≤ (d : ℝ) * (3 - Real.exp 1) := mul_le_mul_of_nonneg_right hdc hpos
    _ ≤ (d : ℝ) / 2 - (d : ℝ) * (∫ t in (0 : ℝ)..1, b t) := by
      have hmul := mul_le_mul_of_nonneg_left hbi (Nat.cast_nonneg d)
      linarith
    _ ≤ ‖v1‖ := hmain

theorem Conjectures.Goldbach.DualsmaleMaxmodulusL2RoucheAndScalingLaw : ((∀ (n : ℕ) (wt : Fin n → ℂ) (w : ℂ) (t : ℝ) (hn : 1 ≤ n), 0 ≤ t → t ≤ 1 → let d : ℕ := n + 1; let S2 : ℝ := (∑ j : Fin n, ‖wt j‖ ^ 2) / (d : ℝ); let Mw : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => ‖wt j‖); Mw * ‖w‖ * t < (d : ℝ) → ‖∑ j : Fin n, (Complex.log (1 - wt j * w * (t : ℂ) / (d : ℂ)) + wt j * w * (t : ℂ) / (d : ℂ))‖ ≤ S2 * (‖w‖ * t) ^ 2 / (2 * (d : ℝ) * (1 - Mw * ‖w‖ * t / (d : ℝ)))) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ) (hn : 1 ≤ n), (∀ j, 0 < ‖ζ j‖ ∧ ‖ζ j‖ ≤ 1) → (∃ j, ‖ζ j‖ = 1) → let d : ℕ := n + 1; let α : ℂ := (∑ j : Fin n, (ζ j)⁻¹) / (d : ℂ); let S2 : ℝ := (∑ j : Fin n, ‖(ζ j)⁻¹‖ ^ 2) / (d : ℝ); let Mw : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => ‖(ζ j)⁻¹‖); ((24 ≤ d ∧ ‖α‖ ≤ (1 : ℝ) / 2 ∧ S2 ≤ 2 ∧ Mw ≤ 2) ∨ (42 ≤ d ∧ ‖α‖ ≤ (7 : ℝ) / 10 ∧ S2 ≤ 2 ∧ Mw ≤ 2) ∨ (90 ≤ d ∧ ‖α‖ ≤ (17 : ℝ) / 20 ∧ S2 ≤ 2 ∧ Mw ≤ 2) ∨ (160 ≤ d ∧ ‖α‖ ≤ (9 : ℝ) / 10 ∧ S2 ≤ 2 ∧ Mw ≤ 3)) → ∃ k : Fin n, (1 : ℝ) < ‖(d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k / ζ j))‖) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ) (Λ : ℝ) (hn : 1 ≤ n), (∀ j, ζ j ≠ 0) → (∑ j : Fin n, (ζ j)⁻¹) ≠ 0 → 0 < Λ → let d : ℕ := n + 1; let αΛ : ℂ := ((Λ : ℂ) / (d : ℂ)) * ∑ j : Fin n, (ζ j)⁻¹; let zmax : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => ‖ζ j‖); (zmax / Λ < 1 / ‖αΛ‖ ↔ zmax * ‖((1 : ℂ) / (d : ℂ)) * ∑ j : Fin n, (ζ j)⁻¹‖ < 1)) ∧ (∀ (n : ℕ) (ζ : Fin n → ℂ) (k₁ : Fin n) (Γ : ℝ), 2 ≤ n → 0 < Γ → ‖ζ k₁‖ = 1 → (∀ j : Fin n, j ≠ k₁ → Γ ≤ ‖ζ j‖) → let d : ℕ := n + 1; let v1 : ℂ := (d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (ζ k₁ / ζ j)); (d : ℝ) / 2 - (d : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) * ((1 + t / Γ) ^ (n - 1) - 1) ≤ ‖v1‖ ∧ (4 ≤ d → (d : ℝ) ≤ Γ → (1 : ℝ) < ‖v1‖))) := by
  exact ⟨dualSmale_logBound, dualSmale_closure, dualSmale_scaling, dualSmale_scaleGap⟩
