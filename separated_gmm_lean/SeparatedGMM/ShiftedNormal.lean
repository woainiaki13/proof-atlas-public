import SeparatedGMM.SimulatorTransfer
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Quantitative TV control for the final bounded jitter of §7.
The normal likelihood ratio has exact second moment exp(j²). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SeparatedGMM.ShiftedNormal

private abbrev γ := gaussianReal 0 1

private def tilt (j x : ℝ) := Real.exp (j*x-j^2/2)

private theorem densityTilt (j x : ℝ) : gaussianPDFReal j 1 x = gaussianPDFReal 0 1 x * tilt j x := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,tilt]
  rw [mul_assoc,← Real.exp_add]
  congr 2; ring

private theorem normExp (s : ℝ) : (∫ x, Real.exp (s*x) ∂γ) = Real.exp (s^2/2) := by
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) s

private theorem tiltMoment (j s : ℝ) :
    (∫ x, Real.exp (s*(j*x-j^2/2)) ∂γ) = Real.exp ((s*j)^2/2-s*j^2/2) := by
  have eq (x : ℝ) : Real.exp (s*(j*x-j^2/2)) = Real.exp (-(s*j^2)/2)*Real.exp ((s*j)*x) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [eq]
  rw [integral_const_mul,normExp,←Real.exp_add]; congr 1; ring

private theorem first (j : ℝ) : (∫ x, tilt j x ∂γ) = 1 := by
  simpa [tilt] using tiltMoment j 1

private theorem second (j : ℝ) : (∫ x, (tilt j x)^2 ∂γ) = Real.exp (j^2) := by
  have h := tiltMoment j 2
  have e (x : ℝ) : (tilt j x)^2 = Real.exp (2*(j*x-j^2/2)) := by rw [tilt, pow_two,←Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [h]; congr 1; ring

private theorem eventTilt (j : ℝ) (S : Set ℝ) (ms : MeasurableSet S) :
    (gaussianReal j 1).real S = ∫ x, S.indicator (tilt j) x ∂γ := by
  rw [measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num)]
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg ..))]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0),← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx,densityTilt j x,smul_eq_mul]

/-- Shifting the standard Gaussian by j changes each Borel event probability
by at most 2|j| for |j|≤1/2. -/
theorem shiftedEvent (j : ℝ) (hj : |j| ≤ 1/2) (S : Set ℝ) (ms : MeasurableSet S) :
    |(gaussianReal j 1).real S - γ.real S| ≤ 2*|j| := by
  by_cases hz : j=0
  · subst j; simp
  have jp := abs_pos.mpr hz
  have t1 : Integrable (tilt j) γ := Integrable.of_integral_ne_zero ((first j).trans_ne one_ne_zero)
  have t2 : Integrable (fun x => (tilt j x)^2) γ :=
    Integrable.of_integral_ne_zero ((second j).trans_ne (Real.exp_pos _).ne')
  let D := fun x => (tilt j x - 1)^2
  have de (x : ℝ) : D x = (tilt j x)^2-2*tilt j x+1 := by dsimp [D]; ring
  have di : Integrable D γ := by
    simp_rw [show D = fun x => (tilt j x)^2-2*tilt j x+1 from funext de]
    exact (t2.sub (t1.const_mul 2)).add (integrable_const 1)
  have integralD : ∫ x, D x ∂γ = Real.exp (j^2)-1 := by
    simp_rw [de]
    rw [integral_add (f:=fun x => (tilt j x)^2-2*tilt j x) (g:=fun _ => (1:ℝ)) (t2.sub (t1.const_mul 2)) (integrable_const _),
      integral_sub t2 (t1.const_mul 2),integral_const_mul,first,second,integral_const]
    simp; ring
  have j2 : j^2 ≤ 1/2 := by nlinarith [sq_nonneg j,abs_le.mp hj,sq_le_sq' (abs_le.mp hj).1 (abs_le.mp hj).2]
  have expj : Real.exp (j^2)-1 ≤ 2*j^2 := by
    have hb := Real.exp_bound_div_one_sub_of_interval (sq_nonneg j) (by linarith : j^2<1)
    have hfrac : 1 / (1-j^2) ≤ 1+2*j^2 := by
      apply (div_le_iff₀ (by linarith : 0<1-j^2)).mpr
      nlinarith [mul_nonneg (sq_nonneg j) (sub_nonneg.mpr j2)]
    linarith
  have evt : (gaussianReal j 1).real S - γ.real S = ∫ x, S.indicator (fun x => tilt j x-1) x ∂γ := by
    rw [eventTilt j S ms,← integral_indicator_one ms (μ:=γ)]
    change (∫ x, S.indicator (tilt j) x ∂γ) - (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂γ) = _
    rw [←integral_sub (t1.indicator ms) ((integrable_const 1).indicator ms)]
    apply integral_congr_ae; filter_upwards with x; by_cases hx : x ∈ S <;> simp [hx]
  rw [evt]
  let G := fun x => (j^2+D x)/(2*|j|)
  have gi : Integrable G γ := ((integrable_const _).add di).div_const _
  have pointwise (x : ℝ) : ‖S.indicator (fun x => tilt j x-1) x‖ ≤ G x := by
    have gn : 0 ≤ G x := by dsimp [G,D]; positivity
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx,Real.norm_eq_abs,G]
      apply (le_div_iff₀ (by positivity)).mpr
      dsimp [D]
      nlinarith [sq_nonneg (|tilt j x-1|-|j|),sq_abs (tilt j x-1),sq_abs j]
    · simpa [hx] using gn
  have H := norm_integral_le_of_norm_le gi (ae_of_all _ pointwise)
  change _ ≤ ∫ x, (j^2+D x)/(2*|j|) ∂γ at H
  rw [integral_div,integral_add (integrable_const _) di,integral_const, integralD] at H
  simp only [measureReal_univ_eq_one,one_smul,Real.norm_eq_abs] at H
  apply H.trans
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_abs j,sq_nonneg j]

/-- Averaging over an arbitrary independent jitter supported in [-w,w]
adds at most 2w in event-wise total variation, including atomic jitter laws. -/
theorem boundedJitter (J : Measure ℝ) [IsProbabilityMeasure J] {w : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1/2) (support : ∀ᵐ j ∂J, |j| ≤ w) :
    SimulatorTransfer.EventBound ((J.prod (gaussianReal 0 1)).map (fun t => t.1+t.2))
      (gaussianReal 0 1) (ENNReal.ofReal (2*w)) := by
  intro S ms
  have ma : Measurable (fun t : ℝ × ℝ => t.1+t.2) := by fun_prop
  rw [Measure.map_apply ma ms,Measure.prod_apply (ma ms)]
  calc
    _ ≤ ∫⁻ _ : ℝ, γ S + ENNReal.ofReal (2*w) ∂J := by
      apply lintegral_mono_ae
      filter_upwards [support] with j hj
      have mt : γ ((fun x => j+x) ⁻¹' S) = gaussianReal j 1 S := by
        rw [←Measure.map_apply (by fun_prop) ms,gaussianReal_map_const_add]
        simp
      change γ ((fun x => j+x) ⁻¹' S) ≤ _
      rw [mt]
      have hi := (abs_le.mp (shiftedEvent j (hj.trans hw') S ms)).2
      have hi' : (gaussianReal j 1).real S ≤ γ.real S + 2*w := by linarith
      have hreal := ENNReal.ofReal_le_ofReal hi'
      rw [ENNReal.ofReal_add (show 0 ≤ γ.real S from measureReal_nonneg)
        (show 0 ≤ 2*w by positivity), ofReal_measureReal,ofReal_measureReal] at hreal
      exact hreal
    _ = _ := by simp

end SeparatedGMM.ShiftedNormal
