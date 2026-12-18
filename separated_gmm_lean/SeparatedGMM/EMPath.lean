import SeparatedGMM.ScoreMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! Interpolation of all unknown component parameters, the pairwise responsibility
derivative, and integration of the resulting scalar moment bounds in Appendix A. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.EMPath
variable {k d : ℕ}

def line (a b t : ℝ) := a+t*(b-a)

theorem line_deriv (a b t : ℝ) : HasDerivAt (line a b) (b-a) t := by
  change HasDerivAt (fun s => a+s*(b-a)) (b-a) t
  simpa using (hasDerivAt_id t).mul_const (b-a) |>.const_add a

def sqResidual (m m' x : Fin d → ℝ) (t : ℝ) :=
  ∑ j, (x j-line (m j) (m' j) t)^2

def linearTerm (m m' x : Fin d → ℝ) (t : ℝ) :=
  ∑ j, (m' j-m j)*(x j-line (m j) (m' j) t)

theorem residual_deriv (m m' x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (sqResidual m m' x) (-2*linearTerm m m' x t) t := by
  unfold sqResidual linearTerm
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  convert (((line_deriv (m j) (m' j) t).const_sub (x j)).pow 2) using 1; ring

def logScore (a a' v v' : ℝ) (m m' x : Fin d → ℝ) (t : ℝ) :=
  Real.log (line a a' t) - (d:ℝ)/2*Real.log (line v v' t) -
    sqResidual m m' x t / (2*line v v' t)

def scoreDerivative (a a' v v' : ℝ) (m m' x : Fin d → ℝ) (t : ℝ) :=
  (a'-a)/line a a' t + linearTerm m m' x t /line v v' t +
    (v'-v)/(2*line v v' t)*(sqResidual m m' x t/line v v' t - d)

/-- Differentiate the actual normalized spherical Gaussian log-score, up to a fixed
additive constant common to all components. Variances are interpolated linearly. -/
theorem logScore_deriv (a a' v v' : ℝ) (m m' x : Fin d → ℝ) (t : ℝ)
    (ha : 0 < line a a' t) (hv : 0 < line v v' t) :
    HasDerivAt (logScore a a' v v' m m' x) (scoreDerivative a a' v v' m m' x t) t := by
  have la := (line_deriv a a' t).log ha.ne'
  have lv := (line_deriv v v' t).log hv.ne'
  have hv2 := (line_deriv v v' t).const_mul 2
  have fact := (la.sub (lv.const_mul ((d:ℝ)/2))).sub
    ((residual_deriv m m' x t).div hv2 (show 2*line v v' t ≠ 0 by positivity))
  convert fact using 1
  unfold scoreDerivative
  field_simp [ha.ne',hv.ne']
  ring

def resp (q : Fin k → ℝ → ℝ) (i : Fin k) (t : ℝ) := q i t/∑ j,q j t

/-- The cross-component formula uses the derivative of every component's own log-score. -/
theorem resp_deriv (q S : Fin k → ℝ → ℝ) (i : Fin k) (t : ℝ)
    (hq : ∀ j, HasDerivAt (q j) (q j t*S j t) t)
    (hz : (∑ j,q j t) ≠ 0) : HasDerivAt (resp q i)
      (∑ j, resp q i t*resp q j t*(S i t-S j t)) t := by
  have dz := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hq j)
  convert (hq i).div dz hz using 1
  unfold resp
  simp_rw [show ∀ j : Fin k, q i t/(∑ l,q l t)*(q j t/(∑ l,q l t))*(S i t-S j t) =
    ((q i t*S i t)*q j t-q i t*(q j t*S j t))/(∑ l,q l t)^2 by intro j; ring]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]

theorem gaussianResponsibilities_deriv (a a' v v' : Fin k → ℝ)
    (m m' : Fin k → Point d) (x : Point d) (i : Fin k) (t : ℝ)
    (ha : ∀ j, 0 < line (a j) (a' j) t) (hv : ∀ j, 0 < line (v j) (v' j) t) :
    let f (j : Fin k) := logScore (a j) (a' j) (v j) (v' j) (m j) (m' j) x
    let q (j : Fin k) (s : ℝ) := Real.exp (f j s)
    let S (j : Fin k) := scoreDerivative (a j) (a' j) (v j) (v' j) (m j) (m' j) x
    HasDerivAt (resp q i) (∑ j, resp q i t*resp q j t*(S i t-S j t)) t := by
  intro f q S
  apply resp_deriv
  · intro j
    exact (logScore_deriv _ _ _ _ _ _ _ t (ha j) (hv j)).exp
  · exact (Finset.sum_pos' (fun j _ => (Real.exp_pos _).le) ⟨i,Finset.mem_univ _,Real.exp_pos _⟩).ne'

private def timeLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)
private instance : IsProbabilityMeasure timeLaw := by
  constructor
  simp [timeLaw,Real.volume_Ioc]

/-- A uniform integrated absolute-derivative bound gives the endpoint moment error.
Joint integrability is derived here, so the interchange with the population integral
does not assume a pointwise dominating function independent of time. -/
theorem integratePath {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f D : ℝ → Ω → ℝ) (ε : ℝ) (hm : Measurable (Function.uncurry D))
    (hd : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → HasDerivAt (fun v => f v x) (D t x) t)
    (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, Integrable (D t) P ∧ (∫ x, |D t x| ∂P) ≤ ε) :
    |∫ x, (f 1 x-f 0 x) ∂P| ≤ ε := by
  let u := timeLaw
  have mid : ∀ᵐ t ∂u, t ∈ Set.Icc (0:ℝ) 1 := by
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro t ht; exact ⟨ht.1.le,ht.2⟩
  have hm' : AEStronglyMeasurable (Function.uncurry D) (u.prod P) := hm.aestronglyMeasurable
  have int : Integrable (Function.uncurry D) (u.prod P) := by
    apply (integrable_prod_iff hm').mpr
    refine ⟨mid.mono (fun t ht => (hp t ht).1),?_⟩
    apply (integrable_const ε).mono' hm'.norm.integral_prod_right'
    filter_upwards [mid] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hp t ht).2
  have eq : (fun x => f 1 x-f 0 x) =ᵐ[P] (fun x => ∫ t, D t x ∂u) := by
    filter_upwards [int.prod_left_ae] with x hx
    have hI : IntervalIntegrable (fun t => D t x) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hx
    have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => f t x)
      (fun t ht => hd x t (by simpa [Set.uIcc_of_le zero_le_one] using ht)) hI
    rw [intervalIntegral.integral_of_le zero_le_one] at E
    exact E.symm
  rw [integral_congr_ae eq,←integral_integral_swap int]
  calc
    _ ≤ ∫ t, |∫ x, D t x ∂P| ∂u := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=u) (fun t => ∫ x, D t x ∂P)
    _ ≤ ∫ _ : ℝ, ε ∂u := by
      apply integral_mono_ae int.integral_prod_left.norm (integrable_const _)
      filter_upwards [mid] with t ht
      exact (norm_integral_le_integral_norm _).trans ((hp t ht).2)
    _ = ε := by simp [u]

end SeparatedGMM.EMPath
