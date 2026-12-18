import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaussian power integrals on a finite product of real lines

The variances are positive. The same completion of the square evaluates
the Hellinger affinity (power 1/2) and the change-of-measure integral
(power 4/3) used by the population convergence proof. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace SeparatedGMM.GaussianOverlap

private theorem log_pdf (m x : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    Real.log (gaussianPDFReal m v x) =
      -(Real.log (2 * Real.pi) + Real.log v) / 2 - (x-m)^2 / (2 * v) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  rw [gaussianPDFReal, Real.log_mul
    (show (Real.sqrt (2 * Real.pi * (v:ℝ)))⁻¹ ≠ 0 by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (by positivity),
    Real.log_mul (show 2 * Real.pi ≠ 0 by positivity) hv'.ne', Real.log_exp]
  ring

/-- Constant in the log of the one-coordinate power integral. -/
def logFactor (a b u m m' : ℝ) : ℝ :=
  let L := u*b + (1-u)*a
  ((1-u)*Real.log a + u*Real.log b - Real.log L)/2 - u*(1-u)*(m-m')^2/(2*L)

private theorem scalar_power (m m' u : ℝ) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < u*(b:ℝ) + (1-u)*(a:ℝ)) :
    (∫ x, (gaussianPDFReal m a x / gaussianPDFReal m' b x)^u ∂gaussianReal m' b) =
      Real.exp (logFactor a b u m m') := by
  let L := u*(b:ℝ)+(1-u)*(a:ℝ)
  have hL' : 0 < L := hL
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  let W : ℝ≥0 := ⟨(a:ℝ)*b/L, (div_pos (mul_pos ha' hb') hL').le⟩
  have hW : 0 < W := by change 0 < (a:ℝ)*b/L; positivity
  let c := (u*(b:ℝ)*m+(1-u)*(a:ℝ)*m')/L
  have hlogW : Real.log W = Real.log a + Real.log b - Real.log L := by
    change Real.log ((a:ℝ)*b/L) = _
    rw [Real.log_div (mul_pos ha' hb').ne' hL'.ne', Real.log_mul ha'.ne' hb'.ne']
  have hquad (x : ℝ) : u * (x-m)^2 / (2*(a:ℝ)) + (1-u)*(x-m')^2/(2*(b:ℝ)) =
      (x-c)^2/(2*(W:ℝ)) + u*(1-u)*(m-m')^2/(2*L) := by
    change _ = (x-(u*(b:ℝ)*m+(1-u)*(a:ℝ)*m')/L)^2/(2*((a:ℝ)*b/L)) + _
    field_simp [ha'.ne', hb'.ne', hL'.ne']
    dsimp [L]
    ring
  have heq (x : ℝ) : gaussianPDFReal m' b x * (gaussianPDFReal m a x / gaussianPDFReal m' b x)^u =
      Real.exp (logFactor a b u m m') * gaussianPDFReal c W x := by
    have hp := gaussianPDFReal_pos m a x ha.ne'
    have hq := gaussianPDFReal_pos m' b x hb.ne'
    have hg := gaussianPDFReal_pos c W x hW.ne'
    apply Real.log_injOn_pos (mul_pos hq (Real.rpow_pos_of_pos (div_pos hp hq) _))
      (mul_pos (Real.exp_pos _) hg)
    rw [Real.log_mul hq.ne' (Real.rpow_pos_of_pos (div_pos hp hq) _).ne',
      Real.log_rpow (div_pos hp hq), Real.log_div hp.ne' hq.ne',
      Real.log_mul (Real.exp_pos _).ne' hg.ne', Real.log_exp,
      log_pdf m x ha, log_pdf m' x hb, log_pdf c x hW, hlogW]
    change _ = ((1-u)*Real.log a+u*Real.log b-Real.log L)/2 -
      u*(1-u)*(m-m')^2/(2*L) + _
    linear_combination -(hquad x)
  rw [integral_gaussianReal_eq_integral_smul hb.ne']
  simp only [smul_eq_mul, heq, integral_const_mul, integral_gaussianPDFReal_eq_one c hW.ne', mul_one]

variable {ι : Type*} [Fintype ι]

/-- Lebesgue density of a spherical product Gaussian. -/
def productPDF (m : ι → ℝ) (v : ℝ≥0) (x : ι → ℝ) := ∏ j, gaussianPDFReal (m j) v (x j)

/-- Log density of the full product, including the common normalization. -/
theorem log_productPDF (m : ι → ℝ) {v : ℝ≥0} (hv : 0 < v) (x : ι → ℝ) :
    Real.log (productPDF m v x) =
      -((Fintype.card ι : ℝ)/2)*(Real.log (2*Real.pi)+Real.log v) -
      (∑ j, (x j-m j)^2)/(2*(v:ℝ)) := by
  unfold productPDF
  rw [Real.log_prod _ _ (fun j _ => (gaussianPDFReal_pos _ _ _ hv.ne').ne')]
  simp_rw [log_pdf _ _ hv]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_div]
  ring

private theorem prod_ratio (m m' : ι → ℝ) (a b : ℝ≥0) (u : ℝ) (x : ι → ℝ) :
    (productPDF m a x / productPDF m' b x)^u =
    ∏ j, (gaussianPDFReal (m j) a (x j) / gaussianPDFReal (m' j) b (x j))^u := by
  rw [Real.finset_prod_rpow _ _ (by intro j _; apply div_nonneg <;> exact gaussianPDFReal_nonneg ..),
    Finset.prod_div_distrib]
  rfl

/-- The full multidimensional likelihood-ratio power moment, under the
actual product Gaussian probability measure. -/
theorem product_power_integral (m m' : ι → ℝ) (u : ℝ) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < u*(b:ℝ)+(1-u)*(a:ℝ)) :
    (∫ x, (productPDF m a x / productPDF m' b x)^u
      ∂Measure.pi (fun j ↦ gaussianReal (m' j) b)) =
    Real.exp ((Fintype.card ι : ℝ)*(((1-u)*Real.log a+u*Real.log b-
      Real.log (u*(b:ℝ)+(1-u)*(a:ℝ)))/2) -
      (u*(1-u)/(2*(u*(b:ℝ)+(1-u)*(a:ℝ)))) * ∑ j, (m j-m' j)^2) := by
  simp_rw [prod_ratio]
  rw [integral_fintype_prod_eq_prod (fun j (y : ℝ) ↦
    (gaussianPDFReal (m j) a y / gaussianPDFReal (m' j) b y)^u)]
  simp_rw [scalar_power _ _ u ha hb hL]
  rw [← Real.exp_sum]
  congr 1
  unfold logFactor
  simp only
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The 4/3 moment in the standardized coordinates of Appendix A. The
denominator is 1+(4/3)(v−1), positive throughout the local basin. -/
theorem renyi_four_thirds (m : ι → ℝ) {v : ℝ≥0} (hv : 0 < v)
    (hden : 0 < 1 + (4/3)*((v:ℝ)-1)) :
    (∫ x, (productPDF (fun _ : ι ↦ 0) 1 x / productPDF m v x)^(4/3:ℝ)
      ∂Measure.pi (fun j ↦ gaussianReal (m j) v)) =
    Real.exp (((Fintype.card ι : ℝ)/2)*((4/3)*Real.log v-Real.log (1+(4/3)*((v:ℝ)-1))) +
      (2/9)*(∑ j, (m j)^2)/(1+(4/3)*((v:ℝ)-1))) := by
  have L : (4/3:ℝ)*v + (1-4/3)*(1:ℝ≥0) = 1+(4/3)*((v:ℝ)-1) := by norm_num; ring
  rw [product_power_integral _ _ _ (by norm_num : (0:ℝ≥0) < 1) hv (L ▸ hden), L]
  congr 1
  simp only [NNReal.coe_one, Real.log_one, mul_zero, zero_add, zero_sub, even_two.neg_pow]
  field_simp [hden.ne']
  ring

private theorem sqrt_factor_integral (m m' : ℝ) {a b : ℝ≥0} (hb : 0 < b) :
    (∫ x : ℝ, Real.sqrt (gaussianPDFReal m a x * gaussianPDFReal m' b x)) =
      ∫ x, (gaussianPDFReal m a x/gaussianPDFReal m' b x)^(1/2:ℝ) ∂gaussianReal m' b := by
  rw [integral_gaussianReal_eq_integral_smul hb.ne']
  apply integral_congr_ae
  filter_upwards with x
  have hp := gaussianPDFReal_nonneg m a x
  have hq := gaussianPDFReal_pos m' b x hb.ne'
  rw [smul_eq_mul, ← Real.sqrt_eq_rpow, Real.sqrt_mul hp, Real.sqrt_div hp]
  rw [← mul_div_assoc]
  apply (eq_div_iff (Real.sqrt_pos.2 hq).ne').2
  nlinarith only [congrArg (fun y : ℝ ↦ Real.sqrt (gaussianPDFReal m a x) * y)
    (Real.sq_sqrt hq.le)]

/-- The Hellinger affinity of two spherical Gaussian product densities,
with unequal variances a and b. The squared separation is the Euclidean
sum of squared differences of coordinates. -/
theorem hellinger_affinity (m m' : ι → ℝ) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, Real.sqrt (productPDF m a x * productPDF m' b x)
      ∂Measure.pi (fun _ : ι ↦ (volume : Measure ℝ))) =
    (2 * Real.sqrt a * Real.sqrt b / ((a:ℝ)+b))^((Fintype.card ι : ℝ)/2) *
      Real.exp (-(∑ j, (m j-m' j)^2)/(4*((a:ℝ)+b))) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hpos := add_pos ha' hb'
  have L : (1/2:ℝ)*b+(1-1/2)*a = ((a:ℝ)+b)/2 := by ring
  have hL : 0 < (1/2:ℝ)*b+(1-1/2)*a := by rw [L]; positivity
  have factor (x : ι → ℝ) : Real.sqrt (productPDF m a x * productPDF m' b x) =
      ∏ j, Real.sqrt (gaussianPDFReal (m j) a (x j) * gaussianPDFReal (m' j) b (x j)) := by
    simp only [Real.sqrt_eq_rpow, productPDF]
    rw [Real.finset_prod_rpow _ _ (fun i _ ↦ mul_nonneg (gaussianPDFReal_nonneg ..)
      (gaussianPDFReal_nonneg ..)), Finset.prod_mul_distrib]
  have rel :
      (∫ x, Real.sqrt (productPDF m a x * productPDF m' b x)
        ∂Measure.pi (fun _ : ι ↦ (volume : Measure ℝ))) =
      ∫ x, (productPDF m a x / productPDF m' b x)^(1/2:ℝ)
        ∂Measure.pi (fun j ↦ gaussianReal (m' j) b) := by
    simp_rw [factor, prod_ratio]
    rw [integral_fintype_prod_eq_prod (fun j (y : ℝ) ↦ Real.sqrt
      (gaussianPDFReal (m j) a y * gaussianPDFReal (m' j) b y)),
      integral_fintype_prod_eq_prod (fun j (y : ℝ) ↦
      (gaussianPDFReal (m j) a y / gaussianPDFReal (m' j) b y)^(1/2:ℝ))]
    exact Finset.prod_congr rfl (fun j _ ↦ sqrt_factor_integral _ _ hb)
  rw [rel, product_power_integral _ _ _ ha hb hL, L,
    Real.rpow_def_of_pos (show 0 < 2 * Real.sqrt a * Real.sqrt b / ((a:ℝ)+b) by positivity),
    ← Real.exp_add, Real.log_div (by positivity) hpos.ne', Real.log_mul (by positivity)
    (Real.sqrt_pos.2 hb').ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.sqrt_pos.2 ha').ne',
    Real.log_sqrt ha'.le, Real.log_sqrt hb'.le, Real.log_div hpos.ne' (by norm_num)]
  congr 1
  field_simp [hpos.ne']
  ring

end SeparatedGMM.GaussianOverlap
