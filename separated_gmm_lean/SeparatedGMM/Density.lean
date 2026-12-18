import SeparatedGMM.Pilot
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Determinacy of polynomial test functions, for the Gaussian Hermite expansion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace SeparatedGMM.Density

/-- Interchange the full Fourier series and the integral for an exponentially integrable
weighted projection. The actual moments here are integrals with respect to `μ`. -/
theorem fourierZeroOfMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f X : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (hX : AEStronglyMeasurable X μ)
    (hdom : Integrable (fun x => |f x| * Real.exp |X x|) μ)
    (hm : ∀ n : ℕ, (∫ x, f x * (X x)^n ∂μ) = 0) :
    (∫ x, (f x : ℂ) * Complex.exp ((X x : ℂ) * Complex.I) ∂μ) = 0 := by
  let F := fun (n : ℕ) x => (f x : ℂ) * (((X x : ℂ) * Complex.I)^n / n.factorial)
  let b := fun (n : ℕ) x => |f x| * (|X x|^n / (n.factorial : ℝ))
  have series (x : Ω) : HasSum (fun n => b n x) (|f x| * Real.exp |X x|) := by
    simpa [b, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp ℝ |X x|).mul_left |f x|
  have limits (x : Ω) : HasSum (fun n => F n x)
      ((f x : ℂ) * Complex.exp ((X x : ℂ) * Complex.I)) := by
    simpa [F, Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp ℂ ((X x : ℂ)*Complex.I)).mul_left (f x : ℂ)
  have swap := hasSum_integral_of_dominated_convergence (μ := μ) b
    (F := F) (fun n => by dsimp [F]; fun_prop)
    (fun n => ae_of_all _ fun x => by simp [F, b, Real.norm_eq_abs])
    (ae_of_all _ (fun x => (series x).summable))
    (by simpa only [(series _).tsum_eq] using hdom)
    (ae_of_all _ limits)
  have each (n : ℕ) : (∫ x, F n x ∂μ) = 0 := by
    have eq (x : Ω) : F n x = ((f x * X x ^ n : ℝ) : ℂ) * (Complex.I ^ n / n.factorial) := by
      dsimp [F]; push_cast; ring
    simp_rw [eq]
    rw [integral_mul_const, integral_complex_ofReal, hm]; simp
  simpa only [each, tsum_zero] using swap.tsum_eq.symm

/-- Integrable real weights with zero Fourier transform vanish almost everywhere.
Uses uniqueness of characteristic functions for finite positive measures. -/
theorem ae_zero_of_fourier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ) (hf : Integrable f μ)
    (hz : ∀ L : StrongDual ℝ E,
      (∫ x, (f x : ℂ) * Complex.exp ((L x : ℂ) * Complex.I) ∂μ) = 0) :
    ∀ᵐ x ∂μ, f x = 0 := by
  let p := fun x => (f x).toNNReal
  let n := fun x => (-f x).toNNReal
  have hp : AEMeasurable p μ := hf.aemeasurable.real_toNNReal
  have hn : AEMeasurable n μ := hf.neg.aemeasurable.real_toNNReal
  let pos := μ.withDensity (fun x => (p x : ℝ≥0∞))
  let neg := μ.withDensity (fun x => (n x : ℝ≥0∞))
  letI : IsFiniteMeasure pos := isFiniteMeasure_withDensity
    ((lintegral_ofReal_le_lintegral_enorm f).trans_lt hf.2).ne
  letI : IsFiniteMeasure neg := isFiniteMeasure_withDensity
    ((lintegral_ofReal_le_lintegral_enorm (fun x => -f x)).trans_lt hf.neg.2).ne
  have eq : pos = neg := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_apply, charFunDual_apply, integral_withDensity_eq_integral_smul₀ hp,
        integral_withDensity_eq_integral_smul₀ hn]
    let c := fun x => Complex.exp ((L x : ℂ)*Complex.I)
    have cp : ∀ x, ‖c x‖ = 1 := by intro x; simp [c, Complex.norm_exp]
    have bound (g : E → NNReal) (hg : AEMeasurable g μ) (hg' : ∀ x, (g x:ℝ) ≤ |f x|) :
        Integrable (fun x => g x • c x) μ := by
      apply hf.norm.mono' (by dsimp [c]; fun_prop)
      filter_upwards with x
      simpa [NNReal.smul_def, norm_smul, cp, Real.norm_eq_abs] using hg' x
    have ip := bound p hp (fun x => by simp [p, Real.coe_toNNReal', le_abs_self])
    have ineg := bound n hn (fun x => by simp [n, Real.coe_toNNReal', neg_le_abs])
    apply sub_eq_zero.mp
    rw [← integral_sub ip ineg]
    convert hz L using 1
    congr 1; funext x
    change p x • c x - n x • c x = (f x : ℂ) * c x
    simp only [NNReal.smul_def, Complex.real_smul, ← sub_mul, ← Complex.ofReal_sub]
    rw [show (p x : ℝ) - (n x : ℝ) = f x by simp [p,n,Real.coe_toNNReal',max_zero_sub_max_neg_zero_eq_self]]
  have densities := (withDensity_eq_iff_of_sigmaFinite hp.coe_nnreal_ennreal hn.coe_nnreal_ennreal).1 eq
  filter_upwards [densities] with x hx
  have val : (p x : ℝ) = (n x : ℝ) := by exact_mod_cast ENNReal.coe_inj.mp hx
  have diff := max_zero_sub_max_neg_zero_eq_self (f x)
  simp only [p,n,Real.coe_toNNReal'] at val
  linarith

end SeparatedGMM.Density
