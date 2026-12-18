import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A distribution-function error controls convolution with the truncated
Gaussian mixture jitter. Each truncated Gaussian has interval superlevel sets.
Layer cake comparison therefore works even if one of the input laws has atoms. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace SeparatedGMM.GaussianSmoothing
variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem intervalDiscrepancy {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, |μ.real (Iic x) - ν.real (Iic x)| ≤ ε) (a b : ℝ) :
    |μ.real (Icc a b) - ν.real (Icc a b)| ≤ 2*ε := by
  by_cases ab : a ≤ b
  · obtain ⟨u,hu,hlt,hl⟩ :
        ∃ u : ℕ → ℝ, StrictMono u ∧ (∀ n, u n < a) ∧ Tendsto u atTop (𝓝 a) :=
      exists_seq_strictMono_tendsto a
    have tail (m : Measure ℝ) [IsProbabilityMeasure m] :
        Tendsto (fun n => m.real (Iic (u n))) atTop (𝓝 (m.real (Iio a))) := by
      have hm : Monotone (fun n => Iic (u n)) := fun i j hij => Iic_subset_Iic.mpr (hu.monotone hij)
      have hl' := tendsto_measure_iUnion_atTop (μ := m) hm
      rw [iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt hl] at hl'
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hl'
    have h₁ := le_of_tendsto' ((tail μ).sub (tail ν)).abs (fun n => h (u n))
    have inc : Iio a ⊆ Iic b := fun _ hx => hx.le.trans ab
    rw [← Iic_diff_Iio, measureReal_diff inc measurableSet_Iio, measureReal_diff inc measurableSet_Iio]
    rw [abs_le] at h₁ ⊢
    have hb := abs_le.mp (h b)
    constructor <;> linarith
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge ab)]
    simp [hε]

/-- A bounded nonnegative kernel whose positive superlevels are closed
intervals can be tested against the difference of two CDFs at cost 2 ε M. -/
theorem layerBound (f : ℝ → ℝ) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (mf : Measurable f)
    (f0 : ∀ x, 0 ≤ f x) (fM : ∀ x, f x ≤ M)
    (levels : ∀ t ∈ Ioc 0 M, ∃ l r, {x | t ≤ f x} = Icc l r)
    (cdf : ∀ x, |μ.real (Iic x) - ν.real (Iic x)| ≤ ε) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2*ε*M := by
  let I := Ioc 0 M
  let G := fun (m : Measure ℝ) (t : ℝ) => m.real {x | t ≤ f x}
  have fi (m : Measure ℝ) [IsProbabilityMeasure m] : Integrable f m :=
    (integrable_const M).mono' mf.aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (f0 x)] using fM x))
  have layer (m : Measure ℝ) [IsProbabilityMeasure m] : ∫ x, f x ∂m = ∫ t in I, G m t :=
    (fi m).integral_eq_integral_Ioc_meas_le (ae_of_all _ f0) (ae_of_all _ fM)
  have gi (m : Measure ℝ) [IsProbabilityMeasure m] : IntegrableOn (G m) I := by
    have gm : Antitone (G m) := fun _ _ hab => measureReal_mono (fun _ h => hab.trans h)
    apply (integrable_const (1:ℝ)).mono' gm.measurable.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (μ:=m) (subset_univ _) |>.trans_eq measureReal_univ_eq_one)
  rw [layer μ,layer ν,← integral_sub (gi μ) (gi ν)]
  have bound : ∀ᵐ t ∂volume.restrict I, ‖G μ t - G ν t‖ ≤ 2*ε := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    obtain ⟨l,r,hr⟩ := levels t ht
    simpa [G,hr,Real.norm_eq_abs] using intervalDiscrepancy μ ν hε cdf l r
  have H := norm_integral_le_of_norm_le_const bound
  simpa [Real.norm_eq_abs,Measure.real, Measure.restrict_apply, I, Real.volume_Ioc,ENNReal.toReal_ofReal hM] using H

/-- This includes translates of each scaled component of the scalar jitter
density, cut to the common jitter interval. -/
def bell (H a c l r x : ℝ) := (Icc l r).indicator (fun y => H * Real.exp (-a*(y-c)^2)) x

theorem bellBound {H a ε : ℝ} (hH : 0 < H) (ha : 0 < a) (hε : 0 ≤ ε)
    (c l r : ℝ) (cdf : ∀ x, |μ.real (Iic x) - ν.real (Iic x)| ≤ ε) :
    |(∫ x, bell H a c l r x ∂μ) - ∫ x, bell H a c l r x ∂ν| ≤ 2*ε*H := by
  apply layerBound μ ν _ hH.le hε
  · unfold bell; apply Measurable.indicator _ measurableSet_Icc; fun_prop
  · intro x; by_cases hx : x ∈ Icc l r
    · simp only [bell,Set.indicator_of_mem hx]; positivity
    · simp [bell,hx]
  · intro x; by_cases hx : x ∈ Icc l r
    · simp only [bell,Set.indicator_of_mem hx]
      exact mul_le_of_le_one_right hH.le (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg (x-c))]))
    · simp [bell,hx,hH.le]
  · intro t ht
    let b := -(Real.log (t/H))/a
    have bt : 0 ≤ b := div_nonneg (neg_nonneg.mpr (Real.log_nonpos (div_nonneg ht.1.le hH.le) ((div_le_one hH).2 ht.2))) ha.le
    refine ⟨max l (c - Real.sqrt b),min r (c + Real.sqrt b),?_⟩
    ext x
    have ga : t ≤ H*Real.exp (-a*(x-c)^2) ↔ |x-c| ≤ Real.sqrt b := by
      rw [mul_comm H,← div_le_iff₀ hH,← Real.log_le_iff_le_exp (div_pos ht.1 hH)]
      have eq : Real.log (t/H) ≤ -a*(x-c)^2 ↔ (x-c)^2 ≤ b := by dsimp [b]; rw [le_div_iff₀ ha]; constructor <;> intro h <;> nlinarith
      rw [eq]
      constructor
      · exact Real.abs_le_sqrt
      · intro hs
        have q := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
        nlinarith [Real.sq_sqrt bt,Real.sqrt_nonneg b,abs_le.mp hs]
    by_cases hx : x ∈ Icc l r
    · simp only [Set.mem_setOf_eq,bell,Set.indicator_of_mem hx,ga,abs_le,Set.mem_Icc,max_le_iff,le_min_iff]
      obtain ⟨h1,h2⟩ := hx
      constructor <;> intro h <;> constructor <;> first | constructor <;> linarith | linarith
    · simp only [Set.mem_setOf_eq,bell,Set.indicator_of_notMem hx,Set.mem_Icc,max_le_iff,le_min_iff]
      constructor
      · intro h; linarith [ht.1]
      · intro h; exact (hx ⟨h.1.1,h.2.1⟩).elim
  · exact cdf

private theorem bellIntegrable (m : Measure ℝ) [IsProbabilityMeasure m]
    {H a : ℝ} (hH : 0 ≤ H) (ha : 0 ≤ a) (c l r : ℝ) : Integrable (bell H a c l r) m := by
  have mf : Measurable (bell H a c l r) := by
    unfold bell; apply Measurable.indicator _ measurableSet_Icc; fun_prop
  apply (integrable_const H).mono' mf.aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x ∈ Icc l r
  · simp only [bell,Set.indicator_of_mem hx, Real.norm_eq_abs,abs_mul,abs_of_nonneg hH,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right hH (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha (sq_nonneg (x-c))]))
  · simpa [bell,hx] using hH

/-- The scaled and truncated mixture jitter, with each Gaussian amplitude
already incorporating its mixture weight, variance prefactor and common
conditioning normalizer. -/
def jitter {ι : Type*} [Fintype ι] (H a c : ι → ℝ) (w y : ℝ) : ℝ :=
  (Icc (-w) w).indicator (fun z => ∑ i, H i * Real.exp (-(a i)*(z-c i)^2)) y

/-- Pointwise error between both convolution densities, directly for the jitter
of §7. The bound is uniform in x and in the Gaussian centers. -/
theorem convolutionDensity {ι : Type*} [Fintype ι] (H a c : ι → ℝ) (w x : ℝ)
    (hH : ∀ i, 0 < H i) (ha : ∀ i, 0 < a i) {ε : ℝ} (hε : 0 ≤ ε)
    (cdf : ∀ t, |μ.real (Iic t) - ν.real (Iic t)| ≤ ε) :
    |(∫ u, jitter H a c w (x-u) ∂μ) - ∫ u, jitter H a c w (x-u) ∂ν| ≤
      2*ε*∑ i, H i := by
  let b := fun i => bell (H i) (a i) (x-c i) (x-w) (x+w)
  have repr (u : ℝ) : jitter H a c w (x-u) = ∑ i, b i u := by
    have hi : x-u ∈ Icc (-w) w ↔ u ∈ Icc (x-w) (x+w) := by
      simp only [mem_Icc]; constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
    by_cases h : u ∈ Icc (x-w) (x+w)
    · simp only [jitter,b,bell,Set.indicator_of_mem h,Set.indicator_of_mem (hi.mpr h)]
      apply Finset.sum_congr rfl; intro i _
      rw [show (x-u-c i)^2 = (u-(x-c i))^2 by ring]
    · simp [jitter,b,bell,h,not_congr hi |>.mpr h]
  have integ (m : Measure ℝ) [IsProbabilityMeasure m] (i : ι) : Integrable (b i) m :=
    bellIntegrable m (hH i).le (ha i).le .. 
  simp_rw [repr]
  rw [integral_finset_sum _ (fun i _ => integ μ i),integral_finset_sum _ (fun i _ => integ ν i),
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  exact bellBound μ ν (hH i) (ha i) hε _ _ _ cdf

end SeparatedGMM.GaussianSmoothing
