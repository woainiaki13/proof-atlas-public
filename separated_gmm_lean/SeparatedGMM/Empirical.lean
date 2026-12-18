import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Empirical means on finite independent sample tapes -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace SeparatedGMM.Empirical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ}

/-- The actual product law for a fresh batch of size n. -/
noncomputable abbrev batchLaw (μ : Measure Ω) (n : ℕ) : Measure (Fin n → Ω) :=
  Measure.pi (fun _ : Fin n ↦ μ)

/-- Average of a statistic on the given sample tape. -/
noncomputable def batchMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Ω → E) (t : Fin n → Ω) : E := (n : ℝ)⁻¹ • ∑ j, Y (t j)

theorem batchMean_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Ω → E} (hY : MemLp Y 2 μ) : MemLp (batchMean (n := n) Y) 2 (batchLaw μ n) := by
  have hs := memLp_finset_sum (μ := batchLaw μ n) (p := 2) Finset.univ
    (f := fun (j : Fin n) (t : Fin n → Ω) ↦ Y (t j))
    (fun j _ ↦ hY.comp_measurePreserving (measurePreserving_eval _ j))
  exact hs.const_smul (n : ℝ)⁻¹

theorem scalar_batchMean_expectation {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (hn : 0 < n) :
    ∫ t, batchMean Y t ∂batchLaw μ n = ∫ x, Y x ∂μ := by
  have hsingle (j : Fin n) : ∫ t : Fin n → Ω, Y (t j) ∂batchLaw μ n = ∫ x, Y x ∂μ := by
    have hp := measurePreserving_eval (fun _ : Fin n ↦ μ) j
    change (∫ t, Y (Function.eval j t) ∂batchLaw μ n) = _
    rw [← integral_map hp.aemeasurable (hp.map_eq.symm ▸ hY.aestronglyMeasurable), hp.map_eq]
  simp only [batchMean, smul_eq_mul, integral_const_mul]
  rw [integral_finset_sum]
  · simp [hsingle, hn.ne']
  · intro j _
    exact (hY.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) j)).integrable
      one_le_two

theorem scalar_batchMean_variance {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (hn : 0 < n) :
    variance (batchMean (n := n) Y) (batchLaw μ n) = variance Y μ / n := by
  let X (j : Fin n) (t : Fin n → Ω) := Y (t j)
  have hX (j : Fin n) : MemLp (X j) 2 (batchLaw μ n) :=
    hY.comp_measurePreserving (measurePreserving_eval _ j)
  have hi : iIndepFun X (batchLaw μ n) :=
    iIndepFun_pi (fun _ : Fin n ↦ hY.aemeasurable)
  have hv (j : Fin n) : variance (X j) (batchLaw μ n) = variance Y μ :=
    (measurePreserving_eval (fun _ : Fin n ↦ μ) j).variance_fun_comp hY.aemeasurable
  have heq : batchMean (n := n) Y = (n : ℝ)⁻¹ • ∑ j, X j := by
    ext t
    simp [batchMean, X]
  rw [heq, variance_smul, IndepFun.variance_sum (fun j _ ↦ hX j)
    (fun i _ j _ hij ↦ hi.indepFun hij)]
  simp [hv, div_eq_mul_inv]
  field_simp [hn.ne']

/-- Mean-square sampling error in one coordinate. -/
theorem scalar_batchMean_mse {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (hn : 0 < n) :
    (∫ t, (batchMean Y t - ∫ x, Y x ∂μ) ^ 2 ∂batchLaw μ n) ≤
      (∫ x, (Y x) ^ 2 ∂μ) / n := by
  rw [← scalar_batchMean_expectation (n := n) hY hn, ← variance_eq_integral
    (batchMean_memLp hY).aemeasurable, scalar_batchMean_variance hY hn]
  exact div_le_div_of_nonneg_right (variance_le_expectation_sq hY.aestronglyMeasurable)
    (Nat.cast_nonneg n)

variable {ι : Type*} [Fintype ι]

/-- Euclidean empirical mean error. Coordinates of a single observation may
be dependent; independence here is exclusively between the batch entries. -/
theorem euclidean_batchMean_mse {Y : Ω → EuclideanSpace ℝ ι}
    (hY : MemLp Y 2 μ) (hn : 0 < n) :
    (∫ t, ‖batchMean Y t - ∫ x, Y x ∂μ‖ ^ 2 ∂batchLaw μ n) ≤
      (∫ x, ‖Y x‖ ^ 2 ∂μ) / n := by
  classical
  let L (j : ι) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) j
  let F (j : ι) (x : Ω) := L j (Y x)
  have hF (j : ι) : MemLp (F j) 2 μ := hY.continuousLinearMap_comp (L j)
  have hbc (j : ι) (t : Fin n → Ω) : L j (batchMean Y t) = batchMean (F j) t := by
    simp [batchMean, F]
  have hec (j : ι) : L j (∫ x, Y x ∂μ) = ∫ x, F j x ∂μ :=
    ((L j).integral_comp_comm (hY.integrable one_le_two)).symm
  have hnorm (t : Fin n → Ω) : ‖batchMean Y t - ∫ x, Y x ∂μ‖ ^ 2 =
      ∑ j, (batchMean (F j) t - ∫ x, F j x ∂μ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change ‖L j (batchMean Y t - ∫ x, Y x ∂μ)‖ ^ 2 = _
    rw [map_sub, hbc, hec, Real.norm_eq_abs, sq_abs]
  have horig (x : Ω) : ‖Y x‖ ^ 2 = ∑ j, (F j x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, F, Real.norm_eq_abs]
  simp_rw [hnorm, horig]
  rw [integral_finset_sum, integral_finset_sum, Finset.sum_div]
  · exact Finset.sum_le_sum fun j _ ↦ scalar_batchMean_mse (hF j) hn
  · exact fun j _ ↦ (hF j).integrable_sq
  · intro j _
    exact ((batchMean_memLp (n := n) (hF j)).sub
      (memLp_const (∫ x, F j x ∂μ))).integrable_sq

/-- Markov's inequality applied to the squared Euclidean norm with the
second-moment budget used in the fresh-batch analysis. -/
theorem euclidean_batchMean_tail {Y : Ω → EuclideanSpace ℝ ι}
    (hY : MemLp Y 2 μ) (hn : 0 < n) {V τ : ℝ}
    (hV : (∫ x, ‖Y x‖ ^ 2 ∂μ) ≤ V) (hτ : 0 < τ) :
    (batchLaw μ n).real {t | τ ≤ ‖batchMean Y t - ∫ x, Y x ∂μ‖} ≤ V / (n * τ ^ 2) := by
  let Z (t : Fin n → Ω) := batchMean Y t - ∫ x, Y x ∂μ
  have hZ : MemLp Z 2 (batchLaw μ n) := (batchMean_memLp hY).sub (memLp_const _)
  have hsq : Integrable (fun t ↦ ‖Z t‖ ^ 2) (batchLaw μ n) :=
    hZ.integrable_norm_pow (by decide : 2 ≠ 0)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := batchLaw μ n) (ae_of_all _ fun t ↦ sq_nonneg ‖Z t‖) hsq (τ ^ 2)
  have hset : {t | τ ^ 2 ≤ ‖Z t‖ ^ 2} = {t | τ ≤ ‖Z t‖} := by
    ext t
    exact sq_le_sq₀ hτ.le (norm_nonneg _)
  rw [hset] at hmark
  change (batchLaw μ n).real {t | τ ≤ ‖Z t‖} ≤ _
  rw [← div_div]
  apply (le_div_iff₀ (sq_pos_of_pos hτ)).2
  calc
    _ = τ ^ 2 * (batchLaw μ n).real {t | τ ≤ ‖Z t‖} := mul_comm _ _
    _ ≤ _ := hmark
    _ ≤ _ := euclidean_batchMean_mse hY hn
    _ ≤ _ := div_le_div_of_nonneg_right hV (Nat.cast_nonneg n)

/-- The same mean-square estimate for a statistic in any finite-dimensional
real inner product space, including a matrix space in Frobenius geometry. -/
theorem hilbert_batchMean_mse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Ω → E} (hY : MemLp Y 2 μ) (hn : 0 < n) :
    (∫ t, ‖batchMean Y t - ∫ x, Y x ∂μ‖ ^ 2 ∂batchLaw μ n) ≤
      (∫ x, ‖Y x‖ ^ 2 ∂μ) / n := by
  let U := (stdOrthonormalBasis ℝ E).repr
  let F (x : Ω) := U (Y x)
  have hF : MemLp F 2 μ := hY.continuousLinearMap_comp U.toContinuousLinearEquiv.toContinuousLinearMap
  have he : ∫ x, F x ∂μ = U (∫ x, Y x ∂μ) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (hY.integrable one_le_two)
  have hb (t : Fin n → Ω) : batchMean F t = U (batchMean Y t) := by
    simp [F, batchMean]
  have h := euclidean_batchMean_mse hF hn
  simpa only [hb, he, ← map_sub, LinearIsometryEquiv.norm_map, F] using h

/-- Simultaneous control for statistics of different dimensions, evaluated on
the same tape, as for the three sufficient statistics of each component. -/
theorem batchMean_family_tail {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ j, Fintype (ι j)]
    {Y : (j : κ) → Ω → EuclideanSpace ℝ (ι j)} (hY : ∀ j, MemLp (Y j) 2 μ)
    (hn : 0 < n) {V τ : ℝ} (hV : ∀ j, (∫ x, ‖Y j x‖ ^ 2 ∂μ) ≤ V) (hτ : 0 < τ) :
    (batchLaw μ n).real (⋃ j, {t | τ ≤ ‖batchMean (Y j) t - ∫ x, Y j x ∂μ‖}) ≤
      Fintype.card κ * V / (n * τ ^ 2) := by
  calc
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : κ, V / (n * τ ^ 2) := Finset.sum_le_sum fun j _ ↦
      euclidean_batchMean_tail (hY j) hn (hV j) hτ
    _ = _ := by simp [mul_div_assoc]

/-- The fourth moment of one standard Gaussian, obtained from its MGF. -/
theorem gaussian_fourth_moment : (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
  let f (t : ℝ) := Real.exp (t ^ 2 / 2)
  have d1 (t : ℝ) : HasDerivAt f (t * f t) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1
    simp [f, id]
    ring
  have d2 (t : ℝ) : HasDerivAt (fun x ↦ x * f x) ((1 + t ^ 2) * f t) t := by
    convert (hasDerivAt_id t).mul (d1 t) using 1
    simp [id]
    ring
  have d3 (t : ℝ) : HasDerivAt (fun x ↦ (1 + x ^ 2) * f x) ((3*t+t^3)*f t) t := by
    convert (((hasDerivAt_id t).pow 2).const_add 1).mul (d1 t) using 1
    simp [id]
    ring
  have d4 : HasDerivAt (fun x ↦ (3*x+x^3)*f x) 3 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).const_mul 3).add ((hasDerivAt_id (0:ℝ)).pow 3)).mul (d1 0)) using 1
    simp [id, f]
  have hfun : mgf (fun x : ℝ ↦ x) (gaussianReal 0 1) = f := by simp [mgf_fun_id_gaussianReal, f]
  change (∫ x, ((fun y : ℝ ↦ y) ^ 4) x ∂gaussianReal 0 1) = 3
  rw [← iteratedDeriv_mgf_zero (X := fun y : ℝ ↦ y) (μ := gaussianReal 0 1) (by simp) 4, hfun]
  rw [show 4=3+1 by decide, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv f = _ from funext (fun t ↦ (d1 t).deriv)]
  rw [show deriv (fun x ↦ x*f x) = _ from funext (fun t ↦ (d2 t).deriv)]
  rw [show deriv (fun x ↦ (1+x^2)*f x) = _ from funext (fun t ↦ (d3 t).deriv)]
  exact d4.deriv

/-- The actual standard Gaussian product tape has fourth radial moment
$d(d+2)$. The real coordinates are independent, with second moment one and
fourth moment three. -/
theorem gaussian_radial_fourth_moment (d : ℕ) (hd : 0 < d) :
    (∫ t : Fin d → ℝ, (∑ j, t j ^ 2) ^ 2 ∂batchLaw (gaussianReal 0 1) d) =
      (d : ℝ) * (d + 2) := by
  let ν := gaussianReal 0 1
  let Y (x : ℝ) := x ^ 2
  have hfour : ∫ x, (Y x) ^ 2 ∂ν = 3 := by
    simpa only [Y, ν, ← pow_mul] using gaussian_fourth_moment
  have htwo : ∫ x, Y x ∂ν = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [Y, ν] using h
  have hY : MemLp Y 2 ν := by
    apply (memLp_two_iff_integrable_sq (by fun_prop (disch := aesop) : AEStronglyMeasurable Y ν)).2
    have h₄ := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_pow
      (by decide : 4 ≠ 0)
    simpa only [ν, Y, id_eq, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide,
      pow_mul, sq_abs] using h₄
  have hv : variance Y ν = 2 := by
    rw [variance_eq_sub hY]
    change (∫ x, Y x ^ 2 ∂ν) - (∫ x, Y x ∂ν) ^ 2 = 2
    rw [hfour, htwo]
    norm_num
  have hbatch := scalar_batchMean_variance hY hd
  rw [variance_eq_sub (batchMean_memLp hY), scalar_batchMean_expectation hY hd, htwo, hv]
    at hbatch
  have hpoint (t : Fin d → ℝ) : (∑ j, t j ^ 2) ^ 2 = (d : ℝ) ^ 2 * (batchMean Y t) ^ 2 := by
    simp [batchMean, Y, mul_pow, hd.ne']
  simp_rw [hpoint]
  rw [integral_const_mul]
  change (d : ℝ) ^ 2 * (∫ t, batchMean Y t ^ 2 ∂batchLaw ν d) = _
  change (∫ t, batchMean Y t ^ 2 ∂batchLaw ν d) - 1 ^ 2 = 2 / (d : ℝ) at hbatch
  have h := (eq_div_iff (Nat.cast_ne_zero.mpr hd.ne')).mp hbatch
  nlinarith [congrArg (fun r : ℝ ↦ r * d) h]

/-- Transfer an almost-everywhere bound by a quadratic Gaussian envelope
into an L² witness and the public numerical second-moment budget. -/
theorem gaussian_envelope_second_moment {E : Type*} [NormedAddCommGroup E]
    {Y : Ω → E} {r : Ω → ℝ} {L : ℝ} {d : ℕ} (hY : AEStronglyMeasurable Y μ)
    (hr : Integrable (fun x ↦ r x ^ 2) μ)
    (hfour : (∫ x, r x ^ 2 ∂μ) = (d : ℝ) * (d + 2))
    (henv : ∀ᵐ x ∂μ, ‖Y x‖ ≤ L + 4 * r x) :
    MemLp Y 2 μ ∧ (∫ x, ‖Y x‖ ^ 2 ∂μ) ≤ 2 * L ^ 2 + 32 * (d * (d + 2) : ℝ) := by
  have hsq : ∀ᵐ x ∂μ, ‖Y x‖ ^ 2 ≤ 2 * L ^ 2 + 32 * (r x) ^ 2 := by
    filter_upwards [henv] with x hx
    nlinarith only [sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx) |>.mpr hx,
      sq_nonneg (L - 4 * r x)]
  have hbound : Integrable (fun x ↦ 2 * L ^ 2 + 32 * r x ^ 2) μ :=
    (integrable_const _).add (hr.const_mul _)
  have hint : Integrable (fun x ↦ ‖Y x‖ ^ 2) μ := hbound.mono' (hY.norm.pow 2) (by
    filter_upwards [hsq] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Y x‖)] using hx)
  refine ⟨(memLp_two_iff_integrable_sq_norm hY).2 hint, (integral_mono_ae hint hbound hsq).trans_eq ?_⟩
  rw [integral_add (integrable_const _) (hr.const_mul _), integral_const, integral_const_mul, hfour]
  simp

end SeparatedGMM.Empirical
