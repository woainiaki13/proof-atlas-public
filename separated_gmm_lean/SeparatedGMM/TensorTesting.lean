import SeparatedGMM.Holomorphic

/-! # Fresh-pair probabilities for trained tensor features -/

namespace SeparatedGMM.TensorTesting

open MeasureTheory ProbabilityTheory SeparatedGMM.Capture SeparatedGMM.Holomorphic
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section

def shifted {r : ℕ} (u : EuclideanSpace ℂ (Fin r)) (s : ℝ) (z : Fin r → ℂ) :
    EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun i => u i+(s:ℂ)*z i)

private theorem centeredTensor {n r : ℕ} (s : ℝ) (z : Fin r → ℂ) :
    tensorPower n (shifted 0 s z) = (s:ℂ)^n • tensorPower n (WithLp.toLp 2 z) := by
  ext p
  simp [tensorPower, shifted, Finset.prod_mul_distrib]

private theorem projectedNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : Submodule ℂ E} [K.HasOrthogonalProjection] {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ K) (x : E) :
    ‖K.starProjection x‖^2 = ∑ i, ‖inner ℂ (b i : E) x‖^2 := by
  calc
    _ = ‖b.repr (K.orthogonalProjection x)‖^2 := by rw [LinearIsometryEquiv.norm_map]; rfl
    _ = _ := by simp only [EuclideanSpace.norm_sq_eq, b.repr_apply_apply,
      Submodule.inner_orthogonalProjection_eq_of_mem_left]

private theorem centeredScalarMoment {n r : ℕ} (T : TensorSpace r n) (s : ℝ) :
    (∫ z, ‖inner ℂ T (tensorPower n (shifted 0 s z))‖^2 ∂noise r) ≤
      (s^2)^n * ((2:ℝ)^n * n.factorial * ‖T‖^2) := by
  simp only [centeredTensor, inner_smul_right, norm_mul, norm_pow, mul_pow, integral_const_mul]
  have hp : (‖(s:ℂ)‖^n)^2 = (s^2)^n := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← pow_mul, Nat.mul_comm n 2, pow_mul, sq_abs]
  rw [hp]
  exact mul_le_mul_of_nonneg_left (tensorSecondMoment_le T) (by positivity)

/-- Equal-label false-positive probability at one trained grid scale.
    `s` is the real coordinate noise standard deviation after division by that scale. -/
theorem centeredFalsePositive {n r m : ℕ} (K : Submodule ℂ (TensorSpace r n))
    [K.HasOrthogonalProjection] (b : OrthonormalBasis (Fin m) ℂ K) (s : ℝ) :
    (noise r).real {z | (1/4 : ℝ)^n/4 ≤ ‖K.starProjection (tensorPower n (shifted 0 s z))‖^2} ≤
      4*m*n.factorial*(8*s^2)^n := by
  let X (z : Fin r → ℂ) := tensorPower n (shifted 0 s z)
  have hi (i) : Integrable (fun z => ‖inner ℂ (b i : TensorSpace r n) (X z)‖^2) (noise r) :=
    tensorShiftedSqIntegrable _ 0 _
  have hip : Integrable (fun z => ‖K.starProjection (X z)‖^2) (noise r) := by
    simp_rw [projectedNorm b]; exact integrable_finset_sum _ (fun i _ => hi i)
  have hexp : (∫ z, ‖K.starProjection (X z)‖^2 ∂noise r) ≤ m*((s^2)^n*2^n*n.factorial) := by
    simp_rw [projectedNorm b]
    rw [integral_finset_sum _ (fun i _ => hi i)]
    calc
      _ ≤ ∑ _i : Fin m, ((s^2)^n*2^n*n.factorial) := by
        apply Finset.sum_le_sum
        intro i _
        have hb : ‖(b i : TensorSpace r n)‖ = 1 := b.norm_eq_one i
        simpa [mul_assoc, hb, X] using centeredScalarMoment (b i : TensorSpace r n) s
      _ = _ := by simp
  have hm := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun z => sq_nonneg (‖K.starProjection (X z)‖)))
    hip ((1/4 : ℝ)^n/4)).trans hexp
  change (noise r).real {z | (1/4 : ℝ)^n/4 ≤ ‖K.starProjection (X z)‖^2} ≤ _
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < (1/4 : ℝ)^n/4)).mp
  apply hm.trans_eq
  rw [mul_pow, show (8:ℝ)^n = 4^n * 2^n by rw [← mul_pow]; norm_num, one_div_pow]
  field_simp

private theorem scalarReMGF (v : ℂ) (t : ℝ) :
    (∫ z, Real.exp (t*(conj v*z).re) ∂circular) = Real.exp (t^2*‖v‖^2/2) := by
  rw [circular, integral_map_equiv]
  have hfun (p : ℝ × ℝ) : Real.exp (t*(conj v*Complex.measurableEquivRealProd.symm p).re) =
      Real.exp ((t*v.re)*p.1)*Real.exp ((t*v.im)*p.2) := by
    rw [← Real.exp_add, Real.exp_eq_exp, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    change t*(v.re*p.1 - -v.im*p.2) = _; ring
  simp_rw [hfun]
  rw [integral_prod_mul (fun x : ℝ => Real.exp (t*v.re*x)) (fun x : ℝ => Real.exp (t*v.im*x))]
  have h (q : ℝ) := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) q
  simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  rw [h, h, ← Real.exp_add, Real.exp_eq_exp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem vectorReMGF {r : ℕ} (u : EuclideanSpace ℂ (Fin r)) (t : ℝ) :
    (∫ z, Real.exp (t*(inner ℂ u (WithLp.toLp 2 z)).re) ∂noise r) =
      Real.exp (t^2*‖u‖^2/2) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', PiLp.toLp_apply,
    Complex.re_sum, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i z => Real.exp (t*(conj (u i)*z).re))]
  simp_rw [scalarReMGF]
  rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_div]

private theorem shiftedPhase {r : ℕ} (u : EuclideanSpace ℂ (Fin r)) (s : ℝ) (z : Fin r → ℂ) :
    (inner ℂ u (shifted u s z)).re = ‖u‖^2+s*(inner ℂ u (WithLp.toLp 2 z)).re := by
  change (inner ℂ u (u + (s:ℂ) • WithLp.toLp 2 z)).re = _
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  exact congrArg (· + _) (inner_self_eq_norm_sq (𝕜:=ℂ) u)

/-- One-sided tail for the scalar phase used by the matched tensor test. -/
theorem phaseFailure {r : ℕ} (u : EuclideanSpace ℂ (Fin r)) {s : ℝ} (hs : 0 < s) :
    (noise r).real {z | (inner ℂ u (shifted u s z)).re < ‖u‖^2/2} ≤
      Real.exp (-‖u‖^2/(8*s^2)) := by
  let t := -(1/(2*s))
  let b := -‖u‖^2/(2*s)
  let Y (z : Fin r → ℂ) := (inner ℂ u (WithLp.toLp 2 z)).re
  have hmg := vectorReMGF u t
  have hi : Integrable (fun z => Real.exp (t*Y z)) (noise r) :=
    Integrable.of_integral_ne_zero (hmg.trans_ne (Real.exp_pos _).ne')
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun z => (Real.exp_pos (t*Y z)).le)) hi
    (Real.exp (t*b))
  simp only [Real.exp_le_exp] at hmark
  rw [show (∫ z, Real.exp (t*Y z) ∂noise r) = _ from hmg] at hmark
  have hsub : {z | (inner ℂ u (shifted u s z)).re < ‖u‖^2/2} ⊆ {z | t*b ≤ t*Y z} := by
    intro z hz
    change (inner ℂ u (shifted u s z)).re < ‖u‖^2/2 at hz
    rw [shiftedPhase] at hz
    apply mul_le_mul_of_nonpos_left _ (show t ≤ 0 from neg_nonpos.mpr (by positivity))
    apply (le_div_iff₀ (by positivity : 0 < 2*s)).mpr
    dsimp [Y]; linarith
  apply (measureReal_mono hsub).trans
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (t*b))).mp
  apply hmark.trans_eq
  rw [← Real.exp_add, Real.exp_eq_exp]
  dsimp [t,b]; field_simp; ring

private theorem discardedTail {n r : ℕ} (D : TensorSpace r n) (u : EuclideanSpace ℂ (Fin r))
    (s : ℝ) (hu : 1 ≤ ‖u‖) (hcap : ‖D‖^2 ≤ (1/200:ℝ)^n*(‖u‖^2)^n) :
    (noise r).real {z | (1/2:ℝ)^n/2*(‖u‖^n)^2 <
      ‖inner ℂ D (tensorPower n (shifted u s z))‖} ≤
      4*(4/200:ℝ)^n*Real.exp (2*(n:ℝ)^2*s^2/‖u‖^2) := by
  let X (z : Fin r → ℂ) := inner ℂ D (tensorPower n (shifted u s z))
  let U := (‖u‖^2)^n
  let e := Real.exp (2*(n:ℝ)^2*s^2/‖u‖^2)
  let cutoff := (1/2:ℝ)^n/2*U
  have hU : 0 < U := pow_pos (sq_pos_of_pos (zero_lt_one.trans_le hu)) _
  have hcut : 0 < cutoff := by dsimp [cutoff]; positivity
  have hnorm : ‖(s:ℂ)‖^2 = s^2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hmom := tensorShiftedSecondMoment D u (s:ℂ) (norm_pos_iff.mp (zero_lt_one.trans_le hu))
  rw [hnorm] at hmom
  change (∫ z, ‖X z‖^2 ∂noise r) ≤ ‖D‖^2*U*e at hmom
  have hs := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun z => sq_nonneg (‖X z‖)))
    (show Integrable (fun z => ‖X z‖^2) (noise r) from tensorShiftedSqIntegrable D u (s:ℂ))
    (cutoff^2)).trans hmom
  have hc : (‖u‖^n)^2 = U := by dsimp [U]; rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  rw [hc]
  change (noise r).real {z | cutoff < ‖X z‖} ≤ 4*(4/200:ℝ)^n*e
  have hsub : {z | cutoff < ‖X z‖} ⊆ {z | cutoff^2 ≤ ‖X z‖^2} :=
    fun _ hz => pow_le_pow_left₀ hcut.le (le_of_lt hz) 2
  apply (measureReal_mono hsub).trans
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hcut)).mp
  apply hs.trans
  have hpos : 0 ≤ U*e := mul_nonneg hU.le (Real.exp_pos _).le
  calc
    ‖D‖^2*U*e ≤ ((1/200:ℝ)^n*U)*(U*e) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcap hpos
    _ = cutoff^2*(4*(4/200:ℝ)^n*e) := by
      dsimp only [cutoff]
      rw [mul_pow, div_pow ((1/2:ℝ)^n), ← pow_mul, Nat.mul_comm n 2, pow_mul]
      have hk : ((1/2:ℝ)^2)^n*(4/200:ℝ)^n = (1/200:ℝ)^n := by
        rw [← mul_pow]; norm_num
      linear_combination -U^2*e*hk

/-- Fresh matched-pair miss probability. The only training input is its
    actual projection residual. Both noise-event probabilities are derived
    from the Gaussian law, including when the retained space is data-dependent
    and held fixed before the fresh pair is drawn. -/
theorem matchedFalseNegative {n r : ℕ} (K : Submodule ℂ (TensorSpace r n))
    [K.HasOrthogonalProjection] (u : EuclideanSpace ℂ (Fin r)) {s : ℝ} (hs : 0 < s)
    (hu : 1 ≤ ‖u‖)
    (hcap : ‖tensorPower n u - K.starProjection (tensorPower n u)‖^2 ≤
      (1/200:ℝ)^n*(‖u‖^2)^n) :
    (noise r).real {z | ‖K.starProjection (tensorPower n (shifted u s z))‖^2 < (1/4:ℝ)^n/4} ≤
      Real.exp (-‖u‖^2/(8*s^2)) + 4*(4/200:ℝ)^n*Real.exp (2*(n:ℝ)^2*s^2/‖u‖^2) := by
  let D := tensorPower n u - K.starProjection (tensorPower n u)
  let A := {z | (inner ℂ u (shifted u s z)).re < ‖u‖^2/2}
  let B := {z | (1/2:ℝ)^n/2*(‖u‖^n)^2 < ‖inner ℂ D (tensorPower n (shifted u s z))‖}
  have hsub : {z | ‖K.starProjection (tensorPower n (shifted u s z))‖^2 < (1/4:ℝ)^n/4} ⊆ A ∪ B := by
    intro z hz
    by_cases hA : z ∈ A
    · exact Or.inl hA
    right
    by_contra hB
    exact not_lt_of_ge (matchedTensorTest n u (shifted u s z) K hu (le_of_not_gt hA)
      (le_of_not_gt hB)) hz
  exact (measureReal_mono hsub).trans ((measureReal_union_le A B).trans <|
    add_le_add (phaseFailure u hs) (discardedTail D u s hu hcap))

end
end SeparatedGMM.TensorTesting
