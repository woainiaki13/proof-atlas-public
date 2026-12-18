import SeparatedGMM.Capture
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Isometry
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Holomorphic moments of circular complex Gaussian noise -/

namespace SeparatedGMM.Holomorphic

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate Real ENNReal
noncomputable section

/-- Independent standard real and imaginary parts, each of variance one. -/
def circular : Measure ℂ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm

instance : IsProbabilityMeasure circular := by
  unfold circular
  exact Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable

def radialDensity (z : ℂ) : ℝ := (2*Real.pi)⁻¹ * Real.exp (-(1/2 : ℝ)*‖z‖^2)

private theorem density_eq (z : ℂ) :
    gaussianPDFReal 0 1 z.re * gaussianPDFReal 0 1 z.im = radialDensity z := by
  have hnorm : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, radialDensity, hnorm]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
  congr 2; ring

theorem integral_circular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    (∫ z, f z ∂circular) = ∫ z : ℂ, radialDensity z • f z := by
  rw [circular, integral_map_equiv, gaussianReal_of_var_ne_zero _ (by norm_num : (1:NNReal) ≠ 0),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top))]
  simp only [ENNReal.toReal_mul, toReal_gaussianPDF]
  rw [← Measure.volume_eq_prod]
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp']
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    simp only [MeasurableEquiv.symm_apply_apply]
    change (gaussianPDFReal 0 1 z.re * gaussianPDFReal 0 1 z.im) • f z = _
    rw [density_eq])

theorem radialMoment (n : ℕ) :
    (∫ z, ‖z‖^(2*n) ∂circular) = (2 : ℝ)^n * n.factorial := by
  rw [integral_circular]
  simp only [radialDensity, smul_eq_mul]
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2*n : ℕ)) (b := 1/2)
    (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  rw [show (((2*n : ℕ) : ℝ)+2)/2 = (n : ℝ)+1 by push_cast; ring,
    show -(((2*n : ℕ) : ℝ)+2)/2 = -((n : ℝ)+1) by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/2)] at h
  simp only [Real.rpow_natCast, Real.rpow_ofNat,
    ← Nat.cast_succ, Real.rpow_natCast, ← inv_pow, one_div, inv_inv] at h
  have hfun (z : ℂ) : (2*Real.pi)⁻¹*Real.exp (-(1/2:ℝ)*‖z‖^2)*‖z‖^(2*n) =
      (2*Real.pi)⁻¹*(‖z‖^(2*n)*Real.exp (-(1/2:ℝ)*‖z‖^2)) := by ring
  simp_rw [hfun]
  rw [integral_const_mul, one_div (2 : ℝ), h, pow_succ]; field_simp

theorem integral_rotated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Circle) (f : ℂ → E) : (∫ z, f ((c:ℂ)*z) ∂circular) = ∫ z, f z ∂circular := by
  rw [integral_circular, integral_circular]
  have h := (rotation c).measurePreserving.integral_comp
    (rotation c).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z : ℂ => radialDensity z • f z)
  simpa only [rotation_apply, radialDensity, norm_mul, Circle.norm_coe, one_mul] using h

/-- Unequal holomorphic and antiholomorphic degrees are orthogonal. -/
theorem mixedMoment_offDiagonal {h q : ℕ} (hne : h ≠ q) :
    (∫ z, z^h * conj z^q ∂circular) = 0 := by
  let N := h+q+1
  let ζ := Complex.exp (2*Real.pi*Complex.I/N)
  have hn : N ≠ 0 := Nat.succ_ne_zero _
  have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hn
  let c : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr (hz.norm'_eq_one hn)⟩
  have hphase : (c : ℂ)^h * conj (c:ℂ)^q ≠ 1 := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow, ← div_eq_mul_inv]
    intro heq
    exact hne (hz.pow_inj (by dsimp [N]; omega) (by dsimp [N]; omega)
      ((div_eq_one_iff_eq (pow_ne_zero q (Circle.coe_ne_zero c))).mp heq))
  have hrot := integral_rotated c (fun z => z^h*conj z^q)
  have hmul (z : ℂ) : ((c:ℂ)*z)^h * conj ((c:ℂ)*z)^q =
      ((c:ℂ)^h * conj (c:ℂ)^q) * (z^h * conj z^q) := by
    rw [map_mul, mul_pow, mul_pow]; ring
  simp_rw [hmul, integral_const_mul] at hrot
  apply (mul_eq_zero.mp (show ((c:ℂ)^h*conj (c:ℂ)^q-1)*
    (∫ z, z^h * conj z^q ∂circular) = 0 by rw [sub_mul, hrot, one_mul, sub_self])).resolve_left
  exact sub_ne_zero.mpr hphase

/-- The scalar mixed moment has exact diagonal weight `2^h h!`. -/
theorem mixedMoment (h q : ℕ) :
    (∫ z, z^h * conj z^q ∂circular) = if h=q then (2 : ℂ)^h * h.factorial else 0 := by
  split_ifs with heq
  · subst q
    have hpoint (z : ℂ) : z^h * conj z^h = ((‖z‖^(2*h) : ℝ) : ℂ) := by
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
      push_cast; rfl
    simp_rw [hpoint]
    rw [integral_complex_ofReal, radialMoment]; push_cast; rfl
  · exact mixedMoment_offDiagonal heq

theorem mixedIntegrable (h q : ℕ) : Integrable (fun z : ℂ => z^h*conj z^q) circular := by
  have hr : Integrable (fun z : ℂ => ‖z‖^(2*(h+q))) circular :=
    Integrable.of_integral_ne_zero ((radialMoment _).trans_ne (by positivity))
  apply ((integrable_const (1:ℝ)).add hr).mono' (by fun_prop)
  apply ae_of_all
  intro z
  simp only [norm_mul, norm_pow, RCLike.norm_conj, Pi.add_apply, ← pow_add]
  rw [Nat.mul_comm 2, pow_mul]
  nlinarith [sq_nonneg (‖z‖^(h+q)-1/2)]

theorem polynomialIntegrable (p : Polynomial ℂ) : Integrable (fun z => p.eval z) circular := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial, pow_zero, mul_one] using (mixedIntegrable n 0).const_mul a

/-- The mean-value identity for every holomorphic polynomial, under the
    coordinate Gaussian law specified above. -/
theorem polynomialExpectation (p : Polynomial ℂ) : (∫ z, p.eval z ∂circular) = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, integral_add (polynomialIntegrable p) (polynomialIntegrable q),
      hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, integral_const_mul]
    cases n with
    | zero => simp
    | succ n =>
      have h := mixedMoment_offDiagonal (h := n+1) (q := 0) (Nat.succ_ne_zero _)
      simpa [h] using congrArg (a * ·) (by simpa using h : (∫ z, z^(n+1) ∂circular) = 0)

theorem shiftedScalarMoment (u scale : ℂ) (n : ℕ) :
    (∫ z, (u+scale*z)^n ∂circular) = u^n := by
  let p : Polynomial ℂ := (Polynomial.C u + Polynomial.C scale*Polynomial.X)^n
  have hp (z : ℂ) : p.eval z = (u + scale*z)^n := by
    unfold p
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]
  simpa only [hp, mul_zero, add_zero] using polynomialExpectation p

abbrev noise (r : ℕ) : Measure (Fin r → ℂ) := Measure.pi (fun _ => circular)

def monomial {r : ℕ} (a : Fin r → ℕ) (z : Fin r → ℂ) : ℂ := ∏ i, z i ^ a i

/-- Exact multivariate Gaussian orthogonality and diagonal moment. -/
theorem monomialMoment {r : ℕ} (a b : Fin r → ℕ) :
    (∫ z, monomial a z * conj (monomial b z) ∂noise r) =
      if a=b then ∏ i, (2:ℂ)^(a i) * (a i).factorial else 0 := by
  classical
  simp only [monomial, map_prod, map_pow, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i z => z^(a i)*conj z^(b i))]
  simp_rw [mixedMoment]
  split_ifs with hab
  · subst b; simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem monomialMixedIntegrable {r : ℕ} (a b : Fin r → ℕ) :
    Integrable (fun z => monomial a z*conj (monomial b z)) (noise r) := by
  simp only [monomial, map_prod, map_pow, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod_dep (fun i => mixedIntegrable (a i) (b i))

def counts {n r : ℕ} (p : Fin n → Fin r) (i : Fin r) : ℕ := Fintype.card {j // p j = i}

theorem monomialCounts {n r : ℕ} (p : Fin n → Fin r) (z : Fin r → ℂ) :
    monomial (counts p) z = ∏ j, z (p j) := by
  simpa only [monomial, counts, Fintype.card_subtype, Finset.prod_const] using
    Finset.prod_fiberwise' Finset.univ p z

theorem sumCounts {n r : ℕ} (p : Fin n → Fin r) : ∑ i, counts p i = n := by
  simpa only [counts, Fintype.card_subtype, Finset.sum_const, nsmul_one,
    Finset.card_univ, Fintype.card_fin] using Finset.sum_fiberwise' Finset.univ p (fun _ => (1 : ℕ))

/-- Every coordinate of the shifted tensor has the true pure-tensor mean,
    including when the index word uses the same coordinate several times. -/
theorem shiftedTensorCoordinate {n r : ℕ} (p : Fin n → Fin r) (u : Fin r → ℂ) (scale : ℂ) :
    (∫ z, ∏ j, (u (p j) + scale * z (p j)) ∂noise r) = ∏ j, u (p j) := by
  have hw (z : Fin r → ℂ) := monomialCounts p (fun i => u i + scale * z i)
  simp_rw [← hw, ← monomialCounts p u, monomial]
  rw [integral_fintype_prod_eq_prod (fun i z => (u i+scale*z)^(counts p i))]
  simp_rw [shiftedScalarMoment]

private def matchingEquiv {n r : ℕ} {p q : Fin n → Fin r} (e : Equiv.Perm (Fin n))
    (he : p ∘ e = q) :
    {g : Equiv.Perm (Fin n) // p ∘ g = p} ≃ {g : Equiv.Perm (Fin n) // p ∘ g = q} where
  toFun g := ⟨e.trans g, by
    funext x
    exact (congrFun g.prop (e x)).trans (congrFun he x)⟩
  invFun g := ⟨e.symm.trans g, by
    funext x
    exact (congrFun g.prop (e.symm x)).trans (by simpa using (congrFun he (e.symm x)).symm)⟩
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp

private theorem matchingCard {n r : ℕ} (p q : Fin n → Fin r) :
    Fintype.card {g : Equiv.Perm (Fin n) // p ∘ g = q} =
      if counts p = counts q then ∏ i, (counts p i).factorial else 0 := by
  classical
  split_ifs with h
  · let e (i : Fin r) : {j // q j = i} ≃ {j // p j = i} :=
      Fintype.equivOfCardEq (congrFun h.symm i)
    let g := Equiv.ofFiberEquiv e
    have hg : p ∘ g = q := funext (Equiv.ofFiberEquiv_map e)
    exact (Fintype.card_congr (matchingEquiv g hg).symm).trans (DomMulAct.stabilizer_card p)
  · apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun ⟨g,hg⟩ => h (funext (fun i => ?_))⟩
    symm
    exact Fintype.card_congr (Equiv.subtypeEquiv g (fun j => by
      change q j = i ↔ p (g j) = i
      rw [← congrFun hg j]; rfl))

def word {n r : ℕ} (p : Fin n → Fin r) (z : Fin r → ℂ) : ℂ := ∏ j, z (p j)

/-- Wick's identity for two index words. Matching their coordinate
    multiplicities counts exactly the permutations pairing all their slots. -/
theorem wordMoment {n r : ℕ} (p q : Fin n → Fin r) :
    (∫ z, word p z * conj (word q z) ∂noise r) =
      (2:ℂ)^n * (Fintype.card {g : Equiv.Perm (Fin n) // p ∘ g = q} : ℕ) := by
  unfold word
  simp_rw [← monomialCounts]
  rw [monomialMoment, matchingCard]
  split_ifs with h
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sumCounts]; push_cast; rfl
  · simp

private theorem wordMixedIntegrable {n k r : ℕ} (p : Fin n → Fin r) (q : Fin k → Fin r) :
    Integrable (fun z => word p z*conj (word q z)) (noise r) := by
  simpa only [monomialCounts, word] using monomialMixedIntegrable (counts p) (counts q)

def feature {n r : ℕ} (a : (Fin n → Fin r) → ℂ) (z : Fin r → ℂ) : ℂ :=
  ∑ p, a p * word p z

private theorem permCollect {n r : ℕ} (p : Fin n → Fin r) (b : (Fin n → Fin r) → ℂ) :
    (∑ q, (Fintype.card {g : Equiv.Perm (Fin n) // p ∘ g = q} : ℕ) * b q) =
      ∑ g : Equiv.Perm (Fin n), b (p ∘ g) := by
  simpa only [Fintype.card_subtype, Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_fiberwise' Finset.univ (fun g : Equiv.Perm (Fin n) => p ∘ g) b

/-- Exact covariance of a tensor test as a sum over all symmetrizing permutations. -/
theorem featureMoment {n r : ℕ} (a : (Fin n → Fin r) → ℂ) :
    ((∫ z, ‖feature a z‖^2 ∂noise r : ℝ) : ℂ) =
      (2:ℂ)^n * ∑ g : Equiv.Perm (Fin n), ∑ p, a p * conj (a (p ∘ g)) := by
  classical
  let f (p q : Fin n → Fin r) (z : Fin r → ℂ) :=
    (a p*conj (a q)) * (word p z*conj (word q z))
  have hf (p q) : Integrable (f p q) (noise r) := (wordMixedIntegrable p q).const_mul _
  have hfun (z : Fin r → ℂ) : ((‖feature a z‖^2 : ℝ) : ℂ) = ∑ p, ∑ q, f p q z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [feature, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, f]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [← integral_complex_ofReal]
  simp_rw [hfun]
  rw [integral_finset_sum _ (fun p _ => integrable_finset_sum _ (fun q _ => hf p q))]
  simp_rw [integral_finset_sum _ (fun q _ => hf _ q), f, integral_const_mul, wordMoment]
  have hs : (∑ g : Equiv.Perm (Fin n), ∑ p, a p * conj (a (p ∘ g))) =
      ∑ p, ∑ g : Equiv.Perm (Fin n), a p * conj (a (p ∘ g)) := Finset.sum_comm
  rw [hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← permCollect p (fun q => a p * conj (a q)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem permEnergy {n r : ℕ} (a : (Fin n → Fin r) → ℂ) (g : Equiv.Perm (Fin n)) :
    ‖∑ p, a p * conj (a (p ∘ g))‖ ≤ ∑ p, ‖a p‖^2 := by
  let e : (Fin n → Fin r) ≃ (Fin n → Fin r) := Equiv.arrowCongr g.symm (Equiv.refl _)
  have he (p : Fin n → Fin r) : e p = p ∘ g := rfl
  have heq : (∑ p, ‖a (p ∘ g)‖^2) = ∑ p, ‖a p‖^2 := by
    simpa only [he] using e.sum_comp (fun p => ‖a p‖^2)
  have hs : (∑ p, ‖a p‖*‖a (p ∘ g)‖) ≤ ∑ p, (‖a p‖^2 + ‖a (p ∘ g)‖^2)/2 :=
    Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (‖a p‖-‖a (p ∘ g)‖)]
  calc
    _ ≤ ∑ p, ‖a p * conj (a (p ∘ g))‖ := norm_sum_le _ _
    _ ≤ ∑ p, (‖a p‖^2 + ‖a (p ∘ g)‖^2)/2 := by simpa only [norm_mul, RCLike.norm_conj] using hs
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, heq]; ring

/-- The dimension-free upper bound `2^n n!` for every coefficient tensor. -/
theorem featureSecondMoment_le {n r : ℕ} (a : (Fin n → Fin r) → ℂ) :
    (∫ z, ‖feature a z‖^2 ∂noise r) ≤ (2:ℝ)^n*n.factorial*∑ p, ‖a p‖^2 := by
  have h := congrArg norm (featureMoment a)
  have hi : 0 ≤ ∫ z, ‖feature a z‖^2 ∂noise r := integral_nonneg (fun _ => sq_nonneg _)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi, norm_mul, norm_pow,
    Complex.norm_ofNat] at h
  rw [h, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ g : Equiv.Perm (Fin n), ‖∑ p, a p*conj (a (p ∘ g))‖ := norm_sum_le _ _
    _ ≤ ∑ _g : Equiv.Perm (Fin n), ∑ p, ‖a p‖^2 := Finset.sum_le_sum (fun g _ => permEnergy a g)
    _ = _ := by simp [Fintype.card_perm]

/-- In the coordinates used by the capture test, every `T` obeys the
    centered circular estimate, without any symmetry assumption. -/
theorem tensorSecondMoment_le {n r : ℕ} (T : Capture.TensorSpace r n) :
    (∫ z, ‖inner ℂ T (Capture.tensorPower n (WithLp.toLp 2 z))‖^2 ∂noise r) ≤
      (2:ℝ)^n*n.factorial*‖T‖^2 := by
  have h := featureSecondMoment_le (fun p => conj (T p))
  simpa only [feature, PiLp.inner_apply, Capture.tensorPower, RCLike.inner_apply',
    PiLp.toLp_apply, RCLike.norm_conj, word, EuclideanSpace.norm_sq_eq] using h

private theorem featureProduct {n k r : ℕ} (a : (Fin n → Fin r) → ℂ)
    (b : (Fin k → Fin r) → ℂ) (z : Fin r → ℂ) :
    feature a z*conj (feature b z) =
      ∑ p, ∑ q, (a p*conj (b q))*(word p z*conj (word q z)) := by
  simp only [feature, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem featureProductIntegrable {n k r : ℕ} (a : (Fin n → Fin r) → ℂ)
    (b : (Fin k → Fin r) → ℂ) :
    Integrable (fun z => feature a z*conj (feature b z)) (noise r) := by
  simp_rw [featureProduct]
  apply integrable_finset_sum
  intro p _
  exact integrable_finset_sum _ (fun q _ => (wordMixedIntegrable p q).const_mul _)

theorem featureOrthogonal {n k r : ℕ} (hne : n ≠ k) (a : (Fin n → Fin r) → ℂ)
    (b : (Fin k → Fin r) → ℂ) :
    (∫ z, feature a z*conj (feature b z) ∂noise r) = 0 := by
  have hz (p : Fin n → Fin r) (q : Fin k → Fin r) :
      (∫ z, word p z*conj (word q z) ∂noise r) = 0 := by
    have h : counts p ≠ counts q := fun eq => hne (by rw [← sumCounts p, eq, sumCounts q])
    simpa only [monomialCounts, word, if_neg h] using monomialMoment (counts p) (counts q)
  let f (p : Fin n → Fin r) (q : Fin k → Fin r) (z : Fin r → ℂ) :=
    (a p*conj (b q))*(word p z*conj (word q z))
  have hf (p q) : Integrable (f p q) (noise r) := (wordMixedIntegrable p q).const_mul _
  simp_rw [featureProduct]
  change (∫ z, ∑ p, ∑ q, f p q z ∂_) = 0
  rw [integral_finset_sum _ (fun p _ => integrable_finset_sum _ (fun q _ => hf p q))]
  simp_rw [integral_finset_sum _ (fun q _ => hf _ q), f, integral_const_mul, hz]
  simp

/-- A cut of the tensor slots into noise slots and fixed mean slots. -/
private def splitSlots {n r : ℕ} (s : Finset (Fin n)) :
    (Fin n → Fin r) ≃ ((Fin s.card → Fin r) × ({j : Fin n // j ∉ s} → Fin r)) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Fin r)).trans
    (Equiv.prodCongr (Equiv.arrowCongr s.equivFin (Equiv.refl _)) (Equiv.refl _))

private def fixedWord {n r : ℕ} (s : Finset (Fin n)) (b : {j : Fin n // j ∉ s} → Fin r)
    (u : Fin r → ℂ) : ℂ := ∏ j, u (b j)

private theorem splitProducts {n r : ℕ} (s : Finset (Fin n)) (p : Fin n → Fin r)
    (z u : Fin r → ℂ) :
    (∏ j ∈ s, z (p j)) * (∏ j ∈ sᶜ, u (p j)) =
      word ((splitSlots s p).1) z * fixedWord s ((splitSlots s p).2) u := by
  congr 1
  · rw [← Finset.prod_attach]
    exact (s.equivFin.symm.prod_comp (fun j : s => z (p j))).symm
  · rw [← Finset.prod_attach]
    let e : {j : Fin n // j ∈ sᶜ} ≃ {j : Fin n // j ∉ s} :=
      Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)
    exact e.prod_comp (fun j => u (p j))

/-- Contract all slots outside `s` against the mean vector. -/
private def contracted {n r : ℕ} (s : Finset (Fin n)) (a : (Fin n → Fin r) → ℂ)
    (u : Fin r → ℂ) (g : Fin s.card → Fin r) :=
  ∑ b, a ((splitSlots s).symm (g,b))*fixedWord s b u

private theorem contractedFeature {n r : ℕ} (s : Finset (Fin n)) (a : (Fin n → Fin r) → ℂ)
    (u z : Fin r → ℂ) : feature (contracted s a u) z =
      ∑ p, a p*((∏ j ∈ s, z (p j))*(∏ j ∈ sᶜ, u (p j))) := by
  simp_rw [splitProducts]
  let e := splitSlots (r := r) s
  let f (p : Fin n → Fin r) := a p*(word (e p).1 z * fixedWord s (e p).2 u)
  change _ = ∑ p, f p
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type]
  unfold feature contracted
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp only [f, Equiv.apply_symm_apply, e]
  ring

private theorem fixedWordEnergy {n r : ℕ} (s : Finset (Fin n)) (u : Fin r → ℂ) :
    (∑ b, ‖fixedWord s b u‖^2) = (∑ i, ‖u i‖^2)^(n - s.card) := by
  simp only [fixedWord, norm_prod, ← Finset.prod_pow]
  have h := (Fintype.prod_sum (fun (_ : {j : Fin n // j ∉ s}) (i : Fin r) => ‖u i‖^2)).symm
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe] using h

set_option maxHeartbeats 1200000 in
private theorem contractionEnergy {n r : ℕ} (s : Finset (Fin n)) (a : (Fin n → Fin r) → ℂ)
    (u : Fin r → ℂ) : (∑ g, ‖contracted s a u g‖^2) ≤
      (∑ p, ‖a p‖^2)*(∑ i, ‖u i‖^2)^(n-s.card) := by
  let e := splitSlots (r := r) s
  have hb (g) : ‖contracted s a u g‖^2 ≤
      (∑ b, ‖a (e.symm (g,b))‖^2)*(∑ i, ‖u i‖^2)^(n-s.card) := by
    rw [← fixedWordEnergy s u]
    unfold contracted
    calc
      _ ≤ (∑ b, ‖a ((splitSlots s).symm (g,b))*fixedWord s b u‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ b, ‖a (e.symm (g,b))‖*‖fixedWord s b u‖)^2 := by simp only [e, norm_mul]
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsum : (∑ g, ∑ b, ‖a (e.symm (g,b))‖^2) = ∑ p, ‖a p‖^2 := by
    let f (p : Fin n → Fin r) := ‖a p‖^2
    exact (Fintype.sum_prod_type (fun x => f (e.symm x))).symm.trans (e.symm.sum_comp f)
  rw [← hsum, Finset.sum_mul]
  exact Finset.sum_le_sum (fun g _ => hb g)

private def cut {n r : ℕ} (s : Finset (Fin n)) (a : (Fin n → Fin r) → ℂ)
    (u : Fin r → ℂ) (scale : ℂ) (z : Fin r → ℂ) :=
  scale^s.card * feature (contracted s a u) z

private theorem cutExpansion {n r : ℕ} (a : (Fin n → Fin r) → ℂ) (u : Fin r → ℂ)
    (scale : ℂ) (z : Fin r → ℂ) :
    feature a (fun j => u j + scale*z j) = ∑ s : Finset (Fin n), cut s a u scale z := by
  classical
  unfold feature word
  simp_rw [add_comm (u _) (scale * _), Fintype.prod_add, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  unfold cut
  rw [contractedFeature, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem cutProductIntegrable {n r : ℕ} (s t : Finset (Fin n))
    (a : (Fin n → Fin r) → ℂ) (u : Fin r → ℂ) (scale : ℂ) :
    Integrable (fun z => cut s a u scale z*conj (cut t a u scale z)) (noise r) := by
  have hi := (featureProductIntegrable (contracted s a u) (contracted t a u)).const_mul
    (scale^s.card*conj (scale^t.card))
  convert hi using 1
  ext z
  simp only [cut, map_mul]
  ring

private theorem cutSqIntegrable {n r : ℕ} (s : Finset (Fin n))
    (a : (Fin n → Fin r) → ℂ) (u : Fin r → ℂ) (scale : ℂ) :
    Integrable (fun z => ‖cut s a u scale z‖^2) (noise r) := by
  have h := (cutProductIntegrable s s a u scale).re
  simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using h

def degreeBound (n k : ℕ) (A U L : ℝ) :=
  A * U^(n-k) * L^k * 2^k * k.factorial

private theorem cutEnergy {n r : ℕ} (s : Finset (Fin n)) (a : (Fin n → Fin r) → ℂ)
    (u : Fin r → ℂ) (scale : ℂ) :
    (∫ z, ‖cut s a u scale z‖^2 ∂noise r) ≤
      degreeBound n s.card (∑ p, ‖a p‖^2) (∑ i, ‖u i‖^2) (‖scale‖^2) := by
  simp only [cut, norm_mul, norm_pow, mul_pow, integral_const_mul]
  have h₁ := featureSecondMoment_le (contracted s a u)
  have h₂ := mul_le_mul_of_nonneg_left (contractionEnergy s a u)
    (by positivity : 0 ≤ (2:ℝ)^s.card * s.card.factorial)
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (sq_nonneg (‖scale‖^s.card))
  apply h₃.trans_eq
  unfold degreeBound
  rw [← pow_mul, Nat.mul_comm s.card 2, pow_mul]; ring

private theorem cutCross {n r : ℕ} (s t : Finset (Fin n)) (a : (Fin n → Fin r) → ℂ)
    (u : Fin r → ℂ) (scale : ℂ) :
    ‖∫ z, cut s a u scale z*conj (cut t a u scale z) ∂noise r‖ ≤
      if s.card=t.card then degreeBound n s.card (∑ p, ‖a p‖^2) (∑ i, ‖u i‖^2) (‖scale‖^2)
      else 0 := by
  split_ifs with h
  · have hs := cutSqIntegrable s a u scale
    have ht := cutSqIntegrable t a u scale
    have hm := integral_mono (cutProductIntegrable s t a u scale).norm ((hs.add ht).div_const 2)
      (fun z => show ‖cut s a u scale z * conj (cut t a u scale z)‖ ≤
          (‖cut s a u scale z‖^2 + ‖cut t a u scale z‖^2)/2 by
        rw [norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖cut s a u scale z‖-‖cut t a u scale z‖)])
    apply (norm_integral_le_integral_norm _).trans
    have h₁ := cutEnergy s a u scale
    have h₂ := cutEnergy t a u scale
    rw [← h] at h₂
    simp only [Pi.add_apply, integral_div, integral_add hs ht] at hm
    linarith
  · have hrewrite (z) : cut s a u scale z*conj (cut t a u scale z) =
        (scale^s.card*conj (scale^t.card))*
        (feature (contracted s a u) z * conj (feature (contracted t a u) z)) := by
      simp only [cut, map_mul]; ring
    simp only [hrewrite, integral_const_mul, featureOrthogonal h, mul_zero, norm_zero, le_refl]

private theorem sumCardGroups {n : ℕ} (F : ℕ → ℝ) :
    (∑ s : Finset (Fin n), ∑ t : Finset (Fin n), if s.card=t.card then F s.card else 0) =
    ∑ h ∈ Finset.range (n+1), (n.choose h : ℝ)^2 * F h := by
  classical
  have hsum (f : ℕ → ℝ) :
      (∑ s : Finset (Fin n), f s.card) = ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*f k := by
    have hs := Finset.sum_powerset (Finset.univ : Finset (Fin n)) (fun s => f s.card)
    simpa only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, Finset.sum_powersetCard,
      nsmul_eq_mul] using hs
  have hin (s : Finset (Fin n)) : s.card ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  have hrow (s : Finset (Fin n)) :
      (∑ t : Finset (Fin n), if s.card=t.card then F s.card else 0) = n.choose s.card * F s.card := by
    rw [hsum (fun k => if s.card = k then F s.card else 0)]
    simp [mul_ite, hin]
  simp_rw [hrow]
  rw [hsum (fun k => n.choose k * F k)]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Shifted tensor second-moment bound before majorizing the finite series.
    Here `a` is the coefficient tensor in coordinates. -/
theorem shiftedMomentSeries {n r : ℕ} (a : (Fin n → Fin r) → ℂ) (u : Fin r → ℂ) (scale : ℂ) :
    (∫ z, ‖feature a (fun i => u i+scale*z i)‖^2 ∂noise r) ≤
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)^2 *
        degreeBound n k (∑ p, ‖a p‖^2) (∑ i, ‖u i‖^2) (‖scale‖^2) := by
  classical
  let f (s : Finset (Fin n)) := cut s a u scale
  have hf (s t) : Integrable (fun z => f s z*conj (f t z)) (noise r) := cutProductIntegrable s t a u scale
  have hfun (z) : ((‖feature a (fun i => u i + scale*z i)‖^2 : ℝ) : ℂ) =
      ∑ s, ∑ t, f s z*conj (f t z) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, cutExpansion, map_sum,
      Finset.sum_mul]
    simp only [Finset.mul_sum, f]
  have h := congrArg norm (show ((∫ z, ‖feature a (fun i => u i+scale*z i)‖^2 ∂noise r : ℝ) : ℂ) =
      ∑ s, ∑ t, ∫ z, f s z*conj (f t z) ∂noise r by
    rw [← integral_complex_ofReal]
    simp_rw [hfun, integral_finset_sum _ (fun s _ => integrable_finset_sum _ (fun t _ => hf s t)),
      integral_finset_sum _ (fun t _ => hf _ t)])
  have hnon : 0 ≤ ∫ z, ‖feature a (fun i => u i+scale*z i)‖^2 ∂noise r := integral_nonneg fun _ => sq_nonneg _
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon] at h
  rw [h, ← sumCardGroups]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro s _
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _ => cutCross s t a u scale))

private theorem seriesExponential (n : ℕ) {A U L : ℝ} (hA : 0 ≤ A) (hU : 0 < U) (hL : 0 ≤ L) :
    (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)^2*degreeBound n k A U L) ≤
      A*U^n*Real.exp (2*n^2*L/U) := by
  have hterm (k : ℕ) (hk : k ≤ n) :
      (n.choose k : ℝ)^2*degreeBound n k A U L ≤
        (A*U^n)*((2*n^2*L/U)^k/k.factorial) := by
    have hc : (k.factorial : ℝ)*(n.choose k : ℝ) ≤ (n : ℝ)^k := by
      exact_mod_cast ((Nat.descFactorial_eq_factorial_mul_choose n k) ▸ n.descFactorial_le_pow k)
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hc' : (n.choose k : ℝ)^2*k.factorial ≤ ((n : ℝ)^k)^2/k.factorial := by
      apply (le_div_iff₀ hfac).mpr
      nlinarith only [pow_le_pow_left₀ (by positivity) hc 2]
    have hUfactor : U^n = U^(n-k)*U^k := by rw [← pow_add, Nat.sub_add_cancel hk]
    have hpow : ((n:ℝ)^2)^k = ((n:ℝ)^k)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
    unfold degreeBound
    calc
      _ = ((n.choose k : ℝ)^2*k.factorial)*(A*U^(n-k)*L^k*2^k) := by ring
      _ ≤ (((n:ℝ)^k)^2/k.factorial)*(A*U^(n-k)*L^k*2^k) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by
        rw [hUfactor, div_pow, mul_pow, mul_pow, hpow]
        field_simp
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), (A*U^n)*((2*n^2*L/U)^k/k.factorial) :=
      Finset.sum_le_sum (fun k hk => hterm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)

/-- Noncentral circular moment estimate for every actual tensor test.
    The signal vector is nonzero, as it is at every matched scale. -/
theorem tensorShiftedSecondMoment {n r : ℕ} (T : Capture.TensorSpace r n)
    (u : EuclideanSpace ℂ (Fin r)) (scale : ℂ) (hu : u ≠ 0) :
    (∫ z, ‖inner ℂ T (Capture.tensorPower n (WithLp.toLp 2 (fun i => u i + scale*z i)))‖^2
        ∂noise r) ≤ ‖T‖^2*(‖u‖^2)^n * Real.exp (2*(n:ℝ)^2*‖scale‖^2/‖u‖^2) := by
  have hU : 0 < ∑ i, ‖u i‖^2 := by
    rw [← EuclideanSpace.norm_sq_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have h := (shiftedMomentSeries (fun p => conj (T p)) (fun i => u i) scale).trans
    (seriesExponential n (Finset.sum_nonneg fun _ _ => sq_nonneg _) hU (sq_nonneg _))
  simpa only [feature, PiLp.inner_apply, Capture.tensorPower, RCLike.inner_apply', PiLp.toLp_apply,
    RCLike.norm_conj, word, EuclideanSpace.norm_sq_eq] using h

/-- All shifted quadratic observations used by Markov's inequality are integrable. -/
theorem tensorShiftedSqIntegrable {n r : ℕ} (T : Capture.TensorSpace r n)
    (u : EuclideanSpace ℂ (Fin r)) (scale : ℂ) :
    Integrable (fun z => ‖inner ℂ T
      (Capture.tensorPower n (WithLp.toLp 2 (fun i => u i+scale*z i)))‖^2) (noise r) := by
  let a (p : Fin n → Fin r) := conj (T p)
  let f (s : Finset (Fin n)) := cut s a u scale
  have h : Integrable (fun z => ∑ s, ∑ t, f s z * conj (f t z)) (noise r) :=
    integrable_finset_sum _ fun s _ => integrable_finset_sum _ (fun t _ => cutProductIntegrable s t _ _ _)
  have hfun (z) : ((‖feature a (fun i => u i+scale*z i)‖^2 : ℝ) : ℂ) = ∑ s, ∑ t, f s z*conj (f t z) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, cutExpansion, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, f]
  simp_rw [← hfun] at h
  simpa only [Complex.ofReal_re, feature, a, PiLp.inner_apply, Capture.tensorPower,
    RCLike.inner_apply', PiLp.toLp_apply, word] using h.re

end
end SeparatedGMM.Holomorphic
