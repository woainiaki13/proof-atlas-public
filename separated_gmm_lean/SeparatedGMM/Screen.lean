import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian screening tails

Laplace transforms under the actual product of standard Gaussian measures.
The lower-tail bound is uniform over the center of the screening ball.
-/

namespace SeparatedGMM.Screen

open MeasureTheory ProbabilityTheory
open scoped BigOperators Real

noncomputable abbrev gaussianPanel (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

def sqDistance {m : ℕ} (a x : Fin m → ℝ) : ℝ := ∑ i, (x i - a i) ^ 2

theorem sqDistance_nonneg {m : ℕ} (a x : Fin m → ℝ) : 0 ≤ sqDistance a x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Completing the square gives the noncentral chi-square transform for one
    standard normal coordinate, valid also at positive tilts below one half. -/
theorem scalarLaplace (a t : ℝ) (ht : 0 < 1 - 2 * t) :
    (∫ x : ℝ, Real.exp (t * (x - a) ^ 2) ∂gaussianReal 0 1) =
      Real.exp (t * a ^ 2 / (1 - 2 * t)) / Real.sqrt (1 - 2 * t) := by
  let D := 1 - 2 * t
  have hD : 0 < D := ht
  let b := -(2 * t * a) / D
  have hsq (x : ℝ) :
      -x ^ 2 / 2 + t * (x - a) ^ 2 = t * a ^ 2 / D + (-(D/2) * (x-b)^2) := by
    dsimp [b, D]
    field_simp [ht.ne']
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hfun (x : ℝ) :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (t * (x-a)^2) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (t * a ^ 2 / D)) *
          Real.exp (-(D/2) * (x-b)^2) := by
    rw [mul_assoc, ← Real.exp_add, hsq, Real.exp_add, mul_assoc]
  simp_rw [hfun]
  rw [integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-(D/2) * y ^ 2)) b,
    integral_gaussian]
  have hfrac : Real.pi / (D / 2) = (2 * Real.pi) / D := by field_simp
  rw [hfrac, Real.sqrt_div (by positivity)]
  change _ = Real.exp (t * a ^ 2 / D) / Real.sqrt D
  field_simp

/-- Exact product transform of the squared distance from an arbitrary center. -/
theorem panelLaplace {m : ℕ} (a : Fin m → ℝ) (t : ℝ) (ht : 0 < 1 - 2 * t) :
    (∫ x, Real.exp (t * sqDistance a x) ∂gaussianPanel m) =
      Real.exp ((t / (1 - 2*t)) * (∑ i, a i ^ 2) - (m : ℝ)/2 * Real.log (1 - 2*t)) := by
  simp only [sqDistance, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (t * (x - a i) ^ 2))]
  simp_rw [scalarLaplace _ _ ht]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum, Real.exp_sub, ← Finset.mul_sum]
  congr 1
  · congr 1
    simp only [Finset.mul_sum, div_mul_eq_mul_div]
  · have hpos := Real.sqrt_pos.mpr ht
    rw [show (m : ℝ)/2 * Real.log (1 - 2*t) = m * Real.log (Real.sqrt (1 - 2*t)) by
      rw [Real.log_sqrt ht.le]; ring, Real.exp_nat_mul, Real.exp_log hpos]

/-- Chernoff bound with a signed tilt. A negative tilt selects a lower tail. -/
theorem panelChernoff {m : ℕ} (a : Fin m → ℝ) (t b : ℝ) (ht : 0 < 1 - 2*t) :
    (gaussianPanel m).real {x | t*b ≤ t * sqDistance a x} ≤ Real.exp
      ((t / (1 - 2*t)) * (∑ i, a i ^ 2) - (m : ℝ)/2 * Real.log (1 - 2*t) - t*b) := by
  have hm := panelLaplace a t ht
  have hi : Integrable (fun x => Real.exp (t * sqDistance a x)) (gaussianPanel m) :=
    Integrable.of_integral_ne_zero (hm.trans_ne (Real.exp_pos _).ne')
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => (Real.exp_pos (t * sqDistance a x)).le)) hi (Real.exp (t*b))
  simp only [Real.exp_le_exp] at hmark
  rw [hm] at hmark
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hmark

/-- A two-sided quadratic bound on the central log transform near zero. -/
private theorem logBound {t : ℝ} (ht : t ≤ 1/4) :
    -2*t - 8*t^2 ≤ Real.log (1 - 2*t) := by
  have hD : 0 < 1 - 2*t := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hD)
  rw [show 1 - (1 - 2*t)⁻¹ = -2*t - 4*t^2/(1 - 2*t) by field_simp [hD.ne']; ring]
  have h : 4*t^2/(1 - 2*t) ≤ 8*t^2 := by
    apply (div_le_iff₀ hD).mpr
    have := mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 4*t by linarith)
    nlinarith
  linarith

/-- Upper central chi-square tail with a fixed numerical exponent. -/
theorem centralUpperTail (m : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    (gaussianPanel m).real {x | (m : ℝ) * (1 + ε) ≤ sqDistance 0 x} ≤
      Real.exp (-(m : ℝ) * ε^2 / 16) := by
  let t := ε/8
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : t ≤ 1/4 := by dsimp [t]; linarith
  have h := panelChernoff (0 : Fin m → ℝ) t ((m : ℝ) * (1 + ε)) (by linarith)
  simp only [mul_le_mul_iff_right₀ ht, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, mul_zero, zero_sub] at h
  apply h.trans (Real.exp_le_exp.mpr ?_)
  have hlog := mul_le_mul_of_nonneg_left (logBound hsmall) (by positivity : 0 ≤ (m : ℝ)/2)
  dsimp [t] at *
  linarith only [hlog]

/-- A lower chi-square tail, uniformly over shifts. This gives false
    acceptance by a screening ball whose radius is below the nominal radius. -/
theorem shiftedLowerTail {m : ℕ} (a : Fin m → ℝ) {ε : ℝ} (he : 0 < ε) :
    (gaussianPanel m).real {x | sqDistance a x ≤ (m : ℝ) * (1 - ε)} ≤
      Real.exp (-(m : ℝ) * ε^2 / 16) := by
  let t := -ε/8
  have ht : t < 0 := by dsimp [t]; linarith
  have hsmall : t ≤ 1/4 := by linarith
  have hD : 0 < 1 - 2*t := by linarith
  have h := panelChernoff a t ((m : ℝ)*(1 - ε)) hD
  simp only [mul_le_mul_left_of_neg ht] at h
  apply h.trans (Real.exp_le_exp.mpr ?_)
  have hlog := mul_le_mul_of_nonneg_left (logBound hsmall) (by positivity : 0 ≤ (m : ℝ)/2)
  have hshift := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ht.le hD.le)
    (Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => sq_nonneg (a i))
  dsimp [t] at *
  linarith only [hlog, hshift]

noncomputable abbrev spherical {m : ℕ} (μ : Fin m → ℝ) (σ : NNReal) :
    Measure (Fin m → ℝ) := Measure.pi (fun i => gaussianReal (μ i) (σ ^ 2))

/-- Coordinatewise affine maps give exactly the spherical component law. -/
theorem affinePreserving {m : ℕ} (μ : Fin m → ℝ) (σ : NNReal) :
    MeasurePreserving (fun (x : Fin m → ℝ) i => μ i + σ * x i)
      (gaussianPanel m) (spherical μ σ) := by
  apply measurePreserving_pi (fun _ => gaussianReal 0 1) (fun i => gaussianReal (μ i) (σ^2))
    (f := fun i x => μ i + (σ : ℝ)*x)
  intro i
  refine ⟨by fun_prop, ?_⟩
  change (gaussianReal 0 1).map ((μ i + ·) ∘ ((σ : ℝ) * ·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp
  rfl

private theorem sqDistance_affine {m : ℕ} (μ c x : Fin m → ℝ) {σ : NNReal} (hσ : 0 < σ) :
    sqDistance c (fun i => μ i + σ*x i) =
      (σ : ℝ)^2 * sqDistance (fun i => (c i - μ i)/σ) x := by
  have hn : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  simp only [sqDistance, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hn]
  ring

/-- A ball of radius at most `σ √m (1 − ε)` has exponentially small
    measure, for every ball center and every spherical Gaussian mean. -/
theorem sphericalSmallBall {m : ℕ} (μ c : Fin m → ℝ) {σ : NNReal} (hσ : 0 < σ)
    {ε b : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hb : b ≤ (σ : ℝ) * Real.sqrt m * (1 - ε)) :
    (spherical μ σ).real {x | Real.sqrt (sqDistance c x) ≤ b} ≤
      Real.exp (-(m : ℝ)*ε^2/16) := by
  have hs : 0 < (σ : ℝ)^2 := sq_pos_of_pos (by exact_mod_cast hσ)
  have hp := affinePreserving μ σ
  rw [← hp.map_eq, map_measureReal_apply hp.measurable
    (measurableSet_le (by unfold sqDistance; fun_prop) measurable_const)]
  apply (measureReal_mono ?_).trans (shiftedLowerTail (fun i => (c i - μ i)/σ) he)
  intro x hx
  change Real.sqrt (sqDistance c (fun i => μ i + σ*x i)) ≤ b at hx
  change sqDistance _ x ≤ _
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hx.trans hb) 2
  rw [Real.sq_sqrt (sqDistance_nonneg c _), sqDistance_affine μ c x hσ,
    mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_assoc] at hsq
  have hmul := (mul_le_mul_iff_right₀ hs).mp hsq
  apply hmul.trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m))
  nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]

/-- A ball about the true mean of radius at least `σ √m (1 + ε)` leaves
    exponentially small mass outside it. -/
theorem sphericalUpperTail {m : ℕ} (μ : Fin m → ℝ) {σ : NNReal} (hσ : 0 < σ)
    {ε b : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hb : (σ : ℝ) * Real.sqrt m * (1 + ε) ≤ b) :
    (spherical μ σ).real {x | b ≤ Real.sqrt (sqDistance μ x)} ≤
      Real.exp (-(m : ℝ)*ε^2/16) := by
  have hs : 0 < (σ : ℝ)^2 := sq_pos_of_pos (by exact_mod_cast hσ)
  have hp := affinePreserving μ σ
  rw [← hp.map_eq, map_measureReal_apply hp.measurable
    (measurableSet_le measurable_const (by unfold sqDistance; fun_prop))]
  apply (measureReal_mono ?_).trans (centralUpperTail m he he')
  intro x hx
  change b ≤ Real.sqrt (sqDistance μ (fun i => μ i + σ*x i)) at hx
  change _ ≤ sqDistance 0 x
  have hsq := pow_le_pow_left₀ (by positivity) (hb.trans hx) 2
  rw [Real.sq_sqrt (sqDistance_nonneg μ _), sqDistance_affine μ μ x hσ,
    mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_assoc] at hsq
  simp only [sub_self, zero_div] at hsq
  apply le_trans _ ((mul_le_mul_iff_right₀ hs).mp hsq)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  nlinarith [sq_nonneg ε]

/-- Distance on coordinate tuples with the Euclidean, rather than the default
    product, norm. -/
noncomputable def radius {m : ℕ} (a x : Fin m → ℝ) : ℝ := Real.sqrt (sqDistance a x)

private theorem radius_eq_dist {m : ℕ} (a x : Fin m → ℝ) : radius a x =
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 a) := by
  rw [EuclideanSpace.dist_eq]
  simp [radius, sqDistance, Real.dist_eq]

theorem radius_triangle {m : ℕ} (c μ x : Fin m → ℝ) :
    radius c x ≤ radius μ x + radius c μ := by
  simp_rw [radius_eq_dist]
  exact dist_triangle _ _ _

def deletionSet {m h : ℕ} (c : Fin h → Fin m → ℝ) (b : Fin h → ℝ) :
    Set (Fin m → ℝ) := ⋃ i, {x | radius (c i) x ≤ b i}

theorem measurableSet_deletionSet {m h : ℕ} (c : Fin h → Fin m → ℝ) (b : Fin h → ℝ) :
    MeasurableSet (deletionSet c b) :=
  MeasurableSet.iUnion fun _ => measurableSet_le (by unfold radius sqDistance; fun_prop) measurable_const

theorem falseDeletion {m h : ℕ} (μ : Fin m → ℝ) (c : Fin h → Fin m → ℝ) (b : Fin h → ℝ)
    {σ : NNReal} (hσ : 0 < σ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hb : ∀ i, b i ≤ (σ : ℝ)*Real.sqrt m*(1-ε)) :
    (spherical μ σ).real (deletionSet c b) ≤ h * Real.exp (-(m : ℝ)*ε^2/16) := by
  calc
    _ ≤ ∑ i, (spherical μ σ).real {x | radius (c i) x ≤ b i} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin h, Real.exp (-(m : ℝ)*ε^2/16) :=
      Finset.sum_le_sum fun i _ => sphericalSmallBall μ (c i) hσ he he' (hb i)
    _ = _ := by simp

theorem survivesOwnCenter {m h : ℕ} (μ : Fin m → ℝ) (c : Fin h → Fin m → ℝ) (b : Fin h → ℝ)
    {σ : NNReal} (hσ : 0 < σ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (i : Fin h)
    (hb : (σ : ℝ)*Real.sqrt m*(1+ε) + radius (c i) μ ≤ b i) :
    (spherical μ σ).real (deletionSet c b)ᶜ ≤ Real.exp (-(m : ℝ)*ε^2/16) := by
  apply (measureReal_mono ?_).trans (sphericalUpperTail μ hσ he he' le_rfl)
  intro x hx
  have hout : ¬ radius (c i) x ≤ b i := by
    intro hin
    exact hx (Set.mem_iUnion.mpr ⟨i, hin⟩)
  change _ ≤ radius μ x
  linarith [radius_triangle (c i) μ x]

private theorem scalarDifference (a b : ℝ) (v w : NNReal) :
    MeasurePreserving (fun p : ℝ × ℝ => p.1-p.2)
      ((gaussianReal a v).prod (gaussianReal b w)) (gaussianReal (a-b) (v+w)) := by
  let P := (gaussianReal a v).prod (gaussianReal b w)
  have hfst : P.map Prod.fst = gaussianReal a v := measurePreserving_fst.map_eq
  have hsnd : P.map Prod.snd = gaussianReal b w := measurePreserving_snd.map_eq
  have hneg : P.map (fun p => -p.2) = gaussianReal (-b) w := by
    change P.map (Neg.neg ∘ Prod.snd) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hsnd, gaussianReal_map_neg]
  have hi : IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => -p.2) P :=
    indepFun_prod (X := fun x : ℝ => x) (Y := fun x : ℝ => -x) (by fun_prop) (by fun_prop)
  refine ⟨by fun_prop, ?_⟩
  simpa only [Pi.add_def, ← sub_eq_add_neg] using
    gaussianReal_add_gaussianReal_of_indepFun hi hfst hneg

/-- Subtraction of independent spherical observations has independent
    Gaussian coordinates with the sum of the two variances. -/
theorem pairDifference {m : ℕ} (μ ν : Fin m → ℝ) (σ τ : NNReal) :
    MeasurePreserving (fun p : (Fin m → ℝ) × (Fin m → ℝ) => p.1 - p.2)
      ((spherical μ σ).prod (spherical ν τ))
      (Measure.pi (fun i => gaussianReal (μ i - ν i) (σ^2 + τ^2))) := by
  let P := fun i : Fin m => gaussianReal (μ i) (σ^2)
  let Q := fun i : Fin m => gaussianReal (ν i) (τ^2)
  have hswap := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m) P Q
  have hd := measurePreserving_pi (fun i => (P i).prod (Q i)) _
    (fun i => scalarDifference (μ i) (ν i) (σ^2) (τ^2))
  exact hd.comp hswap.symm

/-- The observable screen retains both endpoints and enforces a pair radius. -/
def passes {m : ℕ} (D : Set (Fin m → ℝ)) (b : ℝ) :
    Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {p | p.1 ∉ D ∧ p.2 ∉ D ∧ radius 0 (p.1 - p.2) ≤ b}

/-- An oversized pair passes with exponentially small probability, uniformly
    over its two means and all endpoint-deletion sets. -/
theorem oversizedPass {m : ℕ} (μ ν : Fin m → ℝ) (σ τ δ : NNReal) (hδ : 0 < δ)
    (hvar : δ^2 = σ^2 + τ^2) (D : Set (Fin m → ℝ)) {ε b : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hb : b ≤ (δ : ℝ)*Real.sqrt m*(1-ε)) :
    ((spherical μ σ).prod (spherical ν τ)).real (passes D b) ≤
      Real.exp (-(m : ℝ)*ε^2/16) := by
  have hp : MeasurePreserving (fun p : (Fin m → ℝ) × (Fin m → ℝ) => p.1 - p.2)
      ((spherical μ σ).prod (spherical ν τ)) (spherical (μ - ν) δ) := by
    simpa only [spherical, hvar, Pi.sub_apply] using pairDifference μ ν σ τ
  have h := sphericalSmallBall (μ-ν) 0 hδ he he' hb
  rw [← hp.map_eq, map_measureReal_apply hp.measurable
    (measurableSet_le (by unfold sqDistance; fun_prop) measurable_const)] at h
  exact (measureReal_mono (fun _ hx => hx.2.2)).trans h

theorem smallEndpointPass {m : ℕ} (μ ν : Fin m → ℝ) (σ τ : NNReal) (D : Set (Fin m → ℝ))
    (hD : MeasurableSet D) (b p : ℝ)
    (hsmall : (spherical μ σ).real Dᶜ ≤ p ∨ (spherical ν τ).real Dᶜ ≤ p) :
    ((spherical μ σ).prod (spherical ν τ)).real (passes D b) ≤ p := by
  rcases hsmall with h | h
  · have hp : MeasurePreserving Prod.fst ((spherical μ σ).prod (spherical ν τ)) (spherical μ σ) :=
      measurePreserving_fst
    rw [← hp.map_eq, map_measureReal_apply hp.measurable hD.compl] at h
    exact (measureReal_mono (fun _ hx => hx.1)).trans h
  · have hp : MeasurePreserving Prod.snd ((spherical μ σ).prod (spherical ν τ)) (spherical ν τ) :=
      measurePreserving_snd
    rw [← hp.map_eq, map_measureReal_apply hp.measurable hD.compl] at h
    exact (measureReal_mono (fun _ hx => hx.2.1)).trans h

theorem targetPairFailure {m h : ℕ} (μ : Fin m → ℝ) (c : Fin h → Fin m → ℝ) (b : Fin h → ℝ)
    (σ δ : NNReal) (hσ : 0 < σ) (hδ : 0 < δ) (hvar : δ^2 = σ^2+σ^2)
    {ε B : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hb : ∀ i, b i ≤ (σ : ℝ)*Real.sqrt m*(1-ε))
    (hB : (δ : ℝ)*Real.sqrt m*(1+ε) ≤ B) :
    ((spherical μ σ).prod (spherical μ σ)).real (passes (deletionSet c b) B)ᶜ ≤
      (2*(h : ℝ)+1)*Real.exp (-(m : ℝ)*ε^2/16) := by
  let D := deletionSet c b
  let P := (spherical μ σ).prod (spherical μ σ)
  let F : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) := fun p => p.1-p.2
  let S := {x : Fin m → ℝ | B ≤ radius 0 x}
  have hf : MeasurePreserving Prod.fst P (spherical μ σ) := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd P (spherical μ σ) := measurePreserving_snd
  have hd : MeasurePreserving F P (spherical 0 δ) := by
    simpa only [spherical, hvar, sub_self, Pi.zero_apply] using pairDifference μ μ σ σ
  have hdel := falseDeletion μ c b hσ he he' hb
  have hpair := sphericalUpperTail (0 : Fin m → ℝ) hδ he he' hB
  have h₁ : P.real (Prod.fst ⁻¹' D) ≤ h*Real.exp (-(m:ℝ)*ε^2/16) := by
    rw [← map_measureReal_apply hf.measurable (measurableSet_deletionSet c b), hf.map_eq]; exact hdel
  have h₂ : P.real (Prod.snd ⁻¹' D) ≤ h*Real.exp (-(m:ℝ)*ε^2/16) := by
    rw [← map_measureReal_apply hs.measurable (measurableSet_deletionSet c b), hs.map_eq]; exact hdel
  have h₃ : P.real (F ⁻¹' S) ≤ Real.exp (-(m:ℝ)*ε^2/16) := by
    rw [← map_measureReal_apply hd.measurable (measurableSet_le measurable_const
      (by unfold radius sqDistance; fun_prop)), hd.map_eq]; exact hpair
  have hsub : (passes D B)ᶜ ⊆ (Prod.fst ⁻¹' D) ∪ ((Prod.snd ⁻¹' D) ∪ (F ⁻¹' S)) := by
    intro p hp
    by_cases h₁ : p.1 ∈ D
    · exact Or.inl h₁
    by_cases h₂ : p.2 ∈ D
    · exact Or.inr (Or.inl h₂)
    exact Or.inr (Or.inr (le_of_lt (lt_of_not_ge (fun h₃ => hp ⟨h₁,h₂,h₃⟩))))
  have h₄ := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have h₅ := measureReal_union_le (μ := P) (Prod.snd ⁻¹' D) (F ⁻¹' S)
  change P.real (passes D B)ᶜ ≤ _
  linarith only [h₁,h₂,h₃,h₄,h₅]

/-- Explicit constants in the history-dependent screen. For `C = C_f`,
    choose `C_b = 4 (C+1)`, `C_a = C_b+1` and `C_l = C_a+C`. -/
def radiusSlack (C : ℝ) : ℝ := 4*(C+1)
def activeSlack (C : ℝ) : ℝ := radiusSlack C + 1
def lowerSlack (C : ℝ) : ℝ := activeSlack C + C

theorem activeRadiusSlack {C e h b σ : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e) (he' : e ≤ 1)
    (hb : 0 ≤ b) (hactive : h ≤ b*(1-activeSlack C*e)) (hσ : b ≤ σ) :
    h*(1+radiusSlack C*e) ≤ σ*(1-e) := by
  have hr : 0 ≤ radiusSlack C := by unfold radiusSlack; positivity
  calc
    _ ≤ b*((1-activeSlack C*e)*(1+radiusSlack C*e)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hactive (by positivity)
    _ ≤ b*(1-e) := by
      apply mul_le_mul_of_nonneg_left _ hb
      unfold activeSlack
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ radiusSlack C+1 by linarith) hr) (sq_nonneg e)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hσ (sub_nonneg.mpr he')

theorem smallScaleActive {C e h b σ : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hscale : |h-σ| ≤ C*e*σ) (hsmall : σ ≤ b*(1-lowerSlack C*e)) :
    h ≤ b*(1-activeSlack C*e) := by
  have hl : 0 ≤ lowerSlack C := by unfold lowerSlack activeSlack radiusSlack; positivity
  calc
    h ≤ σ*(1+C*e) := by linarith only [(abs_le.mp hscale).2]
    _ ≤ b*((1-lowerSlack C*e)*(1+C*e)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hb
      have hprod := mul_nonneg (mul_nonneg hl hC) (sq_nonneg e)
      unfold lowerSlack at hprod ⊢
      nlinarith only [hprod]

theorem ownRadiusSlack {C e h σ M N error : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e)
    (hsmall : C*e ≤ 1/4) (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    (hdim : N ≤ 2*e*M) (hscale : |h-σ| ≤ C*e*σ) (herror : error ≤ C*σ*N) :
    σ*M*(1+e) + error ≤ h*M*(1+radiusSlack C*e) := by
  have hr : 0 ≤ radiusSlack C := by unfold radiusSlack; positivity
  have h1 : σ*(1-C*e) ≤ h := by linarith only [(abs_le.mp hscale).1]
  have h2 : 1+e+2*C*e ≤ (1-C*e)*(1+radiusSlack C*e) := by
    have hprod := mul_nonneg (sub_nonneg.mpr hsmall) (mul_nonneg hr he)
    unfold radiusSlack at *
    nlinarith [mul_nonneg hC he]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hσ hM)
  have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hM (show 0 ≤ 1+radiusSlack C*e by positivity))
  have h5 := mul_le_mul_of_nonneg_left hdim (mul_nonneg hC hσ)
  linarith only [h3,h4,h5,herror]

/-- With `C_g = 3` and `C_u = 8`, the same normalized pair threshold
    accepts the target variance and excludes variances beyond the upper band. -/
theorem pairThresholdSlack {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/2) :
    (1+e)*(1+e) ≤ 1+3*e ∧ 1+3*e ≤ (1+8*e)*(1-e) := by
  constructor <;> nlinarith [mul_nonneg he (show 0 ≤ 1/2-e by linarith)]

/-- The screening probability exponent in the paper, and the displacement
    inequality used for a saved center, both follow from `m ≥ p/2`. -/
theorem dimensionSlack {A p m n : ℝ} (hA : 1 ≤ A) (hp : 0 < p) (hn : 0 ≤ n)
    (hm : p ≤ 2*m) :
    let e := Real.sqrt (A*n/p)
    Real.sqrt n ≤ 2*e*Real.sqrt m ∧ Real.exp (-m*e^2/16) ≤ Real.exp (-A*n/32) := by
  dsimp only
  have hm' : 0 ≤ m := by linarith
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hn' : 0 ≤ A*n/p := div_nonneg (mul_nonneg hA' hn) hp.le
  have h := mul_le_mul_of_nonneg_right hm hn'
  have hcancel : p*(A*n/p) = A*n := by field_simp
  rw [hcancel] at h
  constructor
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hn, mul_pow, mul_pow, Real.sq_sqrt hm', Real.sq_sqrt hn']
    nlinarith [mul_le_mul_of_nonneg_right hA hn, mul_nonneg hm' hn']
  · apply Real.exp_le_exp.mpr
    rw [Real.sq_sqrt hn']; linarith

/-- The relevant saved representative of a small component, in the list of
    active centers. `smallScaleActive` proves that its scale estimate passes
    the activation test whenever the previous phases supplied the representative. -/
def savedWitness {m h : ℕ} (μ : Fin m → ℝ) (σ C e n : ℝ)
    (c : Fin h → Fin m → ℝ) (s : Fin h → ℝ) : Prop :=
  ∃ i, |s i-σ| ≤ C*e*σ ∧ radius (c i) μ ≤ C*σ*Real.sqrt n

theorem smallLabelEscape {m h : ℕ} {μ : Fin m → ℝ} {σ : NNReal} (hσ : 0 < σ)
    {C e n : ℝ} (hC : 0 ≤ C) (he : 0 < e) (he' : e ≤ 1) (hsmall : C*e ≤ 1/4)
    (hdim : Real.sqrt n ≤ 2*e*Real.sqrt m) {c : Fin h → Fin m → ℝ} {s : Fin h → ℝ}
    (hw : savedWitness μ σ C e n c s) :
    (spherical μ σ).real (deletionSet c (fun i => s i*Real.sqrt m*(1+radiusSlack C*e)))ᶜ ≤
      Real.exp (-(m : ℝ)*e^2/16) := by
  obtain ⟨i,hscale,herror⟩ := hw
  exact survivesOwnCenter μ c _ hσ he he' i
    (ownRadiusSlack hC he.le hsmall σ.coe_nonneg (Real.sqrt_nonneg _) hdim hscale herror)

/-- A pair outside the band reaches the observable training or test statistic
    only with exponentially small probability. The cover assumptions record
    the two possible small-component witnesses in the fixed phase history. -/
theorem inadmissiblePairPass {m h : ℕ} (μ ν : Fin m → ℝ) (σ τ δ : NNReal)
    (hσ : 0 < σ) (hτ : 0 < τ) (hδ : 0 < δ) (hvar : δ^2 = σ^2+τ^2)
    (c : Fin h → Fin m → ℝ) (s : Fin h → ℝ) {C e n b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (he : 0 < e) (he' : e ≤ 1/2) (hsmall : C*e ≤ 1/4) (hdim : Real.sqrt n ≤ 2*e*Real.sqrt m)
    (hcov₁ : (σ : ℝ) < b*(1-lowerSlack C*e) → savedWitness μ σ C e n c s)
    (hcov₂ : (τ : ℝ) < b*(1-lowerSlack C*e) → savedWitness ν τ C e n c s)
    (hout : (σ : ℝ) < b*(1-lowerSlack C*e) ∨ (τ : ℝ) < b*(1-lowerSlack C*e) ∨
      Real.sqrt 2*b*(1+8*e) < δ) :
    ((spherical μ σ).prod (spherical ν τ)).real
      (passes (deletionSet c (fun i => s i*Real.sqrt m*(1+radiusSlack C*e)))
        (Real.sqrt 2*b*Real.sqrt m*(1+3*e))) ≤ Real.exp (-(m : ℝ)*e^2/16) := by
  have he₁ : e ≤ 1 := by linarith
  rcases hout with hs | hs | hd
  · apply smallEndpointPass _ _ _ _ _ (measurableSet_deletionSet _ _) _ _
    exact Or.inl (smallLabelEscape hσ hC he he₁ hsmall hdim (hcov₁ hs))
  · apply smallEndpointPass _ _ _ _ _ (measurableSet_deletionSet _ _) _ _
    exact Or.inr (smallLabelEscape hτ hC he he₁ hsmall hdim (hcov₂ hs))
  · apply oversizedPass μ ν σ τ δ hδ hvar _ he he₁
    have h₁ := mul_le_mul_of_nonneg_left (pairThresholdSlack he.le he').2
      (by positivity : 0 ≤ Real.sqrt 2*b*Real.sqrt m)
    have h₂ := mul_le_mul_of_nonneg_right hd.le
      (mul_nonneg (Real.sqrt_nonneg m) (sub_nonneg.mpr he₁))
    linarith only [h₁,h₂]

/-- Target-band pairs pass the concrete observable screen with the claimed
    probability after conditioning on the phase history. -/
theorem targetBandPair {m h : ℕ} (μ : Fin m → ℝ) (σ δ : NNReal)
    (hσ : 0 < σ) (hδ : 0 < δ) (hvar : δ^2 = σ^2+σ^2) (hstd : (δ : ℝ) = Real.sqrt 2*σ)
    (c : Fin h → Fin m → ℝ) (s : Fin h → ℝ) {C e b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (he : 0 < e) (he' : e ≤ 1/2) (hband : b ≤ σ ∧ (σ : ℝ) ≤ b*(1+e))
    (hactive : ∀ i, s i ≤ b*(1-activeSlack C*e)) :
    ((spherical μ σ).prod (spherical μ σ)).real
      (passes (deletionSet c (fun i => s i*Real.sqrt m*(1+radiusSlack C*e)))
        (Real.sqrt 2*b*Real.sqrt m*(1+3*e)))ᶜ ≤ (2*(h : ℝ)+1)*Real.exp (-(m : ℝ)*e^2/16) := by
  apply targetPairFailure μ c _ σ δ hσ hδ hvar he (by linarith)
  · intro i
    have hi := activeRadiusSlack hC he.le (by linarith) hb (hactive i) hband.1
    have := mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg m)
    linarith only [this]
  · rw [hstd]
    have h₁ := mul_le_mul_of_nonneg_right hband.2
      (by positivity : 0 ≤ Real.sqrt 2*Real.sqrt m*(1+e))
    have h₂ := mul_le_mul_of_nonneg_left (pairThresholdSlack he.le he').1
      (by positivity : 0 ≤ Real.sqrt 2*b*Real.sqrt m)
    linarith only [h₁,h₂]

/-- The adaptive reference and observable procedures can first disagree
    only at one of the budgeted comparisons. The probability assumption is
    restricted to histories on which all previous comparisons agreed. -/
theorem firstDisagreement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {N : ℕ} (observable ideal : Fin N → Ω → Bool) (budget : Fin N → ℝ)
    (hfirst : ∀ i, P.real {ω | (∀ j < i, observable j ω = ideal j ω) ∧
      observable i ω ≠ ideal i ω} ≤ budget i) :
    P.real {ω | ∃ i, observable i ω ≠ ideal i ω} ≤ ∑ i, budget i := by
  classical
  let A (i : Fin N) := {ω | (∀ j < i, observable j ω = ideal j ω) ∧ observable i ω ≠ ideal i ω}
  have hsub : {ω | ∃ i, observable i ω ≠ ideal i ω} ⊆ ⋃ i, A i := by
    rintro ω ⟨k,hk⟩
    let bad := Finset.univ.filter (fun j => observable j ω ≠ ideal j ω)
    have hb : bad.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    let i := bad.min' hb
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_, (Finset.mem_filter.mp (Finset.min'_mem bad hb)).2⟩
    intro j hj
    by_contra hn
    have hjb : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    exact (not_le_of_gt hj) (Finset.min'_le bad j hjb)
  exact (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le A).trans
    (Finset.sum_le_sum fun i _ => hfirst i))

end SeparatedGMM.Screen
