import SeparatedGMM.Hermite
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-! # The Gaussian two-view operator on L² -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace SeparatedGMM.GaussianOperator

variable {ι : Type*} [Fintype ι]

/-- Product standard normal law in the standardized real coordinates. -/
abbrev γ (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

abbrev GaussianL2 (ι : Type*) [Fintype ι] := Lp ℂ 2 (γ ι)

/-- The second view of a standard first view and an independent innovation. -/
def second (ρ b : ℝ) (p : (ι → ℝ) × (ι → ℝ)) (i : ι) : ℝ := ρ * p.1 i + b * p.2 i

theorem scalarSecondPreserves (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => ρ * p.1 + b * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) := by
  let g := gaussianReal 0 1
  have hfst : MeasurePreserving Prod.fst (g.prod g) g := measurePreserving_fst ..
  have hsnd : MeasurePreserving Prod.snd (g.prod g) g := measurePreserving_snd ..
  have hscale (a : ℝ) : MeasurePreserving (a * ·) g
      (gaussianReal 0 ⟨a ^ 2, sq_nonneg _⟩) :=
    ⟨measurable_id.const_mul a, by simpa [g] using gaussianReal_map_const_mul (μ := 0) (v := 1) a⟩
  have hx := ((hscale ρ).comp hfst).map_eq
  have hy := ((hscale b).comp hsnd).map_eq
  have hind : IndepFun (fun p : ℝ × ℝ => ρ * p.1) (fun p => b * p.2) (g.prod g) :=
    indepFun_prod (measurable_id.const_mul ρ) (measurable_id.const_mul b)
  refine ⟨by fun_prop, ?_⟩
  have hvar : (⟨ρ ^ 2, sq_nonneg _⟩ : NNReal) + ⟨b ^ 2, sq_nonneg _⟩ = 1 :=
    Subtype.ext h
  simpa [g, hvar] using gaussianReal_add_gaussianReal_of_indepFun hind hx hy

theorem secondPreserves (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (second (ι := ι) ρ b) ((γ ι).prod (γ ι)) (γ ι) :=
  (measurePreserving_pi _ _ (fun _ : ι => scalarSecondPreserves ρ b h)).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)).symm

/-- The product-Gaussian noise operator: pull back a function by the second
view and apply the adjoint of the first-view pullback. -/
def noise (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) : GaussianL2 ι →L[ℂ] GaussianL2 ι :=
  let U : GaussianL2 ι →ₗᵢ[ℂ] Lp ℂ 2 ((γ ι).prod (γ ι)) :=
    Lp.compMeasurePreservingₗᵢ ℂ Prod.fst (measurePreserving_fst ..)
  let V : GaussianL2 ι →ₗᵢ[ℂ] Lp ℂ 2 ((γ ι).prod (γ ι)) :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (secondPreserves ρ b h)
  U.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap

/-- This is the two-view expectation for all L² test functions, with
integrability following from the two measure-preserving marginal maps. -/
theorem noiseForm (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) (f g : GaussianL2 ι) :
    inner ℂ f (noise ρ b h g) =
      ∫ p, inner ℂ (f p.1) (g (second ρ b p)) ∂(γ ι).prod (γ ι) := by
  let U := Lp.compMeasurePreserving (E := ℂ) (p := 2) Prod.fst
    (measurePreserving_fst (μ := γ ι) (ν := γ ι))
  let V := Lp.compMeasurePreserving (E := ℂ) (p := 2) (second (ι := ι) ρ b) (secondPreserves ρ b h)
  unfold noise
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (U f) (V g) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_fst (μ := γ ι) (ν := γ ι)),
    Lp.coeFn_compMeasurePreserving g (secondPreserves ρ b h)] with p hf hg
  exact congrArg₂ (inner ℂ) hf hg

/-- The real evaluation of the product Hermite, normalized to have squared norm one. -/
def hermitePoint (α : ι → ℕ) (x : ι → ℝ) : ℝ :=
  (∏ i, (Hermite.realHermite (α i)).eval (x i)) / Real.sqrt (∏ i, ((α i).factorial : ℝ))

theorem hermitePoint_memLp (α : ι → ℕ) : MemLp (fun x => (hermitePoint α x : ℂ)) 2 (γ ι) := by
  have hct : Continuous (fun x => (hermitePoint α x : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    exact (continuous_finset_prod _ (fun i _ => (Hermite.realHermite (α i)).continuous.comp
      (continuous_apply i))).div_const _
  apply (memLp_two_iff_integrable_sq_norm hct.aestronglyMeasurable).2
  have hi (i : ι) : Integrable (fun x => ((Hermite.realHermite (α i)).eval x) ^ 2) (gaussianReal 0 1) :=
    (Hermite.integrableGaussianPolynomial (Hermite.realHermite (α i) ^ 2)).congr
      (ae_of_all _ fun _ => Polynomial.eval_pow _)
  have hp := Integrable.fintype_prod hi
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hermitePoint, div_pow, ← Finset.prod_pow]
  exact hp.div_const _

/-- The normalized multivariate Hermite as a vector of complex Gaussian L². -/
def hermiteVector (α : ι → ℕ) : GaussianL2 ι := (hermitePoint_memLp α).toLp _

theorem coe_hermiteVector (α : ι → ℕ) :
    ⇑(hermiteVector α) =ᵐ[γ ι] fun x => (hermitePoint α x : ℂ) := (hermitePoint_memLp α).coeFn_toLp

theorem hermitePoint_orthogonality (α β : ι → ℕ) :
    (∫ x, hermitePoint α x * hermitePoint β x ∂γ ι) = if α = β then 1 else 0 := by
  classical
  simp_rw [hermitePoint, div_mul_div_comm, ← Finset.prod_mul_distrib, integral_div]
  rw [integral_fintype_prod_eq_prod (fun i x => (Hermite.realHermite (α i)).eval x *
    (Hermite.realHermite (β i)).eval x)]
  simp only [Hermite.gaussianHermiteOrthogonality]
  by_cases h : α = β
  · subst β
    simp only [ite_true]
    rw [← sq, Real.sq_sqrt (by positivity), div_self (by positivity)]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_div]

theorem hermiteVector_orthonormal : Orthonormal ℂ (hermiteVector (ι := ι)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro α β
  rw [L2.inner_def]
  calc
    _ = ∫ x, ((hermitePoint α x * hermitePoint β x : ℝ) : ℂ) ∂γ ι := by
      apply integral_congr_ae
      filter_upwards [coe_hermiteVector α, coe_hermiteVector β] with x hx hy
      simp [hx, hy, mul_comm]
    _ = _ := by rw [integral_complex_ofReal, hermitePoint_orthogonality]; split <;> simp

theorem integrable_noiseForm (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) (f g : GaussianL2 ι) :
    Integrable (fun p => inner ℂ (f p.1) (g (second ρ b p))) ((γ ι).prod (γ ι)) := by
  let hf := measurePreserving_fst (μ := γ ι) (ν := γ ι)
  let hg := secondPreserves (ι := ι) ρ b h
  have hi := L2.integrable_inner (𝕜 := ℂ) (Lp.compMeasurePreserving _ hf f)
    (Lp.compMeasurePreserving _ hg g)
  apply hi.congr
  filter_upwards [Lp.coeFn_compMeasurePreserving f hf, Lp.coeFn_compMeasurePreserving g hg]
    with p hp hq
  exact congrArg₂ (inner ℂ) hp hq

/-- The operator eigenvalue for every normalized Hermite multi-index in
the actual complex Hilbert space, including degree zero. -/
theorem noise_hermiteVector (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) (α : ι → ℕ) :
    noise ρ b h (hermiteVector α) = ((ρ ^ (∑ i, α i) : ℝ) : ℂ) • hermiteVector α := by
  apply ext_inner_left ℂ
  intro f
  let g := hermiteVector α
  let e : ℂ := (ρ ^ (∑ i, α i) : ℝ)
  have heig (x : ι → ℝ) :
      (∫ z, (hermitePoint α (second ρ b (x,z)) : ℂ) ∂γ ι) = e * (hermitePoint α x : ℂ) := by
    rw [integral_complex_ofReal]
    unfold hermitePoint second
    rw [integral_div, Hermite.gaussianProductHermiteEigenfunction α ρ b h]
    simp [e, mul_div_assoc]
  have hreplace :
      (fun p => inner ℂ (f p.1) (g (second ρ b p))) =ᵐ[(γ ι).prod (γ ι)]
        fun p => conj (f p.1) * (hermitePoint α (second ρ b p) : ℂ) := by
    filter_upwards [(secondPreserves ρ b h).quasiMeasurePreserving.ae (coe_hermiteVector α)]
      with p hp
    simp [g, hp, mul_comm]
  have hi := (integrable_noiseForm ρ b h f g).congr hreplace
  rw [noiseForm, inner_smul_right, integral_congr_ae hreplace, integral_prod _ hi]
  simp_rw [integral_const_mul, heig]
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [coe_hermiteVector α] with x hx
  rw [hx, RCLike.inner_apply']
  dsimp [e]
  ring

/-- Mehler's Hermite series for every complex pair of Gaussian L²
functions, with completeness of the concrete product Hermites as the
remaining hypothesis. Both the covariance and its series use actual
Gaussian L² representatives. -/
theorem mehlerOfComplete
    (hcomplete : (Submodule.span ℂ (Set.range (hermiteVector (ι := ι))))ᗮ = ⊥)
    (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) (f g : GaussianL2 ι) :
    HasSum (fun α => ((ρ ^ (∑ i, α i) : ℝ) : ℂ) *
      (inner ℂ f (hermiteVector α) * inner ℂ (hermiteVector α) g))
      (∫ p, inner ℂ (f p.1) (g (second ρ b p)) ∂(γ ι).prod (γ ι)) := by
  let B := HilbertBasis.mkOfOrthogonalEqBot hermiteVector_orthonormal hcomplete
  have hB (α) : B α = hermiteVector α := congrFun
    (HilbertBasis.coe_mkOfOrthogonalEqBot hermiteVector_orthonormal hcomplete) α
  have hseries := Hermite.diagonalHilbertExpansion B (noise ρ b h)
    (fun α => ((ρ ^ (∑ i, α i) : ℝ) : ℂ)) (fun α => by rw [hB, noise_hermiteVector]) f g
  simpa only [hB, noiseForm] using hseries

/-- The diagonal form exposes the nonnegative coefficient energy when
the correlation is nonnegative. -/
theorem mehlerEnergyOfComplete
    (hcomplete : (Submodule.span ℂ (Set.range (hermiteVector (ι := ι))))ᗮ = ⊥)
    (ρ b : ℝ) (h : ρ ^ 2 + b ^ 2 = 1) (f : GaussianL2 ι) :
    HasSum (fun α => ρ ^ (∑ i, α i) * ‖inner ℂ (hermiteVector α) f‖ ^ 2)
      ((∫ p, inner ℂ (f p.1) (f (second ρ b p)) ∂(γ ι).prod (γ ι)).re) := by
  have H := (mehlerOfComplete hcomplete ρ b h f f).mapL Complex.reCLM
  convert H using 1
  ext α
  rw [← inner_conj_symm f (hermiteVector α), mul_comm (conj _), Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  rfl

end SeparatedGMM.GaussianOperator
