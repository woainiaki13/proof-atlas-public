import SeparatedGMM.PhysicalSplit
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! The physical projected fresh draw and the actual normalized Gram–Schmidt
columns of a rectangular sketch. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set InnerProductSpace
open scoped Matrix
namespace SeparatedGMM.AffineFit

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
private theorem phase_sum (x : ι → ℝ) : phase (∑ i, x i) = ∏ i, phase (x i) := by
  simp [phase, Finset.sum_mul, Complex.exp_sum]

private theorem gaussianFourier (w : ι → ℝ) :
    (∫ x, phase (w ⬝ᵥ x) ∂Eigenbasis.standardRow ι) =
    Complex.exp (-(↑(w ⬝ᵥ w):ℂ)/2) := by
  have one (u : ℝ) : (∫ x, phase (u*x) ∂gaussianReal 0 1) =
      Complex.exp (-((u:ℂ)^2)/2) := by
    simpa only [charFun_apply_real,phase,NNReal.coe_one,Complex.ofReal_mul,Complex.ofReal_zero,
      Complex.ofReal_one,mul_zero,zero_mul,one_mul,zero_sub,neg_div] using
      charFun_gaussianReal (μ:=0) (v:=1) u
  unfold dotProduct Eigenbasis.standardRow
  simp_rw [phase_sum]
  rw [integral_fintype_prod_eq_prod (fun i x => phase (w i*x))]
  simp_rw [one]
  rw [← Complex.exp_sum]
  congr 1
  simp [← Finset.sum_div,← Finset.sum_neg_distrib,pow_two]

theorem standardProjection [DecidableEq κ] (U : Matrix κ ι ℝ) (hU : U*Uᵀ=1) :
    MeasurePreserving U.mulVec (Eigenbasis.standardRow ι) (Eigenbasis.standardRow κ) := by
  classical
  have m : Measurable U.mulVec := by unfold Matrix.mulVec dotProduct; fun_prop
  refine ⟨m,Measure.ext_of_charFunDual ?_⟩
  funext L
  let c i := L.comp (ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) i)
  let w i := c i 1
  have represent (x : κ → ℝ) : L x = w ⬝ᵥ x := by
    rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : κ => ℝ) L x]
    apply Finset.sum_congr rfl; intro i _
    simpa [w,c,mul_comm] using (c i).map_smul (x i) (1:ℝ)
  rw [charFunDual_apply,charFunDual_apply,integral_map m.aemeasurable (by fun_prop)]
  change (∫ x, phase (L (U *ᵥ x)) ∂Eigenbasis.standardRow ι) =
    ∫ x, phase (L x) ∂Eigenbasis.standardRow κ
  simp_rw [represent, Matrix.dotProduct_mulVec,gaussianFourier]
  rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_vecMul,hU,Matrix.one_mulVec]

def project {d p : ℕ} (U : Matrix (Fin p) (Fin d) ℝ) (o x : Point d) : Point p := U *ᵥ (x-o)

theorem measurableProject {d p : ℕ} (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d) :
    Measurable (project U o) := by unfold project Matrix.mulVec dotProduct; fun_prop

/-- Equality of the entire projected component law for every fitted affine frame,
including arbitrary translation and component standard deviation. -/
theorem componentProjection {d p : ℕ} (U : Matrix (Fin p) (Fin d) ℝ) (hU : U*Uᵀ=1)
    (o μ : Point d) (σ : NNReal) : MeasurePreserving (project U o) (Screen.spherical μ σ)
      (Screen.spherical (project U o μ) σ) := by
  apply PhysicalSplit.descend (Screen.affinePreserving μ σ) (measurableProject U o)
  convert (Screen.affinePreserving (project U o μ) σ).comp (standardProjection U hU) using 1
  funext x
  change U *ᵥ ((μ+(σ:ℝ) • x)-o) = U *ᵥ (μ-o) + (σ:ℝ) • (U *ᵥ x)
  rw [show μ+(σ:ℝ) • x-o = (μ-o)+(σ:ℝ) • x by abel, Matrix.mulVec_add,Matrix.mulVec_smul]

def projectedParameters {d p k : ℕ} (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d)
    (θ : Parameters k d) : Parameters k p :=
  {θ with center := fun i => project U o (θ.center i)}

theorem mixtureProjection {d p k : ℕ} (U : Matrix (Fin p) (Fin d) ℝ) (hU : U*Uᵀ=1)
    (o : Point d) (θ : Parameters k d) :
    MeasurePreserving (project U o) θ.law (projectedParameters U o θ).law := by
  refine ⟨measurableProject U o,?_⟩
  ext S hS
  rw [Measure.map_apply (measurableProject U o) hS]
  simp only [Parameters.law,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  exact (componentProjection U hU o (θ.center i) (θ.scale i)).measure_preimage hS.nullMeasurableSet

abbrev E (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

def sketchColumns {p : ℕ} (A : Matrix ι (Fin p) ℝ) (i : Fin p) : E ι :=
  WithLp.toLp 2 (A.col i)

def fittedRows {p : ℕ} (A : Matrix ι (Fin p) ℝ) : Matrix (Fin p) ι ℝ :=
  fun i j => gramSchmidtNormed ℝ (sketchColumns A) i j

theorem fittedOrthogonal {p : ℕ} (A : Matrix ι (Fin p) ℝ)
    (h : LinearIndependent ℝ A.col) : fittedRows A * (fittedRows A)ᵀ=1 := by
  have li : LinearIndependent ℝ (sketchColumns A) :=
    h.map' (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have normed := orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal li)
  ext i j
  simpa only [fittedRows,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,PiLp.inner_apply,
    RCLike.inner_apply',RCLike.conj_to_real] using normed i j

theorem fittedSpan {p : ℕ} (A : Matrix ι (Fin p) ℝ) :
    Submodule.span ℝ (range (fun i => WithLp.toLp 2 (fittedRows A i))) =
      Submodule.span ℝ (range (sketchColumns A)) :=
  (span_gramSchmidtNormed_range (𝕜:=ℝ) (sketchColumns A)).trans (span_gramSchmidt ℝ (sketchColumns A))

end SeparatedGMM.AffineFit
