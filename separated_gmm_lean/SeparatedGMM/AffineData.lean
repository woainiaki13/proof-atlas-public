import SeparatedGMM.AffineSampling
import SeparatedGMM.AffineResidual

/-! Physical empirical covariance from an unmarked batch, with a pointwise ANOVA
identity valid for every labeling of that batch. -/
noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix
namespace SeparatedGMM.AffineFit

variable {d k N : ℕ} {ι : Type*} [Fintype ι]

def origin (X : Fin N → ι → ℝ) : ι → ℝ := (N:ℝ)⁻¹ • ∑ j,X j

def covariance (X : Fin N → ι → ℝ) : Matrix ι ι ℝ :=
  (N:ℝ)⁻¹ • ∑ j, Matrix.vecMulVec (X j-origin X) (X j-origin X)

omit [Fintype ι] in
theorem covarianceSym (X : Fin N → ι → ℝ) : (covariance X).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply,covariance,Matrix.vecMulVec,Matrix.sum_apply,mul_comm]

theorem covarianceForm (X : Fin N → ι → ℝ) (z : ι → ℝ) :
    quad (covariance X) z = (N:ℝ)⁻¹ * ∑ j,(z ⬝ᵥ (X j-origin X))^2 := by
  unfold quad covariance
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [Matrix.vecMulVec_mulVec,dotProduct_smul,dotProduct_comm (X j - origin X)]
  rw [pow_two]; rfl

theorem centerCoord (U : Finset (Fin N)) (X : Fin N → Point d) :
    AffineSampling.meanU U X = (U.card:ℝ)⁻¹ • ∑ j ∈ U,X j := by
  change (WithLp.linearEquiv 2 ℝ (Point d)) ((U.card:ℝ)⁻¹ • ∑ j ∈ U, liftVec (X j)) = _
  simp [liftVec]

theorem covarianceDecomp (l : Fin N → Fin k) (X : Fin N → Point d) (z : Point d) :
    quad (covariance X) z = AffineSampling.within l X z +
      ∑ i, AffineSampling.weight l i * (z ⬝ᵥ (AffineSampling.center l X i-origin X))^2 := by
  classical
  rw [covarianceForm,← Finset.sum_fiberwise Finset.univ l]
  let U := AffineSampling.fiber l
  let u := AffineSampling.center l X
  let o := origin X
  have groups (i : Fin k) :
      ∑ j ∈ U i, (z ⬝ᵥ (X j-o))^2 = (∑ j ∈ U i, (z ⬝ᵥ (X j-u i))^2) +
        (U i).card * (z ⬝ᵥ (u i-o))^2 := by
    have zero : ∑ j ∈ U i,(z ⬝ᵥ X j - z ⬝ᵥ u i) = 0 := by
      by_cases emp : (U i).card=0
      · simp [Finset.card_eq_zero.mp emp]
      have hp : ((U i).card:ℝ) ≠ 0 := by exact_mod_cast emp
      have mean : z ⬝ᵥ u i = ((U i).card:ℝ)⁻¹ * ∑ j ∈ U i,z ⬝ᵥ X j := by
        change z ⬝ᵥ AffineSampling.meanU (U i) X = _
        rw [centerCoord,dotProduct_smul,dotProduct_sum]; rfl
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mean]
      field_simp; ring
    let f (j : Fin N) := z ⬝ᵥ X j
    let a := z ⬝ᵥ u i
    let b := z ⬝ᵥ o
    have identity (j : Fin N) : (f j-b)^2 = (f j-a)^2+(f j-a)*(2*(a-b))+(a-b)^2 := by ring
    simp only [dotProduct_sub]
    change (∑ j ∈ U i,(f j-b)^2) = (∑ j ∈ U i,(f j-a)^2)+(U i).card*(a-b)^2
    change ∑ j ∈ U i,(f j-a)=0 at zero
    simp_rw [identity,Finset.sum_add_distrib,←Finset.sum_mul,zero,zero_mul,add_zero,Finset.sum_const,nsmul_eq_mul]
  change (N:ℝ)⁻¹ * (∑ i, ∑ j ∈ U i, (z ⬝ᵥ (X j-o))^2) = _
  simp_rw [groups]
  rw [Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  unfold AffineSampling.within
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  dsimp [AffineSampling.weight,U,u,o]
  ring

end SeparatedGMM.AffineFit
