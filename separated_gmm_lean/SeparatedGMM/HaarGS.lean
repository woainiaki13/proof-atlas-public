import SeparatedGMM.PhysicalSplit
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Normalized Gram–Schmidt on d independent Gaussian vectors, stored as rows.
The resulting matrix is orthogonal almost surely and right-invariant in law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Set
open scoped Matrix RealInnerProductSpace ENNReal
namespace SeparatedGMM.HaarGS

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
local instance matrixMeas {d : ℕ} : MeasurableSpace (Mat d) := inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev input (d : ℕ) : Measure (Mat d) := Eigenbasis.sketchLaw (Fin d) (Fin d)
local instance matrixBorel {d : ℕ} : BorelSpace (Mat d) :=
  inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
instance (d : ℕ) : IsProbabilityMeasure (input d) :=
  inferInstanceAs (IsProbabilityMeasure (Eigenbasis.sketchLaw (Fin d) (Fin d)))

def rows {d : ℕ} (G : Mat d) (i : Fin d) : V d := WithLp.toLp 2 (G i)

def qr (d : ℕ) (G : Mat d) : Mat d :=
  fun i j => gramSchmidtNormed ℝ (rows G) i j

private theorem formula {d : ℕ} (f : Fin d → V d) (i : Fin d) :
    gramSchmidt ℝ f i = f i - ∑ j ∈ Finset.Iio i,
      (inner ℝ (gramSchmidt ℝ f j) (f i)/‖gramSchmidt ℝ f j‖^2) • gramSchmidt ℝ f j := by
  exact eq_sub_of_add_eq (gramSchmidt_def'' ℝ f i).symm

private theorem mrows {d : ℕ} (i : Fin d) : Measurable (fun G : Mat d => rows G i) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (show Measurable (fun G : Fin d → Fin d → ℝ => G i) from measurable_pi_apply i)

private theorem measurableGS {d : ℕ} (i : Fin d) :
    Measurable (fun G : Mat d => gramSchmidt ℝ (rows G) i) := by
  apply WellFoundedLT.induction i
  intro t ih
  simp only [formula (i:=t)]
  apply (mrows t).sub
  apply Finset.measurable_sum
  intro j hj
  have prev : Measurable (fun G : Mat d => gramSchmidt ℝ (rows G) j) := ih j (Finset.mem_Iio.mp hj)
  have inn : Measurable (fun G : Mat d => inner ℝ (gramSchmidt ℝ (rows G) j) (rows G t)) :=
    Continuous.measurable2 continuous_inner prev (mrows t)
  exact (inn.div (prev.norm.pow_const 2)).smul prev

theorem measurableQR (d : ℕ) : Measurable (qr d) := by
  apply measurable_pi_lambda; intro i
  have m := measurableGS i
  exact (PiLp.continuous_ofLp 2 _).measurable.comp (m.norm.inv.smul m)

def law (d : ℕ) : Measure (Mat d) := (input d).map (qr d)
instance (d : ℕ) : IsProbabilityMeasure (law d) := Measure.isProbabilityMeasure_map (measurableQR d).aemeasurable

/-- The arbitrary-radius leave-one-out estimate implies that the singular event
has mass zero. This uses no independently assumed regularity of QR. -/
theorem determinant_ne_zero_ae (d : ℕ) : ∀ᵐ G : Mat d ∂input d, G.det ≠ 0 := by
  cases d with
  | zero => filter_upwards with G; simp
  | succ n =>
    let P := input (n+1)
    let bad : Set (Mat (n+1)) := {G | G.det=0}
    have prob : P.real bad = 0 := by
      by_contra ne
      have positive := lt_of_le_of_ne (measureReal_nonneg (μ:=P) (s:=bad)) (Ne.symm ne)
      let ε := P.real bad/(4*(n+1:ℝ))
      have ep : 0 < ε := by dsimp [ε]; positivity
      let near (i : Fin (n+1)) : Set (Mat (n+1)) :=
        {G | (G i,fun j => G (i.succAbove j)) ∈ PowerSketch.nearSpan ε}
      have inc : bad ⊆ ⋃ i, near i := by
        intro G hg
        by_contra hn
        have cert := PowerSketch.inverseFromRowDistances G ep (fun i hi => hn (mem_iUnion.mpr ⟨i,hi⟩))
        have hd := congrArg Matrix.det cert.1
        change G.det=0 at hg
        rw [Matrix.det_mul,hg,zero_mul,Matrix.det_one] at hd
        exact zero_ne_one hd
      have each (i : Fin (n+1)) : P.real (near i) ≤ 2*ε := by
        have hp := PowerSketch.leaveOneOutGaussian i ep.le
        simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*ε)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
      have bound := (measureReal_mono (μ:=P) inc).trans ((measureReal_iUnion_fintype_le (μ:=P) near).trans
        (Finset.sum_le_sum (fun i _ => each i)))
      have h : P.real bad ≤ (n+1:ℝ)*(2*ε) := by simpa using bound
      dsimp [ε] at h
      field_simp at h
      nlinarith [mul_pos (show (0:ℝ)<n+1 by positivity) positive]
    rw [ae_iff]
    simp only [not_not]
    change P bad=0
    rwa [measureReal_eq_zero_iff] at prob

theorem orthogonal_of_det {d : ℕ} (G : Mat d) (h : G.det ≠ 0) : qr d G*(qr d G)ᵀ=1 := by
  have l : LinearIndependent ℝ (rows G) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero h).map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have a := orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal l)
  ext i j
  simpa only [qr,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,PiLp.inner_apply,
    RCLike.inner_apply',RCLike.conj_to_real] using a i j

theorem orthogonal_ae (d : ℕ) : ∀ᵐ Q : Mat d ∂law d, Q*Qᵀ=1 := by
  apply (ae_map_iff (measurableQR d).aemeasurable ?_).mpr
  · filter_upwards [determinant_ne_zero_ae d] with G h using orthogonal_of_det G h
  · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet

private theorem gsMap {d : ℕ} (L : V d →ₗᵢ[ℝ] V d) (f : Fin d → V d) (i : Fin d) :
    gramSchmidt ℝ (L ∘ f) i = L (gramSchmidt ℝ f i) := by
  apply WellFoundedLT.induction i
  intro t ih
  rw [formula,formula f,map_sub,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ih j (Finset.mem_Iio.mp hj),map_smul]
  simp

private theorem innerDot {d : ℕ} (x y : V d) :
    inner ℝ x y = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y) := by
  simp [PiLp.inner_apply,dotProduct,mul_comm]

private def rightIso {d : ℕ} (O : Mat d) (hO : O*Oᵀ=1) : V d →ₗᵢ[ℝ] V d :=
  (Matrix.toEuclideanLin Oᵀ).isometryOfInner (fun x y => by
    simp only [innerDot,Matrix.ofLp_toEuclideanLin_apply,Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul,hO,Matrix.one_mulVec])

private theorem isoRow {d : ℕ} (O : Mat d) (hO : O*Oᵀ=1) (v : V d) :
    WithLp.ofLp (rightIso O hO v) = (WithLp.ofLp v) ᵥ* O := Matrix.mulVec_transpose O _

/-- Equivariance holds pointwise, including on rank-deficient inputs. -/
theorem qr_mul {d : ℕ} (O : Mat d) (hO : O*Oᵀ=1) (G : Mat d) : qr d (G*O) = qr d G*O := by
  let L := rightIso O hO
  have rowEq : rows (G*O) = L ∘ rows G := by
    funext i
    apply (WithLp.linearEquiv 2 ℝ _).injective
    exact (isoRow O hO (rows G i)).symm
  have comm (i : Fin d) : gramSchmidtNormed ℝ (rows (G*O)) i = L (gramSchmidtNormed ℝ (rows G) i) := by
    rw [rowEq,gramSchmidtNormed,gramSchmidtNormed,gsMap,L.norm_map,map_smul]
  ext i j
  change gramSchmidtNormed ℝ (rows (G*O)) i j = _
  rw [comm]
  exact congrFun (isoRow O hO (gramSchmidtNormed ℝ (rows G) i)) j

theorem rightInvariant (d : ℕ) (O : Mat d) (hO : O*Oᵀ=1) :
    MeasurePreserving (fun Q => Q*O) (law d) (law d) := by
  let action (G : Mat d) := G*O
  have entry (i j : Fin d) : Measurable (fun M : Mat d => M i j) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have mact : Measurable action := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    Finset.measurable_sum Finset.univ (fun l _ => (entry i l).mul_const (O l j))
  have hT : Oᵀ*Oᵀᵀ=1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hO
  have one := PhysicalSplit.standardRotation Oᵀ hT
  have rot : MeasurePreserving action (input d) (input d) := by
    convert measurePreserving_pi (fun _ : Fin d => Screen.gaussianPanel d) (fun _ => Screen.gaussianPanel d) (fun _ => one) using 1
    funext G i j
    exact congrFun (Matrix.mulVec_transpose O (G i)).symm j
  refine ⟨mact,?_⟩
  change ((input d).map (qr d)).map action = (input d).map (qr d)
  rw [Measure.map_map mact (measurableQR d),show action ∘ qr d = qr d ∘ action from funext (fun G => (qr_mul O hO G).symm),
    ← Measure.map_map (measurableQR d) mact, rot.map_eq]

/-- The finite sampler partitions d² standard scalar Gaussian draws into d
independent vectors. Each vector enters Gram–Schmidt once, in tape order. -/
def fromTape (d : ℕ) (z : Fin (d*d) → ℝ) : Mat d := qr d (TapeLayout.blocks d d z)

theorem fromTapeLaw (d : ℕ) : MeasurePreserving (fromTape d)
    (Sampling.tape (gaussianReal 0 1) (d*d)) (law d) :=
  (show MeasurePreserving (qr d) (input d) (law d) from ⟨measurableQR d,rfl⟩).comp
    (TapeLayout.blocksLaw (gaussianReal 0 1) d d)

end SeparatedGMM.HaarGS
