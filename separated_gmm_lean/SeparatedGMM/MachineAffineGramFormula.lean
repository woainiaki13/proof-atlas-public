import SeparatedGMM.AffineReference

/-! Coordinate formulas used by the bounded arithmetic loops, with zero
residuals represented by zero rows just as in Mathlib's Gram–Schmidt. -/
noncomputable section
namespace SeparatedGMM.MachineAffineGramFormula
open Matrix InnerProductSpace AffineFit
open scoped BigOperators Matrix

def prefixIndices (p i : ℕ) := Finset.univ.filter (fun j : Fin p => j.val < i)
def residual {p D : ℕ} (q : Fin p → Point D) (z : Point D) (i : ℕ) : Point D :=
  fun j => z j-∑ a ∈ prefixIndices p i, (q a ⬝ᵥ z)*q a j

@[simp] theorem residualZero {p D} (q : Fin p → Point D) (z : Point D) :
    residual q z 0=z := by funext j; simp [residual,prefixIndices]

theorem residualStep {p D} (q : Fin p → Point D) (z : Point D) (i : Fin p) :
    residual q z (i.val+1)=fun j=>residual q z i.val j - (q i ⬝ᵥ z)*q i j := by
  have eq : prefixIndices p (i.val+1)=insert i (prefixIndices p i.val) := by
    ext a; simp [prefixIndices,Fin.ext_iff]; omega
  have ne : i∉prefixIndices p i.val := by simp [prefixIndices]
  funext j
  simp only [residual,eq,Finset.sum_insert ne]
  ring

/-- The previously normalized rows may vanish. Their dot products still supply
the correct coefficients of all the terms in the Gram–Schmidt recurrence. -/
theorem residualEq {p D} (A : Matrix (Fin D) (Fin p) ℝ) (i : Fin p) :
    residual (fittedRows A) (A.col i) i.val =
      WithLp.ofLp (gramSchmidt ℝ (sketchColumns A) i) := by
  let f := sketchColumns A
  have gram := eq_sub_of_add_eq (gramSchmidt_def'' ℝ f i).symm
  have ids : prefixIndices p i.val=Finset.Iio i := by
    ext j; simp only [prefixIndices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]; rfl
  have coeff (j : Fin p) :
      (fittedRows A j ⬝ᵥ A.col i) =
        ‖gramSchmidt ℝ f j‖⁻¹ * inner ℝ (gramSchmidt ℝ f j) (f i) := by
    change (WithLp.ofLp (gramSchmidtNormed ℝ f j) ⬝ᵥ WithLp.ofLp (f i))=_
    rw [←inner_dot,gramSchmidtNormed,real_inner_smul_left]; rfl
  funext b
  change _=gramSchmidt ℝ f i b
  conv_rhs => rw [gram]
  simp only [PiLp.sub_apply]
  change (A.col i b)-_=(A.col i b)-_
  congr 1
  rw [ids,show ∀ (u : Fin p → AffineFit.E (Fin D)), (∑ j ∈ Finset.Iio i, u j) b = ∑ j ∈ Finset.Iio i, u j b from fun u => map_sum (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin D => ℝ) b) u (Finset.Iio i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff]
  change (_ * _) *((‖gramSchmidt ℝ f j‖⁻¹:ℝ)*gramSchmidt ℝ f j b)=_
  change (_ * _) * (_ * _) = (inner ℝ (gramSchmidt ℝ f j) (f i) / ‖gramSchmidt ℝ f j‖^2)*_
  simp only [div_eq_mul_inv,pow_two,_root_.mul_inv_rev]
  ring

def magnitude {D} (x : Point D) := Real.sqrt (x ⬝ᵥ x)
def normalize {D} (x : Point D) : Point D := fun i=>(magnitude x)⁻¹*x i

theorem magnitudeEq {D} (v : AffineFit.E (Fin D)) : magnitude (WithLp.ofLp v)=‖v‖ := by
  rw [magnitude,←inner_dot,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem normalizedResidual {D p} (A : Matrix (Fin D) (Fin p) ℝ) (i : Fin p) :
    normalize (residual (fittedRows A) (A.col i) i.val)=fittedRows A i := by
  rw [residualEq]
  ext j
  rw [normalize,magnitudeEq]
  rfl

end SeparatedGMM.MachineAffineGramFormula
