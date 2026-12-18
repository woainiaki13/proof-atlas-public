import SeparatedGMM.MachineTrainingBatch
import SeparatedGMM.MachineJacobiPlane

/-! Connect the numeric matrix from the batch loop directly to the Jacobi
sweep's input predicate for this recursion level. -/
noncomputable section
namespace SeparatedGMM.MachineEmpiricalCovariance
open Machine MachineTensorRow MachineBilinearPlane MachineGramObservation TensorPacked Training TrainingArray
  RecursiveTraining JacobiLoop Capture

theorem entryEq {r j n} (c : Schedule) (old : Fin j → Batch r n)
    (hh : (RecursiveTraining.run c j old).1≤c.width+1) (cap invN : ℝ) (row : TrainingViews.View r)
    (i k : Fin (r*(RecursiveTraining.run c j old).1)) :
    term (trained c old) hh cap invN row i k=invN • sampleEntry cap (fun w=>(RecursiveTraining.run c j old).2.eval w) row i k := by
  rcases row with _|⟨w,z⟩
  · simp [MachineGramObservation.term,sampleEntry]
  have p (a : V (Fin r)) : lifted (trained c old) hh a=flattenFeature a ((RecursiveTraining.run c j old).2.eval a) := by
    unfold lifted
    apply congrArg (flattenFeature a)
    funext i; exact packedCoord c old a rfl hh i
  simp only [MachineGramObservation.term,sampleEntry,p,gramValue,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem stored {r j n N} (c : Schedule) (old : Fin j → Batch r n)
    (hh : (RecursiveTraining.run c j old).1≤c.width+1) (hd : 2≤r*(RecursiveTraining.run c j old).1)
    (t : Batch r N) (s : Machine.State) (A : ℕ)
    (acc : plane s A (fun i k=>∑ a,term (trained c old) hh c.clip (N:ℝ)⁻¹ (t a) i k)) :
    MachineJacobiPlane.Stored s A (asMatrix (covariance (RecursiveTraining.run c j old).2 hd c t)) := by
  intro i k
  have eq := acc (ix hd i) (ix hd k)
  have dim : 2+(r*(RecursiveTraining.run c j old).1-2)=r*(RecursiveTraining.run c j old).1 := by omega
  have machine : MachineJacobiStride.word s (MachineJacobiPlane.address A i k)=cell s A
      ((ix hd i).val*(r*(RecursiveTraining.run c j old).1)+(ix hd k).val) := by
    unfold MachineJacobiPlane.address MachineJacobiPlane.index MachineJacobiPivot.width cell
    simp only [dim]; rfl
  rw [machine,eq,covarianceEq]
  simp only [entryEq,Finset.smul_sum]

end SeparatedGMM.MachineEmpiricalCovariance
