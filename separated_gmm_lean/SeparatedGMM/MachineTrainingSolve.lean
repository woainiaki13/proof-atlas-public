import SeparatedGMM.MachineJacobiTraining
import SeparatedGMM.TensorProgram
import SeparatedGMM.MachineUpperFrame

/-! Agreement of the physical Jacobi solver with the basis entries consumed
by the compact feature recursion and the serialized coefficient table. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineTrainingSolve
open Training RecursiveTraining JacobiLoop Machine
open MachineJacobiPlane (Stored address)
open MachineJacobiStride (word)

theorem executeRaw {d l r j h N} (xs : List Bool) (tape : Tape d l) (s : State)
    (f : Features r j h) (hd : 2≤r*h) (c : Schedule) (batch : Batch r N) (a u : ℕ)
    (al : 22<a) (ul : 22<u) (sep : a+2*((r*h)*(r*h))≤u ∨ u+2*((r*h)*(r*h))≤a)
    (gram : Stored s a (asMatrix (covariance f hd c batch)))
    (un : s.ints 699=u) (an : s.ints 701=a) (dim : s.ints 700=r*h) (level : s.ints 697=c.sweeps) :
    ∃ t k, MachineCompiler.Executes xs tape MachineJacobiTraining.code s t k ∧
      k≤MachineJacobiTraining.cap (r*h) a u c.sweeps ∧ MachineJacobiTraining.Frame s t a u (r*h) ∧
      (∀ i, t.reals (address a i i)=(solve f hd c batch).2 i) ∧
      (∀ i j, word t (address u i j)=(solve f hd c batch).1 j i) := by
  have eq : MachineJacobiPivot.width (r*h-2)=r*h := by unfold MachineJacobiPivot.width;omega
  let A := asMatrix (covariance f hd c batch)
  have herm : Hermitian A := TrainingViews.physicalHermitian (compactFeature f hd) c.clip batch
  obtain ⟨t,k,ex,bd,fr,weights,cols⟩ := MachineJacobiTraining.outputAgreement xs tape s A herm a u c.sweeps al ul
    (by rwa [eq]) gram un an (by rwa [eq]) level
  exact ⟨t,k,ex,eq ▸ bd,eq ▸ fr,weights,fun i j => cols j i⟩

theorem execute {d l r j h N} (xs : List Bool) (tape : Tape d l) (s : State)
    (f : Features r j h) (hd : 2≤r*h) (c : Schedule) (batch : Batch r N) (a u : ℕ)
    (al : 22<a) (ul : 22<u) (sep : a+2*((r*h)*(r*h))≤u ∨ u+2*((r*h)*(r*h))≤a)
    (gram : Stored s a (asMatrix (covariance f hd c batch)))
    (un : s.ints 699=u) (an : s.ints 701=a) (dim : s.ints 700=r*h) (level : s.ints 697=c.sweeps) :
    ∃ t k, MachineCompiler.Executes xs tape MachineJacobiTraining.code s t k ∧
      k≤MachineJacobiTraining.cap (r*h) a u c.sweeps ∧ MachineJacobiTraining.Frame s t a u (r*h) ∧
      (∀ i, t.reals (address a i i)=(solve f hd c batch).2 i) ∧
      (∀ S : Finset (Fin (2+(r*h-2))), ∀ b i p, conj (word t
        (address u ((slots r h hd).symm (i,p)) (name S b)))=
          TensorProgram.jacobiCoeff hd (solve f hd c batch).1 S b i p) := by
  obtain ⟨t,k,ex,bd,fr,weights,cols⟩ := executeRaw xs tape s f hd c batch a u al ul sep gram un an dim level
  exact ⟨t,k,ex,bd,fr,weights,fun S b i p => congrArg conj (cols ((slots r h hd).symm (i,p)) (name S b))⟩

/-- All permanent public schedule registers remain live across the full solver. -/
theorem keepSchedule {d l c} {xs : List Bool} {tape : Tape d l} {s t : Machine.State}
    (ex : MachineCompiler.Executes xs tape MachineJacobiTraining.code s t c) {j : ℕ} (hi : 840≤j) :
    t.ints j=s.ints j := MachineUpperFrame.keep ex (bound:=840) (by decide) hi

end SeparatedGMM.MachineTrainingSolve
