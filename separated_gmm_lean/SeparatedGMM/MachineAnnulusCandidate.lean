import SeparatedGMM.MachineAnnulusComponent
import SeparatedGMM.MachineAnnulusNode
import SeparatedGMM.LowInitializer

/-! A threshold/root candidate is computed and annulus-tested in one execution.
The radius can address an observed pair distance directly in the input matrix. -/
namespace SeparatedGMM.MachineAnnulusCandidate
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusScan MachineAnnulusWitness MachineAnnulusFloodSweep MachineAnnulusFloodTurns

def prepare : List Assignment := [.copy 358 366,.copy 357 367,.copy 353 383]
def command := Stmt.seq MachineAnnulusComponent.command (.seq (assignments prepare) MachineAnnulusNode.command)
def budget (m : ℕ) := MachineAnnulusComponent.budget m+24+MachineAnnulusNode.rowBudget m*m+32

theorem orientBounds {m} (A : Addresses m) (i : ℕ) :
    (orientation A i).mat=A.mat ∧ ((orientation A i).old=A.old ∨ (orientation A i).old=A.dest) ∧
      ((orientation A i).dest=A.old ∨ (orientation A i).dest=A.dest) := by
  induction i with
  | zero => exact ⟨rfl,Or.inl rfl,Or.inr rfl⟩
  | succ i ih => exact ⟨ih.1,ih.2.2,ih.2.1⟩

theorem candidateExec {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Addresses m) (X : Fin m → E) (r : ℝ) (root : Fin m) (w : ℕ)
    (h : Raw s A (fun i j=>dist (X i) (X j)) r) (seed : s.ints 369=A.old+root)
    (factor : Protected A (s.ints 383)) (scale : s.reals (s.ints 383)=3*(w:ℝ)) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget m ∧
      (t.ints 360=0 ↔ LowInitializer.passes X w (LowInitializer.node X r root)) ∧
      (∀ i : Fin m, t.reals (t.ints 367+i)=mask (LowInitializer.node X r root) i) ∧
      (t.ints 367=A.old ∨ t.ints 367=A.dest) ∧ MachineAnnulusFloodTurns.Frame s t A := by
  let D (i j : Fin m) := dist (X i) (X j)
  let U := LowInitializer.node X r root
  have enc : MachineAnnulusComponent.Encodes (LowInitializer.graph X r) D r := by
    intro i j ne; change _ ↔ i≠j ∧ _; simp [ne,D]
  obtain ⟨b,bc,ex,cap,members,fr,raw⟩ :=
    MachineAnnulusComponent.componentRawExec xs tape s A _ D r root enc h seed
  let a := assigned b prepare
  have orient := orientBounds A m
  have lo : 8≤b.ints 367 := by
    rw [raw.old]; have := (orientation A m).oldMatrix; have := (orientation A m).matLow; omega
  have base : b.ints 366=A.mat := raw.matrix.trans orient.1
  have ptr : b.ints 383=s.ints 383 := fr.stable 383 (by omega)
  have aa : MachineAnnulusNode.Data a w U := by
    refine ⟨raw.count,lo,?_,members,?_⟩
    · change 8≤b.ints 383; rw [ptr]; exact factor.1
    · change b.reals (b.ints 383)=_; rw [ptr,fr.memory _ factor,scale]
  have matrix (i j : Fin m) : a.reals (a.ints 358+i.val*m+j)=D i j := by
    change b.reals (b.ints 366+i.val*m+j)=_; rw [raw.matrix,raw.values]
  obtain ⟨t,c,ex',cap',rej,mem,io,ints,bit⟩ := MachineAnnulusNode.rejectFrameExec xs tape a D w U aa
    (show 8≤b.ints 366 by rw [base]; exact A.matLow) matrix
  have active : t.ints 367=b.ints 367 := ints 367 (by omega)
  have ai (j : ℕ) (hj : j<340 ∨ 375<j) : a.ints j=b.ints j := by
    simp [a,prepare,assigned,Assignment.act,setI,write,show j≠358 by omega,show j≠357 by omega,show j≠353 by omega]
  refine ⟨t,bc+(24+c),ex.seq ((assignmentsExec xs tape prepare b).seq ex'),by unfold budget; omega,?_,?_,?_,
    ⟨⟨io.samples.trans fr.samples,io.coins.trans fr.coins,io.inputPos.trans fr.inputPos,io.output.trans fr.output⟩,fun j hj=>(ints _ (by omega)).trans ((ai _ hj).trans (fr.stable _ hj)),
    fun j hj=>(mem j hj.1).trans (fr.memory j hj)⟩⟩
  · change t.ints 360=0 ↔ ¬Annulus.rejected D w U
    rw [←rej]; omega
  · intro i; rw [active,mem _ (by omega)]; exact members i
  · rw [active,raw.old]; exact orient.2.1

end SeparatedGMM.MachineAnnulusCandidate
