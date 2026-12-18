import SeparatedGMM.MachineTensorNorm

/-! Produce the squared norm of each interleaved complex entry. This fills
the Jacobi pivot score array before its diagonal is overwritten by -1. -/
noncomputable section
namespace SeparatedGMM.MachineEntryScores
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorRow

def advance : List Assignment := [.inc 50,.inc 50,.inc 51,.inc 51,.inc 52]
def body := Stmt.seq (.prim (.mul 53 50 50) rfl) (.seq (.prim (.mul 54 51 51) rfl)
  (.seq (.prim (.add 52 53 54) rfl) (assignments advance)))
def code := countdown 56 body
theorem execute {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State) (A B : ℕ)
    (cnt : s.ints 56=m) (ar : s.ints 50=A) (ai : s.ints 51=A+1) (bp : s.ints 52=B)
    (tmp : s.ints 53=0) (tmp' : s.ints 54=1) (lo : 30≤A) (safe : A+2*m≤B) :
    ∃ t, Executes xs tape code s t (88*m+8) ∧ (∀ i : Fin m,t.reals (B+i)=‖cell s A i‖^2) ∧
      (∀ j, 2≤j → (j<B ∨ B+m≤j) → t.reals j=s.reals j) ∧
      (∀ j,j<50 → t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing s A B with
  | zero=>exact ⟨s,.untilDone (s:=s) (g:=.zero 56) cnt,fun i=>Fin.elim0 i,fun _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih=>
    let a := setI s 56 m
    let b := setR a 53 (s.reals A*s.reals A)
    let c := setR b 54 (s.reals (A+1)*s.reals (A+1))
    let u := setR c 52 (s.reals A*s.reals A+s.reals (A+1)*s.reals (A+1))
    let v := assigned u advance
    have dec_ : Executes xs tape (.prim (.dec 56) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,cnt]
    have r1 : Executes xs tape (.prim (.mul 53 50 50) rfl) a b 8 := by apply Executes.prim; simp [Machine.step,place,b,a,setR,setI,write,ar]
    have r2 : Executes xs tape (.prim (.mul 54 51 51) rfl) b c 8 := by
      apply Executes.prim; simp [Machine.step,place,c,b,a,setR,setI,write,ai,tmp,show A+1≠0 by omega]
    have r3 : Executes xs tape (.prim (.add 52 53 54) rfl) c u 8 := by
      apply Executes.prim; simp [Machine.step,place,u,c,b,a,setR,setI,write,tmp,tmp']
    have fr (j : ℕ) (lj : 2≤j) (nj : j≠B) : v.reals j=s.reals j := by
      change u.reals j=s.reals j
      simp [u,c,b,a,setR,setI,write,tmp,tmp',bp,nj,show j≠0 by omega,show j≠1 by omega]
    have vi (j : ℕ) (hj : j<50) : v.ints j=s.ints j := by
      simp [v,u,c,b,a,setR,setI,advance,assigned,Assignment.act,write,show j≠50 by omega,show j≠51 by omega,
        show j≠52 by omega,show j≠56 by omega]
    have vals : v.ints 56=m ∧ v.ints 50=A+2 ∧ v.ints 51=(A+2)+1 ∧ v.ints 52=B+1 ∧ v.ints 53=0 ∧ v.ints 54=1 := by
      simp [v,u,c,b,a,setR,setI,advance,assigned,Assignment.act,write,ar,ai,bp,tmp,tmp']
    obtain ⟨a56,a50,a51,a52,a53,a54⟩ := vals
    obtain ⟨t,run,out,frame,regs,ts,tc,to_⟩ := ih v (A+2) (B+1) a56 a50 a51 a52 a53 a54 (by omega) (by omega)
    have nz : ¬(Guard.zero 56).holds s := by change s.ints 56≠0; omega
    refine ⟨t,?_,?_,fun j lj esc=>(frame j lj (by omega)).trans (fr j lj (by omega)),
      fun j hj=>(regs j hj).trans (vi j hj),ts,tc,to_⟩
    · have cmd : Executes xs tape body a v 64 := r1.seq (r2.seq (r3.seq (assignmentsExec xs tape advance u)))
      convert Executes.untilIter nz (dec_.seq cmd) run using 1; omega
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · change t.reals (B+0)=‖cell s A 0‖^2
        rw [Nat.add_zero,frame B (by omega) (Or.inl (by omega))]
        change u.reals B=_
        simp [u,c,b,a,setI,setR,write,bp,cell,atCell,Complex.sq_norm,Complex.normSq_apply]
      · change t.reals (B+(j.val+1))=‖cell s A (j.val+1)‖^2
        rw [show B+(j.val+1)=B+1+j.val by omega,out]
        have same : cell v (A+2) j=cell s A (j.val+1) := by
          unfold cell atCell
          rw [fr _ (by omega) (by omega),fr _ (by omega) (by omega)]
          congr 2 <;> omega
        rw [same]

end SeparatedGMM.MachineEntryScores
