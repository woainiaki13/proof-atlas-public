import SeparatedGMM.MachineAnnulusTable

/-! A charged copy from a selected membership row into its output slot. -/
namespace SeparatedGMM.MachineAnnulusCopy
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch

def body := Stmt.seq (.prim (.copy 423 416) rfl) (assignments [.inc 416,.inc 423])
def command := countdown 418 body

theorem copyExec {d n l} (xs : List Bool) (tape : Tape d n) (s : State) (len : s.ints 418=l)
    (addr : s.ints 416+l≤s.ints 423) :
    ∃ t, Executes xs tape command s t (48*l+8) ∧
      (∀ i<l, t.reals (s.ints 423+i)=s.reals (s.ints 416+i)) ∧
      (∀ z, z<s.ints 423 ∨ s.ints 423+l≤z → t.reals z=s.reals z) ∧ t.ints 423=s.ints 423+l ∧
      (∀ j, j≠416 → j≠418 → j≠423 → t.ints j=s.ints j) ∧ MachineAnnulusScan.IO s t := by
  induction l generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 418) len,fun _ hi=>by omega,fun _ _=>rfl,rfl,fun _ _ _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  | succ l ih =>
    let a := setI s 418 l
    let b := setR a 423 (a.reals (a.ints 416))
    let e := assigned b [.inc 416,.inc 423]
    have dec_ : Executes xs tape (.prim (.dec 418) rfl) s a 8 := by apply Executes.prim; simp [a,Machine.step,place,setI,len]
    have cell : Executes xs tape (.prim (.copy 423 416) rfl) a b 8 := .prim rfl
    have ptr : e.ints 423=s.ints 423+1 := rfl
    have src : e.ints 416=s.ints 416+1 := rfl
    have mem (z : ℕ) (p : z≠s.ints 423) : e.reals z=s.reals z := by
      change write s.reals (s.ints 423) _ z=_; simp [write,p]
    obtain ⟨t,ex,vals,keep,p,regs,io⟩ := ih e rfl (by omega)
    have nz : ¬(Guard.zero 418).holds s := by change s.ints 418≠0; omega
    refine ⟨t,?_,?_,fun z hz=>(keep _ (by omega)).trans (mem _ (by omega)),by omega,?_,
      ⟨io.samples,io.coins,io.inputPos,io.output⟩⟩
    · convert Executes.untilIter nz (dec_.seq (cell.seq (assignmentsExec xs tape [.inc 416,.inc 423] b))) ex using 1
      change _=8+(8+(8+16))+8+(48*l+8); omega
    · intro i hi; cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [keep _ (Or.inl (by omega))]; change write s.reals (s.ints 423) (s.reals (s.ints 416)) (s.ints 423)=_
        simp [write]
      | succ i =>
        have v := vals i (by omega)
        rw [ptr,src,mem _ (by omega)] at v
        simpa +arith using v
    · intro u v w zz
      simpa [e,b,a,assigned,Assignment.act,setR,setI,write,v,w,zz] using regs u v w zz

end SeparatedGMM.MachineAnnulusCopy
