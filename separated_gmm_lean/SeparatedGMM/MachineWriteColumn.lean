import SeparatedGMM.MachinePackColumn
import SeparatedGMM.MachineColumnCount

/-! The true branch of the retained-column scan packs a column and advances
the dense slab destination. The false branch leaves its pointer untouched. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineWriteColumn
open Machine MachineInput MachineCompiler MachineSigns MachineGaussianBatch MachineTensorRow

def setup : List Assignment := [.copy 70 46,.copy 71 47,.copy 72 43,.copy 73 42,.copy 74 44,.copy 75 41]
def code := Stmt.seq (assignments setup) (.seq MachinePackColumn.code (.prim (.icopy 47 71) rfl))
def cost (r h K span : ℕ) := 48+((MachinePackColumn.per h K span+24)*r+8)+8
structure Shape (s : State) (r h K span : ℕ) : Prop where
  rreg : s.ints 41=r
  hreg : s.ints 42=h
  stride : s.ints 43=span
  pad : s.ints 44=2*(K-h)

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (r h K S P span : ℕ)
    (shape : Shape s r h K span) (src : s.ints 46=S) (dst : s.ints 47=P) (hh : h≤K) (pd : 0<P)
    (z : s.reals 0=0) (read : ∀ (i : Fin r) (k : Fin h),S+(i.val*h+k.val)*span+1<P) :
    ∃ t, Executes xs tape code s t (cost r h K span) ∧ t.ints 47=P+2*(r*K) ∧ MachinePackColumn.slab (r:=r) (h:=h) s t S P K span ∧
      (∀ j,j<50 → j≠47 → t.ints j=s.ints j) ∧ (∀ j,j<P ∨ P+2*(r*K)≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s setup
  have ai (j : ℕ) (hj : j<50) : a.ints j=s.ints j := by
    have ne (m : ℕ) (hi : 70≤m) : j≠m := by omega
    simp [a,setup,assigned,Assignment.act,setI,write,ne 70 (by decide),ne 71 (by decide),ne 72 (by decide),
      ne 73 (by decide),ne 74 (by decide),ne 75 (by decide)]
  have bank : MachinePackColumn.Bank a S P h K span := by
    constructor <;> simp [a,setup,assigned,Assignment.act,setI,write,src,dst,shape.stride,shape.hreg,shape.pad]
  have cnt : a.ints 75=r := by simpa [a,setup,assigned,Assignment.act,setI,write] using shape.rreg
  obtain ⟨b,run,out,f⟩ := MachinePackColumn.execute xs tape r a S P h K span bank cnt hh pd z read
  let t := setI b 47 (b.ints 71)
  have cp : Executes xs tape (.prim (.icopy 47 71) rfl) b t 8 := .prim rfl
  refine ⟨t,?_,by simpa [t,setI,write] using f.bank.dst,out,?_,f.reals,f.samples,f.coins,f.output⟩
  · exact (assignmentsExec xs tape setup s).seq (run.seq cp)
  · intro j hj h47; simp [t,setI,write,h47,f.regs j hj,ai j hj]

end SeparatedGMM.MachineWriteColumn
