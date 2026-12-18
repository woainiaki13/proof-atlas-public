import SeparatedGMM.MachineGridTest
import SeparatedGMM.MachineNearestScalar
import SeparatedGMM.MachineBasinRegisters
import SeparatedGMM.MachineAffineFrame
import SeparatedGMM.MachineAffineGram

/-! For two stored rotated endpoints, subtract their real and imaginary signal
coordinates and interleave them for the trained tensor test. The final two
source pointers are exactly the starts of the endpoint screening panels. -/
namespace SeparatedGMM.MachineGroupGraphSignal
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest MachineGaussianBatch
open TensorPhysicalArray MachineTensorNetwork MachineTensorRow MachinePairStats

def setup : List Atom := [.mov 1440 1432,.mov 1441 1433,.mov 1442 1432,.mov 1443 1433,
  .mov 1444 1212,.mov 1445 1203]
def ops : List Atom := [.sub 1444 1440 1441,.inc 1444,.sub 1444 1442 1443,.inc 1444,
  .inc 1440,.inc 1441,.inc 1442,.inc 1443]
def align := Stmt.seq (MachineNatural.add 1442 1203 1446) (MachineNatural.add 1443 1203 1446)
def code := Stmt.seq (block setup) (.seq align (countdown 1445 (block ops)))
def cost (r : ℕ) := 152*r+88

structure Frame (s t : State) (W r : ℕ) : Prop extends MachineBasinNearest.IO s t where
  regs : ∀ j, j<1440 ∨ 1446<j → t.ints j=s.ints j
  mem : ∀ j, j<W ∨ W+2*r≤j → t.reals j=s.reals j

theorem execute {d n r m} (xs : List Bool) (tape : Tape d n) (s : State) (x y : Point d)
    (h : (r+r)+m≤d) (A B W : ℕ) (ar : s.ints 1432=A) (br : s.ints 1433=B) (wr : s.ints 1212=W)
    (dim : s.ints 1203=r) (xa : reads s A x) (yb : reads s B y) (ax : A+d≤W) (bx : B+d≤W) :
    ∃ t, Executes xs tape code s t (cost r) ∧ Frame s t W r ∧
      t.ints 1442=A+(r+r) ∧ t.ints 1443=B+(r+r) ∧ Vector t W (signalDiff h x y) := by
  let a := runBlock setup s
  have ad : a.ints 1203=r := dim
  obtain ⟨b,eb,bp,bi,bd⟩ := MachineNatural.addExec xs tape 1442 1203 1446 a (by decide)
  obtain ⟨c,ec,cp,ci,cd⟩ := MachineNatural.addExec xs tape 1443 1203 1446 b (by decide)
  have bdim := (bi 1203 (by decide) (by decide)).trans ad
  rw [ad] at eb bp
  rw [bdim] at ec cp
  have cr (j : ℕ) (h1 : j≠1442) (h2 : j≠1443) (h3 : j≠1446) :=
    (ci j h3 h2).trans (bi j h3 h1)
  have regs (j : ℕ) (hj : j<1440 ∨ 1446<j) : c.ints j=s.ints j := by
    have ne (i : ℕ) (lo : 1440 ≤ i) (hi : i≤1446) : j≠i := by omega
    simp [cr j (by omega) (by omega) (by omega),a,setup,runBlock,Atom.act,setI,write,ne]
  have cc : c.reals=s.reals := cd.1.trans bd.1
  let inv (i : ℕ) (u : State) := Frame s u W i ∧
    u.ints 1440=A+i ∧ u.ints 1441=B+i ∧ u.ints 1442=A+r+i ∧ u.ints 1443=B+r+i ∧ u.ints 1444=W+2*i ∧
    (∀ j : Fin r,j.val < i → cell u W j=signalDiff h x y j)
  have initial : inv 0 c := by
    refine ⟨⟨⟨cd.2.2.1.trans bd.2.2.1,cd.2.2.2.1.trans bd.2.2.2.1,cd.2.2.2.2.trans bd.2.2.2.2,
      cd.2.1.trans bd.2.1⟩,regs,fun j _=>congrFun cc j⟩,?_,?_,?_,?_,?_,by simp⟩
    · rw [cr 1440 (by decide) (by decide) (by decide)]; simpa using ar
    · rw [cr 1441 (by decide) (by decide) (by decide)]; simpa using br
    · rw [ci 1442 (by decide) (by decide),bp]; simpa using congrArg (·+r) ar
    · rw [cp,bi _ (by decide) (by decide)]; simpa using congrArg (·+r) br
    · rw [cr 1444 (by decide) (by decide) (by decide)]; simpa using wr
  have count : c.ints 1445=r := (cr _ (by decide) (by decide) (by decide)).trans dim
  have each (i : ℕ) (hi : i<r) (u : State) (ok : inv i u) (_ : u.ints 1445=r-i) :
      ∃ t, Executes xs tape (block ops) (setI u 1445 (r-(i+1))) t 64 ∧ inv (i+1) t ∧ t.ints 1445=r-(i+1) := by
    let v := setI u 1445 (r-(i+1))
    let t := runBlock ops v
    obtain ⟨fr,p0,p1,p2,p3,p4,past⟩ := ok
    have unchanged (j : ℕ) (ne : j≠W+2*i) (ne' : j≠W+2*i+1) : t.reals j=u.reals j := by
      simp [t,v,ops,runBlock,Atom.act,MachineSigns.setR,setI,write,p4,ne,ne']
    have real_ : t.reals (W+2*i)=x ((Fin.castAdd m (Fin.castAdd r ⟨i,hi⟩)).castLE h)-
        y ((Fin.castAdd m (Fin.castAdd r ⟨i,hi⟩)).castLE h) := by
      simp [t,v,ops,runBlock,Atom.act,MachineSigns.setR,setI,write,realReg,p0,p1,p4]
      rw [fr.mem _ (Or.inl (by omega)),fr.mem _ (Or.inl (by omega))]
      exact congrArg₂ (·-·) (xa ⟨i,by omega⟩) (yb ⟨i,by omega⟩)
    have imag_ : t.reals (W+2*i+1)=x ((Fin.castAdd m (Fin.natAdd r ⟨i,hi⟩)).castLE h)-
        y ((Fin.castAdd m (Fin.natAdd r ⟨i,hi⟩)).castLE h) := by
      simp [t,v,ops,runBlock,Atom.act,MachineSigns.setR,setI,write,realReg,p2,p3,p4,
        show A+r+i≠W+2*i by omega,show B+r+i≠W+2*i by omega]
      rw [fr.mem _ (Or.inl (by omega)),fr.mem _ (Or.inl (by omega))]
      rw [Nat.add_right_comm A r i,Nat.add_right_comm B r i,Nat.add_assoc,Nat.add_assoc]
      exact congrArg₂ (·-·) (xa ⟨i+r,by omega⟩) (yb ⟨i+r,by omega⟩)
    have io' : IO u t := (show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans (runIO ops v)
    refine ⟨t,blockExec xs tape _ _,⟨⟨fr.toIO.trans io',?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · intro j hj
      have ne (z : ℕ) (lo : 1440≤z) (hi : z≤1446) : j≠z := by omega
      simp [t,v,ops,runBlock,Atom.act,setI,MachineSigns.setR,write,ne,fr.regs j hj]
    · intro j om
      exact (unchanged j (by omega) (by omega)).trans (fr.mem j (by omega))
    · simp +arith [t,v,ops,runBlock,Atom.act,setI,MachineSigns.setR,write,p0]
    · simp +arith [t,v,ops,runBlock,Atom.act,setI,MachineSigns.setR,write,p1]
    · simp +arith [t,v,ops,runBlock,Atom.act,setI,MachineSigns.setR,write,p2]
    · simp +arith [t,v,ops,runBlock,Atom.act,setI,MachineSigns.setR,write,p3]
    · simp +arith [t,v,ops,runBlock,Atom.act,setI,MachineSigns.setR,write,p4]
    · intro j hj
      by_cases eq : j.val=i
      · have ej : j=⟨i,hi⟩ := Fin.ext eq
        subst j
        apply Complex.ext
        · exact real_
        · exact imag_
      · have old := past j (by omega)
        apply Complex.ext
        · exact (unchanged _ (by omega) (by omega)).trans (congrArg Complex.re old)
        · exact (unchanged _ (by omega) (by omega)).trans (congrArg Complex.im old)
    · simp [t,v,ops,runBlock,Atom.act,setI,MachineSigns.setR,write]
  obtain ⟨t,loop,⟨fr,_,_,ap,bp',_,vals⟩,_⟩ := MachineLoop.invariant xs tape (block ops) 1445 r 64 inv each
    0 (Nat.zero_le _) c initial (by simpa using count)
  refine ⟨t,?_,fr,by rw [ap]; omega,by rw [bp']; omega,fun j=>vals j j.isLt⟩
  convert (blockExec xs tape setup s).seq ((eb.seq ec).seq loop) using 1
  change 152*r+88=48+(_+_); simp only [Nat.sub_zero]; omega

end SeparatedGMM.MachineGroupGraphSignal
