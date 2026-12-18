import SeparatedGMM.MachineAffineDistanceRow
import SeparatedGMM.MachineSchedule

/-! All pairwise Euclidean distances of a row-major projected observation
batch. The two counted loops use the same program for every public shape,
including dimension zero or an empty batch. -/
namespace SeparatedGMM.MachineAffineDistance
open Machine MachineCompiler MachineInput MachineOutput MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (apart inVec)
open MachineAffineDistanceRow

def rowSetup : List Assignment := [.copy 301 280,.copy 288 282]
def one := Stmt.seq (assignments rowSetup) (.seq row (MachineNatural.add 284 281 289))
def setup : List Assignment := [.copy 284 280,.copy 286 283,.copy 287 282]
def code := Stmt.seq (assignments setup) (countdown 287 one)
def cost (p m : ℕ) := (rowCost p m+32*p+56)*m+32

structure Frame (s t : State) (dst cells : ℕ) : Prop where
  regs : ∀ j, j<284 → t.ints j=s.ints j
  mem : ∀ j, 9≤j → outside dst cells j → t.reals j=s.reals j
  io : Streams s t

theorem matrixExec {d n p m} (xs : List Bool) (tape : Tape d n) (s : State)
    (X : Fin m → Point p) (src dst : ℕ) (sl : 9≤src) (dl : 9≤dst)
    (sep : apart src (m*p) dst (m*m)) (data_ : ∀ i : Fin m,inVec s (src+i.val*p) (X i))
    (source : s.ints 280=src) (dim : s.ints 281=p) (size : s.ints 282=m) (output : s.ints 283=dst) :
    ∃ t, Executes xs tape code s t (cost p m) ∧
      (∀ i j : Fin m,t.reals (dst+i.val*m+j)=Parameters.dist₂ (X i) (X j)) ∧ Frame s t dst (m*m) := by
  let inv (i : ℕ) (u : State) := Frame s u dst (i*m) ∧ u.ints 284=src+i*p ∧ u.ints 286=dst+i*m ∧
    (∀ z : Fin m,z.val < i → ∀ j : Fin m,u.reals (dst+z.val*m+j)=Parameters.dist₂ (X z) (X j))
  let a := assigned s setup
  have init : inv 0 a := by
    refine ⟨⟨?_,fun _ _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩,?_,?_,by simp⟩
    · intro j hj
      have ne (i : ℕ) (h : 284 ≤ i) : j≠i := by omega
      simp [a,setup,assigned,Assignment.act,setI,write,ne]
    · simpa [a,setup,assigned,Assignment.act,setI,write] using source
    · simpa [a,setup,assigned,Assignment.act,setI,write] using output
  have each (i : ℕ) (hi : i<m) (u : State) (ok : inv i u) (_ : u.ints 287=m-i) :
      ∃ t, Executes xs tape one (setI u 287 (m-(i+1))) t (rowCost p m+32*p+32) ∧
        inv (i+1) t ∧ t.ints 287=m-(i+1) := by
    let ix : Fin m := ⟨i,hi⟩
    let q := setI u 287 (m-(i+1))
    let b := assigned q rowSetup
    obtain ⟨fr,left,at_,past⟩ := ok
    have bi (j : ℕ) (h1 : j≠287) (h2 : j≠288) (h3 : j≠301) : b.ints j=u.ints j := by
      simp [b,q,rowSetup,assigned,Assignment.act,setI,write,h1,h2,h3]
    have reg (j : ℕ) (hj : j<284) := (bi j (by omega) (by omega) (by omega)).trans (fr.regs j hj)
    have endX := Nat.mul_le_mul_right p hi
    have endD := Nat.mul_le_mul_right m hi
    rw [Nat.succ_mul] at endX endD
    have med (j : Fin m) : inVec b (src+j.val*p) (X j) := by
      intro k
      have e := Nat.mul_le_mul_right p j.isLt
      rw [Nat.succ_mul] at e
      exact (fr.mem _ (by omega) (by unfold apart outside at *; have := k.isLt; omega)).trans (data_ j k)
    have sr : b.ints 301=src := by
      change u.ints 280=src; exact (fr.regs _ (by decide)).trans source
    have ct : b.ints 288=m := by
      change u.ints 282=m; exact (fr.regs _ (by decide)).trans size
    have bd := (reg 281 (by decide)).trans dim
    obtain ⟨c,hc,vals,rc⟩ := rowExec xs tape b (X ix) X (src+i*p) src (dst+i*m) (by omega) sl
      (by omega) (by unfold apart at *; omega) (by unfold apart at *; omega) (med ix) med bd
      ((bi _ (by decide) (by decide) (by decide)).trans left) sr
      ((bi _ (by decide) (by decide) (by decide)).trans at_) ct
    have cd := (rc.regs 281 (by decide) (by decide) (by decide)).trans bd
    obtain ⟨t,ht,next,ti,td⟩ := MachineNatural.addExec xs tape 284 281 289 c (by decide)
    rw [cd] at ht next
    have run : Executes xs tape one q t (rowCost p m+32*p+32) := by
      convert (assignmentsExec xs tape rowSetup q).seq (hc.seq ht) using 1
      change _=8*2+(_+_); omega
    refine ⟨t,run,⟨⟨?_,?_,⟨td.2.2.1.trans (rc.io.samples.trans fr.io.samples),
      td.2.2.2.1.trans (rc.io.coins.trans fr.io.coins),td.2.2.2.2.trans (rc.io.output.trans fr.io.output),
      td.2.1.trans (rc.io.inputPos.trans fr.io.inputPos)⟩⟩,?_,?_,?_⟩,?_⟩
    · intro j hj
      exact (ti j (by omega) (by omega)).trans ((rc.regs j (by omega) (by omega) (by omega)).trans (reg j hj))
    · intro j hj om
      unfold outside at om
      rw [Nat.succ_mul] at om
      exact (congrFun td.1 j).trans ((rc.mem j hj (by unfold outside; omega)).trans (fr.mem j hj (by unfold outside; omega)))
    · rw [next,rc.regs _ (by decide) (by decide) (by decide),bi _ (by decide) (by decide) (by decide),
        left,Nat.succ_mul]; omega
    · rw [ti _ (by decide) (by decide),rc.out,Nat.succ_mul]; omega
    · intro z hz j
      rw [td.1]
      by_cases eq : z.val=i
      · simpa [show z=ix from Fin.ext eq,ix] using vals j
      have old := Nat.mul_le_mul_right m (show z.val+1 ≤ i by omega)
      rw [Nat.succ_mul] at old
      exact (rc.mem _ (by omega) (Or.inl (by have := j.isLt; omega))).trans (past z (by omega) j)
    · rw [ti _ (by decide) (by decide),rc.regs _ (by decide) (by decide) (by decide)]
      simp [b,q,rowSetup,assigned,Assignment.act,setI,write]
  have ac : a.ints 287=m := by simpa [a,setup,assigned,Assignment.act,setI,write] using size
  obtain ⟨t,ht,⟨fr,_,_,vals⟩,_⟩ := MachineLoop.invariant xs tape one 287 m (rowCost p m+32*p+32)
    inv each 0 (Nat.zero_le _) a init (by simpa using ac)
  refine ⟨t,?_,fun i=>vals i i.isLt,fr⟩
  convert (assignmentsExec xs tape setup s).seq ht using 1
  change (rowCost p m+32*p+56)*m+32=8*3+_
  simp only [Nat.sub_zero]; ring

theorem costFormula (p m : ℕ) : cost p m=(144*p+112)*m^2+(32*p+64)*m+32 := by
  change (((144*p+16+72+24)*m+8)+32*p+56)*m+32=_
  ring

def costExpr {v} (p m : MachineSchedule.Expr v) : MachineSchedule.Expr v :=
  let scan := MachineSchedule.Expr.plus (.times (.nat (MachineAffineScan.unitCost .squaredDistance+24)) p) (.nat 16)
  let r := MachineSchedule.Expr.plus (.times (.plus scan (.nat 96)) m) (.nat 8)
  .plus (.times (.plus (.plus r (.times (.nat 32) p)) (.nat 56)) m) (.nat 32)

theorem costExprEval {v} (x : Fin v → ℕ) (p m : MachineSchedule.Expr v) :
    (costExpr p m).eval x=cost (p.eval x) (m.eval x) := by
  simp only [costExpr,cost,rowCost,cellCost,MachineAffineMoments.reduceCost,MachineSchedule.Expr.eval]

end SeparatedGMM.MachineAffineDistance
