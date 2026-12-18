import SeparatedGMM.MachineAffineProjectRow
import SeparatedGMM.MachineSchedule

/-! Runtime loop over raw observations, writing the coordinates of their affine
projections into a separate row-major batch. Observations, origin and basis
rows stay in their original buffers throughout the computation. -/
namespace SeparatedGMM.MachineAffineProjectBatch
open Machine MachineCompiler MachineInput MachineOutput MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (apart inVec)
open MachineAffineProjectRow

def rowSetup : List Assignment := [.copy 300 277,.copy 288 278]
def one := Stmt.seq (assignments rowSetup) (.seq row (MachineNatural.add 284 281 289))
def setup : List Assignment := [.copy 284 280,.copy 286 283,.copy 287 282]
def code := Stmt.seq (assignments setup) (countdown 287 one)
def cost (D p m : ℕ) := (rowCost D p+32*D+56)*m+32

structure Frame (s t : State) (dst cells : ℕ) : Prop where
  regs : ∀ j, j<284 → t.ints j=s.ints j
  mem : ∀ j, 9≤j → outside dst cells j → t.reals j=s.reals j
  io : Streams s t

structure Layout (D p m : ℕ) where
  raw : ℕ
  origin : ℕ
  basis : ℕ
  dst : ℕ
  rawLo : 9≤raw
  originLo : 9≤origin
  basisLo : 9≤basis
  dstLo : 9≤dst
  rawApart : apart raw (m*D) dst (m*p)
  originApart : apart origin D dst (m*p)
  basisApart : apart basis (p*D) dst (m*p)

structure Registers {D p m} (L : Layout D p m) (s : State) : Prop where
  basis : s.ints 277=L.basis
  width : s.ints 278=p
  origin : s.ints 279=L.origin
  source : s.ints 280=L.raw
  dim : s.ints 281=D
  size : s.ints 282=m
  output : s.ints 283=L.dst

theorem batchExec {d n D p m} (xs : List Bool) (tape : Tape d n) (s : State)
    (X : Fin m → Point D) (U : Matrix (Fin p) (Fin D) ℝ) (o : Point D) (L : Layout D p m)
    (data_ : ∀ i : Fin m,inVec s (L.raw+i.val*D) (X i))
    (basis : ∀ i : Fin p,inVec s (L.basis+i.val*D) (U i))
    (origin : inVec s L.origin o) (h : Registers L s) :
    ∃ t, Executes xs tape code s t (cost D p m) ∧
      (∀ i : Fin m,inVec t (L.dst+i.val*p) (AffineFit.project U o (X i))) ∧ Frame s t L.dst (m*p) := by
  let inv (i : ℕ) (u : State) := Frame s u L.dst (i*p) ∧ u.ints 284=L.raw+i*D ∧ u.ints 286=L.dst+i*p ∧
    (∀ z : Fin m,z.val < i → inVec u (L.dst+z.val*p) (AffineFit.project U o (X z)))
  let a := assigned s setup
  have init : inv 0 a := by
    refine ⟨⟨?_,fun _ _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩,?_,?_,by simp⟩
    · intro j hj
      have ne (i : ℕ) (h : 284 ≤ i) : j≠i := by omega
      simp [a,setup,assigned,Assignment.act,setI,write,ne]
    · simpa [a,setup,assigned,Assignment.act,setI,write] using h.source
    · simpa [a,setup,assigned,Assignment.act,setI,write] using h.output
  have each (i : ℕ) (hi : i<m) (u : State) (ok : inv i u) (_ : u.ints 287=m-i) :
      ∃ t, Executes xs tape one (setI u 287 (m-(i+1))) t (rowCost D p+32*D+32) ∧
        inv (i+1) t ∧ t.ints 287=m-(i+1) := by
    let ix : Fin m := ⟨i,hi⟩
    let q := setI u 287 (m-(i+1))
    let b := assigned q rowSetup
    obtain ⟨fr,left,at_,past⟩ := ok
    have bi (j : ℕ) (h1 : j≠287) (h2 : j≠288) (h3 : j≠300) : b.ints j=u.ints j := by
      simp [b,q,rowSetup,assigned,Assignment.act,setI,write,h1,h2,h3]
    have reg (j : ℕ) (hj : j<284) := (bi j (by omega) (by omega) (by omega)).trans (fr.regs j hj)
    have endX := Nat.mul_le_mul_right D hi
    have endD := Nat.mul_le_mul_right p hi
    rw [Nat.succ_mul] at endX endD
    have earlier {base len : ℕ} (sep : apart base len L.dst (m*p)) {j : ℕ} (offset : j<len) :
        outside L.dst (i*p) (base+j) := by unfold apart outside at *; omega
    have med : inVec b (L.raw+i*D) (X ix) := by
      intro k
      exact (fr.mem _ (by have := L.rawLo; omega) (by
        rw [Nat.add_assoc]; exact earlier L.rawApart (by have := k.isLt; omega))).trans (data_ ix k)
    have bas (j : Fin p) : inVec b (L.basis+j.val*D) (U j) := by
      intro k
      have e := Nat.mul_le_mul_right D j.isLt
      rw [Nat.succ_mul] at e
      exact (fr.mem _ (by have := L.basisLo; omega) (by
        rw [Nat.add_assoc]; exact earlier L.basisApart (by have := k.isLt; omega))).trans (basis j k)
    have orig : inVec b L.origin o := fun j=>
      (fr.mem _ (by have := L.originLo; omega) (earlier L.originApart j.isLt)).trans (origin j)
    have sr : b.ints 300=L.basis := by
      change u.ints 277=L.basis; exact (fr.regs _ (by decide)).trans h.basis
    have ct : b.ints 288=p := by
      change u.ints 278=p; exact (fr.regs _ (by decide)).trans h.width
    have bd := (reg 281 (by decide)).trans h.dim
    have slide {base len a w : ℕ} (sep : apart base len L.dst (m*p)) (bound : a+w≤len) :
        apart (base+a) w (L.dst+i*p) p := by unfold apart at *; omega
    have window {base len : ℕ} (sep : apart base len L.dst (m*p)) : apart base len (L.dst+i*p) p := by
      unfold apart at *; omega
    obtain ⟨c,hc,vals,rc⟩ := rowExec xs tape b (X ix) o U (L.raw+i*D) L.origin L.basis (L.dst+i*p)
      (by have := L.rawLo; omega) L.originLo L.basisLo (by have := L.dstLo; omega)
      (slide L.rawApart endX) (window L.originApart) (window L.basisApart) med orig bas bd
      ((bi _ (by decide) (by decide) (by decide)).trans left) ((reg _ (by decide)).trans h.origin) sr
      ((bi _ (by decide) (by decide) (by decide)).trans at_) ct
    have cd := (rc.regs 281 (by decide) (by decide) (by decide)).trans bd
    obtain ⟨t,ht,next,ti,td⟩ := MachineNatural.addExec xs tape 284 281 289 c (by decide)
    rw [cd] at ht next
    have run : Executes xs tape one q t (rowCost D p+32*D+32) := by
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
      · have v : c.reals (L.dst+i*p+j)=AffineFit.project U o (X ix) j := vals j
        simpa [show z=ix from Fin.ext eq,ix] using v
      have old := Nat.mul_le_mul_right p (show z.val+1 ≤ i by omega)
      rw [Nat.succ_mul] at old
      exact (rc.mem _ (by have := L.dstLo; omega) (Or.inl (by have := j.isLt; omega))).trans (past z (by omega) j)
    · rw [ti _ (by decide) (by decide),rc.regs _ (by decide) (by decide) (by decide)]
      simp [b,q,rowSetup,assigned,Assignment.act,setI,write]
  have ac : a.ints 287=m := by simpa [a,setup,assigned,Assignment.act,setI,write] using h.size
  obtain ⟨t,ht,⟨fr,_,_,vals⟩,_⟩ := MachineLoop.invariant xs tape one 287 m (rowCost D p+32*D+32)
    inv each 0 (Nat.zero_le _) a init (by simpa using ac)
  refine ⟨t,?_,fun i=>vals i i.isLt,fr⟩
  convert (assignmentsExec xs tape setup s).seq ht using 1
  change (rowCost D p+32*D+56)*m+32=8*3+_
  simp only [Nat.sub_zero]; ring

theorem costFormula (D p m : ℕ) : cost D p m=(120*D+104)*p*m+(32*D+64)*m+32 := by
  change (((120*D+16+64+24)*p+8)+32*D+56)*m+32=_
  ring

def costExpr {v} (D p m : MachineSchedule.Expr v) : MachineSchedule.Expr v :=
  let r := MachineSchedule.Expr.plus (.times (.plus (.times (.nat 120) D) (.nat 104)) p) (.nat 8)
  .plus (.times (.plus (.plus r (.times (.nat 32) D)) (.nat 56)) m) (.nat 32)

theorem costExprEval {v} (x : Fin v → ℕ) (D p m : MachineSchedule.Expr v) :
    (costExpr D p m).eval x=cost (D.eval x) (p.eval x) (m.eval x) := by
  rw [costFormula]
  simp only [costExpr,MachineSchedule.Expr.eval]
  ring

end SeparatedGMM.MachineAffineProjectBatch
