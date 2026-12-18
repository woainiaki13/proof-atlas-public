import SeparatedGMM.MachineAffineLowRAMPanel
import SeparatedGMM.MachineAnnulusLibrary

/-! Finish the low branch on the physical register bank shared with the chosen
affine fit. The output ports feed the basin pilot without copying the centers. -/
namespace SeparatedGMM.MachineAffineLowRAMScan
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAffineTranspose
open MachineAffineLowRAMPlan MachineAffineLowRAMPanel MachineSchedule
open MachineAffinePower (inVec)

def ports : List Assignment :=
  [.copy 401 215,.copy 402 216,.copy 403 217,.copy 405 213,.copy 406 214,.copy 407 211,.copy 408 212,.const 383 11,
   .copy 430 215,.copy 431 216,.copy 432 217,.copy 433 219,.copy 434 211,.copy 437 1,.copy 438 218,
   .copy 450 1,.copy 451 211,.copy 452 7,.copy 453 0,.copy 454 10,.copy 455 218,.copy 456 8,.copy 457 9,
   .copy 458 220,.copy 459 221,.copy 460 222,
   .copy 665 7,.copy 666 222,.copy 667 8,.copy 668 9,.copy 669 223]
def code := Stmt.seq MachineAffineLowStart.factor (.seq (assignments ports)
  (.seq MachineAnnulusLibrary.command MachineAffineReadout.code))
def cost : Expr 11 := .plus (.plus (.times (.nat 32) (.var 2)) (.nat 80))
  (.plus (.nat (8*ports.length)) (.plus (MachineAffineLowCost.ann (.var 1) lowQ)
    (MachineAffineReadout.capExpr (.var 1) (.var 0) (.var 7) lowQ)))

private theorem euclidean {p} (x y : Point p) : Parameters.dist₂ x y=dist (AffineSampling.vec x) (AffineSampling.vec y) := by
  rw [AffineFit.dist_eq,dist_eq_norm_sub]; rfl

theorem runPorts {d n} (xs : List Bool) (tape : Tape d n) (s : State) (v : Vars) (safe : Safe v)
    (P : AffineFit.Plane (v 0) (v 7)) (X : Fin (lowQ.eval v) → Point (v 0)) (panel : Panel v s P X) (book : Book v s)
    (origin : inVec s (v 8) P.1) (basis : ∀ i : Fin (v 7),inVec s (v 9+i.val*v 0) (P.2 i)) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost.eval v ∧
      MachinePilotAssembly.Materialized t P (fun i=>AffineFit.liftCenter P
        (LowReadout.centers (v 1) (v 2) (fun z=>AffineFit.project P.2 P.1 (X z)) i)) ∧
      (∀ j,30≤j → j<v 10 → t.reals j=s.reals j) ∧
      (∀ j,j<7 ∨ 1024≤j → t.ints j=s.ints j) ∧ Streams s t ∧
      t.ints 665=v 7 ∧ t.ints 666=(numbers v).result ∧ t.ints 667=v 8 ∧ t.ints 668=v 9 ∧ t.ints 669=endAt v := by
  let m := lowQ.eval v
  let B := numbers v
  let R := readoutLayout v safe
  let Y (i : Fin m) := AffineFit.project P.2 P.1 (X i)
  have heap := safe.heapLo
  have start : v 10+m*v 7=mat v := rfl
  let L := MachineAffineLowLayout.scanLayout (mat v) (v 1) (v 7) m (by omega)
  obtain ⟨f,factor_,scale,keep,regs,fs⟩ := MachineAffineLowStart.factorExec xs tape s
  let a := assigned f ports
  have fj (i : Fin 11) : f.ints i=v i :=
    (regs i (Or.inl (by have := i.isLt; omega))).trans (book.regs i)
  have fp (j : ℕ) (hj : 52≤j) := regs j (Or.inr hj)
  have mema (j : ℕ) (lj : 30≤j) : a.reals j=s.reals j := keep j lj
  have scale' : a.reals 11=3*(v 2:ℝ) := by simpa only [show s.ints 2=v 2 from book.regs 2] using scale
  have matLo : 128≤L.mat := by change 128≤mat v; omega
  have input : MachineAnnulusTable.Inputs L (fun i=>AffineSampling.vec (Y i)) (v 2) a :=
    ⟨(fp _ (by decide)).trans book.count,(fp _ (by decide)).trans book.mat_,(fp _ (by decide)).trans book.old,
      (fp _ (by decide)).trans book.dest,rfl,fun i j=>(mema _ (by omega)).trans ((panel.distances i j).trans (euclidean ..)),scale'⟩
  have outputs : MachineAnnulusLibrary.Output L a (v 1) B.output :=
    ⟨(fp _ (by decide)).trans book.masks,(fp _ (by decide)).trans book.cards,(fp _ (by decide)).trans book.flags,
      (fp _ (by decide)).trans book.cube,(fp _ (by decide)).trans book.count,fj 1,(fp _ (by decide)).trans book.ordered,le_rfl⟩
  obtain ⟨b,bc,ann_,bound,mask_,bm,bi,bs⟩ := MachineAnnulusLibrary.groupAtExec xs tape a L
    (fun i=>AffineSampling.vec (Y i)) (v 2) (v 1) B.output input outputs ((fp _ (by decide)).trans book.masks)
    ((fp _ (by decide)).trans book.cards) ((fp _ (by decide)).trans book.flags)
  have numRegs : MachineAffineReadout.Registers R a :=
    ⟨fj 1,(fp _ (by decide)).trans book.count,fj 7,fj 0,fj 10,(fp _ (by decide)).trans book.ordered,fj 8,fj 9,
      (fp _ (by decide)).trans book.tr,(fp _ (by decide)).trans book.means,(fp _ (by decide)).trans book.result⟩
  have safeRead (u : ℕ) (lo : 30≤u) (hi : u<mat v) : b.reals u=s.reals u :=
    (bm u (by omega) hi).trans (mema u lo)
  have ol := safe.originLo
  have bl := safe.basisLo
  have oe := safe.originEnd
  have be := safe.basisEnd
  have bOrigin (u : Fin (v 0)) : b.reals (v 8+u)=P.1 u :=
    (safeRead _ (by omega) (by have := u.isLt; omega)).trans (origin u)
  have bBasis (i : Fin (v 7)) (j : Fin (v 0)) : b.reals (v 9+i.val*v 0+j)=P.2 i j := by
    have end_ := Nat.mul_le_mul_right (v 0) i.isLt
    rw [Nat.succ_mul] at end_
    have jl := j.isLt
    exact (safeRead _ (by omega) (by omega)).trans (basis i j)
  have data_ (i : Fin m) (j : Fin (v 7)) : b.reals (v 10+i.val*v 7+j)=Y i j := by
    have end_ := Nat.mul_le_mul_right (v 7) i.isLt
    rw [Nat.succ_mul] at end_; have jl := j.isLt
    exact (safeRead _ (by omega) (by omega)).trans (panel.projected i j)
  obtain ⟨t,c,num,limit,_,out,fr⟩ := MachineAffineReadout.readoutExec xs tape b R P Y (v 2)
    (numRegs.transfer (fun u lo _=>bi u (by omega))) mask_ data_ bOrigin bBasis
  have lower : mat v≤B.transposed := by dsimp [B,numbers,MachineAffineLowLayout.buffers]; omega
  have upper : B.transposed≤B.means := Nat.le_add_right ..
  have last : B.means≤B.result := Nat.le_add_right ..
  have before (j : ℕ) (lo : 30≤j) (hj : j<v 10) : t.reals j=s.reals j := by
    have tr : j<R.transposed := by change j<B.transposed; omega
    have me : j<R.means := by change j<B.means; omega
    have re : j<R.result := by change j<B.result; omega
    exact (fr.mem j lo (Or.inl tr) (Or.inl me) (Or.inl re)).trans (safeRead _ lo (by omega))
  have upperInt (j : ℕ) (h : 665≤j) : t.ints j=a.ints j :=
    (MachineUpperFrame.keep num (bound:=665) (by decide) h).trans (bi _ (by omega))
  have rank : t.ints 665=v 7 := (upperInt _ (by decide)).trans (fj 7)
  have cp : t.ints 666=B.result := (upperInt _ (by decide)).trans ((fp _ (by decide)).trans book.result)
  have op : t.ints 667=v 8 := (upperInt _ (by decide)).trans (fj 8)
  have bp : t.ints 668=v 9 := (upperInt _ (by decide)).trans (fj 9)
  have hp : t.ints 669=endAt v := (upperInt _ (by decide)).trans ((fp _ (by decide)).trans book.end_)
  have he : B.result+v 1*v 0=endAt v := rfl
  have full : Executes xs tape code s t ((32*s.ints 2+80)+(8*ports.length+(bc+c))) :=
    factor_.seq ((assignmentsExec xs tape ports f).seq (ann_.seq num))
  have stable (j : ℕ) (hj : j<7 ∨ 1024≤j) : t.ints j=s.ints j := by
    rcases hj with small|large
    · rw [fr.regs _ (by omega),bi _ (by omega),MachineFrame.intsKeep (assignmentsExec xs tape ports f) (lo:=340) (by decide) (by omega)]
      exact regs _ (by omega)
    · exact MachineUpperFrame.keep full (bound:=1024) (by decide) large
  refine ⟨t,_,full,?_,⟨(stable 0 (by omega)).trans (book.regs 0),(stable 1 (by omega)).trans (book.regs 1),rank,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩,before,stable,
    ⟨fr.io.samples.trans (bs.samples.trans fs.samples),fr.io.coins.trans (bs.coins.trans fs.coins),
      fr.io.output.trans (bs.output.trans fs.output),fr.io.inputPos.trans (bs.inputPos.trans fs.inputPos)⟩,rank,cp,op,bp,hp⟩
  · simp only [cost,Expr.eval,MachineAffineLowCost.annEq,MachineAffineReadout.capExprEval]
    rw [show s.ints 2=v 2 from book.regs 2]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add bound limit) _) _
  · intro i j; rw [cp]; exact out i j
  · intro j; rw [op]; have := j.isLt
    exact (before _ (by omega) (by omega)).trans (origin j)
  · intro i j; rw [bp]
    have end_ := Nat.mul_le_mul_right (v 0) i.isLt
    rw [Nat.succ_mul] at end_; have := j.isLt
    exact (before _ (by omega) (by omega)).trans (basis i j)

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (v : Vars) (safe : Safe v)
    (P : AffineFit.Plane (v 0) (v 7)) (X : Fin (lowQ.eval v) → Point (v 0)) (panel : Panel v s P X) (book : Book v s)
    (origin : inVec s (v 8) P.1) (basis : ∀ i : Fin (v 7),inVec s (v 9+i.val*v 0) (P.2 i)) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost.eval v ∧
      MachinePilotAssembly.Materialized t P (fun i=>AffineFit.liftCenter P
        (LowReadout.centers (v 1) (v 2) (fun z=>AffineFit.project P.2 P.1 (X z)) i)) ∧
      (∀ j,30≤j → j<v 10 → t.reals j=s.reals j) ∧
      (∀ j,j<7 ∨ 1024≤j → t.ints j=s.ints j) ∧ Streams s t := by
  obtain ⟨t,c,ex,bound,store,mem,regs,io,_⟩ := runPorts xs tape s v safe P X panel book origin basis
  exact ⟨t,c,ex,bound,store,mem,regs,io⟩

end SeparatedGMM.MachineAffineLowRAMScan
