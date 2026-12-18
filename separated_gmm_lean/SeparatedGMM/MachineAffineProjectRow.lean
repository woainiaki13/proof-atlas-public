import SeparatedGMM.MachineAffinePower
import SeparatedGMM.MachineAffineFrame
import SeparatedGMM.MachineAffineTranspose

/-! Project one observation through all rows of a rectangular affine frame.
The scalar projection kernel advances the basis pointer and resets the
observation and origin pointers at every output coordinate. -/
namespace SeparatedGMM.MachineAffineProjectRow
open Machine MachineCompiler MachineInput MachineOutput MachineAffineMoments MachineAffineScan
open scoped BigOperators
open MachineSigns MachineGaussianBatch MachineAffinePower MachineAffineTranspose

def affineCoord {D} (u o x : Point D) := ∑ j : Fin D,u j*(x j-o j)

def setup : List Assignment :=
  [.copy 301 284,.copy 302 279,.const 303 9,.const 304 9,.copy 305 281,.const 306 0]
def cell := Stmt.seq (assignments setup) (.seq (reduce .project)
  (.seq (.prim (.copy 286 306) rfl) (.prim (.inc 286) rfl)))
def cellCost (p : ℕ) := reduceCost .project p+64

structure CellFrame (s t : State) (p : ℕ) : Prop where
  basis : t.ints 300=s.ints 300+p
  out : t.ints 286=s.ints 286+1
  regs : ∀ j, j<300 → j≠286 → t.ints j=s.ints j
  mem : ∀ j, 9≤j → j≠s.ints 286 → t.reals j=s.reals j
  io : Streams s t

theorem cellExec {d n p} (xs : List Bool) (tape : Tape d n) (s : State) (x o v : Point p)
    (dim : s.ints 281=p) (left : 9≤s.ints 284) (origin : 9≤s.ints 279) (basis : 9≤s.ints 300)
    (vx : inVec s (s.ints 284) x) (vo : inVec s (s.ints 279) o) (vu : inVec s (s.ints 300) v) :
    ∃ t, Executes xs tape cell s t (cellCost p) ∧ t.reals (s.ints 286)=affineCoord v o x ∧
      CellFrame s t p := by
  let a := assigned s setup
  have ai (j : ℕ) (hj : j<300) : a.ints j=s.ints j := by
    have ne (i : ℕ) (h : 300 ≤ i) : j≠i := by omega
    simp [a,setup,assigned,Assignment.act,setI,write,ne]
  have ready : Ready a := by
    refine ⟨?_,rfl⟩
    intro i
    fin_cases i
    · exact basis
    · exact left
    · exact origin
    all_goals exact le_rfl
  obtain ⟨b,hb,fr,_,value⟩ := reduceExec xs tape .project p a ready dim
  have val : b.reals 0=affineCoord v o x := by
    have xx (j : Fin p) : a.reals (a.ints 301+j)=x j := vx j
    have oo (j : Fin p) : a.reals (a.ints 302+j)=o j := vo j
    have vv (j : Fin p) : a.reals (a.ints 300+j)=v j := vu j
    simpa only [termAt,Kernel.term,affineCoord,xx,oo,vv] using value
  have bi (j : ℕ) (h : j<300) := (fr.ints j (by omega) (Or.inl h) (by omega)).trans (ai j h)
  have ptr := bi 286 (by decide)
  have accum := (fr.ints 306 (by decide) (Or.inr (by decide)) (by decide)).trans ready.accum
  let c := setR b 286 (realReg b 306)
  let t := setI c 286 (c.ints 286+1)
  have hc : Executes xs tape (.prim (.copy 286 306) rfl) b c 8 := .prim rfl
  have ht : Executes xs tape (.prim (.inc 286) rfl) c t 8 := .prim rfl
  have run : Executes xs tape cell s t (cellCost p) := by
    convert (assignmentsExec xs tape setup s).seq (hb.seq (hc.seq ht)) using 1
    change _+64=8*6+(_+(8+8)); omega
  refine ⟨t,run,?_,⟨?_,by simp [t,c,setI,setR,write,ptr],?_,?_,
    ⟨fr.samples,fr.coins,fr.output,MachineAffineFrame.inputPos run (by decide)⟩⟩⟩
  · change write b.reals (b.ints 286) (realReg b 306) (s.ints 286)=_
    simp [write,ptr,realReg,accum,val]
  · simpa [t,c,setI,setR,write] using fr.advance 300 (by decide) (by decide)
  · intro j hj ne; simp [t,c,setI,setR,write,ne,bi j hj]
  · intro j hj ne
    change write b.reals (b.ints 286) _ j=_
    simp [write,ptr,ne,fr.data_ j hj,a,assigned,setup,Assignment.act,setI]

def row := countdown 288 cell
def rowCost (p m : ℕ) := (cellCost p+24)*m+8
def outside (b m j : ℕ) := j<b ∨ b+m≤j

structure RowFrame (s t : State) (b m : ℕ) : Prop where
  out : t.ints 286=b+m
  regs : ∀ j, j<300 → j≠286 → j≠288 → t.ints j=s.ints j
  mem : ∀ j, 9≤j → outside b m j → t.reals j=s.reals j
  io : Streams s t

/-- Write all coordinates of the projected observation. -/
theorem rowExec {d n p m} (xs : List Bool) (tape : Tape d n) (s : State)
    (x o : Point p) (Y : Fin m → Point p) (left orig src dst : ℕ)
    (ll : 9≤left) (ol : 9≤orig) (sl : 9≤src) (dl : 9≤dst) (ld : apart left p dst m)
    (od : apart orig p dst m) (sd : apart src (m*p) dst m)
    (px : inVec s left x) (po_ : inVec s orig o) (py : ∀ i : Fin m,inVec s (src+i.val*p) (Y i))
    (dim : s.ints 281=p) (lptr : s.ints 284=left) (optr : s.ints 279=orig) (sptr : s.ints 300=src)
    (dptr : s.ints 286=dst) (cnt : s.ints 288=m) :
    ∃ t, Executes xs tape row s t (rowCost p m) ∧
      (∀ i : Fin m,t.reals (dst+i)=affineCoord (Y i) o x) ∧ RowFrame s t dst m := by
  let inv (i : ℕ) (u : State) := u.ints 300=src+i*p ∧ RowFrame s u dst i ∧
    (∀ j : Fin m,j.val < i → u.reals (dst+j)=affineCoord (Y j) o x)
  have start : inv 0 s := ⟨by simpa using sptr,⟨by simpa using dptr,fun _ _ _ _=>rfl,
    fun _ _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩,by simp⟩
  have step (i : ℕ) (hi : i<m) (u : State) (inv_ : inv i u) (_ : u.ints 288=m-i) :
      ∃ t, Executes xs tape cell (setI u 288 (m-(i+1))) t (cellCost p) ∧
        inv (i+1) t ∧ t.ints 288=m-(i+1) := by
    let a := setI u 288 (m-(i+1))
    let ix : Fin m := ⟨i,hi⟩
    obtain ⟨ur,fr,past⟩ := inv_
    have ai (j : ℕ) (ne : j≠288) : a.ints j=u.ints j := by simp [a,setI,write,ne]
    have al : a.ints 284=left := (ai _ (by decide)).trans ((fr.regs _ (by decide) (by decide) (by decide)).trans lptr)
    have co : a.ints 279=orig := (ai _ (by decide)).trans ((fr.regs _ (by decide) (by decide) (by decide)).trans optr)
    have ar : a.ints 300=src+i*p := (ai _ (by decide)).trans ur
    have ao : a.ints 286=dst+i := (ai _ (by decide)).trans fr.out
    have ad := (ai 281 (by decide)).trans ((fr.regs _ (by decide) (by decide) (by decide)).trans dim)
    have edge := Nat.mul_le_mul_right p hi
    rw [Nat.succ_mul] at edge
    have vx : inVec a (a.ints 284) x := by
      intro j; rw [al]
      exact (fr.mem _ (by omega) (by unfold apart outside at *; have := j.isLt; omega)).trans (px j)
    have origin : inVec a (a.ints 279) o := by
      intro j; rw [co]
      exact (fr.mem _ (by omega) (by unfold apart outside at *; have := j.isLt; omega)).trans (po_ j)
    have vy : inVec a (a.ints 300) (Y ix) := by
      intro j; rw [ar]
      exact (fr.mem _ (by omega) (by unfold apart outside at *; have := j.isLt; omega)).trans (py ix j)
    obtain ⟨t,ht,val,cf⟩ := cellExec xs tape a x o (Y ix) ad (by rw [al]; exact ll)
      (by rw [co]; exact ol) (by rw [ar]; omega) vx origin vy
    have regs (j : ℕ) (hj : j<300) (n1 : j≠286) (n2 : j≠288) :=
      (cf.regs j hj n1).trans ((ai j n2).trans (fr.regs j hj n1 n2))
    refine ⟨t,ht,⟨by rw [cf.basis,ar,Nat.succ_mul]; omega,
      ⟨by rw [cf.out,ao]; omega,regs,?_,⟨cf.io.samples.trans fr.io.samples,
        cf.io.coins.trans fr.io.coins,cf.io.output.trans fr.io.output,cf.io.inputPos.trans fr.io.inputPos⟩⟩,?_⟩,?_⟩
    · intro j hj om
      unfold outside at om
      exact (cf.mem j hj (by rw [ao]; omega)).trans (fr.mem j hj (by unfold outside; omega))
    · intro j hj
      by_cases eq : j.val=i
      · simpa [ao,show j=ix from Fin.ext eq,ix] using val
      exact (cf.mem _ (by omega) (by rw [ao]; omega)).trans (past j (by omega))
    · exact (cf.regs _ (by decide) (by decide)).trans (by simp [a,setI,write])
  obtain ⟨t,ht,⟨_,fr,vals⟩,_⟩ := MachineLoop.invariant xs tape cell 288 m (cellCost p) inv step
    0 (Nat.zero_le _) s start (by simpa using cnt)
  exact ⟨t,by simpa [row,rowCost] using ht,fun i=>vals i i.isLt,fr⟩

end SeparatedGMM.MachineAffineProjectRow
