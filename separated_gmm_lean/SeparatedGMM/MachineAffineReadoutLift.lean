import SeparatedGMM.MachineBasinProjectKernel
import SeparatedGMM.AffineReadout

/-! Lift one projected center by copying the reference origin and adding each
basis row scaled by the corresponding supplied center coordinate. -/
namespace SeparatedGMM.MachineAffineReadoutLift
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest MachineBasinProject Matrix
open scoped BigOperators Matrix

def layout : List Atom := [.num 623 25,.num 624 26,.num 625 27,.mov 616 614,.mov 617 611,.mov 626 612]
def nextOps : List Atom := [.mov 616 618,.inc 626]
def coefficient := Stmt.prim (.copy 625 626) rfl
def rowBody := Stmt.seq coefficient (.seq (pass .update) (block nextOps))
def program := Stmt.seq (block layout) (.seq (pass .copy) (countdown 617 rowBody))
def cost (p d : ℕ) := 48+passCost .copy d+((8+passCost .update d+16+24)*p+8)

/-- The six public inputs 610–615 and all other integer cells outside
616–626 survive. Inputs may reside on either side of the output array. -/
structure Frame (s t : State) (d : ℕ) : Prop extends IO s t where
  ints : ∀ j,j<616 ∨ 626<j → t.ints j=s.ints j
  cells : ∀ j,j<25 ∨ 27<j → Outside j (s.ints 615) d → t.reals j=s.reals j

private structure StateAt {d : ℕ} (s t : State) (i : ℕ) (o : Point d) (f : ℕ → Point d) :
    Prop extends Frame s t d where
  ptr : Pointers t
  cursor : t.ints 616=s.ints 614+i*d
  coeff : t.ints 626=s.ints 612+i
  saved : ∀ j : Fin d,t.reals (s.ints 615+j.val)=o j+∑ z ∈ Finset.range i,f z j

/-- Compute the supplied center in the ambient coordinates of the reference. -/
theorem execute {D n p d : ℕ} (xs : List Bool) (tape : Tape D n) (s : State)
    (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d) (y : Point p) (dim : s.ints 610=d) (rank : s.ints 611=p)
    (sx : 28≤s.ints 612) (so_ : 28≤s.ints 613) (su : 28≤s.ints 614) (sd : 28≤s.ints 615)
    (ax : Apart (s.ints 612) p (s.ints 615) d) (ao : Apart (s.ints 613) d (s.ints 615) d)
    (au : Apart (s.ints 614) (p*d) (s.ints 615) d)
    (input : ∀ j : Fin p,s.reals (s.ints 612+j.val)=y j)
    (origin : ∀ j : Fin d,s.reals (s.ints 613+j.val)=o j)
    (matrix : ∀ i : Fin p,∀ j : Fin d,s.reals (s.ints 614+i.val*d+j.val)=U i j) :
    ∃ t, Executes xs tape program s t (cost p d) ∧ Frame s t d ∧
      ∀ j : Fin d,t.reals (s.ints 615+j.val) = AffineFit.liftCenter (o,U) y j := by
  let f (i : ℕ) (j : Fin d) := if hi : i<p then U ⟨i,hi⟩ j*y ⟨i,hi⟩ else 0
  let a := runBlock layout s
  have ai (j : ℕ) (rg : j<616 ∨ 626<j) : a.ints j=s.ints j := by
    simp [a,runBlock,layout,Atom.act,setI,write,show j≠623 by omega,show j≠624 by omega,
      show j≠625 by omega,show j≠626 by omega,show j≠616 by omega,show j≠617 by omega]
  have pa : Pointers a := ⟨rfl,rfl,rfl⟩
  have ac : a.ints 616=s.ints 614 := rfl
  have ay : a.ints 626=s.ints 612 := rfl
  have ar : a.ints 617=p := by simpa [a,runBlock,layout,Atom.act,setI,write] using rank
  obtain ⟨b,eb,bf,bo⟩ := passExec xs tape .copy a d ((ai _ (by decide)).trans dim) pa
    (by change 28≤a.ints 613; rw [ai _ (by decide)]; exact so_) (by rw [ai _ (by decide)]; exact sd)
    (by change Apart (a.ints 613) _ _ _; rw [ai _ (by decide),ai _ (by decide)]; exact ao)
  have bi (j : ℕ) (rg : j<616 ∨ 626<j) : b.ints j=s.ints j :=
    (bf.ints _ (by omega) (by omega) (by omega)).trans (ai _ rg)
  have initFrame : Frame s b d :=
    ⟨(runIO layout s).trans bf.toIO,bi,fun j hj out => bf.cells j (by omega) (by rwa [ai 615 (by decide)])⟩
  have initial : StateAt s b 0 o f := by
    refine ⟨initFrame,⟨(bf.ints _ (by decide) (by decide) (by decide)).trans pa.diff,
      (bf.ints _ (by decide) (by decide) (by decide)).trans pa.temp,
      (bf.ints _ (by decide) (by decide) (by decide)).trans pa.scale⟩,
      by simpa using (bf.ints _ (by decide) (by decide) (by decide)).trans ac,
      by simpa using (bf.ints _ (by decide) (by decide) (by decide)).trans ay,?_⟩
    intro j
    have v := bo j
    change b.reals (a.ints 615+j.val)=s.reals (a.ints 613+j.val) at v
    simpa [ai 615 (by decide),ai 613 (by decide),origin j] using v
  have cb : b.ints 617=p-0 := by rw [bf.ints _ (by decide) (by decide) (by decide),ar,Nat.sub_zero]
  have one (i : ℕ) (hi : i<p) (q : State) (h : StateAt s q i o f) (_ : q.ints 617=p-i) :
      ∃ t, Executes xs tape rowBody (setI q 617 (p-(i+1))) t (8+passCost .update d+16) ∧
        StateAt s t (i+1) o f ∧ t.ints 617=p-(i+1) := by
    let v := setI q 617 (p-(i+1))
    have vi (j : ℕ) (hn : j≠617) : v.ints j=q.ints j := by simp [v,setI,write,hn]
    have vf (j : ℕ) (rg : j<616 ∨ 626<j) := (vi j (by omega)).trans (h.ints j rg)
    have vr : Pointers v := ⟨(vi _ (by decide)).trans h.ptr.diff,(vi _ (by decide)).trans h.ptr.temp,
      (vi _ (by decide)).trans h.ptr.scale⟩
    have base : v.ints 616=s.ints 614+i*d := (vi _ (by decide)).trans h.cursor
    have cy : v.ints 626=s.ints 612+i := (vi _ (by decide)).trans h.coeff
    let w := setR v 625 (realReg v 626)
    have ew : Executes xs tape coefficient v w 8 := .prim rfl
    have wi (j : ℕ) (rg : j<616 ∨ 626<j) : w.ints j=s.ints j := vf j rg
    have wr : Pointers w := ⟨vr.diff,vr.temp,vr.scale⟩
    have wb : w.ints 616=s.ints 614+i*d := base
    have wd := wi 615 (by decide)
    have wc (j : ℕ) (hj : j≠27) : w.reals j=q.reals j := by
      change write v.reals (v.ints 625) _ j=_
      rw [vr.scale]; simp [write,hj,v,setI]
    have upper := Nat.mul_le_mul_right d (show i+1≤p from hi)
    rw [Nat.add_mul,one_mul] at upper
    have ap : Apart (s.ints 614+i*d) d (s.ints 615) d := by unfold Apart at *; omega
    have mat (j : Fin d) : q.reals (s.ints 614+i*d+j.val)=U ⟨i,hi⟩ j :=
      (h.cells _ (Or.inr (by omega)) (apartAt ap j.isLt)).trans (matrix ⟨i,hi⟩ j)
    have scale : w.reals 27=y ⟨i,hi⟩ := by
      simp only [w,setR,vr.scale,write,ite_true,realReg,cy]
      exact (h.cells _ (Or.inr (by omega)) (apartAt ax hi)).trans (input ⟨i,hi⟩)
    obtain ⟨z,ez,zf,zval⟩ := passExec xs tape .update w d ((wi _ (by decide)).trans dim) wr
      (by change 28≤w.ints 616; rw [wb]; omega) (by rw [wd]; exact sd)
      (by change Apart (w.ints 616) _ _ _; rw [wb,wd]; exact ap)
    let t := runBlock nextOps z
    have ti (j : ℕ) (hj : j≠616) (hj' : j≠626) : t.ints j=z.ints j := by simp [t,nextOps,runBlock,Atom.act,setI,write,hj,hj']
    have frame : Frame s t d :=
      ⟨h.toFrame.toIO.trans ((show IO q v from ⟨rfl,rfl,rfl,rfl⟩).trans ((show IO v w from ⟨rfl,rfl,rfl,rfl⟩).trans (zf.toIO.trans (runIO _ _)))),
        fun j hj => (ti j (by omega) (by omega)).trans ((zf.ints j (by omega) (by omega) (by omega)).trans (wi j hj)),
        fun j hj out => (zf.cells j (by omega) (by rwa [wd])).trans ((wc j (by omega)).trans (h.cells j hj out))⟩
    have tr : Pointers t := ⟨(ti _ (by decide) (by decide)).trans ((zf.ints _ (by decide) (by decide) (by decide)).trans wr.diff),
      (ti _ (by decide) (by decide)).trans ((zf.ints _ (by decide) (by decide) (by decide)).trans wr.temp),
      (ti _ (by decide) (by decide)).trans ((zf.ints _ (by decide) (by decide) (by decide)).trans wr.scale)⟩
    refine ⟨t,ew.seq (ez.seq (blockExec xs tape nextOps z)),⟨frame,tr,?_,?_,?_⟩,?_⟩
    · change z.ints 618=_
      rw [zf.cursor]; change w.ints 616+d=_; rw [wb]; ring
    · change z.ints 626+1=_
      rw [zf.ints _ (by decide) (by decide) (by decide)]
      change v.ints 626+1=_
      rw [cy]; omega
    · intro j
      change z.reals _=_
      have orig := (wc (s.ints 615+j.val) (by omega)).trans (h.saved j)
      have mval := (wc (s.ints 614+i*d+j.val) (by omega)).trans (mat j)
      have put := zval j
      change z.reals (w.ints 615+j.val)=w.reals (w.ints 615+j.val)+w.reals 27*w.reals (w.ints 616+j.val) at put
      rw [wd,wb,orig,mval,scale] at put
      simpa [Finset.sum_range_succ,f,hi,add_assoc,mul_comm] using put
    · rw [ti _ (by decide) (by decide),zf.ints _ (by decide) (by decide) (by decide)]
      simp [w,v,setR,setI,write]
  obtain ⟨t,et,done_,_⟩ := MachineLoop.invariant xs tape rowBody 617 p (8+passCost .update d+16)
    (fun i u=>StateAt s u i o f) one 0 (by omega) b initial cb
  refine ⟨t,?_,done_.toFrame,?_⟩
  · convert (blockExec xs tape layout s).seq (eb.seq et) using 1; simp [cost,layout,Nat.add_assoc]
  · intro j; rw [done_.saved,← Fin.sum_univ_eq_sum_range]
    change o j + _ = o j + _
    congr 1
    apply Finset.sum_congr rfl; intro i _; simp [f,i.isLt]

theorem costFormula (p d : ℕ) : cost p d=56*p*d+80*p+48*d+88 := by
  unfold cost passCost Mode.ops; simp; ring

end SeparatedGMM.MachineAffineReadoutLift
