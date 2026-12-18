import SeparatedGMM.MachineBasinProjectKernel

/-! Literal row-streaming implementation of the pilot affine projection
o + Uᵀ (U (x − o)). The input matrix is row-major, and its transpose and
intermediate vector are never separately materialized. -/
namespace SeparatedGMM.MachineBasinProject
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest Matrix
open scoped BigOperators Matrix

def layout : List Atom := [.num 623 25,.num 624 26,.num 625 27,.mov 616 614,.mov 617 611]
def nextOps : List Atom := [.mov 616 618]
def rowBody := Stmt.seq dot (.seq (pass .update) (block nextOps))
def program := Stmt.seq (block layout) (.seq (pass .copy) (countdown 617 rowBody))
def cost (p d : ℕ) := 40+passCost .copy d+((dotCost d+passCost .update d+8+24)*p+8)

/-- The six public inputs 610–615 and all other integer cells outside
616–625 survive. Inputs may reside on either side of the output array. -/
structure Frame (s t : State) (d : ℕ) : Prop extends IO s t where
  ints : ∀ j,j<616 ∨ 625<j → t.ints j=s.ints j
  cells : ∀ j,j<25 ∨ 27<j → Outside j (s.ints 615) d → t.reals j=s.reals j

private structure StateAt {d : ℕ} (s t : State) (i : ℕ) (o : Point d) (f : ℕ → Point d) :
    Prop extends Frame s t d where
  ptr : Pointers t
  cursor : t.ints 616=s.ints 614+i*d
  saved : ∀ j : Fin d,t.reals (s.ints 615+j.val)=o j+∑ z ∈ Finset.range i,f z j

/-- Compute a projected raw mean in the ambient coordinates. Positive rank,
independence and orthogonality of the row vectors are unnecessary for these
machine semantics. Every real input and the output base must be above 27. -/
theorem execute {D n p d : ℕ} (xs : List Bool) (tape : Tape D n) (s : State)
    (U : Matrix (Fin p) (Fin d) ℝ) (o x : Point d) (dim : s.ints 610=d) (rank : s.ints 611=p)
    (sx : 28≤s.ints 612) (so_ : 28≤s.ints 613) (su : 28≤s.ints 614) (sd : 28≤s.ints 615)
    (ax : Apart (s.ints 612) d (s.ints 615) d) (ao : Apart (s.ints 613) d (s.ints 615) d)
    (au : Apart (s.ints 614) (p*d) (s.ints 615) d)
    (input : ∀ j : Fin d,s.reals (s.ints 612+j.val)=x j)
    (origin : ∀ j : Fin d,s.reals (s.ints 613+j.val)=o j)
    (matrix : ∀ i : Fin p,∀ j : Fin d,s.reals (s.ints 614+i.val*d+j.val)=U i j) :
    ∃ t, Executes xs tape program s t (cost p d) ∧ Frame s t d ∧
      ∀ j : Fin d,t.reals (s.ints 615+j.val) = BasinStats.projected U o x j := by
  let f (i : ℕ) (j : Fin d) := if hi : i<p then U ⟨i,hi⟩ j*AffineFit.project U o x ⟨i,hi⟩ else 0
  let a := runBlock layout s
  have ai (j : ℕ) (rg : j<616 ∨ 625<j) : a.ints j=s.ints j := by
    simp [a,runBlock,layout,Atom.act,setI,write,show j≠623 by omega,show j≠624 by omega,
      show j≠625 by omega,show j≠616 by omega,show j≠617 by omega]
  have pa : Pointers a := ⟨rfl,rfl,rfl⟩
  have ac : a.ints 616=s.ints 614 := rfl
  have ar : a.ints 617=p := by simpa [a,runBlock,layout,Atom.act,setI,write] using rank
  obtain ⟨b,eb,bf,bo⟩ := passExec xs tape .copy a d ((ai _ (by decide)).trans dim) pa
    (by change 28≤a.ints 613; rw [ai _ (by decide)]; exact so_) (by rw [ai _ (by decide)]; exact sd)
    (by change Apart (a.ints 613) _ _ _; rw [ai _ (by decide),ai _ (by decide)]; exact ao)
  have bi (j : ℕ) (rg : j<616 ∨ 625<j) : b.ints j=s.ints j :=
    (bf.ints _ (by omega) (by omega) (by omega)).trans (ai _ rg)
  have initFrame : Frame s b d :=
    ⟨(runIO layout s).trans bf.toIO,bi,fun j hj out => bf.cells j (by omega) (by rwa [ai 615 (by decide)])⟩
  have initial : StateAt s b 0 o f := by
    refine ⟨initFrame,⟨(bf.ints _ (by decide) (by decide) (by decide)).trans pa.diff,
      (bf.ints _ (by decide) (by decide) (by decide)).trans pa.temp,
      (bf.ints _ (by decide) (by decide) (by decide)).trans pa.scale⟩,
      by simpa using (bf.ints _ (by decide) (by decide) (by decide)).trans ac,?_⟩
    intro j
    have v := bo j
    change b.reals (a.ints 615+j.val)=s.reals (a.ints 613+j.val) at v
    simpa [ai 615 (by decide),ai 613 (by decide),origin j] using v
  have cb : b.ints 617=p-0 := by rw [bf.ints _ (by decide) (by decide) (by decide),ar,Nat.sub_zero]
  have one (i : ℕ) (hi : i<p) (q : State) (h : StateAt s q i o f) (_ : q.ints 617=p-i) :
      ∃ t, Executes xs tape rowBody (setI q 617 (p-(i+1))) t (dotCost d+passCost .update d+8) ∧
        StateAt s t (i+1) o f ∧ t.ints 617=p-(i+1) := by
    let v := setI q 617 (p-(i+1))
    have vi (j : ℕ) (hn : j≠617) : v.ints j=q.ints j := by simp [v,setI,write,hn]
    have vf (j : ℕ) (rg : j<616 ∨ 625<j) := (vi j (by omega)).trans (h.ints j rg)
    have vr : Pointers v := ⟨(vi _ (by decide)).trans h.ptr.diff,(vi _ (by decide)).trans h.ptr.temp,
      (vi _ (by decide)).trans h.ptr.scale⟩
    have base : v.ints 616=s.ints 614+i*d := (vi _ (by decide)).trans h.cursor
    have xd := vf 612 (by decide)
    have oo := vf 613 (by decide)
    have od := vf 615 (by decide)
    obtain ⟨w,ew,wf,val⟩ := dotExec xs tape v d ((vf _ (by decide)).trans dim) vr
      (by rw [xd]; exact sx) (by rw [oo]; exact so_) (by rw [base]; omega)
    have wi (j : ℕ) (rg : j<616 ∨ 625<j) := (wf.ints j (by omega) (by omega) (by omega) (by omega)).trans (vf j rg)
    have wr : Pointers w := ⟨(wf.ints _ (by decide) (by decide) (by decide) (by decide)).trans vr.diff,
      (wf.ints _ (by decide) (by decide) (by decide) (by decide)).trans vr.temp,
      (wf.ints _ (by decide) (by decide) (by decide) (by decide)).trans vr.scale⟩
    have wb : w.ints 616=s.ints 614+i*d := (wf.ints _ (by decide) (by decide) (by decide) (by decide)).trans base
    have wd := wi 615 (by decide)
    have upper := Nat.mul_le_mul_right d (show i+1≤p from hi)
    rw [Nat.add_mul,one_mul] at upper
    have ap : Apart (s.ints 614+i*d) d (s.ints 615) d := by unfold Apart at *; omega
    have mat (j : Fin d) : q.reals (s.ints 614+i*d+j.val)=U ⟨i,hi⟩ j :=
      (h.cells _ (Or.inr (by omega)) (apartAt ap j.isLt)).trans (matrix ⟨i,hi⟩ j)
    have scale : w.reals 27 = AffineFit.project U o x ⟨i,hi⟩ := by
      rw [val]; apply Finset.sum_congr rfl; intro j _
      rw [base,xd,oo]
      change q.reals _*(q.reals _-q.reals _)=_
      rw [mat j,h.cells _ (Or.inr (by omega)) (apartAt ax j.isLt),h.cells _ (Or.inr (by omega)) (apartAt ao j.isLt),input,origin]
      rfl
    obtain ⟨z,ez,zf,zval⟩ := passExec xs tape .update w d ((wi _ (by decide)).trans dim) wr
      (by change 28≤w.ints 616; rw [wb]; omega) (by rw [wd]; exact sd)
      (by change Apart (w.ints 616) _ _ _; rw [wb,wd]; exact ap)
    let t := runBlock nextOps z
    have ti (j : ℕ) (hj : j≠616) : t.ints j=z.ints j := by simp [t,nextOps,runBlock,Atom.act,setI,write,hj]
    have frame : Frame s t d :=
      ⟨h.toFrame.toIO.trans ((show IO q v from ⟨rfl,rfl,rfl,rfl⟩).trans (wf.toIO.trans (zf.toIO.trans (runIO _ _)))),
        fun j hj => (ti j (by omega)).trans ((zf.ints j (by omega) (by omega) (by omega)).trans (wi j hj)),
        fun j hj out => (zf.cells j (by omega) (by rwa [wd])).trans ((wf.cells j hj).trans (h.cells j hj out))⟩
    have tr : Pointers t := ⟨(ti _ (by decide)).trans ((zf.ints _ (by decide) (by decide) (by decide)).trans wr.diff),
      (ti _ (by decide)).trans ((zf.ints _ (by decide) (by decide) (by decide)).trans wr.temp),
      (ti _ (by decide)).trans ((zf.ints _ (by decide) (by decide) (by decide)).trans wr.scale)⟩
    refine ⟨t,ew.seq (ez.seq (blockExec xs tape nextOps z)),⟨frame,tr,?_,?_⟩,?_⟩
    · change z.ints 618=_
      rw [zf.cursor]; change w.ints 616+d=_; rw [wb]; ring
    · intro j
      change z.reals _=_
      have orig := (wf.cells (s.ints 615+j.val) (Or.inr (by omega))).trans (h.saved j)
      have mval := (wf.cells (s.ints 614+i*d+j.val) (Or.inr (by omega))).trans (mat j)
      have put := zval j
      change z.reals (w.ints 615+j.val)=w.reals (w.ints 615+j.val)+w.reals 27*w.reals (w.ints 616+j.val) at put
      rw [wd,wb,orig,mval,scale] at put
      simpa [Finset.sum_range_succ,f,hi,add_assoc,mul_comm] using put
    · rw [ti _ (by decide),zf.ints _ (by decide) (by decide) (by decide),
        wf.ints _ (by decide) (by decide) (by decide) (by decide)]
      simp [v,setI,write]
  obtain ⟨t,et,done_,_⟩ := MachineLoop.invariant xs tape rowBody 617 p (dotCost d+passCost .update d+8)
    (fun i u=>StateAt s u i o f) one 0 (by omega) b initial cb
  refine ⟨t,?_,done_.toFrame,?_⟩
  · convert (blockExec xs tape layout s).seq (eb.seq et) using 1; simp [cost,layout,Nat.add_assoc]
  · intro j; rw [done_.saved,← Fin.sum_univ_eq_sum_range]
    change o j + _ = o j + _
    congr 1
    apply Finset.sum_congr rfl; intro i _; simp [f,i.isLt]

theorem costFormula (p d : ℕ) : cost p d=128*p*d+112*p+48*d+80 := by
  unfold cost dotCost passCost Mode.ops; simp; ring

theorem costBound (p d : ℕ) : cost p d≤128*(p+1)*(d+1) := by
  rw [costFormula]; nlinarith

end SeparatedGMM.MachineBasinProject
