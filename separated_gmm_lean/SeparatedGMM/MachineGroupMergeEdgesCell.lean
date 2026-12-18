import SeparatedGMM.MachineNearestScalar
import SeparatedGMM.MachineBasinCore
import SeparatedGMM.MachineAnnulusAdjacency

/-! One entry of the Euclidean merge adjacency matrix. Taking the guarded
square root before thresholding retains the sign of an arbitrary threshold. -/
noncomputable section
namespace SeparatedGMM.MachineGroupMergeEdges
open Machine MachineCompiler MachineInput MachineSigns MachineBasin MachineBasinNearest

def mark (row col : ℕ) (dist sx sy D : ℝ) : ℝ :=
  if row≠col ∧ dist≤D*max sx sy then 1 else 0

def put (v : ℚ) : RBlock := .ops [.lit 1107 v]
def test : RBlock := .le 482 1110 (put 1) (put 0)
def mask : RBlock := .le 1112 1113 (.le 1113 1112 (put 0) test) test
def cutoff : RBlock := .le 480 476 (.ops [.mul 1110 1104 476]) (.ops [.mul 1110 1104 480])
def scalar : RBlock := .seq (.ops [.root 482 482]) (.seq cutoff mask)
def next : List Atom := [.add 1113 1113 1111,.inc 476,.inc 1107]
def cell := Stmt.seq distance (.seq scalar.compile (block next))
def cellBound (d : ℕ) := distCost d+112

structure Ready (s : State) (d : ℕ) : Prop where
  width : s.ints 472=d
  accum : s.ints 482=0
  tmp : s.ints 483=1
  limit : s.ints 1110=2
  unitPtr : s.ints 1111=3
  rowPtr : s.ints 1112=5
  colPtr : s.ints 1113=6
  unit : s.reals 3=1

private theorem tested (s : State) (v lim : ℝ) (acc : realReg s 482=v) (sl : realReg s 1110=lim) :
    (test.run s).reals (s.ints 1107)=(if v≤lim then 1 else 0) := by
  by_cases h : v≤lim <;> simp [test,put,RBlock.run,acc,sl,h,evalOps,RealOp.eval,setR,write]

private theorem masked (s : State) (i j : ℕ) (v lim : ℝ)
    (row : realReg s 1112=(i:ℝ)) (col : realReg s 1113=(j:ℝ)) (acc : realReg s 482=v) (sl : realReg s 1110=lim) :
    (mask.run s).reals (s.ints 1107)=(if i≠j ∧ v≤lim then 1 else 0) := by
  have compare := tested s v lim acc sl
  rcases lt_trichotomy i j with lt|eq|gt
  · simpa [mask,RBlock.run,row,col,lt.le,not_le.mpr lt,ne_of_lt lt] using compare
  · subst j; simp [mask,RBlock.run,row,col,put,evalOps,RealOp.eval,setR,write]
  · simpa [mask,RBlock.run,row,col,not_le.mpr gt,ne_of_gt gt] using compare

private theorem cutoffRun (s : State) (x y D : ℝ) (sx : realReg s 480=x) (sy : realReg s 476=y)
    (dval : realReg s 1104=D) : realReg (cutoff.run s) 1110=D*max x y := by
  change s.reals (s.ints 480)=x at sx
  change s.reals (s.ints 476)=y at sy
  change s.reals (s.ints 1104)=D at dval
  by_cases h : x≤y
  · simp [cutoff,RBlock.run,evalOps,RealOp.eval,setR,realReg,write,sx,sy,dval,h]
  · simp [cutoff,RBlock.run,evalOps,RealOp.eval,setR,realReg,write,sx,sy,dval,h,max_eq_left (le_of_not_ge h)]

abbrev keepKernel (j : ℕ) := j≠476 ∧ j≠480 ∧ j≠481 ∧ j≠1107

structure CellFrame (s t : State) (d : ℕ) : Prop extends IO s t where
  column : t.ints 476=s.ints 476+(d+1)
  dest : t.ints 1107=s.ints 1107+1
  colIndex : t.reals 6=s.reals 6+1
  ints : ∀ j, keepKernel j → t.ints j=s.ints j
  cells : ∀ j, 2≤j → j≠2 → j≠6 → j≠s.ints 1107 → t.reals j=s.reals j

theorem cellExec {dim n d} (xs : List Bool) (tape : Tape dim n) (s : State)
    (i j : ℕ) (x y : Point d) (sx sy D : ℝ) (r : Ready s d)
    (ll : 8≤s.ints 473) (rl : 8≤s.ints 476) (dl : 8≤s.ints 1107) (cl : 8≤s.ints 1104)
    (xl : ∀ z : Fin d,s.reals (s.ints 473+z.val)=x z) (yr : ∀ z : Fin d,s.reals (s.ints 476+z.val)=y z)
    (ls : s.reals (s.ints 473+d)=sx) (rs : s.reals (s.ints 476+d)=sy) (th : realReg s 1104=D)
    (row : s.reals 5=(i:ℝ)) (col : s.reals 6=(j:ℝ)) :
    ∃ t c, Executes xs tape cell s t c ∧ c≤cellBound d ∧
      t.reals (s.ints 1107)=mark i j (Parameters.dist₂ x y) sx sy D ∧ CellFrame s t d := by
  obtain ⟨u,eu,f,ss⟩ := distanceExec xs tape d s r.width r.accum r.tmp (by omega) (by omega)
  have ui (z : ℕ) (h : z≠480 ∧ z≠476 ∧ z≠481) := f.ints z h.1 h.2.1 h.2.2
  have ua := (ui 482 (by decide)).trans r.accum
  have ub := (ui 1110 (by decide)).trans r.limit
  have ut := ui 1107 (by decide)
  have src₁ : u.ints 480=s.ints 473+d := f.row
  have src₂ : u.ints 476=s.ints 476+d := f.center
  have sq : u.reals 0=∑ z : Fin d,(x z-y z)^2 := by simpa only [xl,yr] using ss
  let root : RBlock := .ops [.root 482 482]
  let v := root.run u
  have vi : v.ints=u.ints := rfl
  have rootOK : root.valid u := by
    change 0≤realReg u 482 ∧ True
    exact ⟨by rw [realReg,ua,sq]; positivity,trivial⟩
  have vr (z : ℕ) (ne : z≠0) : v.reals z=u.reals z := by simp [v,root,RBlock.run,evalOps,RealOp.eval,setR,write,ua,ne]
  have dist : realReg v 482=Parameters.dist₂ x y := by simp [realReg,v,root,RBlock.run,evalOps,RealOp.eval,setR,write,ua,sq,Parameters.dist₂]
  have vl : realReg v 480=sx := by
    change v.reals (u.ints 480)=_;rw [src₁,vr _ (by omega),f.cells _ (by omega),ls]
  have vy : realReg v 476=sy := by
    change v.reals (u.ints 476)=_;rw [src₂,vr _ (by omega),f.cells _ (by omega),rs]
  have vd : realReg v 1104=D := by
    change v.reals (u.ints 1104)=_;rw [ui _ (by decide),vr _ (by omega),f.cells _ (by omega)];exact th
  let w := cutoff.run v
  have wf := cutoff.frame v
  have wc (z : ℕ) (ne : z≠2) : w.reals z=v.reals z := wf.2.2 _ (by
    intro a ha;simp [cutoff,RBlock.writes,RealOp.dest] at ha;subst a;exact ub ▸ ne)
  have wr (ptr q : ℕ) (h : u.ints ptr=q) (n0 : q≠0) (n2 : q≠2) (hq : 2≤q) :
      realReg w ptr=s.reals q := by
    change w.reals (w.ints ptr)=_;rw [wf.1,vi,h,wc _ n2,vr _ n0,f.cells _ hq]
  have wd : realReg w 482=Parameters.dist₂ x y := by
    change w.reals (w.ints 482)=_;rw [wf.1,vi,ua,wc _ (by decide)]
    simpa [realReg,vi,ua] using dist
  have tag := masked w i j _ _ ((wr _ _ ((ui _ (by decide)).trans r.rowPtr) (by decide) (by decide) (by decide)).trans row)
    ((wr _ _ ((ui _ (by decide)).trans r.colPtr) (by decide) (by decide) (by decide)).trans col)
    wd (cutoffRun v sx sy D vl vy vd)
  have good (q : State) : cutoff.valid q ∧ mask.valid q := by
    simp [cutoff,mask,test,put,RBlock.valid,validOps,RealOp.ok]
  obtain ⟨fee,es,b⟩ := scalar.exec xs tape u ⟨rootOK,(good v).1,(good w).2⟩
  let a := scalar.run u
  let t := runBlock next a
  have af := scalar.frame u
  have ai (z) : a.ints z=u.ints z := congrFun af.1 z
  have read (z : ℕ) (n0 : z≠0) (n2 : z≠2) (nout : z≠s.ints 1107) : a.reals z=u.reals z := by
    apply af.2.2;intro b hb
    simp [scalar,cutoff,mask,test,put,RBlock.writes,RealOp.dest] at hb
    rcases hb with h|h|h <;> subst b
    · exact ua ▸ n0
    · exact ub ▸ n2
    · exact ut ▸ nout
  have atDst : a.ints 1107=s.ints 1107 := (ai _).trans ut
  have wDst : w.ints 1107=s.ints 1107 := (congrFun wf.1 _).trans ut
  have a6 := (ai 1113).trans ((ui _ (by decide)).trans r.colPtr)
  have a3 := (ai 1111).trans ((ui _ (by decide)).trans r.unitPtr)
  have aOne : a.reals 3=1 := (read _ (by decide) (by decide) (by omega)).trans ((f.cells _ (by decide)).trans r.unit)
  have aCol : a.reals 6=s.reals 6 := (read _ (by decide) (by decide) (by omega)).trans (f.cells _ (by decide))
  have vv : a.reals (s.ints 1107)=mark i j (Parameters.dist₂ x y) sx sy D := by rwa [wDst] at tag
  have streams : IO u a := ⟨af.2.1.samples,af.2.1.coins,af.2.1.output,af.2.1.input⟩
  refine ⟨t,_,eu.seq (es.seq (blockExec xs tape next a)),?_,?_,⟨(f.toIO.trans streams).trans (runIO _ _),?_,?_,?_,?_,?_⟩⟩
  · have cap : scalar.cap=88 := by decide
    change distCost d+(fee+8*3)≤_
    unfold cellBound;omega
  · simp [t,next,runBlock,Atom.act,setI,setR,write,a6,show s.ints 1107≠6 by omega,vv]
  · simp +arith [t,next,runBlock,Atom.act,setI,setR,write,ai,src₂]
  · simp [t,next,runBlock,Atom.act,setI,setR,write,atDst]
  · simp [t,next,runBlock,Atom.act,setI,setR,realReg,write,a6,a3,aOne,aCol]
  · intro z hz;obtain ⟨h₁,h₂,h₃,h₄⟩:=hz
    simp [t,next,runBlock,Atom.act,setI,setR,write,h₁,h₄,ai,ui z ⟨h₂,h₁,h₃⟩]
  · intro z lo n2 n6 nout
    simp [t,next,runBlock,Atom.act,setI,setR,write,a6,n6,(read z (by omega) n2 nout).trans (f.cells z lo)]

end SeparatedGMM.MachineGroupMergeEdges
