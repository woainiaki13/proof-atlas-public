import SeparatedGMM.MachineRealPower
import SeparatedGMM.MachinePublicConversions
import SeparatedGMM.MachineNearestScalar
import SeparatedGMM.MachineAffineFrame
import SeparatedGMM.PhaseBudget

/-! Exact-real arithmetic for the clipping radius and the Gram retention
threshold. All powers have a public natural exponent. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingRadii
open Machine MachineCompiler MachineInput MachineSigns
open MachineBasinNearest (Atom block runBlock blockExec)
open MachineArithmetic (Op)

def inputs : List (ℕ × ℕ) := [(1030,1),(1230,2),(1042,3)]

def route (D src : ℕ) (q : ℚ) : List Atom :=
  [.num 50 D,.num 51 5,.mov 56 src,.lit 50 1,.lit 51 q]

def raiseCode (D src : ℕ) (q : ℚ) := Stmt.seq (block (route D src q)) MachineRealPower.code

structure Frame (s t : State) : Prop extends MachineBasinNearest.IO s t where
  regs : ∀ j, j<49 ∨ 92<j → t.ints j=s.ints j
  cells : ∀ j,21<j → t.reals j=s.reals j

theorem Frame.trans {s t u : State} (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨a.toIO.trans b.toIO,fun j h => (b.regs _ h).trans (a.regs _ h),fun j h => (b.cells _ h).trans (a.cells _ h)⟩

private theorem raiseExec {d l} (xs : List Bool) (tape : Tape d l) (s : State) (D src : ℕ) (q : ℚ)
    (pd : D≠5) (lo : D≤21) (hi : 92<src) :
    ∃ t, Executes xs tape (raiseCode D src q) s t (32*s.ints src+48) ∧
      t.reals D=(q:ℝ)^(s.ints src) ∧ (∀ j,j≠D → j≠5 → t.reals j=s.reals j) ∧ Frame s t := by
  let a := runBlock (route D src q) s
  have ac : a.ints 56=s.ints src := by simp [a,route,runBlock,Atom.act,setI,setR,write,show src≠50 by omega,show src≠51 by omega]
  have ap : a.reals D=1 := by simp [a,route,runBlock,Atom.act,setI,setR,write,pd]
  have af : a.reals 5=q := by simp [a,route,runBlock,Atom.act,setI,setR,write]
  obtain ⟨t,ex,eq,keep,ireg,ss,cc,oo⟩ := MachineRealPower.execute xs tape (s.ints src) a D 5 1 q ac rfl rfl pd ap af
  have e : Executes xs tape (raiseCode D src q) s t (32*s.ints src+48) := by
    convert (blockExec xs tape (route D src q) s).seq ex using 1
    change _=40+_;omega
  have cells (j : ℕ) (jd : j≠D) (jf : j≠5) : t.reals j=s.reals j := by
    simpa [a,route,runBlock,Atom.act,setI,setR,write,jd,jf] using keep j jd
  have io := MachineBasinNearest.runIO (route D src q) s
  refine ⟨t,e,by simpa using eq,cells,⟨⟨ss.trans io.samples,cc.trans io.coins,oo.trans io.output,
    MachineAffineFrame.inputPos e (by rfl)⟩,?_,fun j h => cells _ (by omega) (by omega)⟩⟩
  intro j hj;simpa [a,route,runBlock,Atom.act,setI,setR,write,show j≠50 by omega,show j≠51 by omega,show j≠56 by omega] using
    ireg j (by omega)

def lowBase : ℚ := (2^104 : ℚ)⁻¹
def finish : List Op := [.mul 10 2 3,.sqrt 10 10,.mul 20 4 10,.sqrt 11 1,.lit 12 4,.mul 11 12 11,
  .sqrt 12 6,.div 12 12 11,.div 20 20 12,.lit 13 24,.mul 13 13 1,.mul 21 7 6,.div 21 21 13]

def code := Stmt.seq (MachinePublicConversions.convertList inputs) (.seq (raiseCode 4 1030 5)
  (.seq (raiseCode 6 1030 (1/200)) (.seq (raiseCode 7 1026 lowBase) (MachineArithmetic.compile finish))))

def cap (n r M z : ℕ) := (32*n+48)+(32*M+48)+(32*r+48)+(32*n+48)+(32*n+48)+(32*z+48)+416

private theorem algebra (v : ℕ → ℝ) (n r M z : ℕ) (hn : 0<n) (n1 : v 1=n) (m2 : v 2=M) (r3 : v 3=r)
    (a4 : v 4=(5:ℝ)^n) (a6 : v 6=(1/200:ℝ)^n) (a7 : v 7=PhaseBudget.low z) :
    MachineArithmetic.valid v finish ∧ MachineArithmetic.eval v finish 20=TrainingSchedule.radius r M n ∧
    MachineArithmetic.eval v finish 21=TrainingSchedule.cutoff (PhaseBudget.low z) n := by
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have p₁ : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 nr
  have p₂ : (0:ℝ)<(1/200:ℝ)^n := by positivity
  have p₃ : (0:ℝ)<4*Real.sqrt (n:ℝ) := by positivity
  have p₄ : (0:ℝ)<Real.sqrt ((1/200:ℝ)^n)/(4*Real.sqrt (n:ℝ)) := by positivity
  have p₅ : (0:ℝ)<24*n := by positivity
  simp [finish,MachineArithmetic.valid,MachineArithmetic.eval,Op.valid,Op.value,Op.dst,Op.update,write,
    n1,m2,r3,a4,a6,a7,TrainingSchedule.radius,TrainingSchedule.cutoff,Capture.clippingTolerance,p₂.le,
    p₃.ne',p₄.ne',p₅.ne',mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg r),nr.le]

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) {n r M z : ℕ} (hn : 0<n)
    (depth : s.ints 1030=n) (r0 : s.ints 1042=r) (width : s.ints 1230=M) (zg : s.ints 1026=z) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap n r M z ∧ t.reals 20=TrainingSchedule.radius r M n ∧
      t.reals 21=TrainingSchedule.cutoff (PhaseBudget.low z) n ∧ Frame s t := by
  obtain ⟨a,ea,vs,ai,ar,sa,ca,oa⟩ := MachinePublicConversions.calcExec xs tape inputs (by decide) (by decide) (by decide) s
  have frameA : Frame s a := ⟨⟨sa,ca,oa,MachineAffineFrame.inputPos ea (by rfl)⟩,
    fun j hj => ai j (by omega),fun j hj => ar j (by omega) (by simp [inputs];omega)⟩
  have nr : a.reals 1=(n:ℝ) := (vs (1030,1) (by decide)).trans (congrArg Nat.cast depth)
  have mr : a.reals 2=(M:ℝ) := (vs (1230,2) (by decide)).trans (congrArg Nat.cast width)
  have rr : a.reals 3=(r:ℝ) := (vs (1042,3) (by decide)).trans (congrArg Nat.cast r0)
  obtain ⟨b,eb,b4,br,fb⟩ := raiseExec xs tape a 4 1030 5 (by decide) (by decide) (by decide)
  obtain ⟨g,eg,g6,gr,fg⟩ := raiseExec xs tape b 6 1030 (1/200) (by decide) (by decide) (by decide)
  obtain ⟨w,ew,w7,wr,fw⟩ := raiseExec xs tape g 7 1026 lowBase (by decide) (by decide) (by decide)
  have an := (frameA.regs 1030 (by omega)).trans depth
  have bn := (fb.regs 1030 (by omega)).trans an
  have gz := ((frameA.trans (fb.trans fg)).regs 1026 (by omega)).trans zg
  rw [an] at eb b4;rw [bn] at eg g6;rw [gz] at ew w7
  have init (j : ℕ) (hj : j≤3) : w.reals j=a.reals j :=
    (wr j (by omega) (by omega)).trans ((gr j (by omega) (by omega)).trans (br j (by omega) (by omega)))
  have lz : w.reals 7=PhaseBudget.low z := by
    simpa [lowBase,PhaseBudget.low,inv_pow,←pow_mul] using w7
  obtain ⟨ok,x,y⟩ := algebra w.reals n r M z hn ((init _ (by decide)).trans nr) ((init _ (by decide)).trans mr)
    ((init _ (by decide)).trans rr) (by simpa using (wr 4 (by decide) (by decide)).trans ((gr _ (by decide) (by decide)).trans b4))
    (by simpa using (wr 6 (by decide) (by decide)).trans g6) lz
  obtain ⟨t,et,tm,io⟩ := MachineArithmetic.execute xs tape finish w ok
  have frameT : Frame w t := by
    refine ⟨⟨io.samples,io.coins,io.output,MachineAffineFrame.inputPos et (by rfl)⟩,?_,?_⟩
    · intro j hj;rcases hj with h|h
      · exact io.regs j (by omega)
      · exact MachineUpperFrame.keep et (bound:=93) (by decide) h
    · intro j hj;rw [tm]
      simp [finish,MachineArithmetic.eval,Op.update,Op.dst,write,show j≠10 by omega,show j≠11 by omega,
        show j≠12 by omega,show j≠13 by omega,show j≠20 by omega,show j≠21 by omega]
  refine ⟨t,_,ea.seq (eb.seq (eg.seq (ew.seq et))),?_,tm ▸ x,tm ▸ y,frameA.trans (fb.trans (fg.trans (fw.trans frameT)))⟩
  change MachinePublicConversions.cost s inputs+((32*n+48)+((32*n+48)+((32*z+48)+416)))≤_
  simp [MachinePublicConversions.cost,inputs,depth,width,r0,cap];omega

end SeparatedGMM.MachineTrainingRadii
