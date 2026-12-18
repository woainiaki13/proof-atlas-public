import SeparatedGMM.MachineScalar
import SeparatedGMM.MachineGaussianBatch

/-! A two-array sum for real dot products and squared distances. It supports
both contiguous real arrays and the real/imaginary layout of complex signals. -/
noncomputable section
namespace SeparatedGMM.MachineRealFold
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineScalar MachineGaussianBatch

abbrev F := Expr 2
def lift : F → Expr 3
  | .rat c => .rat c
  | .var i => .var i.castSucc
  | .bin op a b => .bin op (lift a) (lift b)

@[simp] theorem liftEval (f : F) (x : Fin 3 → ℝ) : (lift f).eval x=f.eval (fun i=>x i.castSucc) := by
  induction f <;> simp_all [lift,Expr.eval]

def inputs : Fin 3 → ℕ := ![50,51,60]
def expr (f : F) := Expr.bin Bin.add (.var 2) (lift f)
def data (x y : ℝ) : Fin 2 → ℝ := ![x,y]

def programStep (f : F) := Stmt.seq (MachineScalar.compile inputs 100 2 (expr f))
  (.seq (.prim (.copy 60 100) rfl) (assignments [.inc 50,.inc 51]))
def loop (f : F) := countdown 56 (programStep f)
def cost (f : F) := (expr f).cost+24

theorem stepExec {d n} (xs : List Bool) (tape : Tape d n) (f : F) (s : State) (A B : ℕ)
    (width : (expr f).width≤28) (la : 30≤A) (lb : 30≤B)
    (a : s.ints 50=A) (b : s.ints 51=B) (z : s.ints 60=0) :
    ∃ t, Executes xs tape (programStep f) s t (cost f) ∧ t.reals 0=s.reals 0+f.eval (data (s.reals A) (s.reals B)) ∧
      t.ints 50=A+1 ∧ t.ints 51=B+1 ∧
      (∀ j, j<100 → j≠50 → j≠51 → t.ints j=s.ints j) ∧ (∀ j, 30≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  have low (i : Fin 3) : inputs i<100 := by fin_cases i <;> decide
  have space (i : Fin 3) : outside 2 (expr f).width (s.ints (inputs i)) := by
    fin_cases i <;> simp [inputs,outside,a,b,z] <;> omega
  obtain ⟨u,hu,res⟩ := MachineScalar.compileExec xs tape inputs (fun i=>realReg s (inputs i)) (expr f) 100 2 s
    (fun i=>Or.inl (low i)) space (fun _=>rfl)
  let v := setR u 60 (realReg u 100)
  let t := assigned v [.inc 50,.inc 51]
  have copy : Executes xs tape (.prim (.copy 60 100) rfl) u v 8 := .prim rfl
  have ui (j : ℕ) (hj : j<100) := res.ints j (Or.inl hj)
  have up : u.ints 60=0 := (ui 60 (by decide)).trans z
  have ex : (expr f).eval (fun i=>realReg s (inputs i))=s.reals 0+f.eval (data (s.reals A) (s.reals B)) := by
    simp only [expr,Expr.eval,Bin.val,liftEval]
    congr 1
    · exact congrArg s.reals z
    · apply congrArg (fun x=>f.eval x)
      funext i
      fin_cases i <;> simp [inputs,data,realReg,a,b]
  refine ⟨t,hu.seq (copy.seq (assignmentsExec xs tape [.inc 50,.inc 51] v)),?_,?_,?_,?_,?_,res.samples,res.coins,res.output⟩
  · change write u.reals (u.ints 60) _ 0=_
    rw [up,write,if_pos rfl]
    change u.reals (u.ints 100)=_
    rw [res.points,res.value,ex]
  · simp [t,v,setR,assigned,Assignment.act,setI,write,ui,a]
  · simp [t,v,setR,assigned,Assignment.act,setI,write,ui,b]
  · intro j hi h50 h51; simp [t,v,setR,assigned,Assignment.act,setI,write,ui,h50,h51,hi]
  · intro j hj
    change write u.reals (u.ints 60) _ j=_
    rw [up,write,if_neg (show j≠0 by omega)]
    exact res.reals j (Or.inr (by omega))

def value (f : F) (s : State) (A B i : ℕ) := f.eval (data (s.reals (A+i)) (s.reals (B+i)))

theorem sumExec {d n} (xs : List Bool) (tape : Tape d n) (f : F) (width : (expr f).width≤28)
    (m A B : ℕ) (s : State) (cnt : s.ints 56=m) (la : 30≤A) (lb : 30≤B)
    (a : s.ints 50=A) (b : s.ints 51=B) (z : s.ints 60=0) :
    ∃ t, Executes xs tape (loop f) s t ((cost f+24)*m+8) ∧
      t.reals 0=s.reals 0+∑ i : Fin m, value f s A B i ∧
      (∀ j, j<100 → j≠50 → j≠51 → j≠56 → t.ints j=s.ints j) ∧ (∀ j, 30≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing A B s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 56) cnt,by simp,fun _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let v := setI s 56 m
    have vi (i : ℕ) (hi : i≠56) : v.ints i=s.ints i := by simp [v,setI,write,hi]
    have dec_ : Executes xs tape (.prim (.dec 56) rfl) s v 8 := by apply Executes.prim; simp [Machine.step,place,v,setI,cnt]
    obtain ⟨u,run,val,ua,ub,ui,ur,us,uc,uo⟩ := stepExec xs tape f v A B width la lb
      ((vi _ (by decide)).trans a) ((vi _ (by decide)).trans b) ((vi _ (by decide)).trans z)
    have um : u.ints 56=m := by simpa [v,setI,write] using ui 56 (by decide) (by decide) (by decide)
    have uz : u.ints 60=0 := (ui 60 (by decide) (by decide) (by decide)).trans ((vi _ (by decide)).trans z)
    obtain ⟨t,tail,tv,ti,tr,ts,tc,to_⟩ := ih (A+1) (B+1) u um (by omega) (by omega) ua ub uz
    have nz : ¬(Guard.zero 56).holds s := by change s.ints 56≠0; omega
    refine ⟨t,?_,?_,fun j hi h50 h51 h56=>(ti j hi h50 h51 h56).trans ((ui j hi h50 h51).trans (vi j h56)),
      fun j hj=>(tr j hj).trans (ur j hj),ts.trans us,tc.trans uc,to_.trans uo⟩
    · convert Executes.untilIter nz (dec_.seq run) tail using 1; ring
    · have shift (i : Fin m) : value f u (A+1) (B+1) i=value f s A B i.succ := by
        unfold value
        rw [ur _ (by omega),ur _ (by omega)]
        simp +arith [v,setI]
      rw [tv,val,Fin.sum_univ_succ,Finset.sum_congr rfl (fun i _=>shift i)]
      simp [value,v,setI,add_assoc]

def dot : F := .bin .mul (.var 0) (.var 1)
def delta : F := .bin .sub (.var 0) (.var 1)
def sqDist : F := .bin .mul delta delta

@[simp] theorem dotVal (x y : ℝ) : dot.eval (data x y)=x*y := rfl
@[simp] theorem distanceVal (x y : ℝ) : sqDist.eval (data x y)=(x-y)^2 := by simp [sqDist,delta,Bin.val,Expr.eval,data,pow_two]

end SeparatedGMM.MachineRealFold
