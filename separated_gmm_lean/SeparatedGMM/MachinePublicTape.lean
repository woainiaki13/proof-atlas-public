import SeparatedGMM.MachineSchedule
import SeparatedGMM.MachineGaussianBatch

/-! The public schedule and all input-dependent address calculations for the
Gaussian tape are computed by finite programs from registers k, R, Q. -/
namespace SeparatedGMM.MachinePublicTape
open Machine MachineCompiler MachineInput MachineSchedule MachineNatural MachineGaussianBatch

def compileList {v} (start : ℕ) : List (Expr v) → Stmt
  | [] => .skip
  | e::es => .seq (compileExpr start e) (compileList (start+1) es)

def costList {v} : List (Expr v) → Expr v
  | [] => .nat 0
  | e::es => .plus e.cost (costList es)

theorem compileListExec {v d n} (xs : List Bool) (tape : Tape d n) (es : List (Expr v))
    (start : ℕ) (fresh : v≤start) (x : Fin v → ℕ) (s : State) (regs : ∀ i : Fin v, s.ints i=x i) :
    ∃ t, Executes xs tape (compileList start es) s t ((costList es).eval x) ∧
      (∀ i : Fin es.length, t.ints (start+i)=(es.get i).eval x) ∧
      (∀ j<start, t.ints j=s.ints j) ∧ SameData s t := by
  induction es generalizing s start with
  | nil => exact ⟨s,.skip s,(fun i => Fin.elim0 i),fun _ _ => rfl,.refl _⟩
  | cons e es ih =>
    obtain ⟨a,ha,va,keep,da⟩ := compileExprExec xs tape e start fresh x s regs
    obtain ⟨b,hb,vb,kb,db⟩ := ih (start+1) (by omega) a (fun i => (keep i (by omega)).trans (regs i))
    refine ⟨b,ha.seq hb,?_,fun j hj => (kb j (by omega)).trans (keep j hj),da.trans db⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (kb start (by omega)).trans va
    · simpa +arith using vb j

def reindex {a b : ℕ} (f : Fin a → Fin b) : Expr a → Expr b
  | .nat n => .nat n
  | .var i => .var (f i)
  | .plus e g => .plus (reindex f e) (reindex f g)
  | .times e g => .times (reindex f e) (reindex f g)

@[simp] theorem evalReindex {a b : ℕ} (f : Fin a → Fin b) (e : Expr a) (x : Fin b → ℕ) :
    (reindex f e).eval x=e.eval (fun i => x (f i)) := by induction e <;> simp_all [reindex,Expr.eval]

/-- readAll puts k and R in slots 1 and 3. Its caller supplies Q in slot 6. -/
def inputReg : Fin 3 → Fin 7 := ![1,3,6]

def table (A : ℕ) : List (Expr 7) :=
  let k : Expr 7 := .var 1
  let R : Expr 7 := .var 3
  let Q : Expr 7 := .var 6
  let base := (.plus (.nat 30) Q : Expr 7)
  let root := reindex inputReg (rootCount A)
  let L := reindex inputReg rejectCount
  let m := (.times (.nat 34000) k : Expr 7)
  [ .times root root,.plus L L,base,.plus base L,.plus (.plus base L) L,L,.nat 30,Q,.nat 0,
    .plus m m,.plus base m,m,root,reindex inputReg denominator,.times (.times (.nat 800000000) k) R ]

structure Counts (s : State) (k R Q A : ℕ) : Prop where
  signs : s.ints 31=(GaussianTape.rootCount A k R Q)^2
  raw : s.ints 32=GaussianTape.rejectCount k Q+GaussianTape.rejectCount k Q
  base : s.ints 33=30+Q
  left : s.ints 34=(30+Q)+(GaussianTape.rejectCount k Q-1)
  right : s.ints 35=(30+Q)+GaussianTape.rejectCount k Q+(GaussianTape.rejectCount k Q-1)
  Lreg : s.ints 36=GaussianTape.rejectCount k Q
  ptr : s.ints 37=30
  count : s.ints 38=Q
  pilotObs : s.ints 40=34000*k+34000*k
  pilotRight : s.ints 41=(30+Q)+34000*k
  pilotPairs : s.ints 42=34000*k
  norm : s.ints 43=GaussianTape.rootCount A k R Q
  denom : s.ints 44=GaussianTape.epsDen Q
  factor : s.ints 45=800000000*k*R

def countsCmd (A : ℕ) := Stmt.seq (compileList 31 (table A)) (.seq (.prim (.dec 34) rfl) (.prim (.dec 35) rfl))

theorem countsExec {d n} (xs : List Bool) (tape : Tape d n) (A k R Q : ℕ) (hk : 0<k) (s : State)
    (kreg : s.ints 1=k) (Rreg : s.ints 3=R) (Qreg : s.ints 6=Q) :
    ∃ t c, Executes xs tape (countsCmd A) s t c ∧ c=((costList (table A)).eval (fun i => s.ints i))+16 ∧
      Counts t k R Q A ∧ (∀ j<31, t.ints j=s.ints j) ∧ SameData s t := by
  obtain ⟨u,hu,vals,mem,data_⟩ := compileListExec xs tape (table A) 31 (by decide) (fun i => s.ints i) s (fun _=>rfl)
  let a := setI u 34 (u.ints 34-1)
  let t := setI a 35 (a.ints 35-1)
  have decA : Executes xs tape (.prim (.dec 34) rfl) u a 8 := .prim rfl
  have decT : Executes xs tape (.prim (.dec 35) rfl) a t 8 := .prim rfl
  have e (i : Fin 15) := vals (show Fin (table A).length from i)
  have Lpos : 0<GaussianTape.rejectCount k Q := by unfold GaussianTape.rejectCount GaussianTape.epsDen; positivity
  refine ⟨t,_,hu.seq (decA.seq decT),rfl,?_,?_,data_⟩
  · constructor
    all_goals first
      | simpa [t,a,setI,write,pow_two,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 0
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 1
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 2
      | (have h := e 3; simp [table,Expr.eval,inputReg,kreg,Qreg] at h; simp [t,a,setI,write,h]; omega)
      | (have h := e 4; simp [table,Expr.eval,inputReg,kreg,Qreg] at h; simp [t,a,setI,write,h]; omega)
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 5
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 6
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 7
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 9
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 10
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 11
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 12
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg,denominator,GaussianTape.epsDen] using e 13
      | simpa [t,a,setI,write,table,Expr.eval,inputReg,kreg,Rreg,Qreg] using e 14
  · intro j hj
    simp [t,a,setI,write,show j≠35 by omega,show j≠34 by omega,mem j hj]

end SeparatedGMM.MachinePublicTape
