import SeparatedGMM.MachineNormalGenerator

/-! Feed a polynomial public request for normal coordinates to the calibrated
generator, then serialize the resulting vector on the actual output channel. -/
namespace SeparatedGMM.MachineNormalProgram
open Machine MachineCompiler MachineInput MachineNatural MachineSchedule MachinePublicTape
  MachineGaussianBatch MachineNormalGenerator MachineTapeLayout MachineBuffer TapeLayout

def vars (d k s R t : ℕ) : Fin 5 → ℕ := ![d,k,s,R,t]
def extVars (x : Fin 5 → ℕ) (Q : ℕ) : Fin 7 → ℕ := ![x 0,x 1,x 2,x 3,x 4,0,Q]

def substitute {a b} (f : Fin a → Expr b) : Expr a → Expr b
  | .nat n => .nat n
  | .var i => f i
  | .plus e g => .plus (substitute f e) (substitute f g)
  | .times e g => .times (substitute f e) (substitute f g)

@[simp] theorem substituteEval {a b} (e : Expr a) (f : Fin a → Expr b) (x : Fin b → ℕ) :
    (substitute f e).eval x=e.eval (fun i=>(f i).eval x) := by induction e <;> simp_all [substitute,Expr.eval]

def extendExpr (q : Expr 5) : Fin 7 → Expr 5 := ![.var 0,.var 1,.var 2,.var 3,.var 4,.nat 0,q]

theorem extEval (q : Expr 5) (x : Fin 5 → ℕ) : (fun i => ((extendExpr q) i).eval x) = extVars x (q.eval x) := by
  funext i
  fin_cases i <;> rfl

def rootPoly (A : ℕ) (q : Expr 5) := substitute (extendExpr q) (reindex inputReg (rootCount A))
def lengthPoly (q : Expr 5) := substitute (extendExpr q) (reindex inputReg rejectCount)
def obsPoly (q : Expr 5) := Expr.plus (.times (.nat 68000) (.var 1))
  (.times q (.plus (lengthPoly q) (lengthPoly q)))
def bitsPoly (A : ℕ) (q : Expr 5) := Expr.times q ((rootPoly A q).power 2)

@[simp] theorem obsPolyEq (q : Expr 5) (x : Fin 5 → ℕ) :
    (obsPoly q).eval x=nObs (x 1) (q.eval x) (GaussianTape.rejectCount (x 1) (q.eval x)) := by
  simp [obsPoly,lengthPoly,Expr.eval,extEval,extVars,inputReg,nObs]
  ring

@[simp] theorem bitsPolyEq (A : ℕ) (q : Expr 5) (x : Fin 5 → ℕ) :
    (bitsPoly A q).eval x=nBits (q.eval x) (GaussianTape.rootCount A (x 1) (x 3) (q.eval x)) := by
  simp [bitsPoly,rootPoly,Expr.eval,extEval,extVars,inputReg,nBits]

def total : Expr 5 := .plus (.plus (.plus (.plus (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)

def bound (A : ℕ) (q : Expr 5) : Expr 5 := .plus (.times (.nat 32) total)
  (.plus q.cost (.plus (substitute (extendExpr q) (budget A))
    (.plus (.times (.nat 40) q) (.plus (.nat 152) (.plus (obsPoly q) (bitsPoly A q))))))

theorem boundEval (A d k s R t : ℕ) (q : Expr 5) :
    let x := vars d k s R t
    let Q := q.eval x
    let L := GaussianTape.rejectCount k Q
    let root := GaussianTape.rootCount A k R Q
    (bound A q).eval x=32*(d+k+s+R+t)+q.cost.eval x+(budget A).eval (extVars x Q)+
      40*Q+152+nObs k Q L+nBits Q root := by
  simp [bound,total,Expr.eval,extEval,vars]
  ring

def addresses : List Assignment := [.copy 8 6,.const 9 30]
def cmd (A : ℕ) (q : Expr 5) :=
  Stmt.seq (readAll 0 5 5) (.seq (compileExpr 6 q) (.seq (MachineNormalGenerator.code A)
    (.seq (assignments addresses) (flush 8 9))))

theorem readBank (k d s R t n : ℕ) (tape : Tape d n) :
    ∃ z, Executes (unaryInput k d s R t) tape (readAll 0 5 5) {} z (32*(d+k+s+R+t)+120) ∧
      (∀ i : Fin 5, z.ints i=vars d k s R t i) ∧ z.ints 5=0 ∧ z.samples=0 ∧ z.coins=0 ∧ z.outputRev=[] := by
  obtain ⟨z,h,_,regs,_,hs,hc,ho⟩ := readAllExec tape [d,k,s,R,t] 0 5 (by simp)
    (unaryInput k d s R t) [] [] {} (by simp [unaryInput,encode,unary]) rfl
  refine ⟨z,by simpa +arith using h,?_,by simp [regs,store,write],hs,hc,ho⟩
  intro i
  fin_cases i <;> simp [regs,store,write,vars]

theorem runExact (A d k s R t n : ℕ) (q : Expr 5) (tape : Tape d n) (hk : 0<k) (hd : 0<d)
    (hR : 0<R) (hA : 0<A) (cap : (bound A q).eval (vars d k s R t) ≤ n) :
    let x := vars d k s R t
    let Q := q.eval x
    let L := GaussianTape.rejectCount k Q
    let root := GaussianTape.rootCount A k R Q
    ∃ (ho : nObs k Q L≤n) (hb : nBits Q root≤n),
      Machine.run (program (cmd A q)) k d s R t n tape=some (List.ofFn (GaussianTape.output hk ⟨0,hd⟩
        R root L Q (GaussianTape.eta Q) (layout k Q L root ho hb (history tape)))) := by
  intro x Q L root
  have bnd := boundEval A d k s R t q
  change (bound A q).eval x=32*(d+k+s+R+t)+q.cost.eval x+(budget A).eval (extVars x Q)+40*Q+152+
    nObs k Q L+nBits Q root at bnd
  change (bound A q).eval x ≤ n at cap
  rw [bnd] at cap
  have ho : nObs k Q L≤n := by omega
  have hb : nBits Q root≤n := by omega
  let xs := unaryInput k d s R t
  obtain ⟨a,ha,av,a5,as_,ab,ao⟩ := readBank k d s R t n tape
  obtain ⟨b,hb',bq,bi,bd⟩ := compileExprExec xs tape q 6 (by decide) x a av
  have bank : (fun i : Fin 7 => b.ints i) = extVars x Q := by
    funext i
    fin_cases i
    · exact (bi 0 (by decide)).trans (av 0)
    · exact (bi 1 (by decide)).trans (av 1)
    · exact (bi 2 (by decide)).trans (av 2)
    · exact (bi 3 (by decide)).trans (av 3)
    · exact (bi 4 (by decide)).trans (av 4)
    · exact (bi 5 (by decide)).trans a5
    · exact bq
  obtain ⟨u,c,hu,cb,vals,_,_,uo,ui⟩ := generatorExec xs tape b A k R Q hk hd hR hA
    (congrFun bank 0) (congrFun bank 1) (congrFun bank 3) bq
    (bd.2.2.1.trans as_) (bd.2.2.2.1.trans ab) ho hb
  rw [bank] at cb
  let w := assigned u addresses
  have w8 : w.ints 8=Q := by change u.ints 6=Q; exact (ui _ (by decide)).trans bq
  obtain ⟨z,hz,_,out⟩ := flushExec xs tape 8 9 (by decide) Q w w8
  have wordsEq : words w.reals (w.ints 9) Q=List.ofFn (GaussianTape.output hk ⟨0,hd⟩
      R root L Q (GaussianTape.eta Q) (layout k Q L root ho hb (history tape))) := by
    exact congrArg List.ofFn (funext vals)
  have empty : w.outputRev=[] := uo.trans (bd.2.2.2.2.trans ao)
  rw [wordsEq,empty,List.append_nil] at out
  have path := ha.seq (hb'.seq (hu.seq ((assignmentsExec xs tape addresses u).seq hz)))
  have charge : 32*(d+k+s+R+t)+120+(q.cost.eval x+(c+(8*addresses.length+(40*Q+8))))+8≤n := by
    change 32*(d+k+s+R+t)+120+(q.cost.eval x+(c+(8*2+(40*Q+8))))+8≤n; omega
  exact ⟨ho,hb,by simpa [cmd,out] using run_compiled path charge⟩

end SeparatedGMM.MachineNormalProgram
