import SeparatedGMM.MachineNatural
import SeparatedGMM.GaussianTape

/-! Compile the public integer polynomial schedules into the exact-real
machine's unary increment, decrement and copy operations. -/
namespace SeparatedGMM.MachineSchedule
open Machine MachineCompiler MachineInput MachineNatural

inductive Expr (v : ℕ) where
  | nat (x : ℕ)
  | var (i : Fin v)
  | plus (a b : Expr v)
  | times (a b : Expr v)

def Expr.eval {v} (x : Fin v → ℕ) : Expr v → ℕ
  | .nat n => n
  | .var i => x i
  | .plus a b => a.eval x + b.eval x
  | .times a b => a.eval x * b.eval x

/-- Values with register index below dst, including the public inputs, survive
the whole computation. Registers at and above dst are compiler temporaries. -/
def compileExpr {v} (dst : ℕ) : Expr v → Stmt
  | .nat n => .prim (.iconst dst n) rfl
  | .var i => .prim (.icopy dst i.val) rfl
  | .plus a b => .seq (compileExpr dst a)
      (.seq (compileExpr (dst+1) b) (add dst (dst+1) (dst+2)))
  | .times a b => .seq (compileExpr dst a)
      (.seq (compileExpr (dst+1) b) (mul dst dst (dst+1) (dst+2) (dst+3)))

def Expr.cost {v} : Expr v → Expr v
  | .nat _ | .var _ => .nat 8
  | .plus a b => .plus a.cost (.plus b.cost (.plus (.times (.nat 32) b) (.nat 16)))
  | .times a b => .plus a.cost (.plus b.cost
      (.plus (.times (.plus (.nat 40) (.times (.nat 32) b)) a) (.nat 24)))

theorem compileExprExec {d n v} (xs : List Bool) (tape : Tape d n) (e : Expr v) (dst : ℕ)
    (hdst : v≤dst) (x : Fin v → ℕ) (s : State) (regs : ∀ i : Fin v, s.ints i.val=x i) :
    ∃ t, Executes xs tape (compileExpr dst e) s t (e.cost.eval x) ∧ t.ints dst=e.eval x ∧
      (∀ j<dst, t.ints j=s.ints j) ∧ SameData s t := by
  induction e generalizing dst s with
  | nat a =>
    refine ⟨setI s dst a,.prim rfl,by simp [setI,write,Expr.eval],?_,.refl _⟩
    intro j hj; simp [setI,write,Nat.ne_of_lt hj]
  | var i =>
    refine ⟨setI s dst (s.ints i),.prim rfl,by simp [setI,write,Expr.eval,regs],?_,.refl _⟩
    intro j hj; simp [setI,write,Nat.ne_of_lt hj]
  | plus e f eh fh =>
    obtain ⟨u,hu,uv,ui,ud⟩ := eh dst hdst s regs
    obtain ⟨w,hw,wv,wi,wd⟩ := fh (dst+1) (by omega) u (fun i => (ui i (by omega)).trans (regs i))
    obtain ⟨t,ht,tv,ti,td⟩ := addExec xs tape dst (dst+1) (dst+2) w (by omega)
    rw [wv] at ht tv
    refine ⟨t,hu.seq (hw.seq ht),?_,fun j hj => (ti j (by omega) (by omega)).trans
      ((wi j (by omega)).trans (ui j hj)),ud.trans (wd.trans td)⟩
    exact tv.trans (by rw [wi dst (by omega),uv]; rfl)
  | times e f eh fh =>
    obtain ⟨u,hu,uv,ui,ud⟩ := eh dst hdst s regs
    obtain ⟨w,hw,wv,wi,wd⟩ := fh (dst+1) (by omega) u (fun i => (ui i (by omega)).trans (regs i))
    obtain ⟨t,ht,tv,ti,td⟩ := mulExec xs tape dst dst (dst+1) (dst+2) (dst+3) w
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [wv,wi dst (by omega),uv] at ht tv
    refine ⟨t,hu.seq (hw.seq ht),tv,?_,ud.trans (wd.trans td)⟩
    intro j hj
    exact (ti j (by omega) (by omega) (by omega)).trans ((wi _ (by omega)).trans (ui j hj))

theorem polynomialBound {v} (e : Expr v) : ∃ B a : ℕ, ∀ (T : ℕ) (x : Fin v → ℕ),
    1≤T → (∀ i, x i≤T) → e.eval x ≤ B*T^a := by
  induction e with
  | nat c => exact ⟨c,0,by simp [Expr.eval]⟩
  | var i => exact ⟨1,1,by intro T x _ hx; simpa [Expr.eval] using hx i⟩
  | plus e f eh fh =>
    obtain ⟨A,a,ha⟩ := eh
    obtain ⟨B,b,hb⟩ := fh
    refine ⟨A+B,max a b,?_⟩
    intro T x pos bounds
    rw [Nat.add_mul]
    apply Nat.add_le_add
    · exact (ha T x pos bounds).trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ pos (le_max_left ..)))
    · exact (hb T x pos bounds).trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ pos (le_max_right ..)))
  | times e f eh fh =>
    obtain ⟨A,a,ha⟩ := eh
    obtain ⟨B,b,hb⟩ := fh
    refine ⟨A*B,a+b,?_⟩
    intro T x pos bounds
    simpa [Expr.eval,pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul (ha T x pos bounds) (hb T x pos bounds)

def Expr.power {v} (a : Expr v) : ℕ → Expr v
  | 0 => .nat 1
  | n+1 => .times (a.power n) a

@[simp] theorem evalPower {v} (vals : Fin v → ℕ) (a : Expr v) (q : ℕ) :
    (a.power q).eval vals=(a.eval vals)^q := by induction q <;> simp_all [Expr.power,Expr.eval,pow_succ]

/-- Register inputs for these expressions are k, R and Q, in that order. -/
def denominator : Expr 3 := .times (.nat 1600) (.plus (.var 2) (.nat 1))
def rejectCount : Expr 3 := .times (.times (.nat 17) (.var 0)) denominator
def rootCount (A : ℕ) : Expr 3 := .times (.nat A)
  ((Expr.times (.times (.times (.nat 54400000000) ((.var 0 : Expr 3).power 2))
    ((.var 1 : Expr 3).power 2)) (denominator.power 3)).power 4)

@[simp] theorem rejectCountEq (v : Fin 3 → ℕ) :
    rejectCount.eval v=GaussianTape.rejectCount (v 0) (v 2) := rfl
@[simp] theorem rootCountEq (A : ℕ) (v : Fin 3 → ℕ) :
    (rootCount A).eval v=GaussianTape.rootCount A (v 0) (v 1) (v 2) := by
  simp [rootCount,Expr.eval,GaussianTape.rootCount,GaussianTape.cdfBase,denominator,GaussianTape.epsDen]

end SeparatedGMM.MachineSchedule
