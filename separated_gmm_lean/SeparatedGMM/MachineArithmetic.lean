import SeparatedGMM.MachineGaussianBatch

/-! Compile finite real straight-line arithmetic, including guarded square
roots and divisions, without treating nonlinear operations as total machine
primitives. The arithmetic bank uses literal cell addresses. -/
noncomputable section
namespace SeparatedGMM.MachineArithmetic
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch

inductive Op where
  | lit (dst : ℕ) (q : ℚ)
  | copy (dst x : ℕ)
  | add (dst x y : ℕ)
  | sub (dst x y : ℕ)
  | mul (dst x y : ℕ)
  | div (dst x y : ℕ)
  | sqrt (dst x : ℕ)

def Op.dst : Op → ℕ | .lit i _ | .copy i _ | .add i _ _ | .sub i _ _ | .mul i _ _ | .div i _ _ | .sqrt i _ => i

def Op.x : Op → ℕ | .lit _ _=>0 | .copy _ x | .add _ x _ | .sub _ x _ | .mul _ x _ | .div _ x _ | .sqrt _ x=>x

def Op.y : Op → ℕ | .lit _ _ | .copy _ _ | .sqrt _ _ => 0 | .add _ _ y | .sub _ _ y | .mul _ _ y | .div _ _ y=>y

def Op.value (v : ℕ → ℝ) : Op → ℝ
  | .lit _ q=>q | .copy _ x=>v x | .add _ x y=>v x+v y | .sub _ x y=>v x-v y
  | .mul _ x y=>v x*v y | .div _ x y=>v x/v y | .sqrt _ x=>Real.sqrt (v x)

def Op.valid (v : ℕ → ℝ) : Op → Prop | .div _ _ y=>v y≠0 | .sqrt _ x=>0≤v x | _=>True

def Op.update (v : ℕ → ℝ) (o : Op) := write v o.dst (o.value v)
def Op.inputs (o : Op) : List Assignment := [.const 90 o.dst,.const 91 o.x,.const 92 o.y]

def Op.primitive : Op → Stmt
  | .lit _ q => .prim (.literal 90 q) rfl
  | .copy .. => .prim (.copy 90 91) rfl
  | .add .. => .prim (.add 90 91 92) rfl
  | .sub .. => .prim (.sub 90 91 92) rfl
  | .mul .. => .prim (.mul 90 91 92) rfl
  | .div .. => .prim (.div 90 91 92) rfl
  | .sqrt .. => .prim (.sqrt 90 91) rfl

def Op.compile (o : Op) := Stmt.seq (assignments o.inputs) o.primitive

def compile : List Op → Stmt | [] => .skip | o::L => .seq o.compile (compile L)
def eval (v : ℕ → ℝ) : List Op → ℕ → ℝ | []=>v | o::L=>eval (o.update v) L
def valid (v : ℕ → ℝ) : List Op → Prop | []=>True | o::L=>o.valid v ∧ valid (o.update v) L

structure Frame (s t : State) : Prop where
  regs : ∀ j, j<90 → t.ints j=s.ints j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem opExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (o : Op) (hv : o.valid s.reals) :
    ∃ t, Executes xs tape o.compile s t 32 ∧ t.reals=o.update s.reals ∧ Frame s t := by
  let a := assigned s o.inputs
  let t := setR a 90 (o.value s.reals)
  have route := assignmentsExec xs tape o.inputs s
  have ar : a.reals=s.reals := (assignedData o.inputs s).1
  have ad : a.ints 90=o.dst := by simp [a,Op.inputs,assigned,Assignment.act,setI,write]
  have ax : a.ints 91=o.x := by simp [a,Op.inputs,assigned,Assignment.act,setI,write]
  have ay : a.ints 92=o.y := by simp [a,Op.inputs,assigned,Assignment.act,setI,write]
  have step : Executes xs tape o.primitive a t 8 := by
    cases o <;> apply Executes.prim <;> simp_all [Op.value,Op.valid,Op.x,Op.y,Op.dst,Machine.step,place,t,setR]
  have data_ := assignedData o.inputs s
  refine ⟨t,route.seq step,by change write a.reals (a.ints 90) _=_; rw [ar,ad]; rfl,
    ⟨?_,data_.2.2.1,data_.2.2.2.1,data_.2.2.2.2⟩⟩
  intro j hj; simp [t,setR,a,assigned,Op.inputs,Assignment.act,setI,write,show j≠90 by omega,show j≠91 by omega,show j≠92 by omega]

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (L : List Op) (s : State) (hv : valid s.reals L) :
    ∃ t, Executes xs tape (compile L) s t (32*L.length) ∧ t.reals=eval s.reals L ∧ Frame s t := by
  induction L generalizing s with
  | nil => exact ⟨s,.skip _,rfl,⟨fun _ _=>rfl,rfl,rfl,rfl⟩⟩
  | cons o L ih =>
    obtain ⟨a,run,ra,fa⟩ := opExec xs tape s o hv.1
    obtain ⟨t,tail,rt,ft⟩ := ih a (ra ▸ hv.2)
    refine ⟨t,?_,by simpa only [eval,ra] using rt,⟨fun j hj=>(ft.regs j hj).trans (fa.regs j hj),
      ft.samples.trans fa.samples,ft.coins.trans fa.coins,ft.output.trans fa.output⟩⟩
    convert run.seq tail using 1; simp [Nat.mul_add,Nat.add_comm]

end SeparatedGMM.MachineArithmetic
