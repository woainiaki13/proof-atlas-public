import Mathlib.Data.Real.Sqrt

/-! A finite-program exact-real register machine for the learning question.
    Instructions carry natural register identifiers and rational constants. The
    integer bank also supplies indirect addresses into the real bank. No
    instruction has access to a label, a true parameter or an arbitrary real
    constant. The interpreter is a mathematical semantics on exact reals. -/

namespace SeparatedGMM
namespace Machine

inductive Instr where
  | iconst (dst value : Nat)
  | icopy (dst src : Nat)
  | iread (dst addr : Nat)
  | iwrite (addr src : Nat)
  | inc (dst : Nat)
  | dec (dst : Nat)
  | jump (label : Nat)
  | jumpZero (src label : Nat)
  | input (dst : Nat)
  | literal (dst : Nat) (value : ℚ)
  | copy (dst src : Nat)
  | add (dst x y : Nat)
  | sub (dst x y : Nat)
  | mul (dst x y : Nat)
  | div (dst x y : Nat)
  | sqrt (dst x : Nat)
  | jumpLE (x y label : Nat)
  | sample (dst : Nat)
  | coin (dst : Nat)
  | emit (src : Nat)
  | halt
deriving Repr

abbrev Program := List Instr

structure State where
  pc : Nat := 0
  ints : Nat → Nat := fun _ => 0
  reals : Nat → ℝ := fun _ => 0
  inputPos : Nat := 0
  samples : Nat := 0
  coins : Nat := 0
  outputRev : List ℝ := []

structure Tape (d budget : Nat) where
  observations : Fin budget → Fin d → ℝ
  bits : Fin budget → Bool

def write {α : Type} (bank : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else bank j

inductive Step where
  | next (state : State)
  | done (out : List ℝ)
  | fault

def Instr.charge (d : Nat) : Instr → Nat
  | .sample _ => 8 + 4*d
  | _ => 8

noncomputable def step {d budget : Nat} (input : List Bool) (tape : Tape d budget)
    (s : State) (op : Instr) : Step := by
  classical
  let advance : State := {s with pc := s.pc + 1}
  let putI := fun i v => Step.next {advance with ints := write s.ints i v}
  let putR := fun i v => Step.next {advance with reals := write s.reals (s.ints i) v}
  let r := fun i => s.reals (s.ints i)
  exact match op with
  | .iconst i v => putI i v
  | .icopy i j => putI i (s.ints j)
  | .iread i a => putI i (s.ints (s.ints a))
  | .iwrite a j => putI (s.ints a) (s.ints j)
  | .inc i => putI i (s.ints i + 1)
  | .dec i => putI i (s.ints i - 1)
  | .jump l => .next {s with pc := l}
  | .jumpZero i l => .next (if s.ints i = 0 then {s with pc := l} else advance)
  | .input i =>
      let v := if input[s.inputPos]?.getD false then 1 else 0
      .next {advance with ints := write s.ints i v, inputPos := s.inputPos + 1}
  | .literal i v => putR i (v : ℝ)
  | .copy i x => putR i (r x)
  | .add i x y => putR i (r x + r y)
  | .sub i x y => putR i (r x - r y)
  | .mul i x y => putR i (r x * r y)
  | .div i x y => if r y = 0 then .fault else putR i (r x / r y)
  | .sqrt i x => if r x < 0 then .fault else putR i (Real.sqrt (r x))
  | .jumpLE x y l => .next (if r x ≤ r y then {s with pc := l} else advance)
  | .sample i =>
      if h : s.samples < budget then
        let base := s.ints i
        let bank := fun j => if base ≤ j then
            if hj : j - base < d then tape.observations ⟨s.samples,h⟩ ⟨j-base,hj⟩
            else s.reals j
          else s.reals j
        .next {advance with reals := bank, samples := s.samples + 1}
      else .fault
  | .coin i =>
      if h : s.coins < budget then
        .next {advance with ints := write s.ints i (if tape.bits ⟨s.coins,h⟩ then 1 else 0),
                            coins := s.coins + 1}
      else .fault
  | .emit x => .next {advance with outputRev := r x :: s.outputRev}
  | .halt => .done s.outputRev.reverse

/-- The recursion counter bounds instruction dispatches. The separate credit
    also pays for scalar accesses, loading every sample coordinate and output.
    Reversing the ghost list in the semantics recovers the words in emission order. -/
noncomputable def runFrom {d budget : Nat} (P : Program) (input : List Bool)
    (tape : Tape d budget) : Nat → Nat → State → Option (List ℝ)
  | 0, _, _ => none
  | steps+1, credit, s => do
    let op ← P[s.pc]?
    if op.charge d > credit then none else
      match step input tape s op with
      | .done out => some out
      | .fault => none
      | .next s' => runFrom P input tape steps (credit-op.charge d) s'

def unaryInput (k d s R t : Nat) : List Bool :=
  [d,k,s,R,t].flatMap (fun n => List.replicate n true ++ [false])

noncomputable def run (P : Program) (k d s R t budget : Nat) (tape : Tape d budget) :=
  runFrom P (unaryInput k d s R t) tape budget budget {}

end Machine
end SeparatedGMM
