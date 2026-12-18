import SeparatedGMM.Statement

/-! Pathwise accounting for the register interpreter and the mandatory output list. -/
namespace SeparatedGMM.Machine

def used (d : Nat) (s : State) := d*s.samples + s.coins + s.outputRev.length

private theorem nextCharge {d n : Nat} (input : List Bool) (tape : Tape d n)
    (s s' : State) (op : Instr) (h : step input tape s op = .next s') :
    used d s' ≤ used d s + op.charge d := by
  cases op <;> simp only [step] at h <;> (repeat' split at h) <;>
    (try contradiction) <;> cases h <;> simp [used, Instr.charge, Nat.mul_add] <;> omega

private theorem doneLength {d n : Nat} (input : List Bool) (tape : Tape d n)
    (s : State) (op : Instr) (out : List ℝ) (h : step input tape s op = .done out) :
    out.length ≤ used d s := by
  cases op <;> simp only [step] at h <;> (repeat' split at h) <;>
    try contradiction
  cases h
  simp [used]

/-- Every returned word was charged before the run halted. Failure cannot be confused
with a successful output when an instruction or a sample exhausts the public budget. -/
theorem runFromCharges {d n : Nat} (program : Program) (input : List Bool) (tape : Tape d n)
    (steps credit : Nat) (s : State) (out : List ℝ)
    (h : runFrom program input tape steps credit s = some out) : out.length ≤ used d s + credit := by
  induction steps generalizing credit s with
  | zero => simp [runFrom] at h
  | succ steps ih =>
    cases eqop : program[s.pc]? with
    | none => simp [runFrom,eqop] at h
    | some op =>
      by_cases expensive : op.charge d > credit
      · simp [runFrom,eqop,expensive] at h
      cases eq : step input tape s op with
      | fault => simp [runFrom,eqop,expensive,eq] at h
      | done words =>
        have id : words = out := by simpa [runFrom,eqop,expensive,eq] using h
        subst words; exact (doneLength input tape s op out eq).trans (Nat.le_add_right _ _)
      | next next =>
        have sub := ih (credit-op.charge d) next (by simpa [runFrom,eqop,expensive,eq] using h)
        have charge := nextCharge input tape s next op eq
        omega

theorem validBudget {k d s R t n : Nat} (code : Program) (tape : Tape d n)
    (p : SeparatedGMM.Parameters k d) (h : run code k d s R t n tape = some p.words) :
    k*(d+2) ≤ n := by
  simpa [used] using runFromCharges code _ tape n n {} _ h

end SeparatedGMM.Machine
