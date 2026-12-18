import SeparatedGMM.MachineCompiler

/-! A static check that every write to a given accumulator produces a bit. -/
namespace SeparatedGMM.MachineAnnulusBit
open Machine MachineCompiler

def instrSafe (j : ℕ) : Instr → Bool
  | .iconst dst val => decide (j≠dst ∨ val≤1)
  | .icopy dst _ | .iread dst _ | .inc dst | .dec dst | .input dst | .coin dst => decide (j≠dst)
  | .iwrite .. => false
  | _ => true

def safe (j : ℕ) : Stmt → Bool
  | .skip => true
  | .prim op _ => instrSafe j op
  | .seq a b | .branch _ a b => safe j a && safe j b
  | .loop _ a | .until_ _ a => safe j a

private theorem primBit {d n j : ℕ} {xs : List Bool} {tape : Tape d n} {s t : State} {op : Instr}
    (h : step xs tape (place s 0) op=.next t) (check : instrSafe j op) (bit : s.ints j≤1) : t.ints j≤1 := by
  cases op <;> simp_all [step,place,instrSafe]
  all_goals try split at h
  all_goals try split at h
  all_goals try simp only [Step.next.injEq] at h
  all_goals try contradiction
  all_goals try cases h
  all_goals simp_all [write] <;> split <;> simp_all

theorem preserves {d n} {xs : List Bool} {tape : Tape d n} {s t : State} {cmd : Stmt} {cost j : ℕ}
    (h : Executes xs tape cmd s t cost) (check : safe j cmd) (bit : s.ints j≤1) : t.ints j≤1 := by
  induction h with
  | skip | stop | untilDone => exact bit
  | prim h => exact primBit h check bit
  | seq _ _ ih ik => exact ik (Bool.and_eq_true_iff.mp check).2 (ih (Bool.and_eq_true_iff.mp check).1 bit)
  | yes _ _ ih => exact ih (Bool.and_eq_true_iff.mp check).1 bit
  | no _ _ ih => exact ih (Bool.and_eq_true_iff.mp check).2 bit
  | iter _ _ _ ih ik | untilIter _ _ _ ih ik => exact ik check (ih check bit)

end SeparatedGMM.MachineAnnulusBit
