import SeparatedGMM.MachineCompiler

/-! A decidable write-set check for the fixed public input register prefix. -/
namespace SeparatedGMM.MachineFrame
open Machine MachineCompiler

def instrSafe (lo : ℕ) : Instr → Bool
  | .iconst dst _ | .icopy dst _ | .iread dst _ | .inc dst | .dec dst | .input dst | .coin dst => decide (lo≤dst)
  | .iwrite .. => false
  | _ => true

def safe (lo : ℕ) : Stmt → Bool
  | .skip => true
  | .prim op _ => instrSafe lo op
  | .seq a b | .branch _ a b => safe lo a && safe lo b
  | .loop _ a | .until_ _ a => safe lo a

private theorem primKeep {d n lo j : ℕ} {xs : List Bool} {tape : Tape d n} {s t : State} {op : Instr}
    (h : step xs tape (place s 0) op=.next t) (check : instrSafe lo op) (hj : j<lo) :
    t.ints j=s.ints j := by
  cases op <;> simp_all [step,place,instrSafe]
  all_goals try split at h
  all_goals try split at h
  all_goals try simp only [Step.next.injEq] at h
  all_goals try contradiction
  all_goals try cases h
  all_goals simp_all [write] <;> omega

theorem intsKeep {d n : ℕ} {xs : List Bool} {tape : Tape d n} {s t : State} {cmd : Stmt} {cost : ℕ}
    (h : Executes xs tape cmd s t cost) {lo : ℕ} (check : safe lo cmd) {j : ℕ} (hj : j<lo) :
    t.ints j=s.ints j := by
  induction h with
  | skip => rfl
  | prim h => exact primKeep h check hj
  | seq _ _ ih ik => exact (ik (Bool.and_eq_true_iff.mp check).2).trans (ih (Bool.and_eq_true_iff.mp check).1)
  | yes _ _ ih => exact ih (Bool.and_eq_true_iff.mp check).1
  | no _ _ ih => exact ih (Bool.and_eq_true_iff.mp check).2
  | stop | untilDone => rfl
  | iter _ _ _ ih ik | untilIter _ _ _ ih ik => exact (ik check).trans (ih check)

end SeparatedGMM.MachineFrame
