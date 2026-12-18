import SeparatedGMM.MachineFrame

/-! A fixed upper frame for instructions with direct integer destinations.
It preserves the permanent outer schedule registers through leaf routines. -/
namespace SeparatedGMM.MachineUpperFrame
open Machine MachineCompiler

def before (bound : ℕ) : Instr → Bool
  | .iconst dst _ | .icopy dst _ | .iread dst _ | .inc dst | .dec dst | .input dst | .coin dst => decide (dst<bound)
  | .iwrite .. => false
  | _ => true

def privateBelow (bound : ℕ) : Stmt → Bool
  | .skip => true
  | .prim op _ => before bound op
  | .seq a b | .branch _ a b => privateBelow bound a && privateBelow bound b
  | .loop _ a | .until_ _ a => privateBelow bound a

private theorem primKeep {d n bound j : ℕ} {xs : List Bool} {tape : Tape d n} {s t : State} {op : Instr}
    (h : step xs tape (place s 0) op=.next t) (check : before bound op) (hj : bound≤j) :
    t.ints j=s.ints j := by
  cases op <;> simp_all [step,place,before]
  all_goals try split at h
  all_goals try split at h
  all_goals try simp only [Step.next.injEq] at h
  all_goals try contradiction
  all_goals try cases h
  all_goals simp_all [write] <;> omega

theorem keep {d n : ℕ} {xs : List Bool} {tape : Tape d n} {s t : State} {cmd : Stmt} {cost : ℕ}
    (h : Executes xs tape cmd s t cost) {bound : ℕ} (check : privateBelow bound cmd) {j : ℕ} (hj : bound≤j) :
    t.ints j=s.ints j := by
  induction h with
  | skip => rfl
  | prim h => exact primKeep h check hj
  | seq _ _ ih ik => exact (ik (Bool.and_eq_true_iff.mp check).2).trans (ih (Bool.and_eq_true_iff.mp check).1)
  | yes _ _ ih => exact ih (Bool.and_eq_true_iff.mp check).1
  | no _ _ ih => exact ih (Bool.and_eq_true_iff.mp check).2
  | stop | untilDone => rfl
  | iter _ _ _ ih ik | untilIter _ _ _ ih ik => exact (ik check).trans (ih check)

end SeparatedGMM.MachineUpperFrame
