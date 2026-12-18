import SeparatedGMM.MachineAffineMoments

/-! Commands which only manipulate the numerical buffers leave the public input cursor
in place through all iterations and comparisons. -/
namespace SeparatedGMM.MachineAffineFrame
open Machine MachineCompiler
def silent : Instr → Bool
  | .input _ => false
  | _ => true

def noInput : Stmt → Bool
  | .skip => true
  | .prim op _ => silent op
  | .seq a b | .branch _ a b => noInput a && noInput b
  | .loop _ a | .until_ _ a => noInput a

private theorem nextPos {d n input} {tape : Tape d n} {s t : State} {op : Instr}
    (h : step input tape (place s 0) op=.next t) (check : silent op) : t.inputPos=s.inputPos := by
  cases op <;> simp_all [step,silent,place]
  all_goals try split at h
  all_goals try split at h
  all_goals try simp only [Step.next.injEq] at h
  all_goals try contradiction
  all_goals cases h; rfl

theorem inputPos {d n xs} {tape : Tape d n} {s t : State} {f : Stmt} {c}
    (e : Executes xs tape f s t c) (ok : noInput f) : t.inputPos=s.inputPos := by
  induction e with
  | skip | stop | untilDone => rfl
  | prim h => exact nextPos h ok
  | seq _ _ ih ik => exact (ik (Bool.and_eq_true_iff.mp ok).2).trans (ih (Bool.and_eq_true_iff.mp ok).1)
  | yes _ _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | no _ _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2
  | iter _ _ _ ih ik | untilIter _ _ _ ih ik => exact (ik ok).trans (ih ok)

open MachineAffineMoments MachineAffineScan in
theorem reduceInputPos {d n xs} {tape : Tape d n} {s t : State} {f : Kernel} {c}
    (e : Executes xs tape (reduce f) s t c) : t.inputPos=s.inputPos :=
  inputPos e (by cases f <;> decide)

end SeparatedGMM.MachineAffineFrame
