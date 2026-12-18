import SeparatedGMM.MachineBasinAllocate
import SeparatedGMM.MachineBasinFit

/-! Static register preservation for the complete pilot, including the sticky validity flag and the reserved EM schedule registers. -/
namespace SeparatedGMM.MachineBasinRegisters
open Machine MachineCompiler

def instrSafe (keep : ℕ → Bool) : Instr → Bool
  | .iconst dst _ | .icopy dst _ | .iread dst _ | .inc dst | .dec dst | .input dst | .coin dst => !(keep dst)
  | .iwrite .. => false
  | _ => true

def safe (keep : ℕ → Bool) : Stmt → Bool
  | .skip => true
  | .prim op _ => instrSafe keep op
  | .seq a b | .branch _ a b => safe keep a && safe keep b
  | .loop _ a | .until_ _ a => safe keep a

private theorem primKeep {d n j : ℕ} {keep : ℕ → Bool} {xs : List Bool} {tape : Tape d n} {s t : State} {op : Instr}
    (h : step xs tape (place s 0) op=.next t) (check : instrSafe keep op) (hj : keep j=true) :
    t.ints j=s.ints j := by
  cases op <;> simp_all [step,place,instrSafe]
  all_goals try split at h
  all_goals try split at h
  all_goals try simp only [Step.next.injEq] at h
  all_goals try contradiction
  all_goals try cases h
  all_goals simp_all [write] <;> grind

theorem intsKeep {d n : ℕ} {xs : List Bool} {tape : Tape d n} {s t : State} {cmd : Stmt} {cost : ℕ}
    (h : Executes xs tape cmd s t cost) {keep : ℕ → Bool} (check : safe keep cmd) {j : ℕ} (hj : keep j=true) :
    t.ints j=s.ints j := by
  induction h with
  | skip => rfl
  | prim h => exact primKeep h check hj
  | seq _ _ ih ik => exact (ik (Bool.and_eq_true_iff.mp check).2).trans (ih (Bool.and_eq_true_iff.mp check).1)
  | yes _ _ ih => exact ih (Bool.and_eq_true_iff.mp check).1
  | no _ _ ih => exact ih (Bool.and_eq_true_iff.mp check).2
  | stop | untilDone => rfl
  | iter _ _ _ ih ik | untilIter _ _ _ ih ik => exact (ik check).trans (ih check)

/-- Public problem data other than the reloaded dimension, the sticky flag and
the precomputed EM loop schedule survive the complete pilot. -/
def protectedReg (j : ℕ) : Bool :=
  j==1 || j==2 || j==3 || j==4 || j==10 || j==171 || j==172 || j==173

set_option maxRecDepth 10000 in
theorem programChecked : safe protectedReg (.seq MachineBasinDispatch.full MachineBasinFit.program) := by decide

theorem preserved {d n : ℕ} {xs : List Bool} {tape : Tape d n} {s t : State} {c j : ℕ}
    (ex : Executes xs tape (.seq MachineBasinDispatch.full MachineBasinFit.program) s t c)
    (hj : protectedReg j) : t.ints j=s.ints j := intsKeep ex programChecked hj

end SeparatedGMM.MachineBasinRegisters
