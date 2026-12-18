import SeparatedGMM.MachineCompiler

/-! Exact extension of any successful finite register-machine computation to
a longer sample and bit tape with the same prefix. -/
namespace SeparatedGMM.MachineTapePrefix
open Machine MachineCompiler
variable {d n m : ℕ}
def take (tape : Tape d n) (cap : m≤n) : Tape d m :=
  ⟨fun i => tape.observations (i.castLE cap),fun i => tape.bits (i.castLE cap)⟩

private theorem stepExtend (xs : List Bool) (tape : Tape d n) (cap : m≤n) (s t : State)
    (op : Instr) (h : step xs (take tape cap) s op=.next t) : step xs tape s op=.next t := by
  cases op <;> try exact h
  case sample dst =>
    by_cases avail : s.samples<m
    · simpa only [step,take,avail,dif_pos,avail.trans_le cap] using h
    · simp [step,avail] at h
  case coin dst =>
    by_cases avail : s.coins<m
    · simpa only [step,take,avail,dif_pos,avail.trans_le cap] using h
    · simp [step,avail] at h

theorem execute (xs : List Bool) (tape : Tape d n) (cap : m≤n) {S : Stmt} {u v : State} {c : ℕ}
    (e : Executes xs (take tape cap) S u v c) : Executes xs tape S u v c := by
  induction e with
  | skip => exact .skip _
  | prim h => exact .prim (stepExtend xs tape cap _ _ _ h)
  | seq _ _ ih it => exact ih.seq it
  | yes h _ ih => exact .yes h ih
  | no h _ ih => exact .no h ih
  | stop h => exact .stop h
  | untilDone h => exact .untilDone h
  | iter h _ _ ih it => exact .iter h ih it
  | untilIter h _ _ ih it => exact .untilIter h ih it

end SeparatedGMM.MachineTapePrefix
