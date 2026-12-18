import SeparatedGMM.EMInitConstants
import SeparatedGMM.MachineEMProgram

/-! The fixed one-time setup of the batch EM code initializes every scalar
pointer, the public-count real constants and all four workspace bases. -/
namespace SeparatedGMM.EMWorkspaceSetup
open Machine MachineCompiler MachineEMLoops MachineEMArith EMUpdateControl
variable {d k n : ℕ}
def code := many (EMInitConstants.ops++EMInitPointers.buffers)
theorem same : code=MachineEMProgram.setup := rfl

structure Ready (s t : State) (N k d b : ℕ) : Prop extends EMInitConstants.Ready s t N d where
  pars : t.ints (ptr 40)=b
  moments : t.ints (ptr 41)=b+k*(d+2)
  sample : t.ints (ptr 42)=b+k*(d+2)+k*(d+2)
  scores : t.ints (ptr 43)=b+k*(d+2)+k*(d+2)+d

theorem execute (xs : List Bool) (tape : Tape d n) (dep N b : ℕ) (s : State)
    (ni : s.ints Bound.batch.reg=N) (di : s.ints 0=d) (ki : s.ints 1=k) (base : s.ints 9=b)
    (hn : 0<N) (hd : 0<d) :
    ∃ t, Runs xs tape MachineEMProgram.setup dep s t ∧ Ready s t N k d b := by
  obtain ⟨u,eu,h⟩ := EMInitConstants.execute xs tape dep N s ni di hn hd
  obtain ⟨v,ev,g⟩ := EMInitPointers.bufferExec xs tape dep u k b ((h.low 9 (by decide)).trans base)
    ((h.low 0 (by decide)).trans di) ((h.low 1 (by decide)).trans ki)
  have regular (j : ℕ) (hj : j≤22) : readR v j=readR u j := by
    change v.reals (v.ints (ptr j))=u.reals (u.ints (ptr j)); rw [g.reals,g.constants j hj]
  refine ⟨v,?_,⟨fun j hj => (g.constants j hj).trans (h.fixedP j hj),
    (regular 0 (by decide)).trans h.zero,(regular 1 (by decide)).trans h.one,
    (regular 16 (by decide)).trans h.two,(regular 2 (by decide)).trans h.samples,
    (regular 3 (by decide)).trans h.dim,fun j hj => (g.safe j hj).trans (h.low j hj),
    fun j h2 h3 h16 => (congrFun g.reals j).trans (h.mem j h2 h3 h16)⟩,
    g.pars,g.moments,g.sample,g.scores⟩
  rw [←same]; exact eu.manyAppend ev
end SeparatedGMM.EMWorkspaceSetup
