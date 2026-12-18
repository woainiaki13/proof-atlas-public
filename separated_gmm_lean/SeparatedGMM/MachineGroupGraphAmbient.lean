import SeparatedGMM.MachineGroupGraph

/-! The fresh-pair graph reads its observations and trained model from the real bank.
Its charged execution therefore works with the original ambient observation tape. -/
namespace SeparatedGMM.MachineGroupGraphAmbient
open Machine MachineCompiler MachineGroupGraph

def tapeFreeOp : Instr → Bool
  | .sample _ | .coin _ => false
  | _ => true

def tapeFree : Stmt → Bool
  | .skip => true
  | .prim op _ => tapeFreeOp op
  | .seq a b | .branch _ a b => tapeFree a && tapeFree b
  | .loop _ a | .until_ _ a => tapeFree a

private theorem stepEq {d n p m} (xs : List Bool) (a : Tape d n) (b : Tape p m)
    (s : State) (op : Instr) (h : tapeFreeOp op=true) : step xs a s op=step xs b s op := by
  cases op <;> first | rfl | contradiction

private theorem chargeEq (d p : ℕ) (op : Instr) (h : tapeFreeOp op=true) : op.charge d=op.charge p := by
  cases op <;> first | rfl | contradiction

theorem transfer {d n p m xs s t c cmd} {a : Tape d n} (b : Tape p m)
    (ex : Executes xs a cmd s t c) (h : tapeFree cmd=true) : Executes xs b cmd s t c := by
  induction ex with
  | skip => exact .skip _
  | @prim op _ s _ e => rw [chargeEq d p op h]; exact .prim ((stepEq xs a b _ op h).symm.trans e)
  | seq _ _ ih ik => exact .seq (ih (Bool.and_eq_true_iff.mp h).1) (ik (Bool.and_eq_true_iff.mp h).2)
  | yes test _ ih => exact .yes test (ih (Bool.and_eq_true_iff.mp h).1)
  | no test _ ih => exact .no test (ih (Bool.and_eq_true_iff.mp h).2)
  | stop test => exact .stop test
  | iter test _ _ ih ik => exact .iter test (ih h) (ik h)
  | untilDone test => exact .untilDone test
  | untilIter test _ _ ih ik => exact .untilIter test (ih h) (ik h)

theorem graphFree : tapeFree MachineGroupGraph.code=true := by decide

theorem execute {p X T d n} (xs : List Bool) (tape : Tape d n) (s : State) (M : Model p X)
    (L : Layout M T) (Y : Fin T → Point p) (reg : Registers L s) (bank : Bank L Y s)
    [DecidableRel (EdgePanel.graph M.test Y).Adj] :
    ∃ t c, Executes xs tape MachineGroupGraph.code s t c ∧ c≤cap M T ∧ Frame s t L (T*T) ∧
      (∀ i j : Fin T,t.reals (L.adjacency+i.val*T+j)=MachineAnnulusAdjacency.edge (EdgePanel.graph M.test Y) i j) := by
  let empty : Tape p 0 := ⟨Fin.elim0,Fin.elim0⟩
  obtain ⟨t,c,ex,res⟩ := MachineGroupGraph.execute xs empty s M L Y reg bank
  exact ⟨t,c,transfer tape ex graphFree,res⟩

end SeparatedGMM.MachineGroupGraphAmbient
