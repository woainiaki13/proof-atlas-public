import SeparatedGMM.MachineEMCompiled
import SeparatedGMM.EMOutputValidation
import SeparatedGMM.MachineTapeLayout
import SeparatedGMM.LearnerPadding

/-! The full register refinement and validated serializer, connected to the
single-history observation layout used by the finite-sample probability theorem. -/
namespace SeparatedGMM.MachineEMFitted
open Machine MachineCompiler MachineEMCompiled MachineEMLayout

/-- This finite statement has no input-dependent syntax. -/
def code := Stmt.seq EMSchedule.code (.seq (EMOutputValidation.code.compile 0) MachineBuffer.finish)

abbrev E := MachineSchedule.Expr 5
local instance (n : ℕ) : OfNat E n := ⟨.nat n⟩
local instance : Add E := ⟨.plus⟩
local instance : Mul E := ⟨.times⟩

def cost : E :=
  let d : E := .var 0
  let k : E := .var 1
  EMSchedule.publicCost+(100000*(1+d+d+k).power 4+40*(k*(d+2))+40*d+104+k*(72+40*d))

private theorem exitBound (x : Fin 5→ℕ) :
    EMSchedule.publicCost.eval x+(100000*(1+x 0+x 0+x 1)^4+40*(x 1*(x 0+2))+40*x 0+104+(x 1-1)*(72+40*x 0))≤cost.eval x := by
  change _≤EMSchedule.publicCost.eval x+(100000*((((1:E)+.var 0+.var 0+.var 1).power 4).eval x)+
    40*(x 1*(x 0+2))+40*x 0+104+x 1*(72+40*x 0))
  simp only [MachineSchedule.evalPower]
  apply Nat.add_le_add_left
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

theorem polynomial : ∃ B a : ℕ, ∀ (x : Fin 5→ℕ), cost.eval x≤B*(1+∑j,x j)^a := by
  obtain ⟨B,a,h⟩ := MachineSchedule.polynomialBound cost
  exact ⟨B,a,fun x => h _ x (by omega) (fun i => (Finset.single_le_sum (f:=x)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega))⟩

variable {n : ℕ}

/-- The register cursor selects precisely the ordered block appearing in the
physical prefix/fresh-tape decomposition, including when the ambient tape is padded. -/
theorem physicalGrid (x : Fin 5→ℕ) (tape : Tape (x 0) n) (start : ℕ)
    (cap : start+roundCount x*batchSize x≤n) :
    MachineEMIteration.grid tape start (batchSize x) (roundCount x) =
      (EMRecovery.physicalTape (x 0) (x 1) (x 2) (x 3) (x 4) start
        (LearnerPadding.prefixHistory cap (MachineTapeLayout.history tape))).2 := by
  funext i j
  change MachineEMBatch.point tape (start+i.val*batchSize x) j.val=TapeLayout.blocks _ _ _ i j
  rw [MachineTapeLayout.blocksApply]
  have b := MachineTapeLayout.indexBound i j
  have ok : start+i.val*batchSize x+j.val<n := by omega
  simp only [MachineEMBatch.point,dif_pos ok]
  apply congrArg tape.observations
  apply Fin.ext
  change start+i.val*batchSize x+j.val=start+(i.val*batchSize x+j.val)
  omega

/-- Every input buffer and every history produce proper words within the same public
polynomial. On an accurate physical trajectory the candidate's flag is preserved,
and the same actual execution emits the mathematically fitted parameters. -/
theorem exec (xs : List Bool) (x : Fin 5→ℕ) (tape : Tape (x 0) n) (u : State)
    (hk : 3≤x 1) (hd : 0<x 0) (ht : 3≤x 4) (regs : ∀ i : Fin 5,u.ints i.val=x i)
    (length : u.ints 8=x 1*(x 0+2)) (cap : u.samples+EMSchedule.observations.eval x≤n) :
    ∃ z w c, (∃ e,Executes xs tape EMSchedule.code u z e) ∧ Executes xs tape code u w c ∧
      c+EMSchedule.observations.eval x≤cost.eval x ∧
      z.ints 8=x 1*(x 0+2) ∧ z.ints 9=u.ints 9 ∧
      (∃ p : Parameters (x 1) (x 0),w.outputRev=p.words.reverse++u.outputRev) ∧
      (∀ (P q : Parameters (x 1) (x 0)) (hn : 0<batchSize x), (∀ i,0<P.weight i) →
        u.ints 10=0 → 22<u.ints 9 → Params u (u.ints 9) q →
        P.Accurate (fitted x tape u.samples (by omega) hn q) (x 4) →
        z.ints 10=0 ∧ w.outputRev=(fitted x tape u.samples (by omega) hn q).words.reverse++u.outputRev) := by
  obtain ⟨z,c,run,bc,sm,low,_,out⟩ := EMSchedule.codeExec xs tape x u rfl regs cap
  have cnt := (low 8 (by decide) (by decide)).trans length
  have base := low 9 (by decide) (by decide)
  obtain ⟨w,e,flush,be,valid,pass⟩ := EMOutputValidation.serialize xs tape z 0 (x 1) (u.ints 9) (by omega)
    ((low 0 (by decide) (by decide)).trans (regs 0)) ((low 1 (by decide) (by decide)).trans (regs 1)) base cnt (sm.trans cap)
  obtain ⟨p,pout⟩ := valid
  refine ⟨z,w,c+e,⟨c,run⟩,run.seq flush,(show _≤_ by omega).trans (exitBound x),cnt,base,
    ⟨p,pout.trans (by rw [out])⟩,?_⟩
  intro P q hn pos flag lo buf hit
  obtain ⟨y,f,ey,_,py,_,_,low'⟩ := scheduledFitted xs x tape u P q hk hd ht hn pos regs cap lo buf hit
  obtain ⟨rfl,rfl⟩ := MachineEMTrace.unique run ey
  have clear := (low' 10 (by decide)).trans flag
  exact ⟨clear,(pass _ clear py).trans (by rw [out])⟩

end SeparatedGMM.MachineEMFitted
