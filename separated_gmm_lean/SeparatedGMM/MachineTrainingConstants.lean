import SeparatedGMM.MachineRankSchedule
import SeparatedGMM.MachineTrainingRadii
import SeparatedGMM.ProjectedCoarse

/-! Exact public high-dimensional tensor-training schedule at the point where
the outer header has materialized its counts. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingConstants
open Machine MachineCompiler PhaseBudget

def code := Stmt.seq MachineRankSchedule.code MachineTrainingRadii.code

def schedule (p k z : ℕ) := TrainingSchedule.schedule aspect 1 (depth z)
  (RankCost.gridExponent p aspect (depth z)) (p/4) k (low z)

def cap (p k z : ℕ) := let n := depth z
  MachineRankSchedule.cap p k n (aspect*n) (p/4) + MachineTrainingRadii.cap n (p/4) (schedule p k z).width z

structure Data (t : State) (p k S z : ℕ) : Prop where
  rows : t.ints 1041=batch z
  panel : t.ints 1032=PhaseBudget.panel S p z
  depth : t.ints 1030=PhaseBudget.depth z
  dimension : t.ints 1042=p/4
  gridExponent : t.ints 1219=RankCost.gridExponent p aspect (PhaseBudget.depth z)
  degree : t.ints 1222=RankCost.degree (TrainingSchedule.degreeConstant 1) (PhaseBudget.depth z) (RankCost.gridExponent p aspect (PhaseBudget.depth z))
  width : t.ints 1230=(schedule p k z).width
  sweeps : t.ints 1231=(schedule p k z).sweeps
  clip : t.reals 20=(schedule p k z).clip
  threshold : t.reals 21=(schedule p k z).threshold

structure Frame (s t : State) : Prop extends MachineBasinNearest.IO s t where
  regs : ∀ j,MachineRankSchedule.clean j → (j<49 ∨ 92<j) → t.ints j=s.ints j
  cells : ∀ j,21<j → t.reals j=s.reals j

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) {p k S z : ℕ} (hz : 0<z)
    (dim : s.ints 1024=p) (kn : s.ints 1=k) (rawZ : s.ints 1026=z) (n : s.ints 1030=depth z)
    (an : s.ints 1031=aspect*depth z) (signal : s.ints 1042=p/4)
    (rows : s.ints 1041=batch z) (pn : s.ints 1032=panel S p z) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap p k z ∧ Data t p k S z ∧ Frame s t := by
  obtain ⟨v,cv,ev,vb,vw,vs,vh,vl,keep,vd⟩ := MachineRankSchedule.execute xs tape s p k (depth z) (aspect*depth z) (p/4) dim kn n an signal
  have kw : v.ints 1230=(schedule p k z).width := vw
  have regs (i : ℕ) (h : 1024 ≤ i ∧ i ≤ 1042) : v.ints i=s.ints i := keep i (by unfold MachineRankSchedule.clean;omega)
  obtain ⟨t,ct,et,tb,tc,tt,tf⟩ := MachineTrainingRadii.execute xs tape v (Nat.mul_pos (by decide : 0<1024) hz)
    ((regs 1030 (by omega)).trans n) ((regs 1042 (by omega)).trans signal) kw ((regs 1026 (by omega)).trans rawZ)
  have hi (i : ℕ) (h : 92 < i) := tf.regs i (.inr h)
  refine ⟨t,_,ev.seq et,Nat.add_le_add vb tb,⟨(hi 1041 (by omega)).trans ((regs _ (by omega)).trans rows),
    (hi 1032 (by omega)).trans ((regs _ (by omega)).trans pn),(hi 1030 (by omega)).trans ((regs _ (by omega)).trans n),
    (hi 1042 (by omega)).trans ((regs _ (by omega)).trans signal),(hi 1219 (by omega)).trans vh,
    (hi 1222 (by omega)).trans vl,(hi 1230 (by omega)).trans vw,(hi 1231 (by omega)).trans vs,tc,tt⟩,
    ⟨(show MachineBasinNearest.IO s v from ⟨vd.2.2.1,vd.2.2.2.1,vd.2.2.2.2,vd.2.1⟩).trans tf.toIO,
      fun j kp fp => (tf.regs _ fp).trans (keep _ kp),fun j hj => (tf.cells _ hj).trans (congrFun vd.1 j)⟩⟩

end SeparatedGMM.MachineTrainingConstants
