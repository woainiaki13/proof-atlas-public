import SeparatedGMM.GridTraining
import SeparatedGMM.MachinePhaseScales

/-! A repeated observation can make the empirical pilot zero. The
unconditional program uses a positive grid denominator also on that tape.
At zero band the outer norm gate accepts only a zero signal and every
positive-degree tensor score vanishes, regardless of the trained basis. -/
noncomputable section
namespace SeparatedGMM.MachineZeroBand
open GridTraining RecursiveTraining Capture PhysicalSplit

theorem tensorZero {r n : ℕ} (hn : 0<n) : tensorPower (r:=r) n 0=0 := by
  ext w
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simp [tensorPower,hn.ne']

theorem zeroScore {r n : ℕ} (hn : 0<n) (s : RecursiveTraining.State r n) :
    score s 0=0 := by rw [scoreProjection,tensorZero hn];simp

theorem zeroTest {X : Type*} {r m d H n J N : ℕ} (hn : 0<n) (c : RecursiveTraining.Schedule)
    (Q : Rotation d) (shape : (r+r)+m≤d) (mask : PhysicalMask.Mask m H) (hb : mask.b=0)
    (read : Fin (J+1) → X → TrainingViews.View r) (S : ℝ) (t : GridTraining.Tape X n N) (z : Point d × Point d) :
    GridTraining.test c read Q shape mask S t z =
      (mask.screen Q shape z && decide (PhysicalEdge.observedSignal Q shape z=0)) := by
  let w := PhysicalEdge.observedSignal Q shape z
  have cut : PhysicalEdge.normCut mask.b d n=0 := by simp [PhysicalEdge.normCut,hb]
  have pos : 0 < ((1/4:ℝ)^n / 4) := by positivity
  by_cases hz : w=0
  · have eq (a : Fin (J+1)) : score (run c n (readTape (read a) t)) (PhysicalEdge.scale (PhysicalEdge.grid S a) w)=0 := by
      rw [hz,PhysicalEdge.scale,smul_zero,zeroScore hn]
    simp only [GridTraining.test,EdgePanel.boundedTest,cut,show PhysicalEdge.observedSignal Q shape z=w from rfl,eq]
    simp [hz,pos]
  · have gt : 0<‖w‖ := norm_pos_iff.mpr hz
    simp [GridTraining.test,EdgePanel.boundedTest,cut,show PhysicalEdge.observedSignal Q shape z=w from rfl,hz,not_le.mpr gt]

theorem guardedTest {X : Type*} {r m d H n J N : ℕ} (hn : 0<n) (c : RecursiveTraining.Schedule)
    (Q : Rotation d) (shape : (r+r)+m≤d) (mask : PhysicalMask.Mask m H)
    (bpos : 0≤mask.b) (factor : ℝ) (fpos : 0<factor)
    (read : ℝ→Fin (J+1) → X → TrainingViews.View r) (t : GridTraining.Tape X n N) :
    let S := mask.b*factor
    let g := MachinePhaseScales.guarded S
    GridTraining.test c (read g) Q shape mask g t = GridTraining.test c (read S) Q shape mask S t := by
  intro S g
  by_cases h : mask.b=0
  · funext z; rw [zeroTest hn c Q shape mask h,zeroTest hn c Q shape mask h]
  · have hs : 0<S := mul_pos (lt_of_le_of_ne bpos (Ne.symm h)) fpos
    have e : g=S := by simp [g,MachinePhaseScales.guarded,hs.not_ge]
    rw [e]

end SeparatedGMM.MachineZeroBand
