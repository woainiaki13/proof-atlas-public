import SeparatedGMM.MachineGridTrainingPhysical
import SeparatedGMM.MachineZeroBand
import SeparatedGMM.MachineSavedMask

/-! The numerical test and panel of a physical phase, on every input,
including arbitrary saved records and a zero pilot. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseModel
open MachineGroupGraph PhaseRecovery PhysicalSplit MachinePhysicalOffsets
variable {k p s R : ℕ}

def tape (A : HighPhysical.Design k p) (raw : ℕ → Point p) (g : ℕ → ℝ) :=
  atOffset (HighPhysical.layout k p A.r A.n A.N A.T A.L) raw g 0 0

def band (A : HighPhysical.Design k p) (raw : ℕ → Point p) (g : ℕ → ℝ) (j : Fin A.L) :=
  SavedPhase.band (A.first (tape A raw g).1) A.C.e j

def model (A : HighPhysical.Design k p) (hk : 0 < k) (raw : ℕ → Point p) (g : ℕ → ℝ) (j : Fin A.L)
    (F : List (Estimate (Vec p))) : Model p (PhysicalViews.Row k p A.r) :=
  let Q := A.C.Q (tape A raw g).1 j
  let b := band A raw g j
  MachineGridTrainingPhysical.model hk Q A.C.dim (MachineSavedMask.history Q A.C.dim F b A.C.e)
    (b*A.C.initialMultiplier) A.C.c raw g j A.J A.n A.N A.T

theorem rows (A : HighPhysical.Design k p) (hk : 0 < k) (raw : ℕ → Point p) (g : ℕ → ℝ) (j : Fin A.L)
    (F : List (Estimate (Vec p))) (a : Fin (A.J+1)) (l : Fin A.n) (u : Fin A.N) :
    let M := model A hk raw g j F
    GridTraining.readTape (M.read a) M.batch l u =
      M.read a (MachineTrainingRowsPhysical.row hk j l u raw g A.n A.N A.T A.r) := by
  exact MachineGridTrainingPhysical.rows ..

theorem panelInputs (A : HighPhysical.Design k p) (hk : 0 < k) (raw : ℕ → Point p) (g : ℕ → ℝ)
    (j : Fin A.L) (i : Fin A.T) :
    ((HighPhysical.inject hk ((tape A raw g).2 j)).2 i).2=raw (testPoint k A.n A.N A.T j i) := by
  exact MachineGridTrainingPhysical.fresh (r:=A.r) raw g j i

structure Valid (A : HighPhysical.Design k p) : Prop where
  tagPos : 0 < A.m
  depthPos : 0 < A.n
  slack : A.C.C=16
  errorPos : 0 ≤ A.C.e
  narrow : Screen.lowerSlack 16*A.C.e ≤ 1/2
  firstPos : ∀ z,0 ≤ A.first z
  gridPos : 0 < A.C.initialMultiplier
  noise : A.C.noiseMultiplier=Real.sqrt 2*(1-Screen.lowerSlack 16*A.C.e)

theorem test (A : HighPhysical.Design k p) (cert : Valid A) (hk : 0 < k) (raw : ℕ → Point p) (g : ℕ → ℝ)
    (j : Fin A.L) (F : List (Estimate (Vec p))) :
    let t := tape A raw g
    let Q := A.C.Q t.1 j
    let b := band A raw g j
    (model A hk raw g j F).test=SavedExperiment.test (J:=A.J) A.C.c Q A.C.dim F b A.C.C A.C.e
      (b*A.C.initialMultiplier) (b*A.C.noiseMultiplier) (HighPhysical.inject hk (t.2 j)).1 := by
  intro t Q b
  let mask := MachineSavedMask.history Q A.C.dim F b A.C.e
  let sel := SavedPhase.mask Q A.C.dim F b 16 A.C.e
  let x := (HighPhysical.inject hk (t.2 j)).1
  have hb : 0 ≤ b := mul_nonneg (cert.firstPos _) (pow_nonneg (by linarith [cert.errorPos]) _)
  have hnoise : b*A.C.noiseMultiplier=Real.sqrt (PhysicalGrid.variance sel:ℝ) := by
    rw [cert.noise]
    have h : 0 ≤ b*(Real.sqrt 2*(1-Screen.lowerSlack 16*A.C.e)) :=
      mul_nonneg hb (mul_nonneg (Real.sqrt_nonneg _) (by linarith [cert.narrow]))
    conv_lhs => rw [←Real.sqrt_sq h]
    congr 1
    change _=2*b^2*(1-Screen.lowerSlack 16*A.C.e)^2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)];ring
  let S := b*A.C.initialMultiplier
  let reader (base : ℝ) := PhysicalGrid.atScale (k:=k) (J:=A.J) mask Q A.C.dim base
  change GridTraining.test A.C.c (reader (MachinePhaseScales.guarded S)) Q A.C.dim mask
    (MachinePhaseScales.guarded S) x=_
  have guard_ := MachineZeroBand.guardedTest cert.depthPos A.C.c Q A.C.dim mask hb
    A.C.initialMultiplier cert.gridPos reader x
  change _=GridTraining.test A.C.c (reader S) Q A.C.dim mask S x at guard_
  refine guard_.trans ?_
  dsimp only [reader,mask]
  rw [MachineSavedMask.readEq Q A.C.dim F b A.C.e S cert.tagPos cert.errorPos,
    MachineSavedMask.testEq _ _ Q A.C.dim F b A.C.e S cert.tagPos cert.errorPos x]
  unfold SavedExperiment.test SavedExperiment.read
  rw [cert.slack,hnoise]
  rfl

theorem readerOfValid (A : HighPhysical.Design k p) (cert : Valid A) (hk : 0 < k) (raw : ℕ → Point p) (g : ℕ → ℝ)
    (j : Fin A.L) (F : List (Estimate (Vec p))) :
    let t := tape A raw g
    EdgePanel.panel (model A hk raw g j F).test (fun i : Fin A.T => WithLp.toLp 2 (raw (testPoint k A.n A.N A.T j i))) =
      SeededBands.reader (J:=A.J) A.C t.1 (fun l=>HighPhysical.inject hk (t.2 l)) (A.first t.1) j F := by
  intro t
  rw [SeededBands.reader,dif_pos j.isLt]
  dsimp only [SeededBands.observe,SavedExperiment.panel]
  rw [test A cert hk raw g j F]
  congr 1
  funext i
  exact congrArg (WithLp.toLp 2) (panelInputs A hk raw g j i).symm

end SeparatedGMM.MachinePhaseModel
