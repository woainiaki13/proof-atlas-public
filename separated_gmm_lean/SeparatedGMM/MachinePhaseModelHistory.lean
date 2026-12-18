import SeparatedGMM.MachinePhaseModelDesign
import SeparatedGMM.MachineAffineHighRows

/-! One native panel append is the exact successor in the learner's saved
history. At the last phase the native readout agrees with the original
finite sample-and-normal decoder. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseModel
open MachinePhysicalOffsets PhaseRecovery
variable {k p : ℕ}

def saved (A : HighPhysical.Design k p) (hk : 0 < k) (X : ℕ → Point p) (g : ℕ → ℝ) (j : ℕ) :=
  let t := tape A X g
  SeededBands.savedPrefix (J:=A.J) A.C t.1 (fun l=>HighPhysical.inject hk (t.2 l)) (A.first t.1) (Real.sqrt p) A.h j

def panel (A : HighPhysical.Design k p) (hk : 0 < k) (X : ℕ → Point p) (g : ℕ → ℝ) (j : Fin A.L)
    (F : List (Estimate (Vec p))) :=
  EdgePanel.panel (model A hk X g j F).test (fun i : Fin A.T => WithLp.toLp 2 (X (testPoint k A.n A.N A.T j i)))

theorem empty (A : HighPhysical.Design k p) (hk : 0 < k) (X : ℕ → Point p) (g : ℕ → ℝ) :
    saved A hk X g 0=[] := rfl

theorem next (A : HighPhysical.Design k p) (cert : Valid A) (hk : 0 < k) (X : ℕ → Point p) (g : ℕ → ℝ)
    (j : Fin A.L) :
    let F := saved A hk X g j
    F++entries (panel A hk X g j F) (Real.sqrt p) A.h = saved A hk X g (j.val+1) := by
  intro F
  unfold panel
  rw [readerOfValid A cert hk X g j F]
  rfl

theorem centers (A : HighPhysical.Design k p) (hk : 0 < k) (X : ℕ → Point p) (g : ℕ → ℝ) :
    HighReadout.centers k (saved A hk X g A.L) A.D=HighPhysical.output A hk (tape A X g) := rfl

theorem finite (A : HighPhysical.Design k p) (hk : 0 < k)
    (X : Fin (HighPhysical.layout k p A.r A.n A.N A.T A.L).raw → Point p)
    (g : Fin (HighPhysical.layout k p A.r A.n A.N A.T A.L).scalars → ℝ) :
    HighReadout.centers k (saved A hk (MachineAffineHighRows.extend X) (MachineAffineHighRows.extend g) A.L) A.D =
      HighPhysical.output A hk ((HighPhysical.layout k p A.r A.n A.N A.T A.L).decode (X,g)) := by
  rw [MachineAffineHighRows.extended X g]
  rfl

end SeparatedGMM.MachinePhaseModel
