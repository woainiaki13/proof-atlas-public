import SeparatedGMM.SavedPhase
import SeparatedGMM.TensorPhysicalArray

/-! A fixed-order array for the saved-history screen. Inactive records have an
empty deletion ball, so the physical traversal can retain the packed record order. -/
noncomputable section
namespace SeparatedGMM.MachineSavedMask
open PhysicalMask PhysicalSplit
variable {m H p r k J n N : ℕ}

def activeScale (s b e : ℝ) := if s≤b*(1-Screen.activeSlack 16*e) then s else -1
def array (c : Fin H → Point m) (s : Fin H → ℝ) (b e : ℝ) : Mask m H :=
  ⟨c,fun i=>activeScale (s i) b e,b,16,e⟩

theorem passes (c : Fin H → Point m) (s : Fin H → ℝ) (b e : ℝ) (hm : 0<m) (he : 0≤e) :
    (array c s b e).passSet=(Mask.fromSaved c s b 16 e).passSet := by
  let I := Mask.activeIndex s b 16 e
  let idx := Fintype.equivFin I
  let A := Mask.fromSaved c s b 16 e
  have del : Screen.deletionSet c (fun i=>activeScale (s i) b e*Real.sqrt m*(1+Screen.radiusSlack 16*e))=
      Screen.deletionSet A.c (fun i=>A.s i*Real.sqrt m*(1+Screen.radiusSlack 16*e)) := by
    ext x
    simp only [Screen.deletionSet,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · rintro ⟨j,h⟩
      by_cases act : s j≤b*(1-Screen.activeSlack 16*e)
      · let i : I := ⟨j,act⟩
        exact ⟨idx i,by simpa [A,Mask.fromSaved,idx,I,i,activeScale,act] using h⟩
      · rw [activeScale,if_neg act] at h
        have hr : 0≤Screen.radius (c j) x := Real.sqrt_nonneg _
        have h0 : 0<Real.sqrt (m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
        have hp : 0<1+Screen.radiusSlack 16*e := by unfold Screen.radiusSlack; positivity
        exact False.elim ((not_lt_of_ge (hr.trans h)) (mul_neg_of_neg_of_pos (by linarith) hp))
    · rintro ⟨j,h⟩
      let i := idx.symm j
      exact ⟨i.val,by simpa only [activeScale,if_pos i.property] using h⟩
  change Screen.passes _ _=Screen.passes _ _
  exact congrArg (fun D=>Screen.passes D (Real.sqrt 2*b*Real.sqrt m*(1+3*e))) del

def history (Q : Rotation p) (hd : r+r+m≤p) (past : List (PhaseRecovery.Estimate (PhaseRecovery.Vec p))) (b e : ℝ) :=
  array (SavedPhase.centers Q hd past) (SavedPhase.scales past) b e

theorem screenEq (Q : Rotation p) (hd : r+r+m≤p) (past : List (PhaseRecovery.Estimate (PhaseRecovery.Vec p)))
    (b e : ℝ) (hm : 0<m) (he : 0≤e) :
    (history Q hd past b e).screen Q hd=(SavedPhase.mask Q hd past b 16 e).screen Q hd := by
  funext z
  apply Bool.eq_iff_iff.mpr
  simpa only [Mask.screenTrue] using Iff.of_eq (congrArg (fun D=> (panel Q hd z.1,panel Q hd z.2)∈D)
    (passes (SavedPhase.centers Q hd past) (SavedPhase.scales past) b e hm he))

theorem readEq (Q : Rotation p) (hd : r+r+m≤p) (past : List (PhaseRecovery.Estimate (PhaseRecovery.Vec p)))
    (b e base : ℝ) (hm : 0<m) (he : 0≤e) :
    PhysicalGrid.atScale (k:=k) (J:=J) (history Q hd past b e) Q hd base=
      PhysicalGrid.atScale (SavedPhase.mask Q hd past b 16 e) Q hd base := by
  funext a row
  simp only [PhysicalGrid.atScale,PhysicalViews.observe,screenEq Q hd past b e hm he]
  rfl

theorem testEq {X : Type*} (c : RecursiveTraining.Schedule) (read : Fin (J+1)→X→TrainingViews.View r)
    (Q : Rotation p) (hd : r+r+m≤p) (past : List (PhaseRecovery.Estimate (PhaseRecovery.Vec p)))
    (b e base : ℝ) (hm : 0<m) (he : 0≤e) (t : GridTraining.Tape X n N) :
    GridTraining.test c read Q hd (history Q hd past b e) base t=
      GridTraining.test c read Q hd (SavedPhase.mask Q hd past b 16 e) base t := by
  simp only [GridTraining.test,screenEq Q hd past b e hm he]; rfl

end SeparatedGMM.MachineSavedMask
