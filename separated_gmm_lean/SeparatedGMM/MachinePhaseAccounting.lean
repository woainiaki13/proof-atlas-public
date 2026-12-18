import SeparatedGMM.MachineHighBoundaryResources
import SeparatedGMM.MachineHighPhaseKernels
import SeparatedGMM.MachinePhaseCommit
import SeparatedGMM.MachineBandSeed
import SeparatedGMM.MachineInitializerResources

/-! The sampling, physical preprocessing and variable-length record movement
charges used by the high-branch controller on *every* saved history. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseAccounting
open MachineJointResources MachineOuterResources MachineSchedule MachinePublicTape MachineHighPreludeResources

def panelRows (x : Input) := PhaseBudget.panel x.s (p x) (z x)
def recordCap (x : Input) := (last x+1)*panelRows x
theorem recordsBound : Poly recordCap := (lastCost.1.addition (Bounded.numeral 1)).multiplication panelPoly

theorem bandSeed : Poly (fun x=>MachineBandSeed.cost x.k (p x) x.R) := by
  let data_ (x : Input) (i : Fin 873) := if i.val=871 then x.k else if i.val=872 then p x else 0
  have dims_ (i : Fin 873) : Poly (fun x=>data_ x i) := by
    by_cases hk : i.val=871
    · simpa only [data_,if_pos hk] using dims.2.1
    · by_cases hp : i.val=872
      · simpa only [data_,if_neg hk,if_pos hp] using dims.2.2.2.2.2
      · simpa only [data_,if_neg hk,if_neg hp] using (Bounded.numeral (g:=gauge) 0)
  exact (((Bounded.numeral 24).addition ((Bounded.expression (costList MachineBandSeed.table) data_ dims_).addition
    (Bounded.numeral 40))).addition firstScaleBound)

def commitCharge (x : Input) := MachinePhaseCommit.cost (recordCap x) (panelRows x) (p x)
theorem commitMono {prev new rank P N r : ℕ} (p : prev≤P) (n : new≤N) (d : rank≤r) :
    MachinePhaseCommit.cost prev new rank≤MachinePhaseCommit.cost P N r := by
  unfold MachinePhaseCommit.cost
  dsimp only
  gcongr
  apply MachineHighPhaseResources.evalMono
  intro i
  by_cases he : i.val=930
  · simpa only [if_pos he] using d
  · by_cases hn : i.val=931
    · simpa only [if_neg he,if_pos hn] using n
    · by_cases hp : i.val=932 <;> simp [he,hn,hp,p]

theorem commitBound : Poly commitCharge := by
  let C (c : ℕ) := Bounded.numeral (g:=gauge) c
  let payload (x : Input) (i : Fin 935) := if i.val=930 then p x else if i.val=931 then panelRows x else if i.val=932 then recordCap x else 0
  have cols (i : Fin 935) : Poly (fun x=>payload x i) := by
    by_cases h : i.val=930
    · simpa only [payload,if_pos h] using dims.2.2.2.2.2
    · by_cases n : i.val=931
      · simpa only [payload,if_neg h,if_pos n] using panelPoly
      · by_cases k : i.val=932
        · simpa only [payload,if_neg h,if_neg n,if_pos k] using recordsBound
        · simpa only [payload,if_neg h,if_neg n,if_neg k] using C 0
  have fee := Bounded.expression (g:=gauge) (costList MachinePhaseCommit.table) payload cols
  have len := panelPoly.multiplication (dims.2.2.2.2.2.addition (C 1))
  exact (C 40).addition (fee.addition ((((C 32).multiplication len).addition (C 24)).addition
    ((C 16).addition ((((C 48).multiplication len).addition (C 8)).addition (((C 32).multiplication panelPoly).addition (C 16))))))

def perPhaseExtras (x : Input) := (40+commitCharge x)*(last x+1)
theorem phaseExtras : Poly perPhaseExtras := ((Bounded.numeral 40).addition commitBound).multiplication
  (lastCost.1.addition (Bounded.numeral 1))

def highFixed (x : Input) := haar x+MachineHighBoundaryResources.scalarCells x+MachineHighBoundaryResources.scalarValues x+
  MachineBandSeed.cost x.k (p x) x.R+perPhaseExtras x+MachineHighLiftOut.cost x.k (p x) x.d
theorem fixedBound : Poly highFixed := (((((haarBound.addition MachineHighBoundaryResources.scalarCellsBound).addition
  MachineHighBoundaryResources.scalarValuesBound).addition bandSeed).addition phaseExtras).addition MachineHighBoundaryResources.lift)

end SeparatedGMM.MachinePhaseAccounting
