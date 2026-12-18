import SeparatedGMM.MachinePhaseAccounting
import SeparatedGMM.MachineSavedReadout

/-! A uniform credit for the situated saved-list deduplication and ambient lift,
including the final heap-address computation. -/
noncomputable section
namespace SeparatedGMM.MachineHighReadoutResources
open MachineOuterResources MachineJointResources MachinePhaseAccounting

private def arguments (m p : ℕ) (i : Fin 1095) := if i.val=1090 then m else if i.val=1091 then p else 0

private theorem heapBound : Poly (fun x=>MachineSavedReadout.heap.cost.eval (arguments (recordCap x) (p x))) := by
  apply Bounded.expression
  intro i
  by_cases h : i.val=1090
  · simpa only [arguments,if_pos h] using recordsBound
  · by_cases hp : i.val=1091
    · simpa only [arguments,if_neg h,if_pos hp] using dims.2.2.2.2.2
    · simpa only [arguments,if_neg h,if_neg hp] using (Bounded.numeral (g:=gauge) 0)

theorem savedReadoutBound : ∃ B e : ℕ,∀ (x : Input) (m : ℕ), m≤recordCap x →
    MachineSavedReadout.cost x.k x.d (p x) m≤B*(size x)^e := by
  obtain ⟨C,r,merge⟩ := MachineGroupMerge.polynomial
  have middle := (((recordsBound.addition dims.2.2.2.2.2).addition dims.2.1).addition
    (Bounded.numeral 1)).scaledPower C r
  obtain ⟨B,e,credit⟩ := (Bounded.numeral 40).addition (heapBound.addition
    (middle.addition MachineHighBoundaryResources.lift))
  refine ⟨B,e,fun x m hm=>le_trans ?_ (credit x)⟩
  have ptr : MachineSavedReadout.heap.cost.eval (arguments m (p x))≤
      MachineSavedReadout.heap.cost.eval (arguments (recordCap x) (p x)) := by
    apply MachineHighPhaseResources.evalMono
    intro i
    by_cases h : i.val=1090 <;> simp [arguments,h,hm]
  have mb : MachineGroupMerge.budget ![m,p x,0,0,x.k,0]≤C*(recordCap x+p x+x.k+1)^r :=
    (merge ![m,p x,0,0,x.k,0]).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        change m+p x+x.k+1≤recordCap x+p x+x.k+1
        omega) r))
  exact Nat.add_le_add_left (Nat.add_le_add ptr (Nat.add_le_add_right mb _)) _

/-- This finite supremum is taken only in the operation count; the learner
executes its readout once, at the observed length. -/
def charge (x : Input) := (Finset.range (recordCap x+1)).sup
  (MachineSavedReadout.cost x.k x.d (p x))

theorem chargeBound : Poly charge := by
  obtain ⟨B,e,b⟩ := savedReadoutBound
  refine ⟨B,e,fun x=>Finset.sup_le fun m hm=>b x m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))⟩

theorem readout_le (x : Input) (m : ℕ) (hm : m≤recordCap x) :
    MachineSavedReadout.cost x.k x.d (p x) m≤charge x :=
  Finset.le_sup (f:=MachineSavedReadout.cost x.k x.d (p x)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

end SeparatedGMM.MachineHighReadoutResources
