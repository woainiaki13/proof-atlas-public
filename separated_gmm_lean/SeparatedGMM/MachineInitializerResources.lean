import SeparatedGMM.MachineGlobalResources
import SeparatedGMM.MachineOuterInitializer
import SeparatedGMM.MachineAffineLowRAMCost

/-! Composition with the exact credit charged by the outer initializer and
with the cached affine/annulus implementation used by the low branch. -/
noncomputable section
namespace SeparatedGMM.MachineInitializerResources
open MachineOuterResources MachineJointResources MachineGlobalResources

def cost (A : ℕ) (coarse : Input → ℕ) (x : Input) :=
  MachineOuterInitializer.total A x.k x.d x.s x.R x.t (coarse x) x.hk x.ks x.hr

theorem exactCost (A : ℕ) (coarse : Input → ℕ) (x : Input) :
    cost A coarse x=MachineOuterSource.cost A x.k x.d x.s x.R x.t x.hk x.ks x.hr+
      (coarse x+(pilotCredit x+MachinePostPilot.cost x.d (bitPadding A x) (observationPadding x) (x.k*(x.d+2)))) := by
  change _+(coarse x+(pilotCredit x+MachinePostPilot.cost x.d (bitPadding A x)
    (MachineStagedInput.O x.k (prefixScalars x)+prefixRaw x+BasinInitialization.pilotSize x.k x.s (p x)) (x.k*(x.d+2))))=_
  rw [Nat.add_comm (MachineStagedInput.O ..) (prefixRaw x)];rfl

theorem totalBound (A : ℕ) (coarse : Input → ℕ) (hc : Poly coarse) : Poly (cost A coarse) := by
  exact ((source A).addition (hc.addition (pilotCreditBound.addition (postPilot A)))).of_le (fun x=>(exactCost A coarse x).le)

/-- The tape and the charged outer program use the same coefficient and fixed
exponent, even when the two bounds initially have different powers. -/
theorem totalAndTape (A : ℕ) {coarse : Input → ℕ} (hc : Poly coarse) :
    ∃ B e : ℕ,1≤B ∧ 1≤e ∧ ∀ x, max (FullInitialization.budget A x.k x.d x.s x.R x.hk x.ks x.hr)
      (cost A coarse x)≤B*(size x)^e := by
  obtain ⟨B,e,b⟩ := (tape A).addition (totalBound A coarse hc)
  refine ⟨B+1,e+1,by omega,by omega,fun x=>?_⟩
  exact (show max _ _≤FullInitialization.budget A x.k x.d x.s x.R x.hk x.ks x.hr+cost A coarse x by omega).trans
    ((b x).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (gauge.pos x) (by omega))))

def low (x : Input) := MachineAffineLowRAMCost.total.eval (MachineAffineLowRAMCost.sourceArgs x)
theorem lowBound : Poly low := MachineAffineLowRAMCost.totalBound

/-- Charge the low and high alternatives together to cover a fixed finite
dispatch. The high argument is the actual certified high-body ceiling. -/
theorem branches (A : ℕ) {H : Input → ℕ} (hh : Poly H) (dispatch : ℕ) :
    Poly (cost A (fun x=>dispatch+low x+H x)) :=
  totalBound _ _ (((Bounded.numeral dispatch).addition lowBound).addition hh)

end SeparatedGMM.MachineInitializerResources
