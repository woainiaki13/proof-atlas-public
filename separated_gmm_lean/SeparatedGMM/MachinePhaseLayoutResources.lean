import SeparatedGMM.MachinePhaseLayoutHeader
import SeparatedGMM.MachineJointResources

/-! Uniform allocation cost and maximum allocated real address, including the
dense Jacobi workspaces, as functions of the public schedule and saved pointers. -/
namespace SeparatedGMM.MachinePhaseLayout
open MachineSchedule MachineJointResources
local instance (n : ℕ) : OfNat Ports.E n := ⟨.nat n⟩
local instance : Add Ports.E := ⟨.plus⟩
local instance : Mul Ports.E := ⟨.times⟩
def arenaLimit : Ports.E := (layout (Ports.arguments (Expr.var : Fin 17→Ports.E))).end_
def headerAndArena : Ports.E := .plus Ports.headerCost arenaLimit

theorem arenaLimitEval (a : Sizes ℕ) : arenaLimit.eval (Ports.values a)=(layout a).end_ := rfl

theorem resourceBound : ∃ B b : ℕ,∀ (Z : ℕ) (a : Sizes ℕ),1≤Z → (∀ i,Ports.values a i≤Z) →
    Ports.headerCost.eval (Ports.values a)+(layout a).end_≤B*Z^b := by
  obtain ⟨B,b,cap⟩ := MachineSchedule.polynomialBound headerAndArena
  exact ⟨B,b,fun Z a hz h => cap Z (Ports.values a) hz h⟩

theorem resourceComposition {ι : Type} (g : Gauge ι) (a : ι→Sizes ℕ)
    (h : ∀ i,Bounded g (fun z => Ports.values (a z) i)) :
    Bounded g (fun z=>Ports.headerCost.eval (Ports.values (a z))+(layout (a z)).end_) :=
  Bounded.expression headerAndArena (fun z=>Ports.values (a z)) h

end SeparatedGMM.MachinePhaseLayout
