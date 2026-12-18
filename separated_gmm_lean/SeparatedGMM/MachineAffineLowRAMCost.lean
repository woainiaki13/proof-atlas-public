import SeparatedGMM.MachineAffineLowCached
import SeparatedGMM.MachineOuterResources

/-! The public operation count for the RAM continuation depends polynomially on
the original parameter tuple, including all globally cached observations and normals. -/
namespace SeparatedGMM.MachineAffineLowRAMCost
open MachineSchedule MachineNormalProgram MachineAffineGlobalFit MachineAffineLowRAMInput MachineOuterResources MachineJointResources

private theorem monotone {v : ℕ} (e : Expr v) (x y : Fin v → ℕ) (h : ∀ i,x i≤y i) : e.eval x≤e.eval y := by
  induction e with
  | nat => rfl
  | var i => exact h i
  | plus _ _ ha hb => exact Nat.add_le_add ha hb
  | times _ _ ha hb => exact Nat.mul_le_mul ha hb

def addresses : Fin 11 → Expr 7 := ![.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 0,
  MachineAffineGlobalFit.table[3],MachineAffineGlobalFit.table[8],MachineAffineGlobalFit.table[12]]
def remaining := substitute addresses MachineAffineLowRAM.cost
def total := Expr.plus publicCost remaining

theorem enough (d k sc R t raw normals : ℕ) :
    MachineAffineLowRAM.cost.eval (arguments d k sc R t raw normals)≤remaining.eval (args d k sc R t raw normals) := by
  let x := args d k sc R t raw normals
  change _≤(substitute addresses MachineAffineLowRAM.cost).eval x
  rw [substituteEval]
  apply monotone
  intro j; fin_cases j
  all_goals first | exact le_rfl | exact Nat.min_le_left d k

noncomputable def sourceArgs (x : Input) := args x.d x.k x.s x.R x.t (prefixRaw x) (prefixScalars x)

theorem coordinates (j : Fin 7) : Poly (fun x=>sourceArgs x j) := by
  fin_cases j
  exacts [dims.1,dims.2.1,dims.2.2.1,dims.2.2.2.1,dims.2.2.2.2.1,prefixCounts.1,prefixCounts.2]

theorem remainingBound : Poly (fun x=>remaining.eval (sourceArgs x)) := Bounded.expression remaining sourceArgs coordinates

theorem totalBound : Poly (fun x=>total.eval (sourceArgs x)) := Bounded.expression total sourceArgs coordinates
end SeparatedGMM.MachineAffineLowRAMCost
