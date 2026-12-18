import SeparatedGMM.MachineAffineGlobalFitBranch

/-! A public arithmetic upper bound, including the allocator and both
possible affine-fit continuations. -/
namespace SeparatedGMM.MachineAffineGlobalFit
open MachineSchedule MachinePublicTape
local infixl:65 " +ₑ " => Expr.plus
local infixl:70 " *ₑ " => Expr.times

private def columnsE {v} (f : MachineAffineScan.Kernel) (n d : Expr v) :=
  ((Expr.nat (MachineAffineScan.unitCost f+24) *ₑ n +ₑ Expr.nat 16 +ₑ Expr.nat 72) *ₑ d) +ₑ Expr.nat 8

def observedExpr {v} (d n : Expr v) : Expr v :=
  let cov := (columnsE .centeredProduct n d +ₑ Expr.nat 32 *ₑ n +ₑ Expr.nat 72) *ₑ d +ₑ Expr.nat 8
  let moments := columnsE .sum n d +ₑ cov +ₑ Expr.nat 152
  Expr.nat 32 *ₑ n +ₑ Expr.nat 72 +ₑ (Expr.nat 40 +ₑ (((Expr.nat 56 +ₑ Expr.nat 32 *ₑ d) *ₑ n +ₑ Expr.nat 56) *ₑ d +ₑ Expr.nat 8 +ₑ (Expr.nat 40 +ₑ moments)))

def numericalExpr {v} (d p m : Expr v) : Expr v :=
  Expr.nat 40 +ₑ (((Expr.nat 56 +ₑ Expr.nat 32 *ₑ p) *ₑ d +ₑ Expr.nat 56) *ₑ p +ₑ Expr.nat 8 +ₑ (Expr.nat 64 +ₑ MachineAffinePowerFit.capExpr d p m))

def fullExpr {v} (d p : Expr v) : Expr v :=
  Expr.nat 32 +ₑ (Expr.nat 8 +ₑ ((Expr.nat 40 *ₑ d +ₑ Expr.nat 16) +ₑ ((Expr.nat 72 *ₑ d +ₑ Expr.nat 72) *ₑ p +ₑ Expr.nat 32)))

def publicCost : Expr 7 :=
  let d : Expr 7 := .var 0
  let k : Expr 7 := .var 1
  costList table +ₑ (Expr.nat 32 *ₑ (d +ₑ k) +ₑ Expr.nat 112 +ₑ Expr.nat 16 +ₑ fullExpr d k +ₑ observedExpr d countExpr +ₑ numericalExpr d k stepsExpr)

theorem countEval (x : Fin 7→ℕ) : countExpr.eval x=AffineSampling.sampleSize (x 1) (x 0) (x 2) (x 3) := by
  rw [countExpr,evalReindex,MachineAffineSchedule.countEq]; rfl

theorem observedEval {v} (x : Fin v→ℕ) (d n : Expr v) :
    (observedExpr d n).eval x=observedCost (d.eval x) (n.eval x) := rfl

theorem numericalEval {v} (x : Fin v→ℕ) (d p m : Expr v) :
    (numericalExpr d p m).eval x=numericalCost (d.eval x) (p.eval x) (m.eval x) := by
  simp only [numericalExpr,numericalCost,Expr.eval,MachineAffinePowerFit.capExprEval]

theorem publicCostBound (x : Fin 7→ℕ) (sc : 0<x 2) :
    (costList table).eval x+branchCost (x 0) (x 1) (x 2) (x 3)≤publicCost.eval x := by
  have steps := MachineAffinePowerFit.stepExprEval x (.var 0) (.var 3) (.var 2) sc
  change stepsExpr.eval x=AffineFit.steps (x 0) (x 3) (AffineFit.tolerance (x 2)) at steps
  simp only [publicCost,Expr.eval,numericalEval,observedEval,countEval,steps,fullExpr]
  simp only [branchCost,MachineAffineGramIdentity.referenceCost,MachineAffineGramIdentity.zeroCost,
    MachineAffineGramIdentity.identityCost,numericalCost,MachineAffinePowerFit.capEq]
  gcongr <;> exact Nat.min_le_right _ _

theorem costPolynomial : ∃ B a : ℕ, ∀ T (x : Fin 7→ℕ), 1≤T → (∀ j,x j≤T) → publicCost.eval x≤B*T^a :=
  polynomialBound publicCost

end SeparatedGMM.MachineAffineGlobalFit
