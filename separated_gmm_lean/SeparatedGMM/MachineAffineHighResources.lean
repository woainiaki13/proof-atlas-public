import SeparatedGMM.MachineAffineHighCached
import SeparatedGMM.MachineAffineLowCoarse

/-! A public parameter bound for fitting, projecting and rotating the entire
high block, including the location of the first free cell for phase storage. -/
namespace SeparatedGMM.MachineAffineHighResources
open MachineSchedule MachineOuterResources MachineJointResources MachineAffineGlobalFit MachinePublicTape
open MachineNormalProgram ProjectedCoarse
local infixl:65 " +ₑ " => Expr.plus
local infixl:70 " *ₑ " => Expr.times

def projectE {v} (d p N M : Expr v) : Expr v :=
  let x : Fin 195 → Expr v := fun i=>if i.val=0 then d else if i.val=7 then p else if i.val=194 then N else .nat 0
  .nat 8 +ₑ (substitute x (costList MachineAffineHighProject.addresses) +ₑ
    ((.nat 32 *ₑ N +ₑ .nat 24) +ₑ (.nat 56 +ₑ (MachineAffineProjectBatch.costExpr d p M +ₑ .nat 32))))

theorem projectEval {v} (x : Fin v→ℕ) (d p N M : Expr v) :
    (projectE d p N M).eval x=MachineAffineHighProject.cost (d.eval x) (p.eval x) (N.eval x) (M.eval x) := by
  simp only [projectE,MachineAffineHighProject.cost,Expr.eval,substituteEval,MachineAffineProjectBatch.costExprEval]
  congr 2

noncomputable def stageCount (x : Input) := (stage x.k (p x) x.s x.R x.hk x.ks x.hr).raw
theorem stageBound : Poly stageCount := by
  apply prefixCounts.1.of_le
  intro x
  exact (Nat.le_add_left ..).trans_eq (MachineAffineHighProject.counts x.k x.d x.s x.R _).1.symm

noncomputable def numeric (x : Input) : Fin 4→ℕ :=
  ![x.d,p x,AffineSampling.sampleSize x.k x.d x.s x.R,stageCount x]

theorem coords (i : Fin 4) : Poly (fun x=>numeric x i) := by
  fin_cases i
  exacts [dims.1,dims.2.2.2.2.2,affinePoly,stageBound]

theorem projectBound : Poly (fun x=>MachineAffineHighProject.cost x.d (p x)
    (AffineSampling.sampleSize x.k x.d x.s x.R) (stageCount x)) := by
  have h := Bounded.expression (projectE (.var 0) (.var 1) (.var 2) (.var 3)) numeric coords
  simpa only [projectEval] using h

theorem rotationBound : Poly (fun x=>MachineAffineHighRotation.cost (p x) (stageCount x)) := by
  have h := Bounded.expression (MachineAffineHighRotation.costExpr (.var 1) (.var 3)) numeric coords
  simpa only [MachineAffineHighRotation.costEval] using h

theorem independent (k d sc R aux raw normals M : ℕ) : MachineAffineHighCached.charge k d sc R aux raw normals M =
    MachineAffineHighCached.charge k d sc R 0 raw normals M := by
  unfold MachineAffineHighCached.charge;rw [MachineAffineLowCoarse.fitIndependent d k sc R aux]

theorem chargeBound : Poly (fun x=>MachineAffineHighCached.charge x.k x.d x.s x.R 0
    (prefixRaw x) (prefixScalars x) (stageCount x)) := by
  have h := Bounded.expression publicCost MachineAffineLowRAMCost.sourceArgs MachineAffineLowRAMCost.coordinates
  exact (h.addition (projectBound.addition rotationBound)).of_le fun x=>(independent x.k x.d x.s x.R x.t ..).symm.le

noncomputable def rawBase (x : Input) := tailBase x.d x.k (prefixRaw x) (prefixScalars x)
    (AffineSampling.sampleSize x.k x.d x.s x.R)
theorem rawBound : Poly rawBase := by
  exact Bounded.expression (MachineAffineGlobalFit.table[12]) MachineAffineLowRAMCost.sourceArgs
    MachineAffineLowRAMCost.coordinates

theorem endBound : Poly (fun x=>MachineAffineHighRotation.endAt (rawBase x) (stageCount x) (p x)) := by
  have h := ((rawBound.addition (((Bounded.numeral 2).multiplication stageBound).multiplication dims.2.2.2.2.2)).addition
    (dims.2.2.2.2.2.multiplication dims.2.2.2.2.2)).addition dims.2.2.2.2.2
  exact h.of_le fun x=>(MachineAffineHighRotation.endEq ..).le
end SeparatedGMM.MachineAffineHighResources
