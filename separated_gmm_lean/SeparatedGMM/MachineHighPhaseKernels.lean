import SeparatedGMM.MachineTrainingRows
import SeparatedGMM.MachineTrainingSolve
import SeparatedGMM.MachineGroupGraph
import SeparatedGMM.MachinePhaseAppend
import SeparatedGMM.MachineJointResources

/-! Public costs of the physical view serializer, Gram batch, Jacobi solve,
and component-record extraction. Absolute bank addresses are copied at unit
cost; the integer arithmetic loops use normalized offsets only. -/
noncomputable section
namespace SeparatedGMM.MachineHighPhaseResources
open MachineSchedule MachinePublicTape MachineJointResources

theorem evalMono {v} (e : Expr v) {a b : Fin v → ℕ} (h : ∀ i,a i≤b i) : e.eval a≤e.eval b := by
  induction e with
  | nat _ => exact le_rfl
  | var i => exact h i
  | plus _ _ left right => exact Nat.add_le_add left right
  | times _ _ left right => exact Nat.mul_le_mul left right

def rowArgs (p r m H N : ℕ) : Fin 16 → ℕ :=
  ![p,r,m,H,N,0,0,0,0,0,0,0,0,0,0,N]
def rowCharge (p r m H N : ℕ) :=
  (((costList MachineTrainingRowsPorts.plans).eval (rowArgs p r m H N)+8*MachineTrainingRowsPorts.links.length)
    +MachineTrainingRowsCell.limit r m H+32)*N+24

theorem rowsAddressFree {p r m H N} (L : MachineTrainingRowsPorts.Arena p r m H N) :
    MachineTrainingRows.cap L=rowCharge p r m H N := rfl

theorem solverAddressFree (n a u s : ℕ) :
    MachineJacobiTraining.cap n a u s=MachineJacobiTraining.cap n 0 0 s := rfl

theorem rowsMono {p r m H N p' r' m' H' N' : ℕ} (pa : p≤p') (ra : r≤r') (ma : m≤m') (ha : H≤H') (na : N≤N') :
    rowCharge p r m H N≤rowCharge p' r' m' H' N' := by
  have ev := evalMono (costList MachineTrainingRowsPorts.plans) (a:=rowArgs p r m H N) (b:=rowArgs p' r' m' H' N')
    (by intro i;fin_cases i <;> simp [rowArgs, *])
  unfold rowCharge MachineTrainingRowsCell.limit MachineMask.scanCost MachinePairStats.cost
    MachinePhysicalViews.viewCost MachineViewPart.cost
  gcongr

theorem gramMono {K r j h K' r' j' h' : ℕ} (a : K≤K') (b : r≤r') (c : j≤j') (d : h≤h') :
    MachineTrainingBatch.per K r j h≤MachineTrainingBatch.per K' r' j' h' := by
  unfold MachineTrainingBatch.per MachineGramObservation.cost MachineLiftFeature.cost MachineGramUpdate.cost
    MachineFeatureEval.cost MachineBilinearPlane.per MachineTensorNetwork.levelCost MachineTensorLayer.colCost
  gcongr

theorem solverMono {n m l s : ℕ} (hw : n≤m) (hc : l≤s) :
    MachineJacobiTraining.cap n 0 0 l≤MachineJacobiTraining.cap m 0 0 s := by
  have off := evalMono (costList MachineJacobiOffsets.table) (a:=![n,0,0,n,n]) (b:=![m,0,0,m,m])
    (by intro i;fin_cases i <;> simp [*])
  change MachineJacobiOffsets.cap n 0 0≤MachineJacobiOffsets.cap m 0 0 at off
  unfold MachineJacobiTraining.cap MachineJacobiSetup.cap MachineJacobiRun.cap MachineJacobiSweep.cap MachineJacobiPrepare.cap
  gcongr

theorem scanPolynomial (m q : ℕ) :
    MachineGroupScan.cost m q≤(10000+8*MachineGroupScan.setup.length+8*MachineGroupScan.init.length+
      2*MachineRealFold.cost MachineGroupKey.addBit+MachineRealFold.cost MachineRealFold.sqDist+
      MachineRealFold.cost MachineRealFold.dot)*(m+q+1)^4 := by
  unfold MachineGroupScan.cost MachineGroupScan.price MachineGroupVisit.price MachineGroupMergeKey.price
    MachineAnnulusAdjacency.encodeBudget MachineAnnulusComponent.budget MachineAnnulusFloodTurns.turnBudget
    MachineGroupKey.charge MachineGroupSaved.price MachineGroupCentroid.price MachinePairStats.cost
  ring_nf;omega

section Algebra
attribute [local irreducible] Bounded MachineViewPart.inputs MachineViewPart.formula MachineRealFold.cost
  MachineTensorNorm.stepCost MachineTensorCell.cost MachineBilinearCell.cost costList Expr.eval
  MachineTrainingRowsPorts.links MachineTrainingRowsPorts.plans
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
variable {ι : Type*} {g : Gauge ι} {p r m H N K j h : ι→ℕ}

local macro "credits" : tactic => `(tactic|
  repeat' first
  | (with_reducible assumption)
  | (with_reducible exact Bounded.numeral _)
  | (with_reducible apply Bounded.addition)
  | (with_reducible apply Bounded.multiplication))

theorem rowsBounded (pb : Bounded g p) (rb : Bounded g r) (mb : Bounded g m)
    (hb : Bounded g H) (nb : Bounded g N) : Bounded g (fun x=>rowCharge (p x) (r x) (m x) (H x) (N x)) := by
  have args : ∀ i,Bounded g (fun x=>rowArgs (p x) (r x) (m x) (H x) (N x) i) := by
    intro i;fin_cases i <;> simp only [rowArgs] <;> first | assumption | exact Bounded.numeral _
  have expr := Bounded.expression (costList MachineTrainingRowsPorts.plans) _ args
  unfold rowCharge MachineTrainingRowsCell.limit MachineMask.scanCost MachinePairStats.cost
    MachinePhysicalViews.viewCost MachineViewPart.cost
  credits

theorem gramBounded (bw : Bounded g K) (br : Bounded g r) (bj : Bounded g j) (bh : Bounded g h) :
    Bounded g (fun x=>MachineTrainingBatch.per (K x) (r x) (j x) (h x)) := by
  unfold MachineTrainingBatch.per MachineGramObservation.cost MachineLiftFeature.cost MachineGramUpdate.cost
    MachineFeatureEval.cost MachineBilinearPlane.per MachineTensorNetwork.levelCost MachineTensorLayer.colCost
  credits

theorem solverBounded (bw : Bounded g m) (br : Bounded g N) :
    Bounded g (fun x=> MachineJacobiTraining.cap (m x) 0 0 (N x)) := by
  obtain ⟨B,e,poly⟩:=MachineJacobiTraining.costPolynomial
  apply (((bw.addition br).addition (Bounded.numeral 1)).scaledPower B e).of_le
  intro x
  simpa using poly (m x) 0 0 (N x)

end Algebra
end SeparatedGMM.MachineHighPhaseResources
