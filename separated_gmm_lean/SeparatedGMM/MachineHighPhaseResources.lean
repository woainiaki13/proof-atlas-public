import SeparatedGMM.MachineHighPhaseKernels
import SeparatedGMM.MachineHighResources
import SeparatedGMM.MachineTrainingCost
import SeparatedGMM.MachineGroupMerge

/-! Common resource bounds for the executable kernels of the adaptive high
branch. The level subtotal covers the physical view writer, Gram update batch
and Jacobi solve. A loop bound on any further instructions of a training-grid
driver is a separate execution theorem. -/
noncomputable section
namespace SeparatedGMM.MachineHighPhaseResources
open MachineJointResources

structure Header where
  d : ℕ
  k : ℕ
  s : ℕ
  R : ℕ
  p : ℕ
  hk : 3≤k
  pk : p≤k
  ks : k≤s
  hr : 1≤R
  high : ProjectedCoarse.high p s R

def Header.plan (x : Header) := ProjectedCoarse.design x.hk x.ks x.hr x.high
def Header.z (x : Header) := ProjectedCoarse.z x.s x.R
def Header.schedule (x : Header) := MachineTrainingConstants.schedule x.p x.k x.z
def Header.K (x : Header) := x.schedule.width+1
def recordCap (x : Header) := x.plan.L*x.plan.T
def graphArgs (x : Header) : Fin 8 → ℕ := ![x.p,x.p,x.p,recordCap x,x.K,x.plan.n,x.plan.J+1,x.plan.T]
def graphCharge (x : Header) := MachineGroupGraph.publicCost.eval (graphArgs x)
def levelCharge (x : Header) :=
  rowCharge x.p x.p x.p (recordCap x) x.plan.N+
    (MachineTrainingBatch.per x.K x.p x.plan.n x.K*x.plan.N+8)+
    MachineJacobiTraining.cap (x.p*x.K) 0 0 x.schedule.sweeps
def trainingCharge (x : Header) := levelCharge x*x.plan.n*(x.plan.J+1)
def stepCharge (x : Header) := MachineTrainingConstants.cap x.p x.k x.z+
  trainingCharge x+graphCharge x+MachinePhaseAppend.cost x.plan.T x.p
def loopCharge (x : Header) := 32+((stepCharge x+40)*x.plan.L+8)

theorem designWidth (x : Header) : x.plan.C.c.width+1=x.K := rfl

theorem saved_le (x : Header) (reader : ℕ → List (PhaseRecovery.Estimate (PhaseRecovery.Vec x.p)) →
    PhaseRecovery.Panel (PhaseRecovery.Vec x.p) x.plan.T) (rad : ℝ) (h j : ℕ) (hj : j≤x.plan.L) :
    (PhaseRecovery.history reader rad h j).length≤recordCap x :=
  (SeededPhysical.historyCount reader rad h j).trans (Nat.mul_le_mul_right _ hj)

theorem graph_le {X : Type*} (x : Header) (M : MachineGroupGraph.Model x.p X)
    (hc : M.H≤recordCap x) (hw : M.width≤x.K) (hn : M.n≤x.plan.n) (hj : M.J≤x.plan.J) :
    MachineGroupGraph.cap M x.plan.T≤graphCharge x := by
  rw [← MachineGroupGraph.publicCostEval]
  apply evalMono
  have sh := M.shape
  intro i;fin_cases i <;> simp [MachineGroupGraph.sizes,graphArgs, *] <;> omega

theorem level_le (x : Header) {r m H w j h} (L : MachineTrainingRowsPorts.Arena x.p r m H x.plan.N)
    (rr : r≤x.p) (mm : m≤x.p) (hh : H≤recordCap x) (ww : w≤x.K) (jj : j≤x.plan.n)
    (aa : h≤x.K) (a u : ℕ) :
    MachineTrainingRows.cap L+(MachineTrainingBatch.per w r j h*x.plan.N+8)+
      MachineJacobiTraining.cap (r*h) a u x.schedule.sweeps≤levelCharge x := by
  rw [rowsAddressFree,solverAddressFree]
  exact Nat.add_le_add (Nat.add_le_add (rowsMono le_rfl rr mm hh le_rfl)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (gramMono ww rr jj aa)) 8))
    (solverMono (Nat.mul_le_mul rr aa) le_rfl)

theorem outer_le (x : Header) (b : ℕ) (h : b≤stepCharge x) :
    32+((b+40)*x.plan.L+8)≤loopCharge x := by unfold loopCharge;gcongr

def gauge : Gauge Header := ⟨fun x=>x.k+x.d+x.s+x.R+1,fun _=>Nat.succ_pos _⟩
abbrev Credit (f : Header → ℕ) := Bounded gauge f

theorem kBound : Credit Header.k := Bounded.input (fun x=>by dsimp [gauge];omega)
theorem pBound : Credit Header.p := Bounded.input (fun x=>by have h:=x.pk;dsimp [gauge];omega)
theorem sBound : Credit Header.s := Bounded.input (fun x=>by dsimp [gauge];omega)
theorem RBound : Credit Header.R := Bounded.input (fun x=>by dsimp [gauge];omega)
theorem scaleBound : Credit (fun x=>2*(x.s*x.R)) :=
  (Bounded.numeral 2).multiplication (sBound.multiplication RBound)

theorem setupBound : Credit (fun x=>MachineTrainingConstants.cap x.p x.k x.z) := by
  obtain ⟨C,e,b⟩:=MachineTrainingCost.polynomial
  exact ((scaleBound.scaledPower C e).of_le (fun x=>b x.p x.k x.s x.R x.hk x.pk x.ks x.hr x.high))

theorem countsBound : Credit (fun x=>x.plan.N+x.plan.T+x.plan.n) := by
  obtain ⟨C,e,b⟩:=MachineTrainingCost.countsPolynomial
  exact ((scaleBound.scaledPower C e).of_le (fun x=>b x.p x.k x.s x.R x.hk x.pk x.ks x.hr))

theorem NBound : Credit (fun x=>x.plan.N) := countsBound.of_le (fun _=>by omega)
theorem TBound : Credit (fun x=>x.plan.T) := countsBound.of_le (fun _=>by omega)
theorem nBound : Credit (fun x=>x.plan.n) := countsBound.of_le (fun _=>by omega)

theorem widthBound : Credit Header.K := setupBound.of_le (fun x=>by
  dsimp only [Header.K,Header.schedule,MachineTrainingConstants.cap,MachineTrainingRadii.cap]
  omega)

theorem sweepBound : Credit (fun x=>x.schedule.sweeps) :=
  (Bounded.numeral (TrainingSchedule.sweepExponent PhaseBudget.aspect 1)).multiplication nBound

theorem LBound : Credit (fun x=>x.plan.L) :=
  ⟨1,MachineHighResources.degree,fun x=>by rw [one_mul];exact (MachineHighResources.scheduledFields
    x.k x.d x.s x.R x.p x.hk x.ks x.hr x.pk x.high).phaseLe⟩
theorem JBound : Credit (fun x=>x.plan.J) :=
  ⟨1,MachineHighResources.degree,fun x=>by rw [one_mul];exact (MachineHighResources.scheduledFields
    x.k x.d x.s x.R x.p x.hk x.ks x.hr x.pk x.high).gridLe⟩

theorem savedBound : Credit recordCap := LBound.multiplication TBound

theorem graphBound : Credit graphCharge := by
  apply Bounded.expression MachineGroupGraph.publicCost graphArgs
  intro i
  fin_cases i <;> first | exact pBound | exact savedBound | exact widthBound | exact nBound | exact JBound.addition (Bounded.numeral 1) | exact TBound

theorem levelBound : Credit levelCharge :=
  ((rowsBounded pBound pBound pBound savedBound NBound).addition
    (((gramBounded widthBound pBound nBound widthBound).multiplication NBound).addition (Bounded.numeral 8))).addition
    (solverBounded (pBound.multiplication widthBound) sweepBound)

theorem trainingBound : Credit trainingCharge :=
  (levelBound.multiplication nBound).multiplication (JBound.addition (Bounded.numeral 1))

theorem scanBound : Credit (fun x=>MachineGroupScan.cost x.plan.T x.p) :=
  (((TBound.addition pBound).addition (Bounded.numeral 1)).scaledPower _ 4).of_le
    (fun x=>scanPolynomial x.plan.T x.p)

theorem stepBound : Credit stepCharge :=
  ((setupBound.addition trainingBound).addition graphBound).addition
    (scanBound.addition (((Bounded.numeral 32).multiplication TBound).addition (Bounded.numeral 16)))

theorem loopBound : Credit loopCharge :=
  (Bounded.numeral 32).addition (((stepBound.addition (Bounded.numeral 40)).multiplication LBound).addition (Bounded.numeral 8))

/-- All-history cost of the enumerated kernels and final variable-length merge,
uniform in working addresses and in the number of saved records. -/
theorem polynomial : ∃ B e : ℕ,∀ (x : Header) (a : Fin 6 → ℕ), a 0≤recordCap x → a 1=x.p → a 4=x.k →
    loopCharge x+MachineGroupMerge.budget a+recordCap x≤B*(x.k+x.d+x.s+x.R+1)^e := by
  obtain ⟨C,q,mg⟩:=MachineGroupMerge.polynomial
  have middle:=(((savedBound.addition pBound).addition kBound).addition (Bounded.numeral 1)).scaledPower C q
  obtain ⟨B,e,b⟩:=(loopBound.addition middle).addition savedBound
  refine ⟨B,e,fun x a hc hp hk=>?_⟩
  have sub : MachineGroupMerge.budget a≤C*(recordCap x+x.p+x.k+1)^q := by
    apply (mg a).trans;rw [hp,hk];gcongr
  exact (Nat.add_le_add_right (Nat.add_le_add_left sub _) _).trans (b x)

end SeparatedGMM.MachineHighPhaseResources
