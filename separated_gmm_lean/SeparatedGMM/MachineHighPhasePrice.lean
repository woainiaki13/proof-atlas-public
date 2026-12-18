import SeparatedGMM.MachineHighTrainResources
import SeparatedGMM.MachineScaleControl
import SeparatedGMM.MachineSavedMaskBank

/-! The single-scale public price dominates both suprema occurring in the
executable recursive trainer. The mask bank, entire grid, edge graph and
connected-component scan then share a uniform bound on every history. -/
noncomputable section
namespace SeparatedGMM.MachineHighPhaseResources
open MachineJointResources MachineSchedule

def singleScale (x : Header) :=
  let row := rowCharge x.p x.p x.p (recordCap x) x.plan.N
  let st := stageCharge x.p x.K x.plan.n x.plan.N x.schedule.width x.schedule.sweeps
  let advance := MachineScaleControl.nextCost x.p x.p x.plan.N (MachinePackedLayer.words x.p x.K)
  MachineScaleControl.startCost x.p x.p x.plan.N+(row+800+st+advance+24)*x.plan.n+8

/-- Uniform domination of the two finite suprema defining the clock of one
scale. The proof works for arbitrary level-specific physical banks. -/
theorem singleScaleFormula_le {r m H} (x : Header)
    (bank : Fin x.plan.n→MachineTrainingRowsPorts.Arena x.p r m H x.plan.N) (z : MachineTrainingStage.Layout)
    (rr : r≤x.p) (mm : m≤x.p) (hh : H≤recordCap x) :
    MachineScaleControl.startCost x.p r x.plan.N+
      ((Finset.univ.sup fun i=>MachineTrainingRows.cap (bank i))+800+
      ((Finset.range x.plan.n).sup fun j=>(Finset.range (x.schedule.width+2)).sup fun h=>
        MachineTrainingStage.cap z r h j x.plan.N x.schedule.width x.schedule.sweeps)+
      MachineScaleControl.nextCost x.p r x.plan.N (MachinePackedLayer.words r x.K)+24)*x.plan.n+8≤singleScale x := by
  have rows : (Finset.univ.sup fun i : Fin x.plan.n=>MachineTrainingRows.cap (bank i))≤
      rowCharge x.p x.p x.p (recordCap x) x.plan.N := by
    apply Finset.sup_le;intro i _;rw [rowsAddressFree]
    exact rowsMono le_rfl rr mm hh le_rfl
  have stages : ((Finset.range x.plan.n).sup fun j => (Finset.range (x.schedule.width+2)).sup
      fun h=>MachineTrainingStage.cap z r h j x.plan.N x.schedule.width x.schedule.sweeps)≤
      stageCharge x.p x.K x.plan.n x.plan.N x.schedule.width x.schedule.sweeps := by
    apply Finset.sup_le;intro j hj
    apply Finset.sup_le;intro h ha
    exact stage_le z rr (by dsimp [Header.K];have := Finset.mem_range.mp ha;omega)
      (Finset.mem_range.mp hj).le
  unfold singleScale MachineScaleControl.nextCost MachineScaleControl.startCost MachinePackedLayer.words MachinePackScan.size
  dsimp only
  gcongr

theorem singleScaleBound : Credit singleScale := by
  have rr := pBound
  have nn := NBound
  have k := widthBound
  have depth := nBound
  have row := rowsBounded rr rr rr savedBound nn
  have st := stageBounded rr k depth nn (k.of_le (fun _=>Nat.le_succ _)) sweepBound
  unfold singleScale MachineScaleControl.nextCost MachineScaleControl.startCost MachinePackedLayer.words MachinePackScan.size
  dsimp only
  repeat' first
  | (with_reducible assumption)
  | (with_reducible exact Bounded.numeral _)
  | (with_reducible apply Bounded.addition)
  | (with_reducible apply Bounded.multiplication)

def maskExpr : Expr 5 := MachineSavedMaskBank.costExpr (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def maskArgs (x : Header) : Fin 5→ℕ := ![x.p,x.plan.n,x.p,x.p,recordCap x]
def maskCharge (x : Header) := maskExpr.eval (maskArgs x)

theorem mask_le (x : Header) {r m H} (rr : r≤x.p) (mm : m≤x.p) (hh : H≤recordCap x) :
    MachineSavedMaskBank.cost x.p x.plan.n r m H≤maskCharge x := by
  have actual : maskExpr.eval ![x.p,x.plan.n,r,m,H]=MachineSavedMaskBank.cost x.p x.plan.n r m H :=
    MachineSavedMaskBank.costEval _ _ _ _ _ _
  rw [← actual]
  apply evalMono
  intro i;fin_cases i <;> simp [maskArgs, *]

theorem maskBound : Credit maskCharge := by
  apply Bounded.expression maskExpr maskArgs
  intro i;fin_cases i <;> first | exact pBound | exact nBound | exact savedBound

/-- Per-phase executable kernels, up to the caller's routing, phase commit and
allocation. The scale trainer is the actual bounded depth loop. -/
def fullStep (x : Header) := maskCharge x+gridCharge x (128+singleScale x)+graphCharge x+MachineGroupScan.cost x.plan.T x.p

theorem fullStepBound : Credit fullStep :=
  ((maskBound.addition (gridBound ((Bounded.numeral 128).addition singleScaleBound))).addition graphBound).addition scanBound

def fullLoop (x : Header) (extra : ℕ) := 32+((fullStep x+extra+40)*x.plan.L+8)

theorem fullLoopBound {extra : Header→ℕ} (b : Credit extra) : Credit (fun x=>fullLoop x (extra x)) :=
  (Bounded.numeral 32).addition ((((fullStepBound.addition b).addition
    (Bounded.numeral 40)).multiplication LBound).addition (Bounded.numeral 8))

/-- An arbitrary certified polynomial for the remaining phase commands may
be added before charging every phase, including the final variable-length merge. -/
theorem fullPolynomial {extra : Header→ℕ} (eb : Credit extra) : ∃ B e : ℕ,∀ (x : Header) (a : Fin 6 → ℕ),
    a 0≤recordCap x → a 1=x.p → a 4=x.k →
    fullLoop x (extra x)+MachineGroupMerge.budget a+recordCap x≤B*(x.k+x.d+x.s+x.R+1)^e := by
  obtain ⟨C,q,mg⟩:=MachineGroupMerge.polynomial
  have middle:=(((savedBound.addition pBound).addition kBound).addition (Bounded.numeral 1)).scaledPower C q
  obtain ⟨B,e,b⟩:=((fullLoopBound eb).addition middle).addition savedBound
  refine ⟨B,e,fun x a hc hp hk=>?_⟩
  have sub : MachineGroupMerge.budget a≤C*(recordCap x+x.p+x.k+1)^q := by
    apply (mg a).trans;rw [hp,hk];gcongr
  exact (Nat.add_le_add_right (Nat.add_le_add_left sub _) _).trans (b x)

end SeparatedGMM.MachineHighPhaseResources
