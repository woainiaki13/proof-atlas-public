import SeparatedGMM.MachineHighReadoutResources
import SeparatedGMM.MachinePhasePortResources
import SeparatedGMM.MachineHighPhasePrice
import SeparatedGMM.MachineGroupReadPanel
import SeparatedGMM.MachineAffineHighResources
import SeparatedGMM.MachineBandPreparation

/-! Credits for the concrete high controller, expressed as functions of the
five public parameters. In particular no saved length, learned tensor rank,
heap location or current scale is an argument of these credits. -/
noncomputable section
namespace SeparatedGMM.MachineHighControllerResources
open MachineOuterResources MachineJointResources MachineHighPhaseResources MachinePublicTape

def header (x : Input) (h : ProjectedCoarse.high (p x) x.s x.R) : Header :=
  ⟨x.d,x.k,x.s,x.R,p x,x.hk,Nat.min_le_right ..,x.ks,x.hr,h⟩

def highOnly (f : Header→ℕ) (x : Input) :=
  if h : ProjectedCoarse.high (p x) x.s x.R then f (header x h) else 0

theorem onHigh {f : Header→ℕ} (hf : Credit f) : Poly (highOnly f) := by
  obtain ⟨B,e,b⟩ := hf
  refine ⟨B,e,fun x=>?_⟩
  by_cases h : ProjectedCoarse.high (p x) x.s x.R
  · rw [highOnly,dif_pos h]
    have sz : MachineHighPhaseResources.gauge.size (header x h)≤size x := by
      change x.k+x.d+x.s+x.R+1≤x.d+x.k+x.s+x.R+x.t
      have :=x.ht
      omega
    exact (b (header x h)).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left sz e))
  · simp [highOnly,h]

theorem scanArenaAddressFree (T tail : ℕ) :
    MachineGroupScanArena.cost T tail=MachineGroupScanArena.cost T 0 := rfl

def scanArena (x : Header) := MachineGroupScanArena.cost x.plan.T 0

theorem scanArenaBound : Credit scanArena := by
  have regs (i : Fin 2) : Credit (fun x=> (![x.plan.T,0] : Fin 2→ℕ) i) := by
    fin_cases i; exacts [TBound,Bounded.numeral 0]
  have b := Bounded.expression (costList MachineGroupScanArena.params) (fun x : Header=>![x.plan.T,0]) regs
  exact ((Bounded.numeral 16).addition b).addition (Bounded.numeral (8*MachineGroupScanArena.maps.length))

def panelExtra (x : Header) := (40+(((56+32*x.p)*x.plan.T+56)*x.p+8))+scanArena x

theorem panelExtraBound : Credit panelExtra := by
  let c (n : ℕ) := Bounded.numeral (g:=MachineHighPhaseResources.gauge) n
  exact ((c 40).addition ((((((c 56).addition ((c 32).multiplication pBound)).multiplication TBound).addition
    (c 56)).multiplication pBound).addition (c 8))).addition scanArenaBound

theorem panelEq (x : Header) (tail : ℕ) : MachineGroupReadPanel.cost x.plan.T x.p tail=
    panelExtra x+MachineGroupScan.cost x.plan.T x.p := by
  unfold MachineGroupReadPanel.cost panelExtra scanArena
  rw [scanArenaAddressFree x.plan.T tail]
  simp only [Nat.add_assoc]

def highPrelude (x : Input) :=
  MachineAffineHighCached.charge x.k x.d x.s x.R 0 (prefixRaw x) (prefixScalars x) (MachineAffineHighResources.stageCount x)+
    highOnly (fun y=>MachineTrainingConstants.cap y.p y.k y.z) x+
    MachineHighBoundaryResources.scalarCells x+MachineHighBoundaryResources.scalarValues x+
    MachineBandSeed.cost x.k (p x) x.R+16

theorem preludeBound : Poly highPrelude := ((((MachineAffineHighResources.chargeBound.addition
  (onHigh setupBound)).addition MachineHighBoundaryResources.scalarCellsBound).addition
    MachineHighBoundaryResources.scalarValuesBound).addition MachinePhaseAccounting.bandSeed).addition (Bounded.numeral 16)

theorem preludeEq (x : Input) (h : ProjectedCoarse.high (p x) x.s x.R) :
    highPrelude x=MachineAffineHighCached.charge x.k x.d x.s x.R 0 (prefixRaw x) (prefixScalars x)
      (MachineAffineHighResources.stageCount x)+MachineBandPreparation.cost (p x) x.k x.R (z x)
      (MachineHighPreludeResources.rawRows x) := by
  have alloc : MachineBandPreparation.allocatorCost (p x) (MachineHighPreludeResources.rawRows x)=
     MachineHighBoundaryResources.scalarCells x := rfl
  unfold highPrelude highOnly MachineBandPreparation.cost
  rw [dif_pos h,alloc]
  change _= _+(_+(_+(MachineHighBoundaryResources.scalarValues x+_)))
  simp only [Nat.add_assoc,header,Header.z,z]

def step (x : Input) :=
  highOnly fullStep x+highOnly MachinePhasePortResources.charge x+
    (32*PhaseBudget.batch (z x)+120)+highOnly panelExtra x+MachinePhaseAccounting.commitCharge x+(40+32)

theorem stepBound : Poly step :=
  (((((onHigh fullStepBound).addition (onHigh MachinePhasePortResources.portBound)).addition
    (((Bounded.numeral 32).multiplication batchPoly).addition (Bounded.numeral 120))).addition
    (onHigh panelExtraBound)).addition MachinePhaseAccounting.commitBound).addition (Bounded.numeral (40+32))

def phases (x : Input) := 32+((step x+40)*(last x+1)+8)

theorem phasesBound : Poly phases :=
  (Bounded.numeral 32).addition ((((stepBound.addition (Bounded.numeral 40)).multiplication
    (lastCost.1.addition (Bounded.numeral 1))).addition (Bounded.numeral 8)))

def high (x : Input) := highPrelude x+32+phases x+MachineHighReadoutResources.charge x

theorem highBound : Poly high := (((preludeBound.addition (Bounded.numeral 32)).addition phasesBound).addition MachineHighReadoutResources.chargeBound)

theorem outerAndTape (A dispatch : ℕ) :
    ∃ B e : ℕ,1≤B ∧ 1≤e ∧ ∀ x : Input,
      max (FullInitialization.budget A x.k x.d x.s x.R x.hk x.ks x.hr)
        (MachineInitializerResources.cost A (fun y=>dispatch+MachineInitializerResources.low y+high y) x)
        ≤B*(size x)^e :=
  MachineInitializerResources.totalAndTape A (((Bounded.numeral _).addition MachineInitializerResources.lowBound).addition highBound)

end SeparatedGMM.MachineHighControllerResources
