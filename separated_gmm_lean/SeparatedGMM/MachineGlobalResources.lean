import SeparatedGMM.MachineOuterResources
import SeparatedGMM.MachineAffineLowBranch
import SeparatedGMM.MachineBasinPilot
import SeparatedGMM.MachineGroupMerge
import SeparatedGMM.MachinePostPilot
import SeparatedGMM.MachineEMFitted

/-! Cost closure against the dimensions and counts actually passed between
the prefix programs. Unknown memory addresses are discarded only where the
corresponding machine theorem proves an address-independent bound. -/
noncomputable section
namespace SeparatedGMM.MachineGlobalResources
open MachineOuterResources MachineJointResources MachineSchedule

def args (x : Input) : Fin 5 → ℕ := ![x.d,x.k,x.s,x.R,x.t]
theorem inputBounds (i : Fin 5) : Poly (fun x=>args x i) := by
  fin_cases i;exacts [dims.1,dims.2.1,dims.2.2.1,dims.2.2.2.1,dims.2.2.2.2.1]

theorem plane (A : ℕ) : Poly (fun x=>MachineAffineReference.fuel A (args x)) := by
  obtain ⟨B,e,h⟩:=MachineAffineReference.fuelPolynomial A
  refine ⟨B,e,fun x=>h (size x) (args x) (gauge.pos x) ?_⟩
  intro i;fin_cases i <;> simp [args,size] <;> omega

theorem lowBranch : Poly (fun x=>MachineAffineLowBranch.fuel (args x)) := by
  have panel := Bounded.expression (g:=gauge) MachineAffineLowPanel.panelFuel args inputBounds
  have ann := Bounded.expression (g:=gauge) MachineAffineLowCost.tail args inputBounds
  let C (c : ℕ) := Bounded.numeral (g:=gauge) c
  have hand : Poly (fun x=>MachineAffineLowPilot.handoffCost x.d x.k) :=
    (C 40).addition (((((C 40).addition ((C 32).multiplication dims.1)).multiplication dims.2.1).addition (C 24)).addition
      (((C 32).multiplication (dims.2.1.multiplication dims.1)).addition (C 16)))
  exact (panel.addition ann).addition hand

/-- Any layout of preceding centers and any free heap are covered. -/
theorem pilot : ∃ B e : ℕ,∀ x : Input,∀ a : Fin 8 → ℕ,
    a 0=x.k → a 1=x.d → a 2=p x → a 3=x.s →
      MachineBasinPilot.bound a≤B*(size x)^e := by
  obtain ⟨C,r,b⟩:=MachineBasinPilot.polynomial
  obtain ⟨B,e,be⟩:=((((dims.2.1.addition dims.1).addition dims.2.2.2.2.2).addition
    dims.2.2.1).addition (Bounded.numeral 1)).scaledPower C r
  refine ⟨B,e,fun x a h0 h1 h2 h3=>(b a).trans ?_⟩
  rw [h0,h1,h2,h3];exact be x

def observationPadding (x : Input) := prefixRaw x+MachineStagedInput.O x.k (prefixScalars x)+BasinInitialization.pilotSize x.k x.s (p x)
def bitPadding (A : ℕ) (x : Input) := MachineStagedInput.B A x.k x.R (prefixScalars x)

theorem padding (A : ℕ) : Poly (bitPadding A) ∧ Poly observationPadding := by
  let C (c : ℕ) := Bounded.numeral (g:=gauge) c
  have q := prefixCounts.2
  have den : Poly (fun x=>GaussianTape.epsDen (prefixScalars x)) := (C 1600).multiplication (q.addition (C 1))
  have rej : Poly (fun x=>GaussianTape.rejectCount x.k (prefixScalars x)) :=
    ((C 17).multiplication dims.2.1).multiplication den
  have cdf : Poly (fun x=>GaussianTape.cdfBase x.k x.R (prefixScalars x)) :=
    ((((C 54400000000).multiplication (dims.2.1.power 2)).multiplication (dims.2.2.2.1.power 2)).multiplication (den.power 3))
  have rt : Poly (fun x=>GaussianTape.rootCount A x.k x.R (prefixScalars x)) := (C A).multiplication (cdf.power 4)
  have num : Poly (fun x=>MachineStagedInput.O x.k (prefixScalars x)) :=
    (((C 34000).multiplication dims.2.1).addition ((C 34000).multiplication dims.2.1)).addition (q.multiplication (rej.addition rej))
  exact ⟨q.multiplication (rt.power 2),(prefixCounts.1.addition num).addition pilotPoly⟩

theorem postPilot (A : ℕ) : Poly (fun x=>MachinePostPilot.cost x.d (bitPadding A x) (observationPadding x) (x.k*(x.d+2))) := by
  let C (c : ℕ) := Bounded.numeral (g:=gauge) c
  exact (C 24).addition (((((C 32).multiplication (dims.2.1.multiplication (dims.1.addition (C 2)))).addition (C 16))).addition
    (((((C 32).addition ((C 4).multiplication dims.1)).multiplication (padding A).1).addition (C 8)).addition
     (((C 32).multiplication (padding A).2).addition (C 8))))

theorem em : Poly (fun x=>MachineEMFitted.cost.eval (args x)) :=
  Bounded.expression _ _ inputBounds

/-- If the phase resource theorem bounds the number of saved records, then
the actual merge implementation is polynomial uniformly over both input pointers,
the threshold location and the address of its output. -/
theorem merge {m : Input → ℕ} (hm : Poly m) :
    ∃ B e : ℕ,∀ x : Input,∀ a : Fin 6 → ℕ,
      a 0=m x → a 1=p x → a 4=x.k → MachineGroupMerge.budget a ≤ B*(size x)^e := by
  obtain ⟨C,r,mc⟩:=MachineGroupMerge.polynomial
  obtain ⟨B,e,be⟩:=(((hm.addition dims.2.2.2.2.2).addition dims.2.1).addition
    (Bounded.numeral 1)).scaledPower C r
  refine ⟨B,e,fun x a h0 h1 h4=>(mc a).trans ?_⟩
  rw [h0,h1,h4];exact be x


def pilotCredit (x : Input) := MachineBasinPilot.bound ![x.k,x.d,p x,x.s,0,0,0,0]

theorem pilotLocationIndependent (a : Fin 8 → ℕ) :
    MachineBasinPilot.bound a=MachineBasinPilot.bound ![a 0,a 1,a 2,a 3,0,0,0,0] := rfl

theorem pilotCreditBound : Poly pilotCredit := by
  obtain ⟨B,e,h⟩ := pilot
  exact ⟨B,e,fun x=>h x _ rfl rfl rfl rfl⟩

/-- The whole numerical prefix apart from the high-branch contribution.
The constant includes fixed branch/dispatch instructions for both choices. -/
def common (A : ℕ) (x : Input) := 256+MachineOuterSource.cost A x.k x.d x.s x.R x.t x.hk x.ks x.hr+
  MachineAffineReference.fuel A (args x)+MachineAffineLowBranch.fuel (args x)+pilotCredit x+
  MachinePostPilot.cost x.d (bitPadding A x) (observationPadding x) (x.k*(x.d+2))

theorem commonBound (A : ℕ) : Poly (common A) :=
  ((((((Bounded.numeral 256).addition (source A)).addition (plane A)).addition lowBranch).addition pilotCreditBound).addition (postPilot A))

/-- One bound is shared by every sample history and every control-flow choice
after supplying a certified high-branch cost. -/
theorem prefixFuelBound (A : ℕ) (high : Input → ℕ) (h : Poly high) :
    ∃ B e : ℕ,1≤B ∧ 1≤e ∧ ∀ x : Input, common A x+high x ≤ B*(size x)^e := by
  obtain ⟨B,e,b⟩ := (commonBound A).addition h
  exact ⟨B+1,e+1,by omega,by omega,fun x=>(b x).trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (gauge.pos x) (by omega)))⟩

end SeparatedGMM.MachineGlobalResources
