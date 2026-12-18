import SeparatedGMM.MachineEMLearner
import SeparatedGMM.MachineOuterInitializer
import SeparatedGMM.MachineOuterResources

/-! One fixed coarse register routine completes the program. The source, pilot,
physical padding, validated EM, input parsing and halt carry their own bounds. -/
noncomputable section
namespace SeparatedGMM.MachineEMOuter
open Machine MachineCompiler MachineOuterResources MachineJointResources MachineStagedInput

/-- The pair of dimensional branches operates on the original loaded real bank. -/
def Coarse (A : ℕ) (cmd : Stmt) (K e : ℕ) : Prop :=
  ∀ {k d S R t : ℕ} (hk : 3≤k) (hd : 1≤d) (ks : k≤S) (hr : 1≤R) (ht : 3≤t)
    (tape : Tape d (FullInitialization.budget A k d S R hk ks hr)),
    MachineOuterInitializer.Coarse hk ks hr (unaryInput k d S R t) tape cmd (K*(d+k+S+R+t)^e)

private def past (A : ℕ) (x : Input) := FullInitialization.budget A x.k x.d x.s x.R x.hk x.ks x.hr
private def bitPart (A : ℕ) (x : Input) := B A x.k x.R (prefixScalars x)
private def rawPart (x : Input) := O x.k (prefixScalars x)+prefixRaw x+BasinInitialization.pilotSize x.k x.s (p x)

private theorem partBound (A : ℕ) : Poly (bitPart A) ∧ Poly rawPart := by
  have split (x : Input) : past A x=(prefixRaw x+BasinInitialization.pilotSize x.k x.s (p x))+
      (O x.k (prefixScalars x)+bitPart A x) := rfl
  have all : Poly (past A) := tape A
  exact ⟨all.of_le (fun x => by rw [split]; omega),all.of_le (fun x => by rw [split]; unfold rawPart; omega)⟩

private theorem pilotBound : Poly (fun x => MachineOuterInitializer.pilotCost x.d x.k x.s) := by
  obtain ⟨B,e,bound⟩ := MachineBasinPilot.polynomial
  have sz := (((dims.2.1.addition dims.1).addition dims.2.2.2.2.2).addition dims.2.2.1).addition (Bounded.numeral 1)
  exact (sz.scaledPower B e).of_le (fun x => bound ![x.k,x.d,p x,x.s,0,0,0,0])

theorem totalBound (A K e : ℕ) : Poly (fun x => MachineOuterInitializer.total A x.k x.d x.s x.R x.t
    (K*(size x)^e) x.hk x.ks x.hr) := by
  have ⟨bits,rest⟩ := partBound A
  let W := dims.2.1.multiplication (dims.1.addition (Bounded.numeral 2))
  let pad := (Bounded.numeral 24).addition ((((Bounded.numeral 32).multiplication W).addition (Bounded.numeral 16)).addition
    (((((Bounded.numeral 32).addition ((Bounded.numeral 4).multiplication dims.1)).multiplication bits).addition
       (Bounded.numeral 8)).addition (((Bounded.numeral 32).multiplication rest).addition (Bounded.numeral 8))))
  exact (source A).addition (((Bounded.base gauge).scaledPower K e).addition (pilotBound.addition pad))

attribute [local irreducible] MachineStreamOrder.firstRead MachineOuterInitializer.total
theorem prefix_ {A K e : ℕ} {cmd : Stmt} (ha : 1≤A) (coarse : Coarse A cmd K e) :
    ∃ C b,MachineEMLearner.Prefix A (MachineOuterInitializer.program A cmd) C b := by
  obtain ⟨C,b,h⟩ := totalBound A K e
  refine ⟨C,b,?_⟩
  intro k d S R t hk hd ks hr ht tape s start
  obtain ⟨v,c,ex,bc,low,rows,_,out,len,lo,fit⟩ := MachineOuterInitializer.execute A hk hd ks hr ha
    (unaryInput k d S R t) tape s (start.regs 0) (start.regs 1) (start.regs 2) (start.regs 3)
    start.samples start.coins cmd _ (coarse hk hd ks hr ht tape)
  have tEq : s.ints 4=t := start.regs 4
  rw [tEq] at bc
  let x : Input := ⟨d,k,S,R,t,hk,ks,hr,ht⟩
  exact ⟨v,c,ex,bc.trans (h x),fun i => (low i i.isLt).trans (start.regs i),rows,out.trans start.output,len,lo,fit⟩

theorem uniform_of_coarse (branches : ∀ A : ℕ,1≤A → ∃ cmd K e,Coarse A cmd K e) : UniformRecovery := by
  apply MachineEMLearner.uniform_of_prefix
  intro A ha
  obtain ⟨cmd,K,e,h⟩ := branches A ha
  obtain ⟨C,b,h'⟩ := prefix_ ha h
  exact ⟨_,C,b,h'⟩

end SeparatedGMM.MachineEMOuter
