import SeparatedGMM.MachinePhaseLayoutResources
import SeparatedGMM.MachineAffineHighResources
import SeparatedGMM.MachineHighPhaseResources

/-! The actual five-parameter polynomial for phase allocation, uniform in
the current phase and the number of retained earlier estimates. -/
namespace SeparatedGMM.MachinePhaseLayout
open MachineJointResources
namespace Public
open MachineHighPhaseResources
noncomputable def numeric (x : Header) :=
  x.k+x.p+x.plan.N+x.plan.n+x.plan.T+x.plan.J+x.plan.L+x.K+x.schedule.sweeps+recordCap x+1

theorem numericBound : Credit numeric :=
  by
    unfold numeric
    repeat' first
    | (with_reducible assumption)
    | (with_reducible exact kBound)
    | (with_reducible exact pBound)
    | (with_reducible exact NBound)
    | (with_reducible exact nBound)
    | (with_reducible exact TBound)
    | (with_reducible exact JBound)
    | (with_reducible exact LBound)
    | (with_reducible exact widthBound)
    | (with_reducible exact sweepBound)
    | (with_reducible exact savedBound)
    | (with_reducible exact Bounded.numeral 1)
    | (with_reducible apply Bounded.addition)

structure Matches (a : Sizes ℕ) (x : Header) : Prop where
  k : a.k=x.k
  p : a.p=x.p
  r : a.r≤x.p
  m : a.m≤x.p
  n : a.levels=x.plan.n
  N : a.N=x.plan.N
  T : a.T=x.plan.T
  J : a.J=x.plan.J
  phases : a.last+1=x.plan.L
  width : a.M+1=x.K
  sweeps : a.sweeps=x.schedule.sweeps

private theorem operands (x : Header) (a : Sizes ℕ) (v : Valid a) (u : Matches a x) (i : Fin 17) :
    Ports.values a i≤numeric x+a.past := by
  obtain ⟨k,p,r,m,n,N,T,J,L,M,sw⟩ := u
  have hist := v.history
  rw [L,T] at hist
  have ph := v.phase
  have raw := v.rawEnd
  have rot := v.rotEnd
  have noise := v.normalEnd
  fin_cases i
  · change a.k ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.p ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.r ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.m ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.levels ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.N ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.T ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.J ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.last ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.M ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.sweeps ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.phase ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.H ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.past ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.rot ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.raw ≤ numeric x+a.past
    unfold numeric recordCap; omega
  · change a.normal ≤ numeric x+a.past
    unfold numeric recordCap; omega

open MachineOuterResources MachineAffineHighResources
def header (x : Input) (hi : ProjectedCoarse.high (p x) x.s x.R) : Header :=
  ⟨x.d,x.k,x.s,x.R,p x,x.hk,Nat.min_le_right ..,x.ks,x.hr,hi⟩

/-- The cache reserves sixteen public real cells immediately before the permanent
record array. The numerical cost and all temporary addresses are bounded jointly. -/
theorem allHistories : ∃ C c : ℕ,∀ (x : Input) (hi : ProjectedCoarse.high (p x) x.s x.R)
    (a : Sizes ℕ),Valid a → Matches a (header x hi) →
    a.past≤MachineAffineHighRotation.endAt (rawBase x) (stageCount x) (p x)+16 →
    Ports.headerCost.eval (Ports.values a)+(layout a).end_≤C*(MachineOuterResources.size x)^c := by
  obtain ⟨B,e,nb⟩ := numericBound
  obtain ⟨A,i,res⟩ := resourceBound
  let base := MachineOuterResources.gauge
  have all := (((Bounded.base base).scaledPower B e).addition (endBound.addition (Bounded.numeral 16))).scaledPower A i
  obtain ⟨C,c,bound⟩ := all
  refine ⟨C,c,fun x high a valid cfg past => ?_⟩
  let y := header x high
  have h := nb y
  have public_ : y.k+y.d+y.s+y.R+1≤base.size x := by
    change x.k+x.d+x.s+x.R+1≤MachineOuterResources.size x
    have := x.ht; unfold MachineOuterResources.size; omega
  have nB := h.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left public_ e))
  apply (res _ a (by omega : 1≤B*(base.size x)^e+(MachineAffineHighRotation.endAt (rawBase x) (stageCount x) (p x)+16)) _).trans (bound x)
  intro j; exact (operands y a valid cfg j).trans (Nat.add_le_add nB past)
end Public
end SeparatedGMM.MachinePhaseLayout
