import SeparatedGMM.MachineGridPhase
import SeparatedGMM.MachineScaleCost

/-! All-tape operation bound of the concrete grid controller, expressed in
phase dimensions and the allocator's public workspace addresses. -/
namespace SeparatedGMM.MachineGridPhase
open MachinePhaseLayout MachineGridTrainingFamily RecursiveTraining
def oneSize (a : Sizes ℕ) (c : Schedule) :=
  a.r+(c.width+1)+a.levels+a.N+c.width+c.sweeps+(layout a).matrix+(layout a).vectors+1+a.p+a.m+a.H+(layout a).minus

theorem singleBound : ∃ b e : ℕ,∀ (a : Sizes ℕ) (v : Valid a) (hn : 0<a.levels)
    (c : Schedule) (wc : c.width=a.M),MachineGridOneScale.cap (family a v hn c wc)≤128+b*(oneSize a c)^e := by
  obtain ⟨b,e,h⟩ := MachineScaleTraining.costPolynomial
  refine ⟨b,e,fun a v hn c wc=>MachineGridOneScale.capBound _ (fun i=>?_)⟩
  let F := family a v hn c wc
  let t : MachineScaleTraining.CostInput := ⟨a.p,a.r,a.m,a.H,a.N,a.levels,F.row i,F.stage i,c,F.banks i⟩
  exact h t

theorem phaseBound : ∃ b e : ℕ,∀ (a : Sizes ℕ) (v : Valid a) (hn : 0<a.levels)
    (c : Schedule) (wc : c.width=a.M),cost a v hn c wc≤MachineGridTraining.cost a.levels (a.J+1) (layout a).stride
      (128+b*(oneSize a c)^e) := by
  obtain ⟨b,e,h⟩ := singleBound
  refine ⟨b,e,fun a v hn c wc=>?_⟩
  unfold cost MachineGridTraining.cost MachineGridBankLoop.cost
  gcongr
  exact h a v hn c wc

end SeparatedGMM.MachineGridPhase
