import SeparatedGMM.MachinePhaseTrainerData
import SeparatedGMM.MachinePhaseModelCoordinates
import SeparatedGMM.MachineGridTrainingFamily
import SeparatedGMM.MachinePhaseLayoutBindings

/-! Instantiate the counted grid with the actual observation, Gaussian,
saved-mask and public-parameter banks of one phase. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseTrainer
open Machine MachineCompiler MachineSigns MachinePhaseLayout MachinePhysicalOffsets MachineGroupGraph MachineGridTraining
open MachineGridTrainingFamily MachineGridOneScale MachineTrainingRowsData MachineTrainingRowsPhysical
open MachineAffinePower (inVec)

theorem forPorts {a : Sizes ℕ} (P : ℕ→Bool) (test : Ports.names.all P) {q : ℕ × ℕ} (hq : q∈Ports.wiring a) : P q.1 := by
  have names : (Ports.wiring a).map Prod.fst=Ports.names := rfl
  exact (List.all_eq_true.mp test) q.1 (names ▸ List.mem_map_of_mem hq)

def family {k p} (x : Context k p) (v : Valid x.sizes) (hn : 0<x.design.n) :=
  MachineGridTrainingFamily.family x.sizes v hn x.design.C.c rfl

structure Parameters {k p} (x : Context k p) (s : State) : Prop where
  clip : s.reals x.plan.clip=x.design.C.c.clip
  inverse : s.reals x.plan.reciprocal=(x.design.N:ℝ)⁻¹
  threshold : s.reals x.plan.theta=x.design.C.c.threshold

theorem ready {k p s} {x : Context k p} (v : Valid x.sizes) (hn : 0<x.design.n)
    (ports : Ports.Bound x.sizes s) (depth : s.ints 1030=x.design.n) (cache : Cache x s) (mask : Mask x s)
    (pars : Parameters x s) (u : State) (frame : MachineGridBankInputs.Frame s u x.plan.cutoffs (x.design.J+1))
    (inv : ∀ i : Fin (x.design.J+1),u.reals (x.plan.inverse+i.val)=(PhysicalEdge.grid x.model.base i)⁻¹) :
    Ready (family x v hn) x.rotation x.model.mask x.model.base x.model.batch u := by
  have portsU : Ports.Bound x.sizes u := by
    intro q h
    have safe : MachineGridBankInputs.stableInt q.1 := of_decide_eq_true
      (forPorts (fun j=>decide (MachineGridBankInputs.stableInt j)) (by decide) h)
    exact (frame.regs _ safe).trans (ports _ h)
  have before : x.past≤x.plan.cutoffs := by
    have e := afterInput x.sizes; change x.past≤x.plan.scalar at e
    have b := maskBounds x.sizes v
    change MaskBounds x.sizes x.plan at b
    have := b.unpack; have := b.radii; have := b.radii; have := b.centers; have := b.transposed; have := b.thresholds; omega
  have small (i : ℕ) (lo : 30 ≤ i) (hi : i < x.plan.cutoffs) := frame.mem i lo (Or.inl hi)
  have uc : Cache x u := cache.carry v (fun i lo hi=>small i lo (by omega))
  have um := mask.carry v small
  have first : x.plan.inverse=x.plan.cutoffs+(x.design.J+1) := rfl
  have far : x.plan.clip=x.plan.inverse+(x.design.J+1) := rfl
  have ri : x.plan.reciprocal=x.plan.clip+1 := rfl
  have th : x.plan.theta=x.plan.reciprocal+1 := rfl
  have pl : 30≤x.past := v.past
  have high (i : ℕ) (lo : x.plan.clip ≤ i) : u.reals i=s.reals i := frame.mem i (by omega) (Or.inr (by omega))
  refine ⟨fun i=>rowPorts portsU v i ⟨0,hn⟩,fun i=>stagePorts portsU i,fun i=>?_,fun i=>?_,
    (frame.regs 1030 (by decide)).trans depth,?_,fun _=>(high _ (by omega : x.plan.clip≤x.plan.clip)).trans pars.clip,
    fun _=>(high _ (by omega : x.plan.clip≤x.plan.reciprocal)).trans pars.inverse,
    fun _=>(high _ (by omega : x.plan.clip≤x.plan.theta)).trans pars.threshold⟩
  · simpa [family,MachineGridTrainingFamily.family,baseRow,MachinePhaseLayout.rows] using (phaseSources portsU).1
  · simpa [family,MachineGridTrainingFamily.family,baseRow,MachinePhaseLayout.rows] using (phaseSources portsU).2.1
  · intro a i
    let L := ((family x v hn).banks a).atLevel i
    let A := x.design
    have xr : L.rotated=x.rot+trainPoint k A.n A.N A.T x.phase i 0 0*p := by
      change x.rot+(6800*k+x.phase.val*(A.n*(A.N*2)+A.T))*p+0*(A.N*(p+p))+i.val*(A.N*(p+p))=_
      unfold trainPoint; ring
    have ng : L.noise=x.normal+perturbation p A.r A.n A.N x.phase i 0 0 := by
      change x.normal+(p*p+x.phase.val*(A.n*(A.N*(A.r+A.r))))+0*(A.N*(A.r+A.r))+i.val*(A.N*(A.r+A.r))=_
      unfold perturbation; ring
    have M : MaskData u L x.model.mask x.model.base a := ⟨um.centers,um.radii,um.limit,um.gain,inv a⟩
    exact MachinePhaseModel.inputs A x.positive x.points x.gauss x.phase x.saved i a u L x.rot x.normal xr ng
      (fun j side=>uc.rotated ⟨_,MachineHaarPhysical.trainBound k x.phase i j side⟩) uc.normal M

def gridCode := MachineGridTraining.code MachineGridSavedScale.code

def gridCost {k p} (x : Context k p) (v : Valid x.sizes) (hn : 0<x.design.n) := MachineGridTraining.cost x.design.n
  (x.design.J+1) x.model.stride (MachineGridOneScale.cap (family x v hn))

theorem gridExec {d obs k p} (xs : List Bool) (tape : Tape d obs) (x : Context k p) (v : Valid x.sizes)
    (hn : 0<x.design.n) (hc : 0≤x.design.C.c.clip) (s : State) (ports : Ports.Bound x.sizes s)
    (depth : s.ints 1030=x.design.n) (cache : Cache x s) (mask : Mask x s) (pars : Parameters x s)
    (lo : 30≤s.ints 1083) (hi : s.ints 1083<x.plan.cutoffs) (b : realReg s 1083=x.model.base) :
    ∃ t f, Executes xs tape gridCode s t f ∧ f≤gridCost x v hn ∧ Registers (x.graph v) t ∧ Bank (x.graph v) x.fresh t ∧
      MachineGridTraining.Frame s t x.plan.cutoffs := by
  let F := family x v hn
  exact MachineGridTraining.execute xs tape s x.model (x.graph v) x.fresh (graphPorts x.model _ v x.sizesEq ports) (facts v mask cache)
    (grids x.model _ v x.sizesEq) lo hi b MachineGridSavedScale.code (MachineGridOneScale.cap F)
    (Ready F x.rotation x.model.mask x.model.base x.model.batch) (MachineGridOneScale.stable F) (ready v hn ports depth cache mask pars)
    (MachineGridOneScale.single xs tape F x.rotation x.design.C.dim x.model.mask x.model.base x.model.pos x.model.batch hc)

end SeparatedGMM.MachinePhaseTrainer
