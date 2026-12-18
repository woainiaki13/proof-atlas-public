import SeparatedGMM.MachinePhaseGraphOutput
import SeparatedGMM.MachinePhaseModelHistory
import SeparatedGMM.MachinePhaseTrainerData
import SeparatedGMM.MachinePhaseLayoutPhysical
import SeparatedGMM.MachineBandEnvironment

/-! The native graph, connected components and record commit on the concrete
phase layout. The original projected vectors and the learned graph bank
refer to the same unlabelled fresh test panel. -/
noncomputable section
namespace SeparatedGMM.MachineConcretePhaseGraph
open Machine MachineCompiler MachineInput MachineSigns MachineObservedPhases MachineBandEnvironment
  MachineGroupRecords MachinePhaseTrainer MachinePhaseLayout PhaseRecovery MachinePhysicalOffsets

theorem space (a : Sizes ℕ) (v : Valid a) (b : ℕ) (lo : 30 ≤ b) (past : a.past=b+16) :
    let z := layout a
    MachineGroupScanArena.Bounds a.T a.p z.unrotated z.transpose z.adj z.tail (b+7) (b+6) (b+8) ∧
      z.unrotated+a.T*a.p ≤ z.transpose ∧ b+8 < z.transpose ∧ a.past+a.H*(a.p+1) ≤ z.transpose := by
  intro z
  have row := (testEnd a v).2
  have mb := maskBounds a v
  have mh := mb.old
  have raw := v.rawLo
  have ht : (layout a).transpose+a.p*a.T ≤ (layout a).adj := by
    simp only [layout];rw [Nat.mul_comm a.p a.T];omega
  have sk : (layout a).adj+a.T*a.T ≤ (layout a).tail := by simp only [layout];omega
  have sc : (layout a).scalar ≤ (layout a).transpose := by simp only [layout];omega
  have first : 30 ≤ (layout a).unrotated := by simp only [layout];omega
  change a.past+a.H*(a.p+1) ≤ (layout a).scalar at mh
  dsimp only [z]
  refine ⟨⟨first,by omega,by omega,ht,by omega,sk,by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega⟩

structure Ports (x : Context k p) (b : ℕ) (s : State) : Prop where
  count : s.ints 1032=x.design.T
  dimension : s.ints 1024=p
  unrotated : s.ints 2103=x.plan.unrotated
  transpose : s.ints 2102=x.plan.transpose
  tail : s.ints 2104=x.plan.tail
  threshold : s.ints 1077=b+7
  radius : s.ints 1076=b+6
  zero : s.ints 1078=b+8

def cost (x : Context k p) (newSize : ℕ) := MachineGroupGraph.cap x.model x.design.T+
  MachineGroupReadPanel.cost x.design.T p x.plan.tail+MachinePhaseCommit.cost x.saved.length newSize p

theorem execute {d n k p} (xs : List Bool) (tape : Tape d n) (s : State) (x : Context k p)
    (v : Valid x.sizes) (b : ℕ) (lo : 30 ≤ b) (past : x.past=b+16) (pt : Ports x b s)
    (regs : MachineGroupGraph.Registers (x.graph v) s) (bank : MachineGroupGraph.Bank (x.graph v) x.fresh s)
    (f e : ℝ) (old : At (addresses b) f e x.phase x.saved s) (rad : ℝ) (rnz : rad≠0) (h : ℕ) (pos : 0 < x.design.T)
    (read : ∀ i : Fin x.design.T,MachinePairStats.reads s (x.plan.unrotated+i.val*p) (x.fresh i))
    (zero : s.reals (b+8)=0) (size : s.reals (b+7)=h) (radius : s.reals (b+6)=rad) :
    let P := MachinePhaseModel.panel x.design x.positive x.points x.gauss x.phase x.saved
    let G := entries P rad h
    ∃ t c,Executes xs tape MachinePhaseGraphOutput.code s t c ∧ c≤cost x G.length ∧
      At (addresses b) f e x.phase (x.saved++G) t ∧ Memory b s t ∧ t.ints 1067=s.ints 1067 ∧
      (∀ i,30 ≤ i → i<b+16 → t.reals i=s.reals i) ∧ MachineBasin.Stable s t := by
  intro P G
  obtain ⟨bounds_,apart,scal,room⟩ := space x.sizes v b lo past
  have geo : MachineGroupScanArena.Inputs s x.design.T p x.plan.unrotated x.plan.transpose (x.graph v).adjacency x.plan.tail (b+7) (b+6) (b+8) :=
    ⟨pt.count,pt.dimension,pt.unrotated,pt.transpose,pt.tail,regs.graph,pt.threshold,pt.radius,pt.zero⟩
  have room' : b+16+x.saved.length*(p+1) ≤ x.plan.transpose := by
    change x.past+x.saved.length*(p+1) ≤ x.plan.transpose at room; rwa [past] at room
  obtain ⟨t,c,ex,cb,end_,ti,tr,io⟩ := MachinePhaseGraphOutput.execute xs tape s x.model (x.graph v) x.fresh regs bank
    (addresses b) f e x.phase x.saved old bounds_ geo rad rnz h pos read zero size radius apart (by omega) (by omega) scal
    (by change 30 ≤ b+16; omega) room' lo (by change 30 ≤ b+1;omega) (by change b<b+16;omega) (by change b+1<b+16;omega)
  refine ⟨t,c,ex,cb,end_,⟨fun i hi=>ti i (by unfold MachinePhaseGraphOutput.keeps held at *;omega),
    fun i l hi _=>tr i l (by change i<b+16;omega)⟩,ti _ (by unfold MachinePhaseGraphOutput.keeps;decide),tr,io⟩

end SeparatedGMM.MachineConcretePhaseGraph
