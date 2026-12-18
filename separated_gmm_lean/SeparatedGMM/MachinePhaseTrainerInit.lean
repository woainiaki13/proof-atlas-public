import SeparatedGMM.MachinePhaseTrainerInterface

/-! Compute and bind every arena address, then preserve the two public numerical
constants in the permanent phase slots. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseTrainer
open Machine MachineCompiler MachinePhaseLayout
structure InitFrame {k p} (x : Context k p) (s t : State) : Prop extends MachineAffineTranspose.Streams s t where
  ints : ∀ i, held i → t.ints i=s.ints i
  mem : ∀ i : ℕ, 30 ≤ i → i < x.plan.clip → t.reals i=s.reals i

theorem geom {k p} (x : Context k p) (v : Valid x.sizes) :
    30≤x.past ∧ x.past+x.saved.length*(p+1)≤x.plan.scalar ∧
    x.plan.scalar≤x.plan.cutoffs ∧ x.plan.centers+x.saved.length*x.design.m≤x.plan.cutoffs ∧
    x.plan.cutoffs≤x.plan.clip ∧ x.plan.clip+1=x.plan.reciprocal ∧ x.plan.reciprocal+1=x.plan.theta := by
  have b : MaskBounds x.sizes x.plan := maskBounds _ v
  have e := b.transposed
  have u := b.unpack
  have r := b.radii
  have c := b.centers
  have t := b.thresholds
  have o := b.old
  have i := b.inverse
  have h := b.constants
  exact ⟨v.past,o,by omega,le_trans e (by omega),by omega,rfl,rfl⟩

private theorem headerHeld (j : ℕ) (h : held j) : j<2100 ∧ j∉Ports.names := by
  refine ⟨by unfold held MachineBandEnvironment.held at h; omega,fun hj=>?_⟩
  have check : Ports.names.all (fun i=>decide (¬held i)) := by decide
  exact (of_decide_eq_true (List.all_eq_true.mp check j hj)) h

theorem initExec {d obs k p} (xs : List Bool) (tape : Tape d obs) (x : Context k p) (v : Valid x.sizes) (s : State)
    (Q : MachineHaarCache.Layout p) (h : Start x s Q) :
    ∃ t f, Executes xs tape (.seq Ports.program MachineTrainingSpill.code) s t f ∧
      f≤Ports.headerCost.eval (Ports.values x.sizes)+(32*x.design.N+120) ∧
      Ports.Bound x.sizes t ∧ Parameters x t ∧ InitFrame x s t := by
  obtain ⟨u,eu,pu,ui,ud⟩ := Ports.setupExec xs tape x.sizes s h.dimension h.inputs
  have hu (j : ℕ) (held_ : held j) := ui j (headerHeld j held_).1 (headerHeld j held_).2
  obtain ⟨lo,old,sc,_,cc,ci,it⟩ := geom x v
  have xN : s.ints 1041=x.design.N := h.inputs 5 (by decide)
  have port (i : Fin 64) := pu _ ((Ports.wiring x.sizes).get_mem i)
  let A := stage x.sizes 0
  have hp : u.ints 1617=x.plan.clip := port 34
  have ip : u.ints 1618=x.plan.reciprocal := port 35
  have tp : u.ints 1622=x.plan.theta := port 39
  have big : 30 ≤ x.plan.clip := by omega
  have hv := congrFun ud.1
  obtain ⟨t,f,ef,bf,ch,iv,th,fr⟩ := MachineTrainingSpill.execute xs tape u A x.design.C.c.clip x.design.C.c.threshold
    x.design.N ((hu _ (by decide)).trans xN) ((hv 20).trans h.clip) ((hv 21).trans h.threshold) hp ip tp
    big (by change 30≤x.plan.theta; omega) (by change x.plan.clip≠x.plan.reciprocal; omega)
    (by change x.plan.clip≠x.plan.theta; omega) (by change x.plan.reciprocal≠x.plan.theta; omega)
  have stable (j : ℕ) (safe : held j) : t.ints j=s.ints j := by
    refine Eq.trans ?_ (hu _ safe)
    by_cases low : j<7
    · exact MachineBasinRegisters.intsKeep ef (by decide : MachineBasinRegisters.safe (fun z=>decide (z<7)) MachineTrainingSpill.code)
        (j:=j) (decide_eq_true low)
    · exact fr.ints _ (by unfold held MachineBandEnvironment.held at safe; omega)
  refine ⟨t,_,eu.seq ef,Nat.add_le_add_left bf _,?_,⟨ch,iv,th⟩,
    ⟨⟨fr.samples.trans ud.2.2.1,fr.coins.trans ud.2.2.2.1,fr.output.trans ud.2.2.2.2,fr.inputPos.trans ud.2.1⟩,stable,?_⟩⟩
  · intro a ha
    have hi : 55<a.1 := of_decide_eq_true (forPorts (fun j=>decide (55<j)) (by decide) ha)
    exact (fr.ints _ hi).trans (pu _ ha)
  · intro i lower upper
    exact (fr.real i (by omega) (by change i≠x.plan.clip; omega) (by change i≠x.plan.reciprocal; omega)
      (by change i≠x.plan.theta; omega)).trans (hv i)

end SeparatedGMM.MachinePhaseTrainer
