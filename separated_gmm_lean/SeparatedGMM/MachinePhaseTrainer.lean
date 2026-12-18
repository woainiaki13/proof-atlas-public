import SeparatedGMM.MachinePhaseTrainerInit

/-! Execute the complete pre-graph phase from unlabelled rotated observations,
the Gaussian tape and the packed history. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseTrainer
open Machine MachineCompiler MachineSigns MachinePhaseLayout MachineGroupGraph MachineGroupRecords
open MachineAffinePower (inVec)

private theorem maskKeeps {j : ℕ} (h : held j) : MachineSavedMaskBank.fixed j := by
  unfold held MachineBandEnvironment.held at h
  unfold MachineSavedMaskBank.fixed MachineSavedMaskRows.fixed MachineSavedMaskRotate.fixed MachineSavedMaskRecord.kept
  omega

theorem execute {d obs k p} (xs : List Bool) (tape : Tape d obs) (x : Context k p) (v : Valid x.sizes)
    (s : State) (Q : MachineHaarCache.Layout p) (h : Start x s Q) :
    ∃ t f, Executes xs tape code s t f ∧ f≤cost x v h.depthPos ∧ Registers (x.graph v) t ∧
      Bank (x.graph v) x.fresh t ∧ Frame x s t := by
  obtain ⟨a,fa,ea,ba,portsA,par,fr⟩ := initExec xs tape x v s Q h
  obtain ⟨past,old,sc,ce,cc,ci,it⟩ := geom x v
  let L := MachineSavedMaskLayout.fromPlan x.sizes v Q h.qrLo h.zeroLo h.qrEnd h.zeroEnd
  have sameA (j : ℕ) (lo : 30 ≤ j) (hi : j < x.plan.scalar) := fr.mem j lo (by omega)
  have header (i : Fin 17) (ok : i.val≠3) (hh : held (Ports.input i)) :=
    (fr.ints _ hh).trans (h.inputs i ok)
  have pA : a.ints 1024=p := header 1 (by decide) (by decide)
  have nA : a.ints 1030=x.design.n := header 4 (by decide) (by decide)
  have hA : a.ints 1068=x.saved.length := header 12 (by decide) (by decide)
  have srcA : a.ints 1069=x.past := header 13 (by decide) (by decide)
  have addr (j : ℕ) (p_ : held j) := fr.ints _ p_
  have hPort : MachineHaarCache.Ports Q a := ⟨(addr _ (by decide)).trans h.haar.dim,
    (addr _ (by decide)).trans h.haar.seed,(addr _ (by decide)).trans h.haar.rotation,
    (addr _ (by decide)).trans h.haar.origin⟩
  have qr : MachineHaarCache.QR a Q (fun i=>x.gauss i) := by
    intro i j
    have idx := MachineTapeLayout.indexBound i j
    exact (sameA _ (by have := h.qrLo; omega) (by have := h.qrEnd; omega)).trans (h.qr i j)
  have zero : inVec a Q.origin (0 : Point p) := fun i=>(sameA _ (by have := h.zeroLo; omega)
    (by have := h.zeroEnd; have := i.isLt; omega)).trans (h.zero i)
  have saved : stores a.reals x.past (words x.saved) := by
    intro j hj
    have bound := hj
    rw [wordsLength] at bound
    exact (sameA _ (by omega) (by omega)).trans (h.stored _ hj)
  have readA (i : ℕ) (hh : held i) (lo : 30 ≤ s.ints i) (hi : s.ints i < x.past) : realReg a i=realReg s i := by
    unfold realReg; rw [addr _ hh]
    exact sameA _ lo (by omega)
  have gr := graphPorts x.model x.sizes v x.sizesEq portsA
  have mp : MachineSavedMaskBank.Ports L a x.design.n x.design.r :=
    ⟨maskPorts portsA,hPort,pA,nA,gr.r,gr.m,hA,srcA,(phaseSources portsA).2.2,gr.centers,gr.radii⟩
  obtain ⟨b,fb,eb,bb,vals,bm,bi,bs⟩ := MachineSavedMaskBank.execute xs tape a Q (fun i=>x.gauss i)
    x.saved x.design.C.dim L mp x.band x.design.C.e (by rw [addr 1070 (by decide)]; exact h.bandLo)
    (by rw [addr 1081 (by decide)]; exact h.epsLo) ((readA _ (by decide) h.bandLo h.bandHi).trans h.band)
    ((readA _ (by decide) h.epsLo h.epsHi).trans h.eps) saved qr zero
  have portsB : Ports.Bound x.sizes b := by
    intro q hq
    have ok : MachineSavedMaskBank.fixed q.1 :=
      of_decide_eq_true (forPorts (fun j=>decide (MachineSavedMaskBank.fixed j)) (by decide) hq)
    exact (bi _ ok).trans (portsA _ hq)
  have pre (j : ℕ) (lo : 30 ≤ j) (hi : j < x.plan.scalar) : b.reals j=s.reals j :=
    (bm j lo (Or.inl hi)).trans (sameA j lo hi)
  have late (j : ℕ) (lo : x.plan.clip ≤ j) : b.reals j=a.reals j :=
    bm j (by omega) (Or.inr (by change x.plan.centers+x.saved.length*x.design.m≤j; omega))
  have sameI (j : ℕ) (hh : held j) : b.ints j=s.ints j := (bi _ (maskKeeps hh)).trans (addr j hh)
  have cache := h.cache.carry v (fun j lo hi=>pre j lo (by omega))
  rw [←h.rotation] at vals
  have mask : Mask x b := ⟨vals.centers,vals.radii,vals.pair,vals.norm,vals.gain⟩
  have pars : Parameters x b := ⟨(late _ le_rfl).trans par.clip,(late _ (by omega : x.plan.clip≤x.plan.reciprocal)).trans par.inverse,
    (late _ (by omega : x.plan.clip≤x.plan.theta)).trans par.threshold⟩
  have baseptr := sameI 1083 (by decide)
  have bval : realReg b 1083=x.model.base := by
    unfold realReg; rw [baseptr]
    exact (pre _ h.baseLo (by have := h.baseHi; omega)).trans h.base
  obtain ⟨t,ft,et,bt,regs,bank,grid⟩ := gridExec xs tape x v h.depthPos h.clipNonneg b portsB
    ((bi _ (by decide)).trans nA) cache mask pars (baseptr ▸ h.baseLo)
    (by rw [baseptr]; have := h.baseHi; omega) bval
  have group := groupPorts portsB
  refine ⟨t,_,ea.seq (eb.seq et),?_,regs,bank,⟨⟨grid.samples.trans (bs.samples.trans fr.samples),
    grid.coins.trans (bs.coins.trans fr.coins),grid.output.trans (bs.output.trans fr.output),
    grid.inputPos.trans (bs.inputPos.trans fr.inputPos)⟩,?_,?_,?_⟩⟩
  · unfold cost; omega
  · intro i hh
    refine (grid.ints _ ?_).trans (sameI i hh)
    unfold MachineGridTraining.preserved
    unfold held MachineBandEnvironment.held at hh
    omega
  · intro i lo hi
    exact (grid.prefix_ _ lo (by omega)).trans (pre i lo hi)
  · exact ⟨(grid.ints _ (by decide)).trans group.1,(grid.ints _ (by decide)).trans group.2.1,
      (grid.ints _ (by decide)).trans group.2.2.1,(grid.ints _ (by decide)).trans group.2.2.2⟩

end SeparatedGMM.MachinePhaseTrainer
