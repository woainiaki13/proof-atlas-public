import SeparatedGMM.MachineConcretePhaseSource
import SeparatedGMM.MachinePhaseLayoutPorts

/-! Restore the numerical schedule and compute the guarded training scale from
the current band's observable value, preserving the actual history. -/
noncomputable section
namespace SeparatedGMM.MachineConcretePhase
open Machine MachineCompiler MachineOuterResources MachineBandEnvironment MachineObservedPhases
open MachinePhaseTrainer PhaseRecovery MachineGroupRecords

abbrev first (u : Input) (X : ℕ → Point (p u)) :=
  GlobalBands.first u.k (p u) u.R (by have := u.hk;omega) (fun i=>X i.val)

theorem carryAt {p b j : ℕ} {f e : ℝ} {F : List (Estimate (Vec p))} {s t : State}
    (a : At (addresses b) f e j F s)
    (ir : ∀ i : ℕ, 1066 ≤ i → i ≤ 1071 → t.ints i=s.ints i)
    (rc : t.reals b=s.reals b) (rr : t.reals (b+1)=s.reals (b+1))
    (rs : ∀ i,i<(words F).length → t.reals (b+16+i)=s.reals (b+16+i)) :
    At (addresses b) f e j F t :=
  ⟨⟨(ir 1069 (by decide) (by decide)).trans a.ports.1,(ir 1070 (by decide) (by decide)).trans a.ports.2.1,
    (ir 1071 (by decide) (by decide)).trans a.ports.2.2⟩,(ir 1066 (by decide) (by decide)).trans a.phase,
    (ir 1068 (by decide) (by decide)).trans a.count,rc.trans a.current,rr.trans a.multiplier,fun i h=>(rs i h).trans (a.saved i h)⟩

def prep := Stmt.seq MachineBandEnvironment.reload MachinePhaseScales.code

variable {u : Input} {hi : ProjectedCoarse.high (p u) u.s u.R} {b : ℕ} {X : ℕ → Point (p u)} {g : ℕ → ℝ}
  {ref s : State}

theorem prepare {d n} (xs : List Bool) (tape : Tape d n) (src : Source u hi b X g ref)
    (j : Fin (Plan u hi).L) (F : List (Estimate (Vec (p u)))) (mem : Memory b ref s)
    (old : At (addresses b) (first u X) (PhaseBudget.relative (p u) (z u)) j F s) :
    let x := context u hi b X g ref j F
    ∃ t c, Executes xs tape prep s t c ∧ c≤72 ∧
      At (addresses b) (first u X) (PhaseBudget.relative (p u) (z u)) j F t ∧ Memory b ref t ∧
      t.reals 20=x.design.C.c.clip ∧ t.reals 21=x.design.C.c.threshold ∧
      t.reals (b+13)=x.model.base ∧ t.ints 1067=s.ints 1067 ∧ MachineBasin.Stable s t := by
  intro x
  have lo := src.lo
  obtain ⟨a,ea,data_,ai,ar,as_⟩ := restore xs tape s ref x.positive (fun i=>X i.val) (by omega)
    src.header src.pub mem
  have ma : Memory b ref a :=
    ⟨fun i ih=>(ai i (by unfold held at ih;omega) (by unfold held at ih;omega)).trans (mem.ints i ih),
      fun i l h ne=>(ar i (by omega) (by omega)).trans (mem.cells i l h ne)⟩
  have aa := carryAt old (fun i l h=>ai _ (by omega) (by omega)) (ar _ (by omega) (by omega))
    (ar _ (by omega) (by omega)) (fun i _=>ar _ (by omega) (by omega))
  obtain ⟨layout,_,val⟩ := bundle src.header ma (by omega)
  have bandEq : a.reals b=x.band := aa.current.trans (MachinePhaseModel.observedBand u.hk u.ks u.hr hi X g j).symm
  obtain ⟨t,c,ex,cap,sc,_,_,ti,tr,io⟩ := MachinePhaseScales.execute xs tape a b _ x.band
    x.design.C.initialMultiplier x.design.C.noiseMultiplier layout bandEq val.initial val.noise val.zero
  exact ⟨t,_,ea.seq ex,by omega,carryAt aa (fun i _ _=>congrFun ti i) (tr _ (by omega))
    (tr _ (by omega)) (fun i _=>tr _ (by omega)),⟨fun i h=>(congrFun ti i).trans (ma.ints _ h),
    fun i l h ne=>(tr _ (by omega)).trans (ma.cells _ l h ne)⟩,(tr _ (by omega)).trans data_.clip,
    (tr _ (by omega)).trans data_.threshold,sc,(congrFun ti _).trans (ai _ (by decide) (by decide)),as_.trans io⟩

theorem Source.inputs (src : Source u hi b X g ref) (j : Fin (Plan u hi).L) (F : List (Estimate (Vec (p u))))
    (mem : Memory b ref s) (a : At (addresses b) (first u X) (PhaseBudget.relative (p u) (z u)) j F s) :
    let x := context u hi b X g ref j F
    ∀ i : Fin 17, i.val≠3 → s.ints (MachinePhaseLayout.Ports.input i)=MachinePhaseLayout.Ports.values x.sizes i := by
  intro x i ne
  fin_cases i
  · exact (mem.ints _ (by decide)).trans src.pub.k_
  · exact (mem.ints _ (by decide)).trans src.pub.p_
  · exact (mem.ints _ (by decide)).trans src.pub.radius
  · exact (ne rfl).elim
  · exact (mem.ints _ (by decide)).trans src.pub.levels
  · exact (mem.ints _ (by decide)).trans src.pub.rows
  · exact (mem.ints _ (by decide)).trans src.pub.panel
  · exact (mem.ints _ (by decide)).trans src.grid
  · exact (mem.ints _ (by decide)).trans src.last
  · exact (mem.ints _ (by decide)).trans src.header.width
  · exact (mem.ints _ (by decide)).trans src.header.sweeps
  · exact a.phase
  · exact a.count
  · exact a.ports.1
  · exact mem.ints 1246 (by decide)
  · exact mem.ints 1244 (by decide)
  · exact mem.ints 1241 (by decide)

theorem Source.basis (src : Source u hi b X g ref) (mem : Memory b ref s) :
    MachineHaarCache.Ports src.haar s ∧ MachineHaarCache.QR s src.haar (fun i=>g i.val) ∧
      MachineAffinePower.inVec s src.haar.origin (0 : Point (p u)) := by
  refine ⟨⟨(mem.ints 1240 (by decide)).trans src.haarPorts.dim,(mem.ints 1241 (by decide)).trans src.haarPorts.seed,
    (mem.ints 1242 (by decide)).trans src.haarPorts.rotation,(mem.ints 1243 (by decide)).trans src.haarPorts.origin⟩,?_,?_⟩
  · intro i j
    have e := src.qrEnd;have l := src.qrLo; have ij := MachineTapeLayout.indexBound i j
    exact (mem.cells _ (by omega) (by omega) (by omega)).trans (src.qr i j)
  · intro i
    have e := src.zeroEnd;have l := src.zeroLo; have il := i.isLt
    exact (mem.cells _ (by omega) (by omega) (by omega)).trans (src.zero i)

end SeparatedGMM.MachineConcretePhase
