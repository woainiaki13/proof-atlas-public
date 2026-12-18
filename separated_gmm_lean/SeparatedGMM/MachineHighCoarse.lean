import SeparatedGMM.MachineHighPrepared
import SeparatedGMM.MachineHighControllerResources
import SeparatedGMM.MachineAffineDimensionJoin

/-! Link the actual high-dimensional cache, phases and affine readout to the
coarse learner used by the original-space EM outer program. -/
noncomputable section
namespace SeparatedGMM.MachineHighCoarse
open Machine MachineCompiler MachineOuterResources MachineConcretePhase MachineHighPrepared PhaseRecovery
open MachineObservedPhases MachineBandEnvironment MachineBandPreparation MachineBasin

def code (phase : Stmt) := Stmt.seq MachineAffineHighCached.code (.seq MachineBandPreparation.code (MachineBandLoop.cmd phase))

def Phase (phase : Stmt) := ∀ {u : Input} (hi : ProjectedCoarse.high (p u) u.s u.R) {n : ℕ} (xs : List Bool)
    (ts : Tape u.d n) (b : ℕ) (x : ℕ → Point (p u)) (g : ℕ → ℝ) (r : State), Source u hi b x g r →
    Step xs ts (addresses b) (GlobalBands.first u.k (p u) u.R (by have :=u.hk;omega) (fun i=>x i.val))
      (PhaseBudget.relative (p u) (z u)) (Real.sqrt (p u)) (p u) (Plan u hi).L (reader u hi x g)
      (Memory b r) phase (MachineHighControllerResources.step u)

private theorem lengthEq (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) : last u+1=(Plan u hi).L := by
  rw [last,dif_pos hi]
  change (_+1)-1+1=_+1
  omega

private theorem prelude (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) :
    MachineHighControllerResources.highPrelude u=MachineAffineHighCached.charge u.k u.d u.s u.R 0 (B u hi).raw (B u hi).scalars (Stage u hi).raw+
        MachineBandPreparation.cost (p u) u.k u.R (z u) (Stage u hi).raw := by
  rw [MachineHighControllerResources.preludeEq u hi]
  have br : ProjectedCoarse.stage u.k (p u) u.s u.R u.hk u.ks u.hr=Stage u hi := dif_pos hi
  have rx : MachineHighPreludeResources.rawRows u=count u hi := by
    unfold MachineHighPreludeResources.rawRows
    rw [lengthEq u hi];rfl
  have inputCost := congrArg (fun f : ProjectedCoarse.Stage u.k (p u)=>
    let B := FullInitialization.prefixLayout u.k u.d u.s u.R f
    MachineAffineHighCached.charge u.k u.d u.s u.R 0 B.raw B.scalars f.raw) br
  exact congrArg₂ Nat.add inputCost (congrArg (MachineBandPreparation.cost (p u) u.k u.R (z u)) (rx.trans (counts u hi).1.symm))

theorem coarse (phase : Stmt) (perform : Phase phase) (u : Input) (hd : 1≤u.d)
    (hi : ProjectedCoarse.high (p u) u.s u.R) {n} (xs : List Bool) (ts : Tape u.d n) :
    MachineOuterInitializer.Coarse u.hk u.ks u.hr xs ts (code phase) (MachineHighControllerResources.high u) := by
  intro orig ready
  let w : Word u hi := MachinePhysicalInput.readBank (B u hi) orig
  let x := X u hi w
  let g := G u hi w
  have hk := u.hk
  have ks := u.ks
  have hr := u.hr
  have hk0 : 0<u.k := by omega
  have hp : 0<p u := lt_min hd hk0
  have hz : 0<z u := Nat.clog_pos (by decide) ((show 1<u.s by omega).trans_le (Nat.le_mul_of_pos_right _ u.hr))
  obtain ⟨v,cp,ep,bp,cache,_,_,kv,streams⟩ := MachineAffineHighPrefix.execute u.hk u.ks u.hr hi xs ts orig hd ready
  change Cached u hi w v at cache
  have pub := MachineAffineHighPrefix.bandPublic u.hk u.ks u.hr hi ready cache kv
  have ⟨rlo,blo,room⟩ := MachineAffineHighPrefix.startBounds u.hk u.ks u.hr hi cache ((show 32≤128 by decide).trans (MachineAffineHighPrefix.rawLo u.hk u.ks u.hr hi hd))
  obtain ⟨t,ct,et,bt,head,kt,mt,st⟩ := MachineBandPreparation.execute xs ts v hk0 hp u.hr hz pub (fun i=>x i.val) (obs cache) rlo blo room
  have lc := (kv 1043 (by decide)).trans (ready.public_.bands.last hi)
  have gr := (kv 1044 (by decide)).trans (ready.public_.bands.grid hi)
  let b := scalarBase v
  let src := source hd cache pub lc gr head kt mt
  have run := perform hi xs ts b x g (MachineBandLoop.saved t) src
  have len := lengthEq u hi
  rw [←len] at run
  have lastWord : t.ints 1043=last u := by rw [last,dif_pos hi];exact (kt _ (by decide)).trans lc
  have tk : t.ints 1=u.k := (kt _ (by decide)).trans pub.k_
  have td : t.ints 0=u.d := (kt _ (by decide)).trans ((kv _ (by decide)).trans ready.d_)
  have tp : t.ints 1024=p u := (kt _ (by decide)).trans pub.p_
  have hpfix : Fixed (addresses b) t := ⟨head.record,head.layout 0 (by decide),head.layout 1 (by decide)⟩
  obtain ⟨res,cr,er,br,stored,kept,post⟩ := MachineBandLoop.execute xs ts t b (last u) _ _ _ (Plan u hi).D
    (p u) (reader u hi x g) _ (plane hd cache kt mt) tk td tp lastWord blo hpfix head.seed head.constants.ratio
    (head.layout 2 (by decide)) head.constants.merge phase (MachineHighControllerResources.step u) run
  let F := history (reader u hi x g) (Real.sqrt (p u)) (p u) (last u+1)
  have fine : F.length≤MachinePhaseAccounting.recordCap u := SeededPhysical.historyCount ..
  have bc := MachineHighReadoutResources.readout_le u F.length fine
  have pre := prelude u hi
  have highBudget : cp+(ct+cr)≤MachineHighControllerResources.high u := by
    change cp≤MachineAffineHighCached.charge u.k u.d u.s u.R 0 (B u hi).raw (B u hi).scalars (Stage u hi).raw at bp
    change ct≤MachineBandPreparation.cost (p u) u.k u.R (z u) (Stage u hi).raw at bt
    change cr≤MachineBandLoop.cost (MachineHighControllerResources.step u) (last u) u.k u.d (p u) F.length at br
    unfold MachineBandLoop.cost at br
    unfold MachineHighControllerResources.high MachineHighControllerResources.phases
    omega
  have result : HighReadout.centers u.k F (Plan u hi).D=(Stage u hi).read
      (FullInitialization.projectBatch (FullInitialization.fitted u.k u.d u.s u.R (Stage u hi) w) (Stage u hi) w.2) := by
    dsimp only [F];rw [len]
    exact MachinePhaseModel.finite (Plan u hi) hk0 _ _
  have buf : MachinePilotAssembly.Materialized res (FullInitialization.fitted u.k u.d u.s u.R (Stage u hi) w)
      (FullInitialization.coarse u.k u.d u.s u.R (Stage u hi) w) := by
    change MachinePilotAssembly.Materialized res _ (fun i=>AffineFit.liftCenter _ (HighReadout.centers u.k F (Plan u hi).D i)) at stored
    rw [result] at stored
    exact stored
  have same (i : ℕ) (h : i<5 ∨ i=1064 ∨ i=1065) : res.ints i=orig.ints i := (kept i h).trans
    ((kt _ (by unfold MachineBandPreparation.kept;omega)).trans (kv _ (by omega)))
  have sta : Stable orig v := ⟨streams.samples,streams.coins,streams.output,streams.inputPos⟩
  refine ⟨res,_,ep.seq (et.seq er),highBudget,?_,fun i h=>same i (.inl h),same 1064 (by decide),same 1065 (by decide),sta.trans (st.trans post)⟩
  have branch : ProjectedCoarse.stage u.k (min u.d u.k) u.s u.R u.hk u.ks u.hr=Stage u hi := dif_pos hi
  rw [branch];exact buf

theorem high (phase : Stmt) (perform : Phase phase) (A : ℕ) : ∃ K e, MachineAffineDimensionJoin.High A (code phase) K e := by
  obtain ⟨K,e,bnd⟩ := MachineHighControllerResources.highBound
  refine ⟨K,e,?_⟩
  intro k d sc R t hk hd ks hr ht hi tape s ready
  let u : Input := ⟨d,k,sc,R,t,hk,ks,hr,ht⟩
  obtain ⟨v,c,ex,cap,rest⟩ := coarse phase perform u hd hi _ tape s ready
  exact ⟨v,c,ex,cap.trans (bnd u),rest⟩

end SeparatedGMM.MachineHighCoarse
