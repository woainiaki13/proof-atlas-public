import SeparatedGMM.MachineEMIteration
import SeparatedGMM.EMRoundInitialization
import SeparatedGMM.EMWorkspaceSetup
import SeparatedGMM.EMSchedule

/-! The register implementation and the finite-sample physical EM procedure
agree word for word on their accepted trajectory. The accepted comparisons
and fresh sample locations are determined by the observed tape. -/
namespace SeparatedGMM.MachineEMCompiled
open Machine MachineCompiler MachineEMLoops MachineEMArith MachineEMLayout MachineEMTransition ObservedEM
open MachineEMAccumulateRow (P)
variable {k d n : ℕ}

set_option maxHeartbeats 1600000 in
theorem roundLaw (xs : List Bool) (tape : Tape d n) (hk : 0<k) (hd : 0<d)
    (N H : ℕ) (hn : 0<N) : MachineEMIteration.RoundLaw xs tape hk hd N H hn := by
  intro dep s q C room wp ok
  have old := C.old
  have stat := C.stat
  obtain ⟨u,⟨c,ex⟩,U⟩ := EMRoundInitialization.execute xs tape dep (P s 40) (P s 41) s q C.fixed C.zero
    C.dim C.comps rfl rfl C.old (by omega) hk (Or.inl C.stat) C.params wp
  obtain ⟨sm,out,co⟩ := MachineEMTrace.preservesSample ex (by decide) (by omega)
  have I (j : ℕ) (h : MachineEMSample.Preserved dep j) : u.ints j=s.ints j :=
    U.ints j (updateProtected h)
  have pc (j : ℕ) (hj : j≤44) : P u j=P s j := I _ (Or.inr (Or.inl ⟨j,hj,rfl⟩))
  have r (j : ℕ) (hj : j≤22) (h1 : j≠1) (h4 : j≠4) (h21 : j≠21) : readR u j=readR s j := by
    unfold readR MachineSigns.realReg
    rw [U.fixedP j hj,C.fixed j hj,U.mem j h1 h4 h21 (Or.inl (by omega))]
  have Cu : Config u N H q := ⟨U.fixedP,(I 0 (Or.inl (by decide))).trans C.dim,
    (I 1 (Or.inl (by decide))).trans C.comps,(I 171 (Or.inl (by decide))).trans C.count,
    (I 172 (Or.inl (by decide))).trans C.precision,(r 0 (by decide) (by decide) (by decide) (by decide)).trans C.zero,
    (r 2 (by decide) (by decide) (by decide) (by decide)).trans C.nReal,(r 3 (by decide) (by decide) (by decide) (by decide)).trans C.dReal,
    (r 16 (by decide) (by decide) (by decide) (by decide)).trans C.two,by rw [pc 40 (by decide)]; exact U.parameters,
    by rw [pc 40 (by decide)]; exact C.old,by rw [pc 40 (by decide),pc 41 (by decide)]; exact C.stat,
    by rw [pc 41 (by decide),pc 42 (by decide)]; exact C.obs,by rw [pc 42 (by decide),pc 43 (by decide)]; exact C.dest⟩
  have z : MachineEMBatch.Zero u (P u 41) d k := by
    rw [pc 41 (by decide)]
    have bound (i : Fin k) : i.val*(d+2)+1+d<k*(d+2) := by
      have h := Nat.mul_le_mul_right (d+2) i.isLt
      change (i.val+1)*(d+2)≤_ at h; rw [Nat.succ_mul] at h; omega
    constructor
    · intro i; apply U.zeros <;> unfold row <;> have := bound i <;> omega
    · intro i j; apply U.zeros <;> unfold row <;> have := bound i <;> omega
    · intro i; apply U.zeros <;> unfold row <;> have := bound i <;> omega
  obtain ⟨t,e,et,cfg,eff⟩ := MachineEMTransition.execute xs tape u dep H N q hk hd hn Cu (by rwa [sm])
    U.minimum z (by rwa [sm])
  rw [sm] at cfg
  refine ⟨t,c+e,?_,cfg,fun j h => (eff.ints j h).trans (I j h),?_,eff.output.trans out⟩
  · rw [roundShape]; exact ex.seq et
  · rw [eff.samples,sm]

theorem acceptedExec (xs : List Bool) (tape : Tape d n) (s : State) (q : Parameters k d)
    (N H T base : ℕ) (hk : 0<k) (hd : 0<d) (hn : 0<N) (room : s.samples+N*T≤n)
    (hD : s.ints 0=d) (hK : s.ints 1=k) (hN : s.ints 171=N) (hH : s.ints 172=H) (hT : s.ints 173=T)
    (ps : s.ints 9=base) (lo : 22<base) (par : Params s base q)
    (path : EMSuccessPaths.AcceptedPath hk hn H T q (MachineEMIteration.grid tape s.samples N T)) :
    ∃ t c, Executes xs tape MachineEMProgram.code s t c ∧
      Params t base (EMIteration.run hk hn H T q (MachineEMIteration.grid tape s.samples N T)) ∧
      t.samples=s.samples+N*T ∧ t.outputRev=s.outputRev ∧ (∀ j<180,t.ints j=s.ints j) := by
  obtain ⟨u,⟨c,ex⟩,U⟩ := EMWorkspaceSetup.execute xs tape 0 N base s hN hD hK ps hn hd
  obtain ⟨sm,out,_⟩ := MachineEMTrace.preservesSample ex (by decide) (by omega)
  have pu : Params u base q := par.move (fun j hj _ => U.mem _ (by omega) (by omega) (by omega))
  have C : Config u N H q := ⟨U.fixedP,(U.low 0 (by decide)).trans hD,(U.low 1 (by decide)).trans hK,
    (U.low 171 (by decide)).trans hN,(U.low 172 (by decide)).trans hH,U.zero,U.samples,U.dim,U.two,
    by change Params u (u.ints (ptr 40)) q; rwa [U.pars],by change 22<u.ints (ptr 40); rwa [U.pars],
    by change u.ints _+_≤u.ints _; rw [U.pars,U.moments],
    by change u.ints _+_≤u.ints _; rw [U.moments,U.sample],
    by change u.ints _+_≤u.ints _; rw [U.sample,U.scores]⟩
  obtain ⟨t,e,et,D,F⟩ := MachineEMIteration.run xs tape 0 N H T hk hd hn (roundLaw xs tape hk hd N H hn) u q C
    ((U.low 173 (by decide)).trans hT) (by rwa [sm]) (by rwa [sm])
  have cell : P t 40=base := (F.ptr 40 (by decide)).trans U.pars
  have data := D.params
  rw [cell,sm] at data
  exact ⟨t,_,ex.seq (et.seq (.skip t)),data,by rw [F.samples,sm],F.output.trans out,
    fun j hj => (F.low j hj).trans (U.low j hj)⟩

abbrev batchSize (x : Fin 5→ℕ) := EMRecovery.samples (x 0) (x 1) (x 2) (x 3) (x 4)
abbrev roundCount (x : Fin 5→ℕ) := EMRecovery.iterations (x 0) (x 4)
abbrev precision (x : Fin 5→ℕ) := EMRecovery.squarings (x 0) (x 1) (x 2) (x 3) (x 4)

theorem observationCount (x : Fin 5→ℕ) : EMSchedule.observations.eval x=batchSize x*roundCount x := by
  change EMSchedule.batch.eval x*EMSchedule.rounds.eval x=_
  exact congrArg₂ (·*·) (EMSchedule.bound_eq x .batch) (EMSchedule.bound_eq x .rounds)

noncomputable def fitted (x : Fin 5→ℕ) (tape : Tape (x 0) n) (start : ℕ) (hk : 0<x 1)
    (hn : 0<batchSize x) (q : Parameters (x 1) (x 0)) : Parameters (x 1) (x 0) :=
  EMRecovery.fitted (x 0) (x 1) (x 2) (x 3) (x 4) hk hn q
    (MachineEMIteration.grid tape start (batchSize x) (roundCount x))

/-- On every tape on which finite-sample refinement is accurate, the program computed
from the five public integers leaves those exact component rows in the output buffer. -/
theorem scheduledFitted (xs : List Bool) (x : Fin 5→ℕ) (tape : Tape (x 0) n) (u : State)
    (P q : Parameters (x 1) (x 0)) (hk : 3≤x 1) (hd : 0<x 0) (ht : 3≤x 4) (hn : 0<batchSize x)
    (positive : ∀ i,0<P.weight i) (regs : ∀ i : Fin 5,u.ints i.val=x i)
    (cap : u.samples+EMSchedule.observations.eval x≤n) (lo : 22<u.ints 9)
    (par : Params u (u.ints 9) q) (accurate : P.Accurate (fitted x tape u.samples (by omega) hn q) (x 4)) :
    ∃ z c, Executes xs tape EMSchedule.code u z c ∧ c+EMSchedule.observations.eval x≤EMSchedule.publicCost.eval x ∧
      Params z (u.ints 9) (fitted x tape u.samples (by omega) hn q) ∧
      z.samples=u.samples+EMSchedule.observations.eval x ∧ z.outputRev=u.outputRev ∧
      (∀ j<171,z.ints j=u.ints j) := by
  have kp : 0<x 1 := by omega
  obtain ⟨a,ex,sc,low,data⟩ := EMSchedule.setupExec xs tape x u regs
  have counts (i : Bound) := (sc i).trans (EMSchedule.bound_eq x i)
  have path := EMSuccessPaths.guards_of_accurate P q (by omega) hn (precision x) (roundCount x)
    (by omega : 2≤x 4) positive (MachineEMIteration.grid tape u.samples (batchSize x) (roundCount x)) accurate
  have pa : Params a (u.ints 9) q := par.move (fun j _ _ => congrFun data.1 j)
  obtain ⟨b,c,step,rows,number,output,ints⟩ := acceptedExec xs tape a q (batchSize x) (precision x) (roundCount x)
    (u.ints 9) kp hd hn (by rwa [data.2.2.1,←observationCount]) (counts .dim) (counts .comps) (counts .batch)
    (counts .precision) (counts .rounds) (low 9 (by decide)) lo pa (by rwa [data.2.2.1])
  have exec : Executes xs tape EMSchedule.code u b _ := ex.seq step
  obtain ⟨b',c',ex',bound,_⟩ := EMSchedule.codeExec xs tape x u rfl regs cap
  obtain ⟨rfl,rfl⟩ := MachineEMTrace.unique exec ex'
  rw [data.2.2.1] at rows number
  exact ⟨b,_,exec,bound,rows,by rwa [observationCount],output.trans data.2.2.2.2,
    fun j h => (ints j (by omega)).trans (low j h)⟩

end SeparatedGMM.MachineEMCompiled
