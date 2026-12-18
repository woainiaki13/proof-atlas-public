import SeparatedGMM.MachineEMBatch
import SeparatedGMM.EMTransition

/-! The fresh-sample sweep and guarded M-step compose on the exact same
physical update used by the finite-sample theorem. -/
namespace SeparatedGMM.MachineEMTransition
open Machine MachineCompiler MachineEMLoops MachineEMArith MachineEMLayout ObservedEM
open MachineEMAccumulateRow (P)
variable {d k n : ℕ}

/-- Workspace constants and the serialized estimate between full EM rounds. -/
structure Config (s : State) (N H : ℕ) (q : Parameters k d) : Prop where
  fixed : Fixed s
  dim : s.ints 0=d
  comps : s.ints 1=k
  count : s.ints 171=N
  precision : s.ints 172=H
  zero : readR s 0=0
  nReal : readR s 2=N
  dReal : readR s 3=d
  two : readR s 16=2
  params : Params s (P s 40) q
  old : 22<P s 40
  stat : P s 40+k*(d+2)≤P s 41
  obs : P s 41+k*(d+2)≤P s 42
  dest : P s 42+d≤P s 43

structure Effect (dep : ℕ) (s t : State) (N : ℕ) : Prop where
  ints : ∀ j,MachineEMSample.Preserved dep j → t.ints j=s.ints j
  samples : t.samples=s.samples+N
  output : t.outputRev=s.outputRev

theorem Effect.ptr {dep s t N} (h : Effect dep s t N) (j : ℕ) (hj : j≤44) :
    P t j=P s j := h.ints _ (Or.inr (Or.inl ⟨j,hj,rfl⟩))

theorem Effect.low {dep s t N} (h : Effect dep s t N) (j : ℕ) (hj : j<180) :
    t.ints j=s.ints j := h.ints j (Or.inl hj)

theorem Effect.fixed {dep s t N} (h : Effect dep s t N) (f : Fixed s) : Fixed t :=
  fun j hj => (h.ptr j (by omega)).trans (f j hj)

theorem updateProtected {dep j} (h : MachineEMSample.Preserved dep j) : EMUpdateControl.Protected dep j := by
  obtain hj|⟨l,hl,rfl⟩|⟨l,hl,rfl⟩ := h
  · exact EMUpdateControl.protected_low hj
  · exact EMUpdateControl.protected_ptr (by omega) (by omega) (by omega)
  · unfold EMUpdateControl.Protected
    refine ⟨?_,?_,?_,?_⟩
    · unfold counter ptr; omega
    · unfold counter ptr; omega
    · unfold counter ptr; omega
    · intro m h; unfold counter; omega

def tail := Block.seq MachineEMBatch.code (.seq MachineEMProgram.updateRows .skip)

theorem roundShape : MachineEMProgram.roundCode=.seq MachineEMProgram.initializeRound tail := rfl

set_option maxHeartbeats 1500000 in
theorem execute (xs : List Bool) (tape : Tape d n) (s : State) (dep H N : ℕ)
    (q : Parameters k d) (hk : 0<k) (hd : 0<d) (hn : 0<N)
    (C : Config s N H q) (room : s.samples+N≤n)
    (minimum : readR s 4=EMSampling.minimum q hk)
    (zero : MachineEMBatch.Zero s (P s 41) d k)
    (ok : Accepted q (moments (resp H q (EMSampling.minimum q hk)) q (MachineEMBatch.batch tape s.samples N))) :
    ∃ t c, Executes xs tape (tail.compile dep) s t c ∧
      Config t N H (EMTransition.step hk hn H q (MachineEMBatch.batch tape s.samples N)) ∧ Effect dep s t N := by
  let hm := EMSampling.minimum q hk
  let data_ := MachineEMBatch.batch tape s.samples N
  have hp : 0<hm := EMSampling.minimum_pos q hk
  have layout : MachineEMSample.Layout s H q hm :=
    ⟨C.fixed,⟨C.dim,C.comps,C.precision⟩,⟨C.zero,C.two,minimum⟩,C.params,C.old,C.stat,C.obs,C.dest⟩
  obtain ⟨a,c,ea,raw,ai,ac,ao,ar⟩ := MachineEMBatch.execute xs tape s N dep H q hp layout C.count room zero
  have ap (l : ℕ) (hl : l≤44) : P a l=P s l := ai _ (Or.inr (Or.inl ⟨l,hl,rfl⟩))
  have af : Fixed a := fun j hj => (ap j (by omega)).trans (C.fixed j hj)
  have low := C.old
  have stat := C.stat
  have ar' (j : ℕ) (hj : j≤22) (sc : j∉MachineEMSample.scratch) : readR a j=readR s j := by
    unfold readR MachineSigns.realReg; rw [af j hj,C.fixed j hj,ar _ sc (by omega)]
  have par : Params a (P s 40) q := C.params.move (fun j h1 h2 =>
    ar _ (by simp [MachineEMSample.scratch]; omega) (by omega))
  obtain ⟨t,et,pars,ti,tr⟩ := EMUpdateRows.execute xs tape dep a (ap 40 (by decide)) (ap 41 (by decide))
    C.old (by omega) (Or.inl C.stat) af ((ar' 0 (by decide) (by decide)).trans C.zero)
    ((ar' 2 (by decide) (by decide)).trans C.nReal) ((ar' 3 (by decide) (by decide)).trans C.dReal)
    ((ai 0 (Or.inl (by decide))).trans C.dim) ((ai 1 (Or.inl (by decide))).trans C.comps)
    hd hk hn H q hp data_ par raw ok
  obtain ⟨e,ec,_,ts,fr,_,_⟩ := EMUpdateRows.serialized_resources xs tape dep (P s 40) a t
    (update hk hn H q hm hp data_) (by omega) et pars ti
  have E : Effect dep s t N := ⟨fun j hj => (ti j (updateProtected hj)).trans (ai j hj),ts.trans ac,
    fr.output.trans ao⟩
  have f := E.fixed C.fixed
  have keep (j : ℕ) (hj : j≤22) (clean : EMUpdateRow.Clean j) (sc : j∉MachineEMSample.scratch) :
      readR t j=readR s j := by
    unfold readR MachineSigns.realReg
    rw [f j hj,C.fixed j hj,tr _ clean (Or.inl (by omega)),ar _ sc (by omega)]
  refine ⟨t,_,ea.seq (ec.seq (.skip t)),?_,E⟩
  exact ⟨f,(E.low 0 (by decide)).trans C.dim,(E.low 1 (by decide)).trans C.comps,
    (E.low 171 (by decide)).trans C.count,(E.low 172 (by decide)).trans C.precision,
    (keep 0 (by decide) (by unfold EMUpdateRow.Clean; decide) (by decide)).trans C.zero,(keep 2 (by decide) (by unfold EMUpdateRow.Clean; decide) (by decide)).trans C.nReal,
    (keep 3 (by decide) (by unfold EMUpdateRow.Clean; decide) (by decide)).trans C.dReal,(keep 16 (by decide) (by unfold EMUpdateRow.Clean; decide) (by decide)).trans C.two,
    by rw [E.ptr 40 (by decide)]; exact pars,by rwa [E.ptr 40 (by decide)],
    by rwa [E.ptr 40 (by decide),E.ptr 41 (by decide)],by rw [E.ptr 41 (by decide),E.ptr 42 (by decide)]; exact C.obs,
    by rw [E.ptr 42 (by decide),E.ptr 43 (by decide)]; exact C.dest⟩

end SeparatedGMM.MachineEMTransition
