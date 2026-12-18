import SeparatedGMM.MachineEMTransition
import SeparatedGMM.EMSuccessPaths

/-! Exact flattened fresh-batch addressing and forward composition of accepted
EM rounds on the compiled public loop. -/
namespace SeparatedGMM.MachineEMIteration
open Machine MachineCompiler MachineInput MachineOutput MachineEMLoops MachineEMArith MachineEMLayout
open ObservedEM MachineEMTransition
open MachineEMAccumulateRow (P)
variable {d k n : ℕ}

def grid (tape : Tape d n) (start N T : ℕ) (l : Fin T) : Fin N→Point d :=
  MachineEMBatch.batch tape (start+l.val*N) N

theorem head (tape : Tape d n) (start N T : ℕ) :
    grid tape start N (T+1) 0=MachineEMBatch.batch tape start N := by simp [grid]
theorem next (tape : Tape d n) (start N T : ℕ) :
    (fun l : Fin T => grid tape start N (T+1) l.succ)=grid tape (start+N) N T := by
  funext l; simp [grid,Nat.succ_mul]; congr 1 <;> omega

theorem notCounter {dep j} (h : MachineEMSample.Preserved dep j) : j≠counter dep := by
  obtain h|⟨l,_,rfl⟩|⟨l,hl,rfl⟩ := h <;> simp only [counter,ptr] at * <;> omega

theorem nested {dep j} (h : MachineEMSample.Preserved dep j) : MachineEMSample.Preserved (dep+1) j := by
  obtain h|⟨l,hl,rfl⟩|⟨l,hl,rfl⟩ := h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨l,hl,rfl⟩)
  · exact Or.inr (Or.inr ⟨l,by omega,rfl⟩)

theorem configCounter {s : State} {N H : ℕ} {q : Parameters k d} (C : Config s N H q)
    (dep m : ℕ) : Config (setI s (counter dep) m) N H q := by
  let u := setI s (counter dep) m
  have p (j : ℕ) : P u j=P s j := by simp [P,u,setI,write,show ptr j≠counter dep by unfold ptr counter; omega]
  have i (j : ℕ) (hj : j<180) : u.ints j=s.ints j := by simp [u,setI,write,show j≠counter dep by unfold counter; omega]
  have r (j : ℕ) : readR u j=readR s j := by change s.reals (P u j)=s.reals (P s j); rw [p]
  change Config u N H q
  refine ⟨fun j hj => (p j).trans (C.fixed j hj),(i 0 (by decide)).trans C.dim,(i 1 (by decide)).trans C.comps,
    (i 171 (by decide)).trans C.count,(i 172 (by decide)).trans C.precision,(r 0).trans C.zero,(r 2).trans C.nReal,
    (r 3).trans C.dReal,(r 16).trans C.two,?_,?_,?_,?_,?_⟩
  · rw [p]; exact C.params.move (by intros; rfl)
  · rw [p]; exact C.old
  · rw [p,p]; exact C.stat
  · rw [p,p]; exact C.obs
  · rw [p,p]; exact C.dest

def RoundLaw (xs : List Bool) (tape : Tape d n) (hk : 0<k) (hd : 0<d) (N H : ℕ) (hn : 0<N) : Prop :=
  ∀ dep s (q : Parameters k d), Config s N H q → s.samples+N≤n → (∀ i,0<q.weight i) →
    Accepted q (moments (resp H q (EMSampling.minimum q hk)) q (MachineEMBatch.batch tape s.samples N)) →
    ∃ u c, Executes xs tape (MachineEMProgram.roundCode.compile dep) s u c ∧
      Config u N H (EMTransition.step hk hn H q (MachineEMBatch.batch tape s.samples N)) ∧ Effect dep s u N

set_option maxHeartbeats 1500000 in
theorem run (xs : List Bool) (tape : Tape d n) (dep N H T : ℕ) (hk : 0<k) (hd : 0<d) (hn : 0<N)
    (law : RoundLaw xs tape hk hd N H hn) (s : State) (q : Parameters k d)
    (C : Config s N H q) (rounds : s.ints Bound.rounds.reg=T) (cap : s.samples+N*T≤n)
    (good : EMSuccessPaths.AcceptedPath hk hn H T q (grid tape s.samples N T)) :
    ∃ t c, Executes xs tape ((Block.bounded .rounds MachineEMProgram.roundCode).compile dep) s t c ∧
      Config t N H (EMIteration.run hk hn H T q (grid tape s.samples N T)) ∧ Effect dep s t (N*T) := by
  let ctr := counter dep
  have loop (T : ℕ) (s : State) (q : Parameters k d) (C : Config s N H q)
      (count : s.ints ctr=T) (cap : s.samples+N*T≤n)
      (good : EMSuccessPaths.AcceptedPath hk hn H T q (grid tape s.samples N T)) :
      ∃ t c, Executes xs tape (countdown ctr (MachineEMProgram.roundCode.compile (dep+1))) s t c ∧
        Config t N H (EMIteration.run hk hn H T q (grid tape s.samples N T)) ∧ Effect dep s t (N*T) := by
    induction T generalizing s q with
    | zero => exact ⟨s,8,.untilDone (g:=.zero ctr) count,C,⟨by simp,by simp,rfl⟩⟩
    | succ T ih =>
      obtain ⟨wp,ok,tail⟩ := good
      rw [head] at ok tail
      rw [next] at tail
      let a := setI s ctr T
      let q' := EMTransition.step hk hn H q (MachineEMBatch.batch tape s.samples N)
      have dec : Executes xs tape (.prim (.dec ctr) rfl) s a 8 := by
        apply Executes.prim; simp [a,Machine.step,place,setI,count]
      rw [Nat.mul_succ] at cap
      obtain ⟨u,c,ex,cu,E⟩ := law (dep+1) a q (configCounter C dep T) (by change s.samples+N≤n; omega) wp ok
      have ct : u.ints ctr=T := (E.ints ctr (Or.inr (Or.inr ⟨dep,by omega,rfl⟩))).trans (by simp [a,setI,write])
      have samples : u.samples=s.samples+N := E.samples
      obtain ⟨t,e,et,done_,F⟩ := ih u q' cu ct (by omega) (by rwa [samples])
      have nz : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
      refine ⟨_,_,.untilIter nz (dec.seq ex) et,?_,?_,?_,?_⟩
      · simpa only [EMIteration.run,head,next,←samples] using done_
      · intro j hj
        rw [F.ints j hj,E.ints j (nested hj)]
        simp [a,setI,write,show j≠ctr from notCounter hj]
      · rw [F.samples,samples,Nat.mul_succ]; omega
      · exact F.output.trans E.output
  let a := setI s ctr T
  have cp : Executes xs tape (.prim (.icopy ctr Bound.rounds.reg) rfl) s a 8 := by
    apply Executes.prim; simp [a,Machine.step,place,setI,rounds]
  obtain ⟨t,c,ex,cf,ef⟩ := loop T a q (configCounter C dep T) (by simp [a,setI,write]) cap good
  exact ⟨_,_,cp.seq ex,cf,⟨fun j hj => (ef.ints _ hj).trans (by simp [a,setI,write,show j≠ctr from notCounter hj]),
    ef.samples,ef.output⟩⟩

end SeparatedGMM.MachineEMIteration
