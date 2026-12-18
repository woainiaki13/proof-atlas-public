import SeparatedGMM.MachineAnnulusPack

/-! One materialized row of the observed threshold/root table. -/
namespace SeparatedGMM.MachineAnnulusRecord
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness MachineAnnulusFloodSweep MachineAnnulusFloodTurns

def restore : List Assignment := [.copy 356 407,.copy 366 408,.copy 367 405,.copy 368 406,.copy 342 409,.copy 369 411]
def advance : List Assignment := [.inc 402,.inc 403,.inc 411]
def command := Stmt.seq (assignments restore) (.seq MachineAnnulusCandidate.command
  (.seq (.prim (.icopy 356 407) rfl) (.seq MachineAnnulusPack.command (assignments advance))))
def budget (m : ℕ) := MachineAnnulusCandidate.budget m+56*m+136

structure Input {m} (s : State) (A : Addresses m) (D : Fin m → Fin m → ℝ) (r : ℝ) (x : Fin m) (w : ℕ) : Prop where
  count : s.ints 407=m
  mat : s.ints 408=A.mat
  old : s.ints 405=A.old
  new_ : s.ints 406=A.dest
  rad : s.ints 409=A.rad
  seed : s.ints 411=A.old+x
  values : ∀ i j : Fin m, s.reals (A.mat+i.val*m+j)=D i j
  radius : s.reals A.rad=r
  factor : Protected A (s.ints 383)
  scale : s.reals (s.ints 383)=3*(w:ℝ)
  oldOut : A.old+m≤s.ints 401
  newOut : A.dest+m≤s.ints 401
  cardOut : s.ints 401+m≤s.ints 402
  passOut : s.ints 402<s.ints 403

structure Frame {m} (A : Addresses m) (s t : State) : Prop extends MachineAnnulusScan.IO s t where
  masks : t.ints 401=s.ints 401+m
  cards : t.ints 402=s.ints 402+1
  pass : t.ints 403=s.ints 403+1
  rootNext : t.ints 411=s.ints 411+1
  ints : ∀ j, j<340 ∨ (375<j ∧ (j<400 ∨ 404<j) ∧ j≠411) → t.ints j=s.ints j
  memory : ∀ z, Protected A z → z≠s.ints 402 → z≠s.ints 403 →
    (z<s.ints 401 ∨ s.ints 401+m≤z) → t.reals z=s.reals z

theorem recordExec {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Addresses m) (X : Fin m → E) (r : ℝ) (x : Fin m) (w : ℕ)
    (h : Input s A (fun i j=>dist (X i) (X j)) r x w) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget m ∧ Frame A s t ∧
      (∀ i : Fin m, t.reals (s.ints 401+i)=mask (LowInitializer.node X r x) i) ∧
      t.reals (s.ints 402)=(LowInitializer.node X r x).card ∧
      t.reals (s.ints 403)=(if LowInitializer.passes X w (LowInitializer.node X r x) then 1 else 0) := by
  let a := assigned s restore
  have ar : Raw a A (fun i j=>dist (X i) (X j)) r :=
    ⟨h.count,h.mat,h.old,h.new_,h.rad,h.radius,h.values⟩
  obtain ⟨b,bc,bcmd,cap,ok,vals,ptr,fr⟩ := MachineAnnulusCandidate.candidateExec xs tape a A X r x w ar h.seed h.factor h.scale
  let e := setI b 356 (b.ints 407)
  have reload : Executes xs tape (.prim (.icopy 356 407) rfl) b e 8 := .prim rfl
  have ai (j : ℕ) (p : j<340 ∨ 375<j) : a.ints j=s.ints j := by
    simp [a,restore,assigned,Assignment.act,setI,write,show j≠356 by omega,show j≠366 by omega,show j≠367 by omega,
      show j≠368 by omega,show j≠342 by omega,show j≠369 by omega]
  have ei (j : ℕ) (p : j<340 ∨ 375<j) : e.ints j=s.ints j := by
    simp [e,setI,write,show j≠356 by omega,fr.stable j p,ai j p]
  have es : e.ints 367+m≤e.ints 401 := by
    rw [ei 401 (by omega)]; change b.ints 367+m≤_
    rcases ptr with p|p <;> rw [p]
    · exact h.oldOut
    · exact h.newOut
  obtain ⟨f,fc,fcmd,cap',ms,cs,ps,out,keep,io,mem⟩ := MachineAnnulusPack.packExec xs tape e _ _
    ((fr.stable 407 (by omega)).trans h.count) es (by rw [ei 401 (by omega),ei 402 (by omega)]; exact h.cardOut)
    (by rw [ei 402 (by omega),ei 403 (by omega)]; exact h.passOut) vals ok
  let t := assigned f advance
  have fk (j : ℕ) (p : j<340 ∨ (375<j ∧ (j<400 ∨ 404<j))) :
      f.ints j=s.ints j := (keep _ (by omega) (by omega) (by omega)).trans (ei _ (by omega))
  have tk (j : ℕ) (p : j≠402) (q : j≠403) (v : j≠411) : t.ints j=f.ints j := by
    simp [t,advance,assigned,Assignment.act,setI,write,p,q,v]
  have ep1 := ei 401 (by omega)
  have ep2 := ei 402 (by omega)
  have ep3 := ei 403 (by omega)
  refine ⟨t,48+(bc+(8+(fc+24))),
    (assignmentsExec xs tape restore s).seq (bcmd.seq (reload.seq (fcmd.seq (assignmentsExec xs tape advance f)))),
    by unfold budget; omega,⟨⟨io.samples.trans fr.samples,io.coins.trans fr.coins,io.inputPos.trans fr.inputPos,
    io.output.trans fr.output⟩,?_,?_,?_,?_,
    fun j hj=>(tk _ (by omega) (by omega) (by omega)).trans (fk _ (by omega)),?_⟩,?_,?_,?_⟩
  · rw [tk 401 (by decide) (by decide) (by decide),out,ep1]
  · change f.ints 402+1=_; rw [keep _ (by decide) (by decide) (by decide),ep2]
  · change f.ints 403+1=_; rw [keep _ (by decide) (by decide) (by decide),ep3]
  · change f.ints 411+1=_; rw [fk _ (by omega)]
  · intro z hz p q outside
    exact (mem z (by rwa [ep2]) (by rwa [ep3]) (by rwa [ep1])).trans (fr.memory z hz)
  · intro i; change f.reals _=_; rw [←ep1]; exact ms i
  · change f.reals _=_; rwa [←ep2]
  · change f.reals _=_; rwa [←ep3]

end SeparatedGMM.MachineAnnulusRecord
