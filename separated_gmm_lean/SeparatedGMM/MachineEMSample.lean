import SeparatedGMM.MachineEMAccumulatePanel

/-! One physical observation enters the sample register, receives a complete
normalized E-step, and contributes to every row of the moment panel. -/
namespace SeparatedGMM.MachineEMSample
open Machine MachineCompiler MachineEMLoops MachineEMArith MachineEMLayout ObservedEM
open MachineEMAccumulateRow (P)
variable {d k n : ℕ}

def code : Block := .seq (.op (.sample 42)) (.seq MachineEMScorePanel.code MachineEMAccumulatePanel.code)

def Preserved (dep j : ℕ) : Prop := j<180 ∨ (∃ l≤44,j=ptr l) ∨ ∃ l<dep,j=counter l
def scratch : List ℕ := [1,5,6,7,8,10,12,13,14,15]

theorem keepScore (dep j : ℕ) (h : Preserved dep j) : j∉MachineEMScorePanel.changed dep := by
  rcases h with h | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩ <;> simp [MachineEMScorePanel.changed,ptr,counter] <;> omega

theorem keepAccum (dep j : ℕ) (h : Preserved dep j) : j∉MachineEMAccumulatePanel.changed dep := by
  rcases h with h | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩ <;>
    simp [MachineEMAccumulatePanel.changed,MachineEMAccumulateRow.iscratch,ptr,counter] <;> omega

structure Layout (s : State) (H : ℕ) (q : Parameters k d) (hm : ℝ) : Prop where
  fixed : Fixed s
  controls : s.ints 0=d ∧ s.ints 1=k ∧ s.ints 172=H
  constants : readR s 0=0 ∧ readR s 16=2 ∧ readR s 4=hm
  params : Params s (P s 40) q
  old : 22<P s 40
  stat : P s 40+k*(d+2)≤P s 41
  obs : P s 41+k*(d+2)≤P s 42
  dest : P s 42+d≤P s 43

structure Delta (s t : State) (dep H : ℕ) (q : Parameters k d) (x : Point d) (hm : ℝ) : Prop where
  ints : ∀ j,Preserved dep j → t.ints j=s.ints j
  samples : t.samples=s.samples+1
  output : t.outputRev=s.outputRev
  mass : ∀ i : Fin k,t.reals (row (P s 41) d i)=s.reals (row (P s 41) d i)+resp H q hm i x
  first : ∀ (i : Fin k) (j : Fin d),t.reals (row (P s 41) d i+1+j)=
    s.reals (row (P s 41) d i+1+j)+resp H q hm i x*z q i x j
  second : ∀ i : Fin k,t.reals (row (P s 41) d i+1+d)=
    s.reals (row (P s 41) d i+1+d)+resp H q hm i x*radiusSq q i x
  memory : ∀ j,j∉scratch → (j<P s 41 ∨ P s 41+k*(d+2)≤j) → j<P s 42 → t.reals j=s.reals j

set_option maxHeartbeats 2500000 in
theorem one (xs : List Bool) (tape : Tape d n) (s : State) (dep H : ℕ)
    (q : Parameters k d) {hm : ℝ} (pos : 0<hm) (L : Layout s H q hm) (room : s.samples<n) :
    ∃ t c, Executes xs tape (code.compile dep) s t c ∧
      Delta s t dep H q (tape.observations ⟨s.samples,room⟩) hm := by
  let a := MachineSamples.load tape s (ptr 42) room
  let x := tape.observations ⟨s.samples,room⟩
  have ex := MachineSamples.loadExec xs tape s (ptr 42) room
  have pre (j : ℕ) (before : j<P s 42) : a.reals j=s.reals j := by
    simp [a,MachineSamples.load,show ¬s.ints (ptr 42)≤j from not_le.mpr before]
  have raw (j : Fin d) : a.reals (P s 42+j)=x j := by
    simp [a,MachineSamples.load,P,x,Nat.le_add_right,j.isLt]
  have low := L.old
  have pa := L.stat
  have mo := L.obs
  have od := L.dest
  obtain ⟨hd,hk,prec⟩ := L.controls
  obtain ⟨z0,two,min_⟩ := L.constants
  have cmp (b : ℕ) (hb : b≤22) : readR a b=readR s b := by
    change a.reals (s.ints (ptr b))=s.reals (s.ints (ptr b))
    apply pre; rw [L.fixed b hb]; omega
  have param : Params a (P a 40) q := L.params.move (fun j h hj => pre j (by omega))
  have scoreL : MachineEMScorePanel.Layout a q H x hm :=
    ⟨param,L.fixed,hd,hk,prec,(cmp 0 (by decide)).trans z0,(cmp 16 (by decide)).trans two,
      (cmp 4 (by decide)).trans min_,L.old,by change 22<P s 42; omega,by change P s 40+k*(d+2)≤P s 43; omega,L.dest,raw⟩
  obtain ⟨u,e,eu,S,score_,den⟩ := MachineEMScorePanel.scan xs tape a dep H q x hm scoreL
  have si (j : ℕ) (hj : Preserved dep j) : u.ints j=s.ints j := S.ints j (keepScore dep j hj)
  have sp (j : ℕ) (hj : j≤44) : P u j=P s j := si _ (Or.inr (Or.inl ⟨j,hj,rfl⟩))
  have sf : Fixed u := fun j hj => (sp _ (by omega)).trans (L.fixed _ hj)
  have scoreHigh (j : ℕ) (hj : 22<j) : j∉MachineEMScorePanel.scratch := by
    simp [MachineEMScorePanel.scratch]; omega
  have before (j : ℕ) (safe : j∉MachineEMScorePanel.scratch) (hj : j<P s 42) : u.reals j=s.reals j :=
    (S.memory j safe (Or.inl (by change _<P s 43; omega))).trans (pre j hj)
  have up0 : readR u 0=0 := by
    change u.reals (u.ints (ptr 0))=_
    rw [sf 0 (by decide),before 0 (by decide) (by omega)]
    simpa [readR,MachineSigns.realReg,L.fixed 0 (by decide)] using z0
  have obs (j : Fin d) : u.reals (P u 42+j)=x j := by
    rw [sp 42 (by decide)]
    exact (S.memory _ (scoreHigh _ (by omega)) (Or.inl (by change _<P s 43; omega))).trans (raw j)
  have paramU : Params u (P u 40) q := by
    rw [sp 40 (by decide)]
    exact L.params.move (fun j hj lo => before _ (scoreHigh j (by omega)) (by omega))
  have scoreU (i : Fin k) : u.reals (P u 43+i)=score H q hm i x := by
    rw [sp 43 (by decide)]; exact score_ i
  have accL : MachineEMAccumulatePanel.Layout u H q x hm :=
    ⟨sf,(si 0 (Or.inl (by decide))).trans hd,(si 1 (Or.inl (by decide))).trans hk,
      up0,paramU,obs,scoreU,den,by rwa [sp 40 (by decide)],
      by rwa [sp 40 (by decide),sp 41 (by decide)],by rwa [sp 41 (by decide),sp 42 (by decide)],
      by rwa [sp 42 (by decide),sp 43 (by decide)]⟩
  obtain ⟨t,c,et,A⟩ := MachineEMAccumulatePanel.scan xs tape u dep H q x pos accL
  have sa : a.samples≤n := by change s.samples+1≤n; omega
  have uf := MachineEMTrace.preservesSample eu (by decide) sa
  have tf := MachineEMTrace.preservesSample et (by decide) (uf.1 ▸ sa)
  have limit (i : Fin k) : row (P s 41) d i+1+d<P s 42 := by
    have hh := Nat.mul_le_mul_right (d+2) i.isLt
    change (i.val+1)*(d+2)≤_ at hh
    rw [Nat.succ_mul] at hh; unfold row; omega
  have high (i : Fin k) : 22<row (P s 41) d i := by unfold row; omega
  refine ⟨t,_,ex.seq (eu.seq et),?_,tf.1.trans uf.1,tf.2.1.trans uf.2.1,?_,?_,?_,?_⟩
  · intro j hj; exact (A.ints j (keepAccum dep j hj)).trans (si j hj)
  · intro i; have v := A.mass i i.isLt
    rwa [sp 41 (by decide),before _ (scoreHigh _ (high i)) (by have := limit i; omega)] at v
  · intro i j; have v := A.first i j i.isLt
    rwa [sp 41 (by decide),before _ (scoreHigh _ (by have := high i; omega)) (by have := limit i; omega)] at v
  · intro i; have v := A.second i i.isLt
    rwa [sp 41 (by decide),before _ (scoreHigh _ (by have := high i; omega)) (limit i)] at v
  · intro j safe out_ hj
    have accSafe : j∉MachineEMAccumulatePanel.scratch := by
      simp [scratch] at safe; simp [MachineEMAccumulatePanel.scratch,MachineEMAccumulateRow.scratch]; tauto
    have scSafe : j∉MachineEMScorePanel.scratch := by simp [scratch] at safe; simp [MachineEMScorePanel.scratch]; tauto
    rw [A.memory j accSafe (by simpa [sp 41 (by decide),row] using out_),before j scSafe hj]

end SeparatedGMM.MachineEMSample
