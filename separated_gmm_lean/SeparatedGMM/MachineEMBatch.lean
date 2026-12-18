import SeparatedGMM.MachineEMSample
import SeparatedGMM.EMUpdateRows

/-! The actual successive sample instructions populate the three raw
finite-sample moment arrays used in the verified M-step. -/
namespace SeparatedGMM.MachineEMBatch
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith MachineEMLayout ObservedEM
open MachineEMAccumulateRow (P)
open MachineEMSample (Preserved scratch)
variable {d k n : ℕ}

def point (tape : Tape d n) (start i : ℕ) : Point d :=
  if h : start+i<n then tape.observations ⟨start+i,h⟩ else 0
def batch (tape : Tape d n) (start m : ℕ) (j : Fin m) := point tape start j.val

def code := Block.bounded .batch MachineEMSample.code

structure Zero (s : State) (m d k : ℕ) : Prop where
  mass : ∀ i : Fin k,s.reals (row m d i)=0
  first : ∀ (i : Fin k) (j : Fin d),s.reals (row m d i+1+j)=0
  second : ∀ i : Fin k,s.reals (row m d i+1+d)=0

structure Prefix (s u : State) (a H dep : ℕ) (q : Parameters k d) (x : ℕ→Point d) (hm : ℝ) : Prop where
  ints : ∀ j,Preserved dep j → u.ints j=s.ints j
  samples : u.samples=s.samples+a
  output : u.outputRev=s.outputRev
  mass : ∀ i : Fin k,u.reals (row (P s 41) d i)=∑ b∈Finset.range a,resp H q hm i (x b)
  first : ∀ (i : Fin k) (j : Fin d),u.reals (row (P s 41) d i+1+j)=
    ∑ b∈Finset.range a,resp H q hm i (x b)*z q i (x b) j
  second : ∀ i : Fin k,u.reals (row (P s 41) d i+1+d)=
    ∑ b∈Finset.range a,resp H q hm i (x b)*radiusSq q i (x b)
  memory : ∀ j,j∉scratch → j<P s 41 → u.reals j=s.reals j

private theorem outerNe {dep j} (h : Preserved dep j) : j≠counter dep := by
  obtain hj|⟨l,_,rfl⟩|⟨l,hl,rfl⟩ := h <;> simp only [counter,ptr] at * <;> omega

private theorem deeper {dep j} (h : Preserved dep j) : Preserved (dep+1) j := by
  obtain hj|⟨l,hl,rfl⟩|⟨l,hl,rfl⟩ := h
  · exact Or.inl hj
  · exact Or.inr (Or.inl ⟨l,hl,rfl⟩)
  · exact Or.inr (Or.inr ⟨l,by omega,rfl⟩)

set_option maxHeartbeats 2000000 in
theorem execute (xs : List Bool) (tape : Tape d n) (s : State) (N dep H : ℕ)
    (q : Parameters k d) {hm : ℝ} (pos : 0<hm) (L : MachineEMSample.Layout s H q hm)
    (count : s.ints 171=N) (room : s.samples+N≤n) (init : Zero s (P s 41) d k) :
    ∃ t c, Executes xs tape (code.compile dep) s t c ∧
      EMUpdateRows.Raw t (P s 41) H q hm (batch tape s.samples N) ∧
      (∀ j,Preserved dep j → t.ints j=s.ints j) ∧ t.samples=s.samples+N ∧
      t.outputRev=s.outputRev ∧ (∀ j,j∉scratch → j<P s 41 → t.reals j=s.reals j) := by
  let x := point tape s.samples
  let u := setI s (counter dep) N
  have start : Prefix s u 0 H dep q x hm := by
    constructor
    · intro j h; simp [u,setI,write,outerNe h]
    · simp [u,setI]
    · rfl
    · intro i; simpa [u,setI] using init.mass i
    · intro i j; simpa [u,setI] using init.first i j
    · intro i; simpa [u,setI] using init.second i
    · simp [u,setI]
  obtain ⟨t,c,ex,S⟩ := counted xs tape dep .batch MachineEMSample.code s N count (fun a v => Prefix s v a H dep q x hm)
    start (by
    intro i hi t I _
    let v := setI t (counter dep) (N-(i+1))
    have vi (j : ℕ) (hj : Preserved dep j) : v.ints j=s.ints j := by
      simpa [v,setI,write,outerNe hj] using I.ints j hj
    have vp (j : ℕ) (hj : j≤44) : P v j=P s j := vi _ (Or.inr (Or.inl ⟨j,hj,rfl⟩))
    have vf : Fixed v := fun j hj => (vp j (by omega)).trans (L.fixed _ hj)
    have old := L.old
    have st := L.stat
    have ob := L.obs
    have dst := L.dest
    have keep (j : ℕ) (hj : j∉scratch) (lower : j<P s 41) : v.reals j=s.reals j := I.memory j hj lower
    have r (j : ℕ) (hj : j≤22) (safe : j∉scratch) : readR v j=readR s j := by
      unfold readR realReg
      rw [vf j hj,L.fixed j hj,keep j safe (by omega)]
    have param : Params v (P v 40) q := by
      rw [vp 40 (by decide)]
      exact L.params.move (fun j low high => keep j (by simp [scratch]; omega) (by omega))
    have Lv : MachineEMSample.Layout v H q hm := ⟨vf,⟨(vi 0 (Or.inl (by decide))).trans L.controls.1,
      (vi 1 (Or.inl (by decide))).trans L.controls.2.1,(vi 172 (Or.inl (by decide))).trans L.controls.2.2⟩,
      ⟨(r 0 (by decide) (by decide)).trans L.constants.1,(r 16 (by decide) (by decide)).trans L.constants.2.1,
      (r 4 (by decide) (by decide)).trans L.constants.2.2⟩,param,by rwa [vp 40 (by decide)],
      by rwa [vp 40 (by decide),vp 41 (by decide)],by rwa [vp 41 (by decide),vp 42 (by decide)],
      by rwa [vp 42 (by decide),vp 43 (by decide)]⟩
    have si : v.samples=s.samples+i := I.samples
    have cap : v.samples<n := by omega
    obtain ⟨w,c,ew,D⟩ := MachineEMSample.one xs tape v (dep+1) H q pos Lv cap
    have eqx : tape.observations ⟨v.samples,cap⟩=x i := by
      dsimp [x,point]
      simp [show s.samples+i<n by omega,si]
    rw [eqx] at D
    have cr : w.ints (counter dep)=N-(i+1) := by
      rw [D.ints _ (Or.inr (Or.inr ⟨dep,by omega,rfl⟩))]; simp [v,setI,write]
    refine ⟨w,_,ew,?_,cr⟩
    constructor
    · exact fun j h => (D.ints j (deeper h)).trans (vi j h)
    · rw [D.samples,si]; omega
    · exact D.output.trans I.output
    · intro j
      have hj := D.mass j
      rw [vp 41 (by decide)] at hj
      rw [hj,Finset.sum_range_succ]
      exact congrArg (·+_) (I.mass j)
    · intro j l
      have hj := D.first j l
      rw [vp 41 (by decide)] at hj
      rw [hj,Finset.sum_range_succ]
      exact congrArg (·+_) (I.first j l)
    · intro j
      have hj := D.second j
      rw [vp 41 (by decide)] at hj
      rw [hj,Finset.sum_range_succ]
      exact congrArg (·+_) (I.second j)
    · intro j safe low
      exact (D.memory j safe (Or.inl (by rwa [vp 41 (by decide)])) (by rw [vp 42 (by decide)]; omega)).trans (I.memory j safe low))
  refine ⟨t,c,ex,?_,S.ints,S.samples,S.output,S.memory⟩
  constructor
  · intro i; rw [S.mass,←Fin.sum_univ_eq_sum_range]; rfl
  · intro i j; rw [S.first,←Fin.sum_univ_eq_sum_range]; rfl
  · intro i; rw [S.second,←Fin.sum_univ_eq_sum_range]; rfl

end SeparatedGMM.MachineEMBatch
