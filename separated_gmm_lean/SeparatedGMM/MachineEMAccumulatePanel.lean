import SeparatedGMM.MachineEMAccumulateRow

/-! All k components add the three normalized empirical moments of one
observation to contiguous rows. Scores and denominator come from the same
physical E-step. -/
namespace SeparatedGMM.MachineEMAccumulatePanel
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith MachineEMLayout ObservedEM
variable {k d n : ℕ}

def setup : Block := .seq (.op (.move 45 40)) (.seq (.op (.move 46 41)) (.op (.move 50 43)))
def code := Block.seq setup (.bounded .comps MachineEMAccumulateRow.code)
open MachineEMAccumulateRow (P)
abbrev scratch := MachineEMAccumulateRow.scratch
def changed (dep : ℕ) := counter dep::MachineEMAccumulateRow.iscratch (dep+1)

structure Layout (s : State) (H : ℕ) (q : Parameters k d) (x : Point d) (hm : ℝ) : Prop where
  fixed : Fixed s
  dim : s.ints 0=d
  comps : s.ints 1=k
  zero : readR s 0=0
  params : Params s (P s 40) q
  observations : ∀ j : Fin d,s.reals (P s 42+j)=x j
  scores : ∀ i : Fin k,s.reals (P s 43+i)=score H q hm i x
  total : readR s 5=∑ i,score H q hm i x
  old : 22<P s 40
  stat : P s 40+k*(d+2)≤P s 41
  obs : P s 41+k*(d+2)≤P s 42
  dest : P s 42+d≤P s 43

structure Slice (s t : State) (dep a H : ℕ) (q : Parameters k d) (x : Point d) (hm : ℝ) : Prop where
  ints : ∀ j,j∉changed dep → t.ints j=s.ints j
  old : P t 45=row (P s 40) d a
  stat : P t 46=row (P s 41) d a
  dest : P t 50=P s 43+a
  mass : ∀ i : Fin k,i.val<a → t.reals (row (P s 41) d i)=s.reals (row (P s 41) d i)+resp H q hm i x
  first : ∀ (i : Fin k) (j : Fin d),i.val<a → t.reals (row (P s 41) d i+1+j)=
    s.reals (row (P s 41) d i+1+j)+resp H q hm i x*z q i x j
  second : ∀ i : Fin k,i.val<a → t.reals (row (P s 41) d i+1+d)=s.reals (row (P s 41) d i+1+d)+
    resp H q hm i x*radiusSq q i x
  memory : ∀ j,j∉scratch → (j<P s 41 ∨ row (P s 41) d a≤j) → t.reals j=s.reals j

theorem scan (xs : List Bool) (tape : Tape d n) (s : State) (dep H : ℕ)
    (q : Parameters k d) (x : Point d) {hm : ℝ} (pos : 0<hm) (L : Layout s H q x hm) :
    ∃ t c, Executes xs tape (code.compile dep) s t c ∧ Slice s t dep k H q x hm := by
  let a := setI s (ptr 45) (P s 40)
  let b := setI a (ptr 46) (P a 41)
  let u := setI b (ptr 50) (P b 43)
  let v := setI u (counter dep) k
  have ea : Executes xs tape (.prim (.icopy (ptr 45) (ptr 40)) rfl) s a 8 := .prim rfl
  have eb : Executes xs tape (.prim (.icopy (ptr 46) (ptr 41)) rfl) a b 8 := .prim rfl
  have eu : Executes xs tape (.prim (.icopy (ptr 50) (ptr 43)) rfl) b u 8 := .prim rfl
  have dc (j l : ℕ) : ptr j≠counter l := by unfold ptr counter; omega
  have vc : u.ints 1=k := by simpa [u,b,a,P,setI,write,ptr] using L.comps
  have start : Slice s v dep 0 H q x hm := by
    constructor
    · intro j hj; simp only [changed,MachineEMAccumulateRow.iscratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
      simp [v,u,b,a,setI,write,show j≠counter dep by tauto,show j≠ptr 45 by tauto,
        show j≠ptr 46 by tauto,show j≠ptr 50 by tauto]
    · simp [v,u,b,a,P,setI,write,ptr,counter]; omega
    · simp [v,u,b,a,P,setI,write,ptr,counter]; omega
    · simp [v,u,b,a,P,setI,write,ptr,counter]; omega
    · simp
    · simp
    · simp
    · simp [v,u,b,a,setI]
  obtain ⟨t,c,ex,inv⟩ := counted xs tape dep .comps MachineEMAccumulateRow.code u k vc
    (fun i v => Slice s v dep i H q x hm) start (by
    intro i hi t I _
    let ii : Fin k := ⟨i,hi⟩
    let e := setI t (counter dep) (k-(i+1))
    have alive (j : ℕ) (hj : j∉changed dep) : e.ints j=s.ints j := by
      have cj : j≠counter dep := by intro eq; subst j; simp [changed] at hj
      simpa [e,setI,write,cj] using I.ints j hj
    have pt (j : ℕ) : P e j=P t j := by simp [P,e,setI,write,dc]
    have keepP (j : ℕ) (hj : j≤44) : P e j=P s j :=
      alive _ (by simp [changed,MachineEMAccumulateRow.iscratch,ptr,counter]; omega)
    have ef : Fixed e := fun j hj => (keepP _ (by omega)).trans (L.fixed j hj)
    have pub (j : ℕ) (hj : j≤172) := alive j (by simp [changed,MachineEMAccumulateRow.iscratch,ptr,counter]; omega)
    have o := (pt 45).trans I.old
    have m := (pt 46).trans I.stat
    have dst := (pt 50).trans I.dest
    have dlo := L.old
    have pst := L.stat
    have pob := L.obs
    have pdt := L.dest
    have lim (j : ℕ) (hj : j<k) : j*(d+2)+1+d<k*(d+2) := by
      have h := Nat.mul_le_mul_right (d+2) hj
      change (j+1)*(d+2)≤_ at h; rw [Nat.succ_mul] at h; omega
    have lj := lim i hi
    have oldlo : 22<P e 45 := by rw [o]; unfold row; omega
    have fullOld : P e 45+1+d<P s 41 := by rw [o]; unfold row; omega
    have statlo : P e 45+1+d<P e 46 := by rw [m]; unfold row; omega
    have oblo : P e 46+1+d<P e 42 := by rw [m,keepP 42 (by decide)]; unfold row; omega
    have destlo : P e 42+d≤P e 50 := by rw [keepP 42 (by decide),dst]; omega
    have high (j : ℕ) (hj : 22<j) : j∉scratch := by simp [scratch,MachineEMAccumulateRow.scratch]; omega
    have mem (j : ℕ) (hj : j∉scratch) (outside : j<P s 41 ∨ P e 46≤j) : e.reals j=s.reals j :=
      I.memory j hj (by rwa [←m])
    have read (j : ℕ) (hj : j≤22) (sj : j∉scratch) : readR e j=readR s j := by
      unfold readR realReg; rw [ef j hj,L.fixed j hj,mem j sj (Or.inl (by omega))]
    have rowScale : e.reals (P e 45+1+d)=(q.scale ii:ℝ) := by
      rw [mem _ (high _ (by omega)) (Or.inl fullOld),o]; exact L.params.scale ii
    have den := (read 5 (by decide) (by decide)).trans L.total
    have rlayout : MachineEMAccumulateRow.Layout e d := ⟨ef,(pub 0 (by decide)).trans L.dim,
      (read 0 (by decide) (by decide)).trans L.zero,by rw [den]; exact denominator_pos H q pos x,
      by rw [rowScale]; exact q.positive ii,oldlo,statlo,oblo,destlo⟩
    have wt : MachineEMAccumulateRow.weight e=resp H q hm ii x := by
      change e.reals (P e 50)/readR e 5=_
      rw [den,mem _ (high _ (by omega)) (Or.inr (by omega)),dst,L.scores ii]; rfl
    have zz (j : Fin d) : MachineEMAccumulateRow.z e d j=z q ii x j := by
      unfold MachineEMAccumulateRow.z
      rw [rowScale,mem _ (high _ (by omega)) (Or.inr (by omega)),keepP 42 (by decide),L.observations j,
        mem _ (high _ (by omega)) (Or.inl (by omega)),o,L.params.center ii j]; rfl
    obtain ⟨v,c,ev,R⟩ := MachineEMAccumulateRow.execute xs tape e (dep+1) rlayout
    have keepC : v.ints (counter dep)=k-(i+1) := by
      rw [R.ints _ (by simp [MachineEMAccumulateRow.iscratch,ptr,counter]; omega)]
      simp [e,setI,write]
    refine ⟨v,c,ev,?_,keepC⟩
    constructor
    · intro j hj; exact (R.ints j (fun in_ => hj (List.mem_cons_of_mem _ in_))).trans (alive j hj)
    · rw [R.nextOld,o,row_succ]
    · rw [R.nextStat,m,row_succ]
    · rw [R.nextScore,dst]; omega
    · intro r hr
      by_cases eq : r.val=i
      · have eq' : r=ii := Fin.ext eq; subst r
        rw [show row (P s 41) d ii=P e 46 from m.symm,R.mass,wt,mem _ (high _ (by omega)) (Or.inr le_rfl)]
      · have before : row (P s 41) d r+1+d<P e 46 := by
          rw [m]; unfold row
          have hh := Nat.mul_le_mul_right (d+2) (by omega : r.val + 1 ≤ i)
          rw [Nat.succ_mul] at hh; omega
        rw [R.memory _ (high _ (by unfold row; omega)) (Or.inl (by omega))]
        exact I.mass r (by omega)
    · intro r j hr
      by_cases eq : r.val=i
      · have eq' : r=ii := Fin.ext eq; subst r
        rw [show row (P s 41) d ii=P e 46 from m.symm,R.first,wt,zz j,
          mem _ (high _ (by omega)) (Or.inr (by omega))]
      · have before : row (P s 41) d r+1+d<P e 46 := by
          rw [m]; unfold row
          have hh := Nat.mul_le_mul_right (d+2) (by omega : r.val + 1 ≤ i)
          rw [Nat.succ_mul] at hh; omega
        rw [R.memory _ (high _ (by unfold row; omega)) (Or.inl (by omega))]
        exact I.first r j (by omega)
    · intro r hr
      by_cases eq : r.val=i
      · have eq' : r=ii := Fin.ext eq; subst r
        rw [show row (P s 41) d ii=P e 46 from m.symm,R.second,wt,
          mem _ (high _ (by omega)) (Or.inr (by omega))]
        simp only [zz,radiusSq]
      · have before : row (P s 41) d r+1+d<P e 46 := by
          rw [m]; unfold row
          have hh := Nat.mul_le_mul_right (d+2) (by omega : r.val + 1 ≤ i)
          rw [Nat.succ_mul] at hh; omega
        rw [R.memory _ (high _ (by unfold row; omega)) (Or.inl before)]
        exact I.second r (by omega)
    · intro j sj outside
      rw [row_succ,←m] at outside
      have lower : P s 41≤P e 46 := by rw [m]; unfold row; omega
      exact (R.memory j sj (by omega)).trans (mem j sj (by omega)))
  exact ⟨t,_,(ea.seq (eb.seq eu)).seq ex,inv⟩

end SeparatedGMM.MachineEMAccumulatePanel
