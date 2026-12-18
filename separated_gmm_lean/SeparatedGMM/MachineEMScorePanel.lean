import SeparatedGMM.MachineEMLayout
import SeparatedGMM.MachineEMObservation

/-! A complete E-step score panel for one unlabeled observation. The compiler
sweeps the serialized rows, stores every score, and obtains their exact sum. -/
namespace SeparatedGMM.MachineEMScorePanel
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith
open MachineEMLayout ObservedEM
variable {k d n : ℕ}

def setup : Block := .seq (.op (.move 45 40)) (.seq (.op (.move 50 43)) (.op (.literal 5 0)))
def bump : Block := .seq (.op (.bump 50)) (.seq (.op (.move 45 49)) (.op (.bump 45)))
def body : Block := .seq (scalePointer 49 45) (.seq (.op (.copy 12 49)) (.seq MachineEMObservation.component bump))
def code := Block.seq setup (.bounded .comps body)

noncomputable def entry (H : ℕ) (q : Parameters k d) (hm : ℝ) (x : Point d) (i : ℕ) :=
  if h : i<k then score H q hm ⟨i,h⟩ x else 0

def scratch := [1,5,6,7,8,12,13,14,15]
def changed (dep : ℕ) := [counter dep,counter (dep+1),ptr 45,ptr 47,ptr 48,ptr 49,ptr 50,ptr 120]

structure Layout (s : State) (q : Parameters k d) (H : ℕ) (x : Point d) (hm : ℝ) : Prop where
  pars : Params s (s.ints (ptr 40)) q
  fixed : Fixed s
  dim : s.ints 0=d
  comps : s.ints 1=k
  precision : s.ints 172=H
  zero : readR s 0=0
  two : readR s 16=2
  minimum : readR s 4=hm
  oldBase : 22<s.ints (ptr 40)
  obsBase : 22<s.ints (ptr 42)
  afterPars : s.ints (ptr 40)+k*(d+2)≤s.ints (ptr 43)
  afterObs : s.ints (ptr 42)+d≤s.ints (ptr 43)
  observations : ∀ j : Fin d,s.reals (s.ints (ptr 42)+j)=x j

structure Slice (s v : State) (dep i H : ℕ) (q : Parameters k d) (x : Point d) (hm : ℝ) : Prop where
  ints : ∀ j,j∉changed dep → v.ints j=s.ints j
  old : v.ints (ptr 45)=row (s.ints (ptr 40)) d i
  dest : v.ints (ptr 50)=s.ints (ptr 43)+i
  memory : ∀ j,j∉scratch → (j<s.ints (ptr 43) ∨ s.ints (ptr 43)+i≤j) → v.reals j=s.reals j
  scores : ∀ j < i,v.reals (s.ints (ptr 43)+j)=entry H q hm x j
  total : readR v 5=∑ l∈Finset.range i,entry H q hm x l

private theorem advance (xs : List Bool) (tape : Tape d n) (s u : State) (dep i rem H : ℕ)
    (q : Parameters k d) (x : Point d) (hm : ℝ) (L : Layout s q H x hm) (lt : i<k)
    (h : Slice s u dep i H q x hm) :
    let a := setI u (counter dep) rem
    ∃ w c, Executes xs tape (body.compile (dep+1)) a w c ∧ c≤240*d+64*H+440 ∧
      w.ints (counter dep)=rem ∧ Slice s w dep (i+1) H q x hm := by
  intro a
  let old := s.ints (ptr 40)
  let dst := s.ints (ptr 43)
  let ii : Fin k := ⟨i,lt⟩
  have dc (v j : ℕ) : ptr v≠counter j := by unfold ptr counter; omega
  have alive (j : ℕ) (hj : j∉changed dep) : a.ints j=s.ints j := by
    have neq : j≠counter dep := by intro eq; subst j; simp [changed] at hj
    simpa [a,setI,write,neq] using h.ints j hj
  have kept (v : ℕ) (low : v≤44) : ptr v∉changed dep := by
    simp [changed,dc,ptr,counter]; omega
  have af (v : ℕ) (hv : v≤22) := (alive _ (kept v (by omega))).trans (L.fixed v hv)
  have ap (v : ℕ) (lo : v≤44) := alive _ (kept v lo)
  have pub (j : ℕ) (hj : j≤172) := alive j (by simp [changed,counter,ptr]; omega)
  have ao : a.ints (ptr 45)=row old d i := by simpa [old,a,setI,write,dc] using h.old
  have ad : a.ints (ptr 50)=dst+i := by simpa [dst,a,setI,write,dc] using h.dest
  have lo := L.oldBase
  have obslo := L.obsBase
  have room := L.afterPars
  have oroom := L.afterObs
  have upto : row old d i+1+d<dst := by
    have bnd := Nat.mul_le_mul_right (d+2) lt
    change (i+1)*(d+2)≤k*(d+2) at bnd
    rw [Nat.succ_mul] at bnd
    dsimp [old,dst,row]; omega
  have lower : 22<row old d i := by dsimp [old,row]; omega
  have untouched (j : ℕ) (sj : j∉scratch) (before : j<dst) : a.reals j=s.reals j :=
    h.memory j sj (Or.inl before)
  have high (j : ℕ) (hj : 22<j) : j∉scratch := by simp [scratch]; omega
  have src (j : Fin d) : a.reals (s.ints (ptr 42)+j)=x j :=
    (untouched _ (high _ (by omega)) (by dsimp [dst]; omega)).trans (L.observations j)
  have rw0 : a.reals (row old d i)=(q.weight ii:ℝ) :=
    (untouched _ (high _ lower) (by omega)).trans (L.pars.weight ii)
  have rwS : a.reals (row old d i+1+d)=(q.scale ii:ℝ) :=
    (untouched _ (high _ (by omega)) upto).trans (L.pars.scale ii)
  have rwM (j : Fin d) : a.reals (row old d i+1+j)=q.center ii j :=
    (untouched _ (high _ (by omega)) (by omega)).trans (L.pars.center ii j)
  obtain ⟨b,eb,b49,bi,bd⟩ := scalePtrExec xs tape a (dep+1) 49 45 ((pub 0 (by decide)).trans L.dim)
  rw [ao] at b49
  let v := setR b (ptr 12) (realReg b (ptr 49))
  have ev : Executes xs tape (.prim (.copy (ptr 12) (ptr 49)) rfl) b v 8 := .prim rfl
  have vi (j : ℕ) (h49 : j≠49) : v.ints (ptr j)=a.ints (ptr j) :=
    bi _ (dc j _) (by unfold ptr; omega)
  have vf : Fixed v := fun j hj => (vi _ (by omega)).trans (af j hj)
  have vp (j : ℕ) (hj : j≤172) : v.ints j=s.ints j :=
    (bi _ (by unfold counter; omega) (by unfold ptr; omega)).trans (pub j hj)
  have v12 : v.ints (ptr 12)=12 := vf 12 (by decide)
  have vm (j : ℕ) (hj : j≠12) : v.reals j=a.reals j := by
    change write b.reals (b.ints (ptr 12)) _ j=_
    change b.ints (ptr 12)=12 at v12
    rw [v12,write,if_neg hj,bd.1]
  have scal : readR v 12=q.scale ii := by simp [v,readR,realReg,setR,write,b49,bd.1,rwS]
  have cst (j : ℕ) (hj : j≤22) (safe : j∉scratch) : readR v j=readR s j := by
    unfold readR realReg; rw [vf j hj,L.fixed j hj,vm j (by simp [scratch] at safe; tauto),
      untouched j safe (by omega)]
  have vo := (vi 45 (by decide)).trans ao
  have vd := (vi 50 (by decide)).trans ad
  have vx := (vi 42 (by decide)).trans (ap 42 (by decide))
  obtain ⟨t,c,et,bc,tQ,tZ,ti,tr⟩ := MachineEMObservation.physical xs tape v (dep+1) H q ii x hm vf
    ((cst 0 (by decide) (by decide)).trans L.zero) ((vp 0 (by decide)).trans L.dim)
    ((vp 172 (by decide)).trans L.precision) ((cst 16 (by decide) (by decide)).trans L.two) scal
    (by change v.reals (v.ints (ptr 45))=_; rw [vo,vm _ (by omega),rw0])
    ((cst 4 (by decide) (by decide)).trans L.minimum) (by rwa [vx]) (by rwa [vo])
    (by rw [vd]; omega)
    (fun j => by rw [vx,vm _ (by omega),src j]) (fun j => by rw [vo,vm _ (by omega),rwM j])
  have T (j : ℕ) (hj : j≤50) (h47 : j≠47) (h48 : j≠48) : t.ints (ptr j)=v.ints (ptr j) :=
    ti _ (dc _ _) (by unfold ptr; omega) (by unfold ptr; omega) (by unfold ptr; omega)
  let e := setI t (ptr 50) (t.ints (ptr 50)+1)
  let g := setI e (ptr 45) (e.ints (ptr 49))
  let w := setI g (ptr 45) (g.ints (ptr 45)+1)
  have ee : Executes xs tape (.prim (.inc (ptr 50)) rfl) t e 8 := .prim rfl
  have eg : Executes xs tape (.prim (.icopy (ptr 45) (ptr 49)) rfl) e g 8 := .prim rfl
  have ew : Executes xs tape (.prim (.inc (ptr 45)) rfl) g w 8 := .prim rfl
  have wi (j : ℕ) (h45 : j≠ptr 45) (h50 : j≠ptr 50) : w.ints j=t.ints j := by
    simp [w,g,e,setI,write,h45,h50]
  have keep (j : ℕ) (j1 : j∉changed dep) : w.ints j=a.ints j := by
    simp only [changed,List.mem_cons,List.not_mem_nil,or_false,not_or] at j1
    rw [wi j (by tauto) (by tauto),ti j (by tauto) (by tauto) (by tauto) (by tauto)]
    exact bi j (by tauto) (by tauto)
  have full (j : ℕ) (safe : j∉scratch) (sd : j≠dst+i) : w.reals j=a.reals j := by
    change t.reals j=_
    simp only [scratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    rw [tr j (by simp; tauto) (by rwa [vd]),vm j (by tauto)]
  have reg49 : t.ints (ptr 49)=row old d i+1+d := (T _ (by decide) (by decide) (by decide)).trans b49
  have reg50 : t.ints (ptr 50)=dst+i := (T _ (by decide) (by decide) (by decide)).trans vd
  have keepCtr : w.ints (counter dep)=rem := by
    rw [wi _ (Ne.symm (dc _ _)) (Ne.symm (dc _ _)),ti _ (by unfold counter; omega)
      (Ne.symm (dc _ _)) (Ne.symm (dc _ _)) (Ne.symm (dc _ _))]
    change b.ints (counter dep)=_
    rw [bi _ (by unfold counter; omega) (Ne.symm (dc _ _))]; simp [a,setI,write]
  refine ⟨w,_,eb.seq (ev.seq (et.seq (ee.seq (eg.seq ew)))),by omega,keepCtr,?_⟩
  constructor
  · exact fun j hj => (keep j hj).trans (alive j hj)
  · rw [row_succ]
    simp [w,g,e,setI,write,ptr,show t.ints (180+2*49)=row old d i+1+d from reg49,old]
  · simp [w,g,e,setI,write,ptr,show t.ints (180+2*50)=dst+i from reg50,dst,Nat.add_assoc]
  · intro j safe outside
    exact (full j safe (by dsimp [dst]; omega)).trans (h.memory j safe (by omega))
  · intro j hj
    by_cases eq : j=i
    · subst j
      change t.reals (dst+i)=_
      change t.reals (t.ints (ptr 50))=_ at tQ
      simpa [reg50,entry,lt,ii] using tQ
    · change w.reals (dst+j)=_
      exact (full _ (high _ (by omega)) (by omega)).trans (h.scores j (by omega))
  · have wz : readR w 5=readR t 5 := by simp [w,g,e,setI,write,readR,realReg,ptr]
    have v5 : readR v 5=readR u 5 := by
      change v.reals (v.ints (ptr 5))=u.reals (u.ints (ptr 5))
      rw [vi 5 (by decide),vm _ (by rw [af 5 (by decide)]; decide)]
      simp [a,setI,write,dc]
    rw [wz,tZ,v5,h.total,Finset.sum_range_succ]
    simp [entry,lt,ii]

theorem scan (xs : List Bool) (tape : Tape d n) (s : State) (dep H : ℕ)
    (q : Parameters k d) (x : Point d) (hm : ℝ) (L : Layout s q H x hm) :
    ∃ t c, Executes xs tape (code.compile dep) s t c ∧ Slice s t dep k H q x hm ∧
      (∀ i : Fin k,t.reals (s.ints (ptr 43)+i)=score H q hm i x) ∧
      readR t 5=∑ i,score H q hm i x := by
  let a := setI s (ptr 45) (s.ints (ptr 40))
  let b := setI a (ptr 50) (a.ints (ptr 43))
  let v := setR b (ptr 5) 0
  let u := setI v (counter dep) k
  have ea : Executes xs tape (.prim (.icopy (ptr 45) (ptr 40)) rfl) s a 8 := .prim rfl
  have eb : Executes xs tape (.prim (.icopy (ptr 50) (ptr 43)) rfl) a b 8 := .prim rfl
  have ev : Executes xs tape (.prim (.literal (ptr 5) 0) rfl) b v 8 := by
    apply Executes.prim; simp [v,step,place,setR]
  have e1 : Executes xs tape (setup.compile dep) s v 24 := ea.seq (eb.seq ev)
  have vc : v.ints 1=k := by simpa [v,b,a,setR,setI,write,ptr] using L.comps
  have dc (j : ℕ) : ptr j≠counter dep := by unfold ptr counter; omega
  have b5 : b.ints (ptr 5)=5 := by simpa [b,a,setI,write,ptr] using L.fixed 5 (by decide)
  have start : Slice s u dep 0 H q x hm := by
    constructor
    · intro j hj
      simp only [changed,List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
      simp [u,v,b,a,setR,setI,write,show j≠counter dep by tauto,show j≠ptr 45 by tauto,show j≠ptr 50 by tauto]
    · simp [row_zero,u,v,b,a,setI,setR,write,counter,ptr]; omega
    · simp [u,v,b,a,setI,setR,write,counter,ptr]; omega
    · intro j sj _; change write b.reals (b.ints (ptr 5)) 0 j=_
      rw [b5,write,if_neg (by simp [scratch] at sj; tauto)]; rfl
    · simp
    · simp [readR,realReg,u,v,setI,setR,write,dc]
  obtain ⟨t,c,et,inv⟩ := counted xs tape dep .comps body v k vc (fun i u => Slice s u dep i H q x hm)
    start (by
      intro i hi w wi _
      obtain ⟨t,c,et,_,cnt,inv⟩ := advance xs tape s w dep i (k-(i+1)) H q x hm L hi wi
      exact ⟨t,c,et,inv,cnt⟩)
  refine ⟨t,_,e1.seq et,inv,fun i => ?_,?_⟩
  · simpa [entry,i.isLt] using inv.scores i i.isLt
  · rw [inv.total,←Fin.sum_univ_eq_sum_range]
    simp [entry]

end SeparatedGMM.MachineEMScorePanel
