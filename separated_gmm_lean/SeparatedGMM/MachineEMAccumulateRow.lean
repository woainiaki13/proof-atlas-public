import SeparatedGMM.MachineEMMomentScan
import SeparatedGMM.MachineEMLayout
import SeparatedGMM.MachineEMScorePanel

/-! A complete A/B/C update of one component row from one observed point, using
the score and denominator supplied by the preceding E-step. -/
namespace SeparatedGMM.MachineEMAccumulateRow
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith MachineEMLayout
variable {d n : ℕ}

def massOps : List Scalar := [.div 10 50 5,.plus 46 46 10]
def init : Block := .seq (scalePointer 49 45) (.seq (.op (.copy 12 49))
  (.seq (.op (.move 48 45)) (.seq (.op (.bump 48)) (.seq (.op (.move 47 42))
  (.seq (.op (.literal 7 0)) (.seq (command massOps) (.op (.bump 46))))))))
def finalize : Block := .seq (command MachineEMMomentCell.radial)
  (.seq (.op (.bump 46)) MachineEMScorePanel.bump)
def code := Block.seq init (.seq MachineEMMomentScan.code finalize)

def P (s : State) (i : ℕ) := s.ints (ptr i)
noncomputable def weight (s : State) := readR s 50/readR s 5
noncomputable def z (s : State) (d j : ℕ) :=
  (s.reals (P s 42+j)-s.reals (P s 45+1+j))/s.reals (P s 45+1+d)

structure Layout (s : State) (d : ℕ) : Prop where
  fixed : Fixed s
  dim : s.ints 0=d
  zero : readR s 0=0
  den : 0<readR s 5
  scale : 0<s.reals (P s 45+1+d)
  old : 22<P s 45
  stat : P s 45+1+d<P s 46
  obs : P s 46+1+d<P s 42
  score : P s 42+d≤P s 50

def iscratch (dep : ℕ) := [counter dep,ptr 45,ptr 46,ptr 47,ptr 48,ptr 49,ptr 50]
def scratch := [6,7,10,12,15]

structure Ready (s v : State) (d dep : ℕ) : Prop where
  ints : ∀ j,j≠counter dep → j≠ptr 46 → j≠ptr 47 → j≠ptr 48 → j≠ptr 49 → v.ints j=s.ints j
  fixed : Fixed v
  stat : P v 46=P s 46+1
  obs : P v 47=P s 42
  mean : P v 48=P s 45+1
  scalePtr : P v 49=P s 45+1+d
  scalar : readR v 12=s.reals (P s 45+1+d)
  resp : readR v 10=weight s
  zero : readR v 0=0
  radius : readR v 7=0
  mass : v.reals (P s 46)=s.reals (P s 46)+weight s
  memory : ∀ j,j∉scratch → j≠P s 46 → v.reals j=s.reals j

theorem prepare (xs : List Bool) (tape : Tape d n) (s : State) (dep : ℕ) (L : Layout s d) :
    ∃ v c, Executes xs tape (init.compile dep) s v c ∧ Ready s v d dep := by
  obtain ⟨a,ea,a49,ai,ad⟩ := scalePtrExec xs tape s dep 49 45 L.dim
  let b := setR a (ptr 12) (realReg a (ptr 49))
  let c := setI b (ptr 48) (b.ints (ptr 45))
  let e := setI c (ptr 48) (c.ints (ptr 48)+1)
  let g := setI e (ptr 47) (e.ints (ptr 42))
  let h := setR g (ptr 7) 0
  let u := MachineEMArith.run h massOps
  let v := setI u (ptr 46) (u.ints (ptr 46)+1)
  have eb : Executes xs tape (.prim (.copy (ptr 12) (ptr 49)) rfl) a b 8 := .prim rfl
  have ec : Executes xs tape (.prim (.icopy (ptr 48) (ptr 45)) rfl) b c 8 := .prim rfl
  have ee : Executes xs tape (.prim (.inc (ptr 48)) rfl) c e 8 := .prim rfl
  have eg : Executes xs tape (.prim (.icopy (ptr 47) (ptr 42)) rfl) e g 8 := .prim rfl
  have eh : Executes xs tape (.prim (.literal (ptr 7) 0) rfl) g h 8 := by
    apply Executes.prim; simp [h,setR,step,place]
  have dc (j : ℕ) : ptr j≠counter dep := by unfold ptr counter; omega
  have aPtr (j : ℕ) (ne : j≠49) : a.ints (ptr j)=P s j := ai _ (dc _ ) (by unfold ptr; omega)
  have hPtr (j : ℕ) (h47 : j≠47) (h48 : j≠48) : h.ints (ptr j)=a.ints (ptr j) := by
    simp [h,g,e,c,b,setI,setR,write,show ptr j≠ptr 47 by unfold ptr; omega,
      show ptr j≠ptr 48 by unfold ptr; omega]
  have hf : Fixed h := fun j hj => (hPtr _ (by omega) (by omega)).trans
    ((aPtr _ (by omega)).trans (L.fixed _ hj))
  have af (j : ℕ) (hj : j≤22) : a.ints (ptr j)=j := (aPtr _ (by omega)).trans (L.fixed _ hj)
  have hr (j : ℕ) (h7 : j≠7) (h12 : j≠12) : h.reals j=s.reals j := by
    change write (write a.reals (a.ints (ptr 12)) _) (g.ints (ptr 7)) _ j=_
    have g7 : g.ints (ptr 7)=7 := hf 7 (by decide)
    rw [g7,af 12 (by decide),write,if_neg h7,write,if_neg h12,ad.1]
  have hs : readR h 12=s.reals (P s 45+1+d) := by
    have g7 : g.ints (ptr 7)=7 := hf 7 (by decide)
    change write (write a.reals (a.ints (ptr 12)) _) (g.ints (ptr 7)) _ (h.ints (ptr 12))=_
    rw [g7,af 12 (by decide),hf 12 (by decide),write,if_neg (by decide),write,if_pos rfl]
    exact congrFun ad.1 _ |>.trans (congrArg s.reals a49)
  have r0 (j : ℕ) (hj : j≤22) (h7 : j≠7) (h12 : j≠12) : readR h j=readR s j := by
    unfold readR realReg; rw [hf j hj,L.fixed j hj,hr _ h7 h12]
  have hid (j : ℕ) (h47 : j≠47) (h48 : j≠48) (h49 : j≠49) : h.ints (ptr j)=P s j :=
    (hPtr j h47 h48).trans (aPtr j h49)
  have lo := L.old
  have st := L.stat
  have ob := L.obs
  have sc := L.score
  have h50 : readR h 50=readR s 50 := by change h.reals (h.ints (ptr 50))=s.reals (P s 50)
                                         rw [hid 50 (by decide) (by decide) (by decide),hr _ (by omega) (by omega)]
  have h46 : h.ints (ptr 46)=P s 46 := hid 46 (by decide) (by decide) (by decide)
  have z0 := (r0 0 (by decide) (by decide) (by decide)).trans L.zero
  have vld : Valid h massOps := by simp [massOps,Valid,Scalar.valid,z0,r0 5 (by decide) (by decide) (by decide),L.den]
  obtain ⟨eu,ex,_⟩ := runExec xs tape massOps h dep vld
  have ui : u.ints=h.ints := sameInts .. 
  have ev : Executes xs tape (.prim (.inc (ptr 46)) rfl) u v 8 := .prim rfl
  have vi (j : ℕ) (h46' : j≠46) : v.ints (ptr j)=h.ints (ptr j) := by
    simp [v,setI,write,ui,show ptr j≠ptr 46 by unfold ptr; omega]
  have same (j : ℕ) (h10 : j≠10) (hst : j≠P s 46) : v.reals j=h.reals j := by
    change u.reals j=h.reals j
    apply runKeeps
    intro o ho; simp [massOps] at ho; rcases ho with rfl|rfl <;> simp [Scalar.dst,hf 10 (by decide),h46,h10,hst]
  have vf : Fixed v := fun j hj => (vi _ (by omega)).trans (hf j hj)
  refine ⟨v,_,ea.seq (eb.seq (ec.seq (ee.seq (eg.seq (eh.seq (ex.seq ev)))))),?_⟩
  constructor
  · intro j jc j46 j47 j48 j49
    change write u.ints (ptr 46) _ j=_
    rw [write,if_neg j46,ui]
    simp [h,g,e,c,b,setR,setI,write,j47,j48,ai j jc j49]
  · exact vf
  · simp [P,v,setI,write,ui,h46]
  · change v.ints (ptr 47)=_; rw [vi 47 (by decide)]
    simp [h,g,e,c,b,setR,setI,write,ptr,show a.ints (180+2*42)=P s 42 from aPtr 42 (by decide)]
  · change v.ints (ptr 48)=_; rw [vi 48 (by decide)]
    simp [h,g,e,c,b,setR,setI,write,ptr,show a.ints (180+2*45)=P s 45 from aPtr 45 (by decide)]
  · change v.ints (ptr 49)=_; rw [vi 49 (by decide),hPtr 49 (by decide) (by decide)]; exact a49
  · change v.reals (v.ints (ptr 12))=_
    rw [vf 12 (by decide),same 12 (by decide) (by omega)]
    simpa [readR,realReg,hf 12 (by decide)] using hs
  · change u.reals (v.ints (ptr 10))=_
    rw [vf 10 (by decide)]
    change write (write h.reals (h.ints (ptr 10)) _) (h.ints (ptr 46)) _ 10=_
    simp [write,h46,hf 10 (by decide),show 10≠P s 46 by omega,h50,r0 5 (by decide) (by decide) (by decide),weight]
  · change v.reals (v.ints (ptr 0))=_
    rw [vf 0 (by decide),same 0 (by decide) (by omega)]
    simpa [readR,realReg,hf 0 (by decide)] using z0
  · change v.reals (v.ints (ptr 7))=_
    rw [vf 7 (by decide),same 7 (by decide) (by omega)]
    change write g.reals (g.ints (ptr 7)) 0 7=_
    have g7 : g.ints (ptr 7)=7 := hf 7 (by decide)
    simp [write,g7]
  · change write (write h.reals (h.ints (ptr 10)) _) (h.ints (ptr 46)) _ (P s 46)=_
    rw [h46,write,if_pos rfl]
    simp [Scalar.run,read_store,hf 10 (by decide),h46,show P s 46≠10 by omega,h50,
      r0 5 (by decide) (by decide) (by decide),weight]
    change h.reals (h.ints (ptr 46))=_; rw [h46,hr _ (by omega) (by omega)]
  · intro j safe jst; simp [scratch] at safe
    exact (same j (by tauto) jst).trans (hr j (by tauto) (by tauto))

structure Result (s w : State) (d dep : ℕ) : Prop where
  ints : ∀ j,j∉iscratch dep → w.ints j=s.ints j
  nextOld : P w 45=P s 45+1+d+1
  nextStat : P w 46=P s 46+1+d+1
  nextScore : P w 50=P s 50+1
  mass : w.reals (P s 46)=s.reals (P s 46)+weight s
  first : ∀ j : Fin d,w.reals (P s 46+1+j)=s.reals (P s 46+1+j)+weight s*z s d j
  second : w.reals (P s 46+1+d)=s.reals (P s 46+1+d)+weight s*(∑ j : Fin d,(z s d j)^2)
  memory : ∀ j,j∉scratch → (j<P s 46 ∨ P s 46+1+d<j) → w.reals j=s.reals j

set_option maxHeartbeats 2000000 in
theorem execute (xs : List Bool) (tape : Tape d n) (s : State) (dep : ℕ) (L : Layout s d) :
    ∃ w c, Executes xs tape (code.compile dep) s w c ∧ Result s w d dep := by
  obtain ⟨v,c,ev,R⟩ := prepare xs tape s dep L
  have dc (j : ℕ) : ptr j≠counter dep := by unfold ptr counter; omega
  have lo := L.old
  have st := L.stat
  have ob := L.obs
  have sc := L.score
  have stat := R.stat
  have obs := R.obs
  have mean := R.mean
  have sv (j : ℕ) (h46 : j≠46) (h47 : j≠47) (h48 : j≠48) (h49 : j≠49) :
      P v j=P s j := R.ints _ (dc _) (by unfold ptr; omega) (by unfold ptr; omega)
        (by unfold ptr; omega) (by unfold ptr; omega)
  have vd : v.ints 0=d := (R.ints 0 (by unfold counter; omega) (by decide) (by decide) (by decide) (by decide)).trans L.dim
  have VL : MachineEMMomentScan.Layout v d :=
    ⟨by change 22<P v 46; omega,by change 22<P v 47; omega,by change 22<P v 48; omega,
      Or.inr (by change P v 46+d≤P v 47; omega),Or.inl (by change P v 48+d≤P v 46; omega)⟩
  obtain ⟨u,e,eu,_,S⟩ := MachineEMMomentScan.scan xs tape v dep R.fixed R.zero (R.scalar ▸ L.scale) vd VL
  have ui (j : ℕ) (h46 : j≠46) (h47 : j≠47) (h48 : j≠48) : P u j=P v j :=
    S.ints _ (dc _) (by unfold ptr; omega) (by unfold ptr; omega) (by unfold ptr; omega)
  have uf : Fixed u := fun j hj => (ui j (by omega) (by omega) (by omega)).trans (R.fixed _ hj)
  have us : P u 46=P s 46+1+d := (S.cursor 46 (by decide)).trans (by change P v 46+d=_; rw [stat])
  have mem (j : ℕ) (h6 : j≠6) (h7 : j≠7) (h15 : j≠15) (outside : j<P s 46+1 ∨ P s 46+1+d≤j) :
      u.reals j=v.reals j := S.memory j h6 h7 h15 (by change j<P v 46 ∨ P v 46+d≤j; rwa [stat])
  have high (j : ℕ) (hj : 22<j) : j∉scratch := by simp [scratch]; omega
  have zz (j : Fin d) : MachineEMMomentScan.zc v j=z s d j := by
    change (v.reals (P v 47+j)-v.reals (P v 48+j))/readR v 12=_
    rw [obs,mean,R.scalar,R.memory _ (high _ (by omega)) (by omega),
      R.memory _ (high _ (by omega)) (by omega)]
    rfl
  have rad : readR u 7=∑ j : Fin d,(z s d j)^2 := by
    rw [S.radius,R.radius,zero_add,←Fin.sum_univ_eq_sum_range]
    simp only [zz]
  have wt : readR u 10=weight s := by
    change u.reals (u.ints (ptr 10))=_
    rw [uf 10 (by decide),mem 10 (by decide) (by decide) (by decide) (by omega)]
    simpa [readR,realReg,R.fixed 10 (by decide)] using R.resp
  obtain ⟨ok,radial⟩ := MachineEMMomentCell.radialSpec u uf (by change 22<P u 46; omega)
  let a := MachineEMArith.run u MachineEMMomentCell.radial
  let b := setI a (ptr 46) (a.ints (ptr 46)+1)
  let g := setI b (ptr 50) (b.ints (ptr 50)+1)
  let h := setI g (ptr 45) (g.ints (ptr 49))
  let w := setI h (ptr 45) (h.ints (ptr 45)+1)
  obtain ⟨g0,eg,_⟩ := runExec xs tape MachineEMMomentCell.radial u dep ok
  have ea : Executes xs tape (.prim (.inc (ptr 46)) rfl) a b 8 := .prim rfl
  have eb : Executes xs tape (.prim (.inc (ptr 50)) rfl) b g 8 := .prim rfl
  have eh : Executes xs tape (.prim (.icopy (ptr 45) (ptr 49)) rfl) g h 8 := .prim rfl
  have ew : Executes xs tape (.prim (.inc (ptr 45)) rfl) h w 8 := .prim rfl
  have ai : a.ints=u.ints := sameInts ..
  have wi (j : ℕ) (h45 : j≠ptr 45) (h46 : j≠ptr 46) (h50 : j≠ptr 50) : w.ints j=u.ints j := by
    simp [w,h,g,b,setI,write,h45,h46,h50,ai]
  have wr (j : ℕ) (h15 : j≠15) (neq : j≠P s 46+1+d) : w.reals j=u.reals j := by
    change a.reals j=u.reals j
    apply runKeeps
    intro op hop; simp [MachineEMMomentCell.radial] at hop
    rcases hop with rfl|rfl <;> simp [Scalar.dst,uf 15 (by decide),show u.ints (ptr 46)=_ from us,h15,neq]
  have f49 : P u 49=P s 45+1+d := (ui 49 (by decide) (by decide) (by decide)).trans R.scalePtr
  have f50 : P u 50=P s 50 := (ui 50 (by decide) (by decide) (by decide)).trans
    (sv 50 (by decide) (by decide) (by decide) (by decide))
  refine ⟨w,_,ev.seq (eu.seq (eg.seq (ea.seq (eb.seq (eh.seq ew))))),?_⟩
  constructor
  · intro j jc
    simp only [iscratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at jc
    rw [wi j (by tauto) (by tauto) (by tauto),S.ints j (by tauto) (by tauto) (by tauto) (by tauto),
      R.ints j (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)]
  · simp [P,w,h,g,b,setI,write,ai,ptr,show u.ints (180+2*49)=_ from f49]
  · simp [P,w,h,g,b,setI,write,ai,ptr,show u.ints (180+2*46)=_ from us]
  · simp [P,w,h,g,b,setI,write,ai,ptr,show u.ints (180+2*50)=_ from f50]
  · rw [wr _ (by omega) (by omega),mem _ (by omega) (by omega) (by omega) (by omega),R.mass]
  · intro j
    rw [wr _ (by omega) (by omega),←stat]
    change u.reals (MachineEMMomentScan.base v 46+j)=_
    rw [S.updated j j.isLt,R.resp,zz j]
    change v.reals (P v 46+j)+_=_
    rw [stat,R.memory _ (high _ (by omega)) (by omega)]
  · change a.reals (P s 46+1+d)=_
    change a.reals (a.ints (ptr 46))=_ at radial
    rw [ai,show u.ints (ptr 46)=_ from us,wt,rad] at radial
    rw [radial]
    change u.reals (P u 46)+_=_ 
    rw [us,mem _ (by omega) (by omega) (by omega) (by omega),
      R.memory _ (high _ (by omega)) (by omega)]
  · intro j sj outside
    have h6 : j≠6 := by simp [scratch] at sj; tauto
    have h7 : j≠7 := by simp [scratch] at sj; tauto
    have h15 : j≠15 := by simp [scratch] at sj; tauto
    rw [wr j h15 (by omega),mem j h6 h7 h15 (by omega),R.memory j sj (by omega)]

end SeparatedGMM.MachineEMAccumulateRow
