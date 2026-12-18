import SeparatedGMM.MachineTrainingProducts
import SeparatedGMM.MachineGramWeight

/-! Accumulate one accepted physical observation into the stored empirical
covariance. The code computes both radial clipping factors, multiplies by
the inverse sample count, and updates every interleaved Hermitian entry. -/
noncomputable section
namespace SeparatedGMM.MachineGramUpdate
open Machine MachineInput MachineCompiler MachineSigns MachineGaussianBatch MachineTensorRow MachineTensorNetwork
open MachineBilinearCell MachineBilinearPlane MachineTrainingProducts TrainingArray

def route (src dst : ℕ) : List Assignment := [.copy 20 18,.copy 21 src,.copy 22 13,.copy 23 dst]
def clip (src dst : ℕ) := Stmt.seq (assignments (route src dst)) MachineClipGain.code

structure Frame (s t : State) (G : ℕ) : Prop where
  regs : ∀ j,j<20 ∨ (23<j ∧ j<50 ∧ j≠28) → t.ints j=s.ints j
  reals : ∀ j,30≤j → j≠G → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem clipAt {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (src dst X H G : ℕ) (x : Fin m → ℂ) (cap : ℝ)
    (sl : src<20) (dl : dst<20) (xp : s.ints src=X) (gp : s.ints dst=G) (hp : s.ints 13=H) (dim : s.ints 18=m)
    (lx : 30≤X) (lh : 30≤H) (lg : 30≤G) (vx : Vector s X x) (hcap : s.reals H=cap) (hn : 0≤cap) :
    ∃ t c, Executes xs tape (clip src dst) s t c ∧ c≤(MachineTensorNorm.stepCost+24)*m+144 ∧
      t.reals G=gain cap x ∧ Frame s t G := by
  let a := assigned s (route src dst)
  have ai (j : ℕ) (out : j<20 ∨ 23<j) : a.ints j=s.ints j := by
    simp [a,route,assigned,Assignment.act,setI,write,show j≠20 by omega,show j≠21 by omega,show j≠22 by omega,show j≠23 by omega]
  have p : a.ints 20=m ∧ a.ints 21=X ∧ a.ints 22=H ∧ a.ints 23=G := by
    simp [a,route,assigned,Assignment.act,setI,write,show src≠20 by omega,show dst≠20 by omega,show dst≠21 by omega,
      show dst≠22 by omega,dim,xp,hp,gp]
  obtain ⟨t,c,run,cb,val,ti,tr,ts,tc,to_⟩ := MachineClipGain.execute xs tape a X H G x cap p.1 p.2.1 p.2.2.1 p.2.2.2 lx lh lg vx hcap hn
  refine ⟨t,_,(assignmentsExec xs tape (route src dst) s).seq run,?_,val,⟨fun j hj=>(ti j (by omega) (by omega)).trans (ai j (by omega)),
    tr,ts,tc,to_⟩⟩
  change 8*4+c≤_; omega

def setup : List Assignment := [.copy 70 10,.copy 71 11,.copy 72 10,.copy 73 11,.copy 74 12,.copy 75 16,.copy 76 18,.copy 77 18]
def code := Stmt.seq (clip 10 14) (.seq (clip 11 15) (.seq MachineGramWeight.code (.seq (assignments setup) (MachineBilinearPlane.code gram))))
def cost (m : ℕ) := 2*((MachineTensorNorm.stepCost+24)*m+144)+104+((per gram m+24)*m+8)

structure Input (s : State) (m X Y O H G1 G2 G I : ℕ) : Prop where
  x : s.ints 10=X
  y : s.ints 11=Y
  out : s.ints 12=O
  cap : s.ints 13=H
  pos : s.ints 14=G1
  neg : s.ints 15=G2
  gain : s.ints 16=G
  inv : s.ints 17=I
  dim : s.ints 18=m

theorem execute {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (X Y O H G1 G2 G I : ℕ)
    (u v : Fin m → ℂ) (Z : Fin m → Fin m → ℂ) (cap invN : ℝ) (b : Input s m X Y O H G1 G2 G I)
    (lh : 30≤H) (li : 30 ≤ I) (l1 : H<G1) (l2 : I<G1) (g12 : G1<G2) (g2 : G2<G) (gx : G<X) (gy : G<Y)
    (safe : Safe X Y X Y O G m m) (xu : Vector s X u) (yv : Vector s Y v) (zm : plane s O Z)
    (hcap : s.reals H=cap) (hinv : s.reals I=invN) (hn : 0≤cap) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost m ∧
      plane t O (fun i j=>Z i j+gramValue (u i) (v i) (u j) (v j) ((1/2)*gain cap u*gain cap v*invN)) ∧
      (∀ j,j<20 ∨ (23<j ∧ j<50 ∧ j≠28) → t.ints j=s.ints j) ∧
      (∀ j,30≤j → j≠G1 → j≠G2 → j≠G → j<O ∨ O+2*(m*m)≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  obtain ⟨a,ac,arun,ab,va,fa⟩ := clipAt xs tape s 10 14 X H G1 u cap (by decide) (by decide) b.x b.pos b.cap b.dim
    safe.la lh (by omega) xu hcap hn
  have ay : Vector a Y v := by intro j; unfold cell atCell; rw [fa.reals _ (by omega) (by omega),fa.reals _ (by omega) (by omega)]; exact yv j
  obtain ⟨v',vc,vrun,vb,vg,fv⟩ := clipAt xs tape a 11 15 Y H G2 v cap (by decide) (by decide)
    ((fa.regs _ (by decide)).trans b.y) ((fa.regs _ (by decide)).trans b.neg) ((fa.regs _ (by decide)).trans b.cap)
    ((fa.regs _ (by decide)).trans b.dim) safe.lb lh (by omega) ay ((fa.reals _ lh (by omega)).trans hcap) hn
  have vi (j : ℕ) (h : j<20 ∨ (23<j ∧ j<50 ∧ j≠28)) := (fv.regs j h).trans (fa.regs j h)
  have vv (j : ℕ) (h : 30≤j) (n1 : j≠G1) (n2 : j≠G2) := (fv.reals j h n2).trans (fa.reals j h n1)
  have ri : v'.ints 17=I := (vi _ (by decide)).trans b.inv
  obtain ⟨c,crun,cg,ci,cr,cs,cc,co⟩ := MachineGramWeight.execute xs tape v' G (gain cap u) (gain cap v) invN
    ((vi _ (by decide)).trans b.gain) (by omega) (by omega) (by omega)
    (by change v'.reals (v'.ints 14)=_; rw [vi _ (by decide),b.pos,fv.reals _ (by omega) (by omega),va])
    (by change v'.reals (v'.ints 15)=_; rw [vi _ (by decide),b.neg,vg])
    (by change v'.reals (v'.ints 17)=_; rw [ri,vv _ li (by omega) (by omega),hinv])
  let w := assigned c setup
  have wi (j : ℕ) (h : j<20 ∨ (23<j ∧ j<50 ∧ j≠28)) : w.ints j=s.ints j := by
    have less (k : ℕ) (hk : 70≤k) : j≠k := by omega
    simp [w,setup,assigned,Assignment.act,setI,write,less 70 (by decide),less 71 (by decide),less 72 (by decide),
      less 73 (by decide),less 74 (by decide),less 75 (by decide),less 76 (by decide),less 77 (by decide),ci j (by omega),vi j h]
  have keep (j : ℕ) (lj : 30≤j) (n1 : j≠G1) (n2 : j≠G2) (ng : j≠G) : w.reals j=s.reals j :=
    (cr j lj ng).trans (vv j lj n1 n2)
  have pastG (j : ℕ) (gt : G<j) : w.reals j=s.reals j := keep _ (by omega) (by omega) (by omega) (by omega)
  have copyCell (j : ℕ) (gt : G<j) : atCell w j=atCell s j := by unfold atCell; rw [pastG _ gt,pastG _ (by omega)]
  have wc (j : ℕ) (h : j<20) : c.ints j=s.ints j := (ci j (by omega)).trans (vi j (Or.inl h))
  have bank : Bank w X Y X Y O G m := by
    constructor <;> simp [w,setup,assigned,Assignment.act,setI,write,wc 10 (by decide),wc 11 (by decide),wc 12 (by decide),
      wc 16 (by decide),wc 18 (by decide),b.x,b.y,b.out,b.gain,b.dim]
  have count : w.ints 76=m := by simp [w,setup,assigned,Assignment.act,setI,write,wc 18 (by decide),b.dim]
  obtain ⟨t,trun,planeVal,ft⟩ := gramExec xs tape w X Y O G u v Z _ bank safe count
    (by intro i; rw [cell,copyCell _ (by omega)]; exact xu i) (by intro i; rw [cell,copyCell _ (by omega)]; exact yv i)
    (by intro i j; rw [cell,copyCell _ (by have := safe.rg; omega)]; exact zm i j) cg
  refine ⟨t,_,arun.seq (vrun.seq (crun.seq ((assignmentsExec xs tape setup c).seq trun))),?_,planeVal,
    fun j h=>(ft.regs j (by omega)).trans (wi j h),fun j lj n1 n2 ng outside=>(ft.reals j lj outside).trans (keep j lj n1 n2 ng),
    ft.samples.trans (cs.trans (fv.samples.trans fa.samples)),ft.coins.trans (cc.trans (fv.coins.trans fa.coins)),
    ft.output.trans (co.trans (fv.output.trans fa.output))⟩
  unfold cost
  change ac+(vc+(40+(8*8+_)))≤_; omega

end SeparatedGMM.MachineGramUpdate
