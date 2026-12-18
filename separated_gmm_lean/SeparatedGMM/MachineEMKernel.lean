import SeparatedGMM.MachineSigns
import SeparatedGMM.Refinement

/-! The strict EM radial kernel uses two loops of length H. The number 2^H
is built as a real by doubling, and is never used as an integer loop limit. -/
namespace SeparatedGMM.MachineEMKernel
open Machine MachineCompiler MachineInput MachineOutput MachineSigns

inductive Action where | double | square

def Action.val : Action → ℝ → ℝ
  | .double, x => x+x
  | .square, x => x*x

def Action.cmd (i : ℕ) : Action → Stmt
  | .double => .prim (.add i i i) rfl
  | .square => .prim (.mul i i i) rfl

def Action.iter (op : Action) : ℕ → ℝ → ℝ
  | 0, x => x
  | m+1, x => op.iter m (op.val x)

theorem iter_double (m : ℕ) (x : ℝ) : Action.double.iter m x=x*2^m := by
  induction m generalizing x with
  | zero => simp [Action.iter]
  | succ m ih => rw [Action.iter, ih]; simp only [Action.val,pow_succ]; ring

theorem iter_square (m : ℕ) (x : ℝ) : Action.square.iter m x=x^(2^m) := by
  induction m generalizing x with
  | zero => simp [Action.iter]
  | succ m ih =>
    rw [Action.iter,ih]
    change (x*x)^(2^m)=_
    rw [←sq,←pow_mul, pow_succ, Nat.mul_comm]

theorem actionExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (ptr : ℕ) (op : Action) :
    Executes xs tape (op.cmd ptr) s (setR s ptr (op.val (realReg s ptr))) 8 := by
  cases op <;> exact .prim rfl

structure Frame (s t : State) (ctr dst : ℕ) : Prop where
  ints : ∀ j, j≠ctr → t.ints j=s.ints j
  reals : ∀ j, j≠s.ints dst → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  inputPos : t.inputPos=s.inputPos
  output : t.outputRev=s.outputRev

theorem loopExec {d n} (xs : List Bool) (tape : Tape d n) (ctr dst : ℕ) (apart : dst≠ctr)
    (op : Action) (m : ℕ) (s : State) (count : s.ints ctr=m) :
    ∃ t, Executes xs tape (countdown ctr (op.cmd dst)) s t (32*m+8) ∧
      realReg t dst=op.iter m (realReg s dst) ∧ Frame s t ctr dst ∧ t.ints ctr=0 := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero ctr) count,rfl,⟨by simp,by simp,rfl,rfl,rfl,rfl⟩,count⟩
  | succ m ih =>
    let a := setI s ctr m
    let b := setR a dst (op.val (realReg a dst))
    have ha : Executes xs tape (.prim (.dec ctr) rfl) s a 8 := by
      apply Executes.prim; simp [step,place,a,setI,count]
    have pt : a.ints dst=s.ints dst := by simp [a,setI,write,apart]
    have nextval : realReg b dst=op.val (realReg s dst) := by
      simp [b,realReg,setR,write,a,setI,apart]
    obtain ⟨t,ht,tv,fr,zero⟩ := ih b (by simp [b,a,setR,setI,write])
    have nz : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    refine ⟨t,?_,by rw [tv,nextval]; rfl,?_,zero⟩
    · convert Executes.untilIter nz (ha.seq (actionExec xs tape a dst op)) ht using 1; omega
    · refine ⟨?_,?_,fr.samples,fr.coins,fr.inputPos,fr.output⟩
      · intro j hj; simpa [b,a,setR,setI,write,hj] using fr.ints j hj
      · intro j hj
        rw [fr.reals j (by simpa [b,setR,pt] using hj)]
        simp [b,setR,write,hj,a,setI,apart]

/-- Integer register H is preserved; ctr is its mutable copy. The other three
registers point to distinct real cells containing the result, argument, and
the rational literal one. The caller may choose the real addresses dynamically. -/
def kernel (H ctr dst arg one : ℕ) : Stmt :=
  .seq (.prim (.literal dst 1) rfl)
  (.seq (.prim (.icopy ctr H) rfl)
  (.seq (countdown ctr (Action.double.cmd dst))
  (.seq (.prim (.div dst arg dst) rfl)
  (.seq (.prim (.add dst one dst) rfl)
  (.seq (.prim (.div dst one dst) rfl)
  (.seq (.prim (.icopy ctr H) rfl) (countdown ctr (Action.square.cmd dst))))))))

noncomputable def value (H : ℕ) (u : ℝ) :=
  ((1+u/((2^H : ℕ):ℝ))⁻¹)^(2^H)

theorem divExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (dst x y : ℕ)
    (hy : realReg s y≠0) :
    Executes xs tape (.prim (.div dst x y) rfl) s (setR s dst (realReg s x/realReg s y)) 8 := by
  apply Executes.prim
  simpa [step,place,setR,realReg] using (by simpa [realReg] using hy : s.reals (s.ints y)≠0)

theorem kernelExec {d n} (xs : List Bool) (tape : Tape d n)
    (H ctr dst arg one : ℕ) (s : State) (m : ℕ) (u : ℝ)
    (hc : s.ints H=m) (hx : realReg s arg=u) (hu : 0≤u) (unit : realReg s one=1)
    (hh : H≠ctr) (hd : dst≠ctr) (ha : arg≠ctr) (ho : one≠ctr)
    (ad : s.ints arg≠s.ints dst) (od : s.ints one≠s.ints dst) :
    ∃ t, Executes xs tape (kernel H ctr dst arg one) s t (64*m+64) ∧
      realReg t dst=value m u ∧ Frame s t ctr dst ∧ t.ints ctr=0 := by
  let a := setR s dst 1
  let b := setI a ctr m
  have init : Executes xs tape (.prim (.literal dst 1) rfl) s a 8 := by
    apply Executes.prim; simp [a,setR,step,place]
  have cp : Executes xs tape (.prim (.icopy ctr H) rfl) a b 8 := by
    change Executes _ _ _ a (setI a ctr m) _; rw [←hc]; exact .prim rfl
  have bi (i : ℕ) (hi : i≠ctr) : b.ints i=s.ints i := by simp [b,a,setI,setR,write,hi]
  have bv : realReg b dst=1 := by simp [realReg,b,a,setI,setR,write,hd]
  obtain ⟨c,run1,cv,fr,zc⟩ := loopExec xs tape ctr dst hd .double m b (by simp [b,setI,write])
  have ci (i : ℕ) (hi : i≠ctr) := (fr.ints i hi).trans (bi i hi)
  have cr (j : ℕ) (hj : j≠s.ints dst) : c.reals j=s.reals j := by
    rw [fr.reals j (by rwa [bi dst hd])]
    simp [b,a,setR,setI,write,hj]
  have val : realReg c dst=(2:ℝ)^m := by simpa [bv,iter_double] using cv
  have src : realReg c arg=u := by simpa [realReg,ci arg ha,cr _ ad] using hx
  let e := setR c dst (realReg c arg/realReg c dst)
  let f := setR e dst (realReg e one+realReg e dst)
  let g := setR f dst (realReg f one/realReg f dst)
  let h := setI g ctr m
  have ec := divExec xs tape c dst arg dst (by rw [val]; positivity)
  have oc : realReg c one=1 := by simpa [realReg,ci one ho,cr _ od] using unit
  have sep : c.ints one≠c.ints dst := by rwa [ci one ho,ci dst hd]
  have oe : realReg e one=1 := by simpa [e,setR,realReg,write,sep] using oc
  have ve : realReg e dst=u/(2:ℝ)^m := by change write c.reals (c.ints dst) _ (c.ints dst)=_; simp [write,src,val]
  have of' : realReg f one=1 := by simpa [f,e,realReg,setR,write,sep] using oc
  have vf : realReg f dst=1+u/(2:ℝ)^m := by change write e.reals (e.ints dst) _ (e.ints dst)=_; simp [write,oe,ve]
  have fc : Executes xs tape (.prim (.add dst one dst) rfl) e f 8 := .prim rfl
  have gc := divExec xs tape f dst one dst (by rw [vf]; positivity)
  have hc' : Executes xs tape (.prim (.icopy ctr H) rfl) g h 8 := by
    have eq : g.ints H=m := (ci H hh).trans hc
    change Executes _ _ _ g (setI g ctr m) _; rw [←eq]; exact .prim rfl
  have hv : realReg h dst=(1+u/(2:ℝ)^m)⁻¹ := by
    change write f.reals (f.ints dst) _ (write g.ints ctr m dst)=_; simp [write,hd,g,setR,of',vf,one_div]
  obtain ⟨t,run2,tv,ft,zt⟩ := loopExec xs tape ctr dst hd .square m h (by simp [h,setI,write])
  refine ⟨t,?_,by simpa [iter_square,hv,value] using tv,?_,zt⟩
  · convert init.seq (cp.seq (run1.seq (ec.seq (fc.seq (gc.seq (hc'.seq run2)))))) using 1; omega
  · refine ⟨?_,?_,ft.samples.trans fr.samples,ft.coins.trans fr.coins,
      ft.inputPos.trans fr.inputPos,ft.output.trans fr.output⟩
    · intro j hj; simpa [h,g,f,e,setI,setR,write,hj,ci j hj] using ft.ints j hj
    · intro j hj
      have neq : j≠c.ints dst := by rwa [ci dst hd]
      rw [ft.reals j (by simpa [h,setI,write,hd,g,f,e,setR] using neq)]
      simp [h,g,f,e,setI,setR,write,neq,cr j hj]

theorem positive {H : ℕ} {u : ℝ} (hu : 0≤u) : 0<value H u := by
  unfold value; positivity

theorem bounded {H : ℕ} {u : ℝ} (hu : 0≤u) : value H u≤1 := by
  unfold value
  apply pow_le_one₀ (by positivity)
  apply (inv_le_one₀ (by positivity)).2
  linarith [show (0:ℝ)≤u/((2^H:ℕ):ℝ) by positivity]

theorem weighted_accuracy {H : ℕ} (hH : 2≤H) {u : ℝ} (hu : 0≤u) :
    (1+2*u)*|value H u-Real.exp (-u)| ≤ 100/((2^H:ℕ):ℝ) :=
  Refinement.dyadic_kernel_bound H hH u hu

end SeparatedGMM.MachineEMKernel
