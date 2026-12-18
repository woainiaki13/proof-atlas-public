import SeparatedGMM.MachineSigns

/-! Compile fixed scalar formulas used by compact tensor contractions on
runtime-addressed arrays. Each temporary has a separate integer pointer and
real storage cell; input array elements may be anywhere outside that interval. -/
namespace SeparatedGMM.MachineScalar
open Machine MachineCompiler MachineInput MachineSigns

inductive Bin where | add | sub | mul

def Bin.val : Bin → ℝ → ℝ → ℝ | .add => (·+·) | .sub => (·-·) | .mul => (·*·)
def Bin.cmd (dst a b : ℕ) : Bin → Stmt
  | .add => .prim (.add dst a b) rfl
  | .sub => .prim (.sub dst a b) rfl
  | .mul => .prim (.mul dst a b) rfl

theorem Bin.exec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (dst a b : ℕ) (op : Bin) :
    Executes xs tape (op.cmd dst a b) s (setR s dst (op.val (realReg s a) (realReg s b))) 8 := by
  cases op <;> exact .prim rfl

inductive Expr (v : ℕ) where
  | rat (c : ℚ)
  | var (i : Fin v)
  | bin (op : Bin) (a b : Expr v)

def Expr.eval {v} (x : Fin v → ℝ) : Expr v → ℝ
  | .rat c => c
  | .var i => x i
  | .bin op a b => op.val (a.eval x) (b.eval x)

def Expr.width {v} : Expr v → ℕ
  | .rat _ | .var _ => 1
  | .bin _ a b => max a.width (b.width+1)

@[simp] theorem Expr.widthPos {v} (e : Expr v) : 0<e.width := by
  cases e <;> simp [Expr.width]

def Expr.cost {v} : Expr v → ℕ
  | .rat _ | .var _ => 16
  | .bin _ a b => a.cost + (b.cost + 8)

/-- The fixed syntax maps each input variable to a machine pointer register. -/
def compile {v} (inputs : Fin v → ℕ) (reg mem : ℕ) : Expr v → Stmt
  | .rat c => .seq (.prim (.iconst reg mem) rfl) (.prim (.literal reg c) rfl)
  | .var i => .seq (.prim (.iconst reg mem) rfl) (.prim (.copy reg (inputs i)) rfl)
  | .bin op a b => .seq (compile inputs reg mem a)
    (.seq (compile inputs (reg+1) (mem+1) b) (op.cmd reg reg (reg+1)))

def outside (base width j : ℕ) := j<base ∨ base+width≤j

structure Result (s t : State) (reg mem width : ℕ) (y : ℝ) : Prop where
  points : t.ints reg=mem
  value : t.reals mem=y
  ints : ∀ j, outside reg width j → t.ints j=s.ints j
  reals : ∀ j, outside mem width j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private theorem atom {s : State} (reg mem : ℕ) (y : ℝ) :
      let a := setI s reg mem
      let b := setR a reg y
      Result s b reg mem 1 y := by
  intro a b
  refine ⟨by simp [b,a,setI,setR,write],by simp [b,a,setI,setR,write],?_,?_,rfl,rfl,rfl⟩
  · intro j hj; unfold outside at hj
    simp [b,a,setR,setI,write,show j≠reg by omega]
  · intro j hj; unfold outside at hj
    simp [b,a,setR,setI,write,show j≠mem by omega]

theorem compileExec {v d n} (xs : List Bool) (tape : Tape d n) (inputs : Fin v → ℕ)
    (x : Fin v → ℝ) (e : Expr v) (reg mem : ℕ) (s : State)
    (regSpace : ∀ i, outside reg e.width (inputs i))
    (memSpace : ∀ i, outside mem e.width (s.ints (inputs i)))
    (vars : ∀ i, realReg s (inputs i)=x i) :
    ∃ t, Executes xs tape (compile inputs reg mem e) s t e.cost ∧ Result s t reg mem e.width (e.eval x) := by
  induction e generalizing s reg mem with
  | rat c =>
    let a := setI s reg mem
    have init : Executes xs tape (.prim (.iconst reg mem) rfl) s a 8 := .prim rfl
    have lit : Executes xs tape (.prim (.literal reg c) rfl) a (setR a reg c) 8 := by
      apply Executes.prim; simp [step,place,setR]
    exact ⟨_,init.seq lit,atom reg mem c⟩
  | var i =>
    let a := setI s reg mem
    have init : Executes xs tape (.prim (.iconst reg mem) rfl) s a 8 := .prim rfl
    have ex := regSpace i
    change inputs i<reg ∨ reg+1 ≤ inputs i at ex
    have ax : realReg a (inputs i)=x i := by simpa [realReg,a,setI,write,show inputs i≠reg by omega] using vars i
    have cp : Executes xs tape (.prim (.copy reg (inputs i)) rfl) a (setR a reg (x i)) 8 := by
      rw [←ax]; exact .prim rfl
    exact ⟨_,init.seq cp,atom reg mem _⟩
  | bin op a b ih ik =>
    have left (p j : ℕ) (hyp : outside p (max a.width (b.width+1)) j) : outside p a.width j := by
      unfold outside at *; omega
    have right (p j : ℕ) (hyp : outside p (max a.width (b.width+1)) j) : outside (p+1) b.width j := by
      unfold outside at *; omega
    obtain ⟨u,hu,ua⟩ := ih reg mem s (fun i=>left _ _ (regSpace i)) (fun i=>left _ _ (memSpace i)) vars
    have varpt (i) := ua.ints _ (left _ _ (regSpace i))
    have varv (i) : realReg u (inputs i)=x i := by
      change u.reals (u.ints (inputs i))=_
      rw [varpt,ua.reals _ (left _ _ (memSpace i))]
      exact vars i
    obtain ⟨w,hw,ub⟩ := ik (reg+1) (mem+1) u (fun i=>right _ _ (regSpace i))
      (fun i=> by rw [varpt]; exact right _ _ (memSpace i)) varv
    have wp : w.ints reg=mem := (ub.ints reg (Or.inl (by omega))).trans ua.points
    have vx : realReg w reg=a.eval x := by
      change w.reals (w.ints reg)=_
      rw [wp,ub.reals mem (Or.inl (by omega)),ua.value]
    have vy : realReg w (reg+1)=b.eval x := by simp [realReg,ub.points,ub.value]
    let t := setR w reg (op.val (realReg w reg) (realReg w (reg+1)))
    refine ⟨t,hu.seq (hw.seq (op.exec xs tape w reg reg (reg+1))),wp,?_,?_,?_,
      ub.samples.trans ua.samples,ub.coins.trans ua.coins,ub.output.trans ua.output⟩
    · simp [t,setR,write,wp,vx,vy,Expr.eval]
    · intro j h
      exact (ub.ints j (right _ _ h)).trans (ua.ints j (left _ _ h))
    · intro j h
      have aw := a.widthPos
      have ll := left _ _ h
      unfold outside at ll
      simp [t,setR,write,wp,show j≠mem by omega,ub.reals j (right _ _ h),ua.reals j (left _ _ h)]

end SeparatedGMM.MachineScalar
