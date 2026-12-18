import SeparatedGMM.MachineEMArith

/-! Execution rules for the two public countdowns and the pointer operations
used by the in-place EM row update. -/
namespace SeparatedGMM.EMUpdateControl
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineEMLoops MachineEMArith
variable {d n : ℕ} {xs : List Bool} {tape : Tape d n}

def Runs (xs : List Bool) (tape : Tape d n) (b : Block) (dep : ℕ) (s t : State) : Prop :=
  ∃ c, Executes xs tape (b.compile dep) s t c

theorem Runs.seq {a b : Block} {dep : ℕ} {s u t : State}
    (h : Runs xs tape a dep s u) (g : Runs xs tape b dep u t) : Runs xs tape (.seq a b) dep s t := by
  obtain ⟨c,ec⟩ := h; obtain ⟨e,ee⟩ := g
  exact ⟨_,ec.seq ee⟩

theorem Runs.done (s : State) (dep : ℕ) : Runs xs tape .skip dep s s := ⟨0,.skip _⟩

def many (l : List Block) := l.foldr Block.seq Block.skip

theorem Runs.manyAppend {l r : List Block} {dep : ℕ} {s u t : State}
    (h : Runs xs tape (many l) dep s u) (g : Runs xs tape (many r) dep u t) :
    Runs xs tape (many (l++r)) dep s t := by
  induction l generalizing s with
  | nil =>
    obtain ⟨_,e⟩ := h
    change Executes _ _ .skip _ _ _ at e
    cases e; exact g
  | cons b l ih =>
    obtain ⟨_,e⟩ := h
    change Executes _ _ (.seq _ _) _ _ _ at e
    cases e with
    | seq ea eb => exact (show Runs _ _ b dep _ _ from ⟨_,ea⟩).seq (ih ⟨_,eb⟩)

def move (s : State) (j v : ℕ) := setI s (ptr j) (s.ints (ptr v))
def bump (s : State) (j : ℕ) := setI s (ptr j) (s.ints (ptr j)+1)

theorem runsMove (s : State) (j v dep : ℕ) : Runs xs tape (.op (.move j v)) dep s (move s j v) := ⟨8,.prim rfl⟩
theorem runsBump (s : State) (j dep : ℕ) : Runs xs tape (.op (.bump j)) dep s (bump s j) := ⟨8,.prim rfl⟩
theorem runsCopy (s : State) (j v dep : ℕ) : Runs xs tape (.op (.copy j v)) dep s (storeR s j (readR s v)) := ⟨8,.prim rfl⟩
theorem runsLit (s : State) (j dep : ℕ) (q : ℚ) : Runs xs tape (.op (.literal j q)) dep s (storeR s j q) := by
  exact ⟨8,.prim rfl⟩

theorem requires (s : State) (dep j : ℕ) (hz : readR s 0=0) (hp : 0<readR s j) :
    Runs xs tape (.op (.requirePos j)) dep s (place s 1) := by
  have e : Executes xs tape (.prim (.literal zeroPtr 0) rfl) s (place s 1) 8 := by
    rw [← resetZero s hz]; apply Executes.prim; simp [step,place,setR]
  have ng : ¬(Guard.le (ptr j) zeroPtr).holds (place s 1) := by change ¬readR s j≤readR s 0; rw [hz]; exact hp.not_ge
  exact ⟨_, e.seq (.no ng (.skip _))⟩

theorem count {bound : Bound} {s : State} {dep L : ℕ} {body : Block}
    (boundEq : s.ints bound.reg=L) (P : ℕ → State → Prop) (ini : P 0 s)
    (counterFree : ∀ j a r,P j a → P j (setI a (counter dep) r))
    (next : ∀ j<L, ∀ a, P j a → ∃ b, Runs xs tape body (dep+1) a b ∧
      b.ints (counter dep)=a.ints (counter dep) ∧ P (j+1) b) :
    ∃ t, Runs xs tape (.bounded bound body) dep s t ∧ P L t := by
  let ctr := counter dep
  have loop (m j : ℕ) (a : State) (ct : a.ints ctr=m) (sz : j+m=L) (inv : P j a) :
      ∃ t c, Executes xs tape (countdown ctr (body.compile (dep+1))) a t c ∧ P L t := by
    induction m generalizing j a with
    | zero => exact ⟨a,8,.untilDone (g:=.zero _) ct,by simpa using sz ▸ inv⟩
    | succ m ih =>
      let b := setI a ctr m
      have dec : Executes xs tape (.prim (.dec ctr) rfl) a b 8 := by
        apply Executes.prim; simp [step,b,setI,place,ct]
      obtain ⟨v,⟨c,ev⟩,vc,vp⟩ := next j (by omega) b (counterFree j a m inv)
      have vct : v.ints ctr=m := vc.trans (by simp [b,ctr,setI,write])
      obtain ⟨t,e,ex,p⟩ := ih (j+1) v vct (by omega) vp
      have nz : ¬(Guard.zero ctr).holds a := by change a.ints ctr≠0; omega
      exact ⟨t,_,.untilIter nz (dec.seq ev) ex,p⟩
  let a := setI s ctr L
  have cp : Executes xs tape (.prim (.icopy ctr bound.reg) rfl) s a 8 := by
    apply Executes.prim; simp [step,a,place,setI,boundEq]
  obtain ⟨t,c,e,p⟩ := loop L 0 a (by simp [a,setI,write]) (by omega) (counterFree 0 s L ini)
  exact ⟨t,⟨_,cp.seq e⟩,p⟩

theorem ptr_ne_counter (i j : ℕ) : ptr i≠counter j := by unfold ptr counter; omega

/-- Integer cells other than the M-step's three cursors and its own nested counters. -/
def Protected (dep j : ℕ) := j≠ptr 45 ∧ j≠ptr 46 ∧ j≠ptr 49 ∧ ∀ m,dep≤m → j≠counter m
def IntFrame (dep : ℕ) (s t : State) := ∀ j,Protected dep j → t.ints j=s.ints j
theorem protected_ptr {dep i : ℕ} (h₁ : i≠45) (h₂ : i≠46) (h₃ : i≠49) : Protected dep (ptr i) :=
  ⟨by unfold ptr; omega, by unfold ptr; omega, by unfold ptr; omega, fun m _ => ptr_ne_counter i m⟩
theorem protected_low {dep j : ℕ} (h : j<180) : Protected dep j := by
  refine ⟨?_,?_,?_,fun m hm => ?_⟩ <;> simp only [ptr,counter] <;> omega
theorem protected_outer {dep : ℕ} : Protected (dep+1) (counter dep) := by
  refine ⟨?_,?_,?_,fun m hm => ?_⟩ <;> simp only [ptr,counter] <;> omega
theorem Protected.deeper {dep j : ℕ} (h : Protected dep j) : Protected (dep+1) j :=
  ⟨h.1,h.2.1,h.2.2.1,fun m hm => h.2.2.2 m (by omega)⟩
theorem IntFrame.fixed {dep : ℕ} {s t : State} (h : IntFrame dep s t) (f : Fixed s) : Fixed t :=
  fun v hv => (h _ (protected_ptr (by omega) (by omega) (by omega))).trans (f v hv)
theorem IntFrame.trans {dep : ℕ} {s u t : State} (h : IntFrame dep s u) (g : IntFrame dep u t) :
    IntFrame dep s t := fun j hj => (g j hj).trans (h j hj)

end SeparatedGMM.EMUpdateControl
