import SeparatedGMM.MachineLoop
import SeparatedGMM.MachineGaussianBatch
import SeparatedGMM.BasinInitialization

/-! Literal arithmetic programs for the original-space pilot. Each guarded real
block runs at fixed indirect integer pointers and leaves both random streams intact. -/
noncomputable section
namespace SeparatedGMM.MachineBasin
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch

/-- All operands are indirect real pointers. A conditional observes two current
real values and returns the exact state of the chosen branch. -/
inductive RealOp where
  | lit (z : ℕ) (v : ℚ) | cp (z x : ℕ) | add (z x y : ℕ) | sub (z x y : ℕ) | mul (z x y : ℕ)
  | div (z x y : ℕ) | root (z x : ℕ)

def RealOp.code : RealOp → Stmt
  | .lit z v => .prim (.literal z v) rfl | .cp z x => .prim (.copy z x) rfl
  | .add z x y => .prim (.add z x y) rfl | .sub z x y => .prim (.sub z x y) rfl
  | .mul z x y => .prim (.mul z x y) rfl | .div z x y => .prim (.div z x y) rfl
  | .root z x => .prim (.sqrt z x) rfl

def RealOp.eval (s : State) : RealOp → State
  | .lit z v => setR s z v | .cp z x => setR s z (realReg s x)
  | .add z x y => setR s z (realReg s x+realReg s y)
  | .sub z x y => setR s z (realReg s x-realReg s y)
  | .mul z x y => setR s z (realReg s x*realReg s y)
  | .div z x y => setR s z (realReg s x/realReg s y)
  | .root z x => setR s z (Real.sqrt (realReg s x))

def RealOp.ok (s : State) : RealOp → Prop
  | .div _ _ y => realReg s y ≠ 0
  | .root _ x => 0 ≤ realReg s x
  | _ => True

theorem RealOp.exec {d n} (xs : List Bool) (tape : Tape d n) (i : RealOp) (s : State)
    (ok : i.ok s) : Executes xs tape i.code s (i.eval s) 8 := by
  cases i <;> apply Executes.prim
  all_goals first | rfl | simpa [step,place,RealOp.eval,setR,realReg,not_lt] using ok

inductive RBlock where
  | ops (a : List RealOp) | seq (a b : RBlock) | le (x y : ℕ) (yes no : RBlock)

def ops : List RealOp → Stmt
  | [] => .skip | a::l => .seq a.code (ops l)
def evalOps (s : State) : List RealOp → State
  | [] => s | a::l => evalOps (a.eval s) l
def validOps (s : State) : List RealOp → Prop
  | [] => True | a::l => a.ok s ∧ validOps (a.eval s) l

def RBlock.compile : RBlock → Stmt
  | .ops l => MachineBasin.ops l | .seq a b => .seq a.compile b.compile
  | .le x y a b => .branch (.le x y) a.compile b.compile

def RBlock.run (s : State) : RBlock → State
  | .ops l => evalOps s l | .seq a b => b.run (a.run s)
  | .le x y a b => if realReg s x ≤ realReg s y then a.run s else b.run s

def RBlock.valid (s : State) : RBlock → Prop
  | .ops l => validOps s l | .seq a b => a.valid s ∧ b.valid (a.run s)
  | .le x y a b => if realReg s x ≤ realReg s y then a.valid s else b.valid s

def RBlock.cap : RBlock → ℕ
  | .ops l => 8*l.length | .seq a b => a.cap+b.cap | .le _ _ a b => 16+max a.cap b.cap

theorem opsExec {d n} (xs : List Bool) (tape : Tape d n) (l : List RealOp) (s : State)
    (ok : validOps s l) : Executes xs tape (ops l) s (evalOps s l) (8*l.length) := by
  induction l generalizing s with
  | nil => exact .skip _
  | cons a l ih =>
    exact (by simpa [Nat.mul_add,Nat.add_comm] using (a.exec xs tape s ok.1).seq (ih _ ok.2))

theorem RBlock.exec {d n} (xs : List Bool) (tape : Tape d n) (b : RBlock) (s : State)
    (ok : b.valid s) : ∃ c, Executes xs tape b.compile s (b.run s) c ∧ c≤b.cap := by
  induction b generalizing s with
  | ops l => exact ⟨_,opsExec xs tape l s ok,le_rfl⟩
  | seq a b ha hb =>
    obtain ⟨_,ex,bc⟩ := ha s ok.1
    obtain ⟨_,ey,cc⟩ := hb (a.run s) ok.2
    exact ⟨_,ex.seq ey,Nat.add_le_add bc cc⟩
  | le x y a b ha hb =>
    by_cases t : realReg s x≤realReg s y
    · obtain ⟨cost,ex,bc⟩ := ha s (by simpa [valid,t] using ok)
      refine ⟨8+cost,?_,?_⟩
      · simpa only [RBlock.compile,RBlock.run,if_pos t] using
          Executes.yes (b:=b.compile) (show (Guard.le x y).holds s from t) ex
      · dsimp [cap]; omega
    · obtain ⟨cost,ex,bc⟩ := hb s (by simpa [valid,t] using ok)
      refine ⟨8+cost+8,?_,?_⟩
      · simpa only [RBlock.compile,RBlock.run,if_neg t] using
          Executes.no (a:=a.compile) (show ¬(Guard.le x y).holds s from t) ex
      · dsimp [cap]; omega

def RealOp.dest : RealOp → ℕ
  | .lit z _ | .cp z _ | .add z _ _ | .sub z _ _ | .mul z _ _ | .div z _ _ | .root z _ => z

def RBlock.writes : RBlock → List ℕ
  | .ops l => l.map RealOp.dest | .seq a b | .le _ _ a b => a.writes ++ b.writes

structure Stable (s t : State) : Prop where
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev
  input : t.inputPos=s.inputPos

theorem Stable.trans {s t u : State} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.samples.trans a.samples,b.coins.trans a.coins,b.output.trans a.output,b.input.trans a.input⟩
theorem Stable.refl (s : State) : Stable s s := ⟨rfl,rfl,rfl,rfl⟩
theorem RealOp.stable (a : RealOp) (s : State) : Stable s (a.eval s) := by
  cases a <;> exact ⟨rfl,rfl,rfl,rfl⟩
theorem RealOp.ints (a : RealOp) (s : State) : (a.eval s).ints=s.ints := by cases a <;> rfl
theorem RealOp.other (a : RealOp) (s : State) (j : ℕ) (hj : j≠s.ints a.dest) :
    (a.eval s).reals j=s.reals j := by
  cases a <;> simp_all [RealOp.eval,setR,write,RealOp.dest]

theorem opsFrame (l : List RealOp) (s : State) :
    (evalOps s l).ints=s.ints ∧ Stable s (evalOps s l) ∧
      ∀ j, (∀ a∈l, j≠s.ints a.dest) → (evalOps s l).reals j=s.reals j := by
  induction l generalizing s with
  | nil => exact ⟨rfl,.refl _,fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨i,b,f⟩ := ih (a.eval s)
    exact ⟨i.trans (a.ints s),(a.stable s).trans b,fun j h =>
      (f j (fun z hz => by rw [a.ints]; exact h z (List.mem_cons_of_mem _ hz))).trans
        (a.other s j (h a List.mem_cons_self))⟩

theorem RBlock.frame (b : RBlock) (s : State) :
    (b.run s).ints=s.ints ∧ Stable s (b.run s) ∧
      ∀ j, (∀ a∈b.writes, j≠s.ints a) → (b.run s).reals j=s.reals j := by
  induction b generalizing s with
  | ops l =>
    obtain ⟨i,t,r⟩ := opsFrame l s
    exact ⟨i,t,fun j h => r j (fun a ha => h a.dest (List.mem_map.mpr ⟨a,ha,rfl⟩))⟩
  | seq a b ha hb =>
    obtain ⟨ia,sa,ra⟩ := ha s
    obtain ⟨ib,sb,rb⟩ := hb (a.run s)
    exact ⟨ib.trans ia,sa.trans sb,fun j h => (rb j fun x hx => by
      rw [ia]; exact h x (List.mem_append_right _ hx)).trans
      (ra j fun x hx => h x (List.mem_append_left _ hx))⟩
  | le x y a b ha hb =>
    dsimp only [run,writes]; split
    · obtain ⟨i,ss,r⟩ := ha s
      exact ⟨i,ss,fun j h => r j (fun x hx => h x (List.mem_append_left _ hx))⟩
    · obtain ⟨i,ss,r⟩ := hb s
      exact ⟨i,ss,fun j h => r j (fun x hx => h x (List.mem_append_right _ hx))⟩

/-- A loop with branch-dependent instruction costs bounded by a public number. -/
theorem finiteLoop {d n} (xs : List Bool) (tape : Tape d n) (body : Stmt) (ctr m C : ℕ)
    (inv : ℕ → State → Prop)
    (step : ∀ i<m, ∀ s, inv i s → s.ints ctr=m-i →
      ∃ t c, Executes xs tape body (setI s ctr (m-(i+1))) t c ∧ c≤C ∧ inv (i+1) t ∧ t.ints ctr=m-(i+1)) :
    ∀ i≤m, ∀ s, inv i s → s.ints ctr=m-i → ∃ t c,
      Executes xs tape (countdown ctr body) s t c ∧ c≤(C+24)*(m-i)+8 ∧ inv m t ∧ t.ints ctr=0 := by
  suffices h : ∀ rem i, i+rem=m → ∀ s, inv i s → s.ints ctr=rem → ∃ t c,
      Executes xs tape (countdown ctr body) s t c ∧ c≤(C+24)*rem+8 ∧ inv m t ∧ t.ints ctr=0 by
    intro i hi s hs cs; exact h (m-i) i (by omega) s hs cs
  intro rem
  induction rem with
  | zero =>
    intro i eq s hs cs
    refine ⟨s,8,.untilDone (g:=.zero ctr) (s:=s) cs,by simp,?_,cs⟩
    simp only [Nat.add_zero] at eq
    exact eq ▸ hs
  | succ rem ih =>
    intro i eq s hs cs
    obtain ⟨u,cu,ex,bu,iu,count⟩ := step i (by omega) s hs (by omega)
    obtain ⟨t,ct,ey,bt,it,ct0⟩ := ih (i+1) (by omega) u iu (by omega)
    have dec_ : Executes xs tape (.prim (.dec ctr) rfl) s (setI s ctr (m-(i+1))) 8 := by
      apply Executes.prim; simp [Machine.step,place,setI,cs,show m-(i+1)=rem by omega]
    have nz : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    refine ⟨t,_,Executes.untilIter nz (dec_.seq ex) ey,?_,it,ct0⟩
    rw [Nat.mul_succ]; omega

end SeparatedGMM.MachineBasin
