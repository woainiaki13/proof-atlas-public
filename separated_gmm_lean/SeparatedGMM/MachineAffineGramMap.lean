import SeparatedGMM.MachineAffinePower

/-! Runtime vector kernels for the Gram–Schmidt residual. An input can coincide
with the destination or be disjoint, which covers copying, residual subtraction
and normalization of a row in place. -/
namespace SeparatedGMM.MachineAffineGramMap
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffinePower
open MachineGaussianBatch

inductive Op where | copy | remove | scale

def Op.eval : Op → ℝ → ℝ → ℝ → ℝ
  | .copy, _, y, _ => y
  | .remove, x, y, c => x-c*y
  | .scale, x, _, c => c*x

def Op.code : Op → Stmt
  | .copy => .prim (.copy 250 251) rfl
  | .remove => .seq (.prim (.mul 253 252 251) rfl) (.prim (.sub 250 250 253) rfl)
  | .scale => .prim (.mul 250 252 250) rfl

def Op.cost : Op → ℕ | .remove => 16 | _ => 8
def moves : List Assignment := [.inc 250,.inc 251]
def cell (op : Op) := Stmt.seq op.code (assignments moves)
def loop (op : Op) := countdown 254 (cell op)
def cost (op : Op) (D : ℕ) := (op.cost+40)*D+8

structure Layout (s : State) : Prop where
  dst : 9≤s.ints 250
  src : 9≤s.ints 251
  factor : s.ints 252=0
  temp : s.ints 253=8

private structure Next (s t : State) (op : Op) : Prop where
  wr : t.ints 250=s.ints 250+1
  rd : t.ints 251=s.ints 251+1
  regs : ∀ j, j≠250 → j≠251 → t.ints j=s.ints j
  data_ : ∀ j, j≠8 → j≠s.ints 250 → t.reals j=s.reals j
  value : t.reals (s.ints 250)=op.eval (realReg s 250) (realReg s 251) (s.reals 0)
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private theorem cellExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (h : Layout s) (op : Op) :
    ∃ t, Executes xs tape (cell op) s t (op.cost+16) ∧ Next s t op := by
  let c := s.reals 0
  let y := realReg s 251
  let x := realReg s 250
  let b := setR s 253 (c*y)
  have hy : realReg b 250=x := by
    simp [b,realReg,setR,write,h.temp,show s.ints 250≠8 by have := h.dst; omega,x]
  have ht : realReg b 253=c*y := by simp [b,realReg,setR,write]
  let a := match op with
    | .copy => setR s 250 y
    | .remove => setR b 250 (x-c*y)
    | .scale => setR s 250 (c*x)
  have ex : Executes xs tape op.code s a op.cost := by
    cases op with
    | copy => exact .prim rfl
    | scale => apply Executes.prim; simp [a,Machine.step,place,setR,realReg,c,x,h.factor]
    | remove =>
      have first : Executes xs tape (.prim (.mul 253 252 251) rfl) s b 8 := by
        apply Executes.prim; simp [b,Machine.step,place,setR,realReg,c,y,h.factor]
      have second : Executes xs tape (.prim (.sub 250 250 253) rfl) b a 8 := by
        apply Executes.prim; simp only [Machine.step,place,a,setR] 
        rw [show b.reals (b.ints 250)=x from hy,show b.reals (b.ints 253)=c*y from ht]
      exact first.seq second
  have ri : a.ints=s.ints := by cases op <;> rfl
  let t := assigned a moves
  refine ⟨t,ex.seq (assignmentsExec xs tape moves a),⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp [t,assigned,moves,Assignment.act,setI,write,ri]
  · simp [t,assigned,moves,Assignment.act,setI,write,ri]
  · intro j h1 h2; simp [t,assigned,moves,Assignment.act,setI,write,h1,h2,ri]
  · intro j h1 h2
    cases op <;> simp [t,assigned,moves,Assignment.act,setI,write,a,b,setR,h.temp,h1,h2]
  · cases op <;> simp [t,assigned,moves,Assignment.act,setI,write,a,b,setR,h.temp,Op.eval,c,x,y]
  all_goals cases op <;> rfl

structure Frame (s t : State) (ob D : ℕ) : Prop where
  regs : ∀ j, j≠250 → j≠251 → j≠254 → t.ints j=s.ints j
  data_ : ∀ j, j≠8 → (j<ob ∨ ob+D≤j) → t.reals j=s.reals j
  wr : t.ints 250=s.ints 250+D
  rd : t.ints 251=s.ints 251+D
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private structure Prefix {D} (start : State) (op : Op) (x y : Point D) (c : ℝ)
    (dst src i : ℕ) (s : State) : Prop where
  regs : ∀ j, j≠250 → j≠251 → j≠254 → s.ints j=start.ints j
  wr : s.ints 250=dst+i
  rd : s.ints 251=src+i
  data_ : ∀ j, j≠8 → (j<dst ∨ dst+i≤j) → s.reals j=start.reals j
  val : ∀ j : Fin D, j.val < i → s.reals (dst+j.val)=op.eval (x j) (y j) c
  samples : s.samples=start.samples
  coins : s.coins=start.coins
  output : s.outputRev=start.outputRev

theorem loopExec {d n D} (xs : List Bool) (tape : Tape d n) (start : State) (op : Op)
    (x y : Point D) (dst src : ℕ) (c : ℝ) (layout : Layout start)
    (ad : start.ints 250=dst) (bs : start.ints 251=src) (ct : start.ints 254=D)
    (hx : inVec start dst x) (hy : inVec start src y) (hc : start.reals 0=c)
    (sep : dst=src ∨ apart src D dst D) :
    ∃ t, Executes xs tape (loop op) start t (cost op D) ∧
      inVec t dst (fun j=>op.eval (x j) (y j) c) ∧ Frame start t dst D := by
  have gd := ad ▸ layout.dst
  have gs := bs ▸ layout.src
  have init : Prefix start op x y c dst src 0 start := ⟨fun _ _ _ _=>rfl,by simpa using ad,
    by simpa using bs,fun _ _ _=>rfl,fun _ h=>by omega,rfl,rfl,rfl⟩
  have step (i : ℕ) (hi : i<D) (s : State) (inv : Prefix start op x y c dst src i s)
      (_ : s.ints 254=D-i) : ∃ t, Executes xs tape (cell op) (setI s 254 (D-(i+1))) t (op.cost+16) ∧
        Prefix start op x y c dst src (i+1) t ∧ t.ints 254=D-(i+1) := by
    let q := setI s 254 (D-(i+1))
    have qi (j : ℕ) (hj : j≠254) : q.ints j=s.ints j := by simp [q,setI,write,hj]
    have qr (j : ℕ) (h₁ : j≠250) (h₂ : j≠251) (h₃ : j≠254) : q.ints j=start.ints j :=
      (qi _ h₃).trans (inv.regs _ h₁ h₂ h₃)
    have wd : q.ints 250=dst+i := (qi _ (by decide)).trans inv.wr
    have rs : q.ints 251=src+i := (qi _ (by decide)).trans inv.rd
    have ready : Layout q := ⟨by rw [wd]; omega,by rw [rs]; omega,
      (qr _ (by decide) (by decide) (by decide)).trans layout.factor,
      (qr _ (by decide) (by decide) (by decide)).trans layout.temp⟩
    obtain ⟨t,ex,f⟩ := cellExec xs tape q ready op
    have argX : realReg q 250=x ⟨i,hi⟩ := by
      simp only [realReg,wd]
      exact (inv.data_ _ (by omega) (Or.inr le_rfl)).trans (hx ⟨i,hi⟩)
    have argY : realReg q 251=y ⟨i,hi⟩ := by
      simp only [realReg,rs]
      have apart_ : src+i<dst ∨ dst+i≤src+i := by
        rcases sep with e|e
        · omega
        · unfold apart at e; omega
      exact (inv.data_ _ (by omega) apart_).trans (hy ⟨i,hi⟩)
    have factor : q.reals 0=c := (inv.data_ 0 (by decide) (Or.inl (by omega))).trans hc
    have value : t.reals (dst+i)=op.eval (x ⟨i,hi⟩) (y ⟨i,hi⟩) c := by
      simpa only [wd,argX,argY,factor] using f.value
    refine ⟨t,ex,⟨fun j h1 h2 h3=>(f.regs _ h1 h2).trans (qr j h1 h2 h3),
      by rw [f.wr,wd]; omega,by rw [f.rd,rs]; omega,?_,?_,f.samples.trans inv.samples,
      f.coins.trans inv.coins,f.output.trans inv.output⟩,?_⟩
    · intro j hj sep_
      rw [f.data_ _ hj (by rw [wd]; omega)]
      exact inv.data_ j hj (by omega)
    · intro j hj
      by_cases e : j.val=i
      · subst i; exact value
      rw [f.data_ _ (by omega) (by rw [wd]; omega)]
      exact inv.val j (by omega)
    · rw [f.regs 254 (by decide) (by decide)]
      simp [q,setI,write]
  obtain ⟨t,ht,f,_⟩ := MachineLoop.invariant xs tape (cell op) 254 D (op.cost+16)
    (Prefix start op x y c dst src) step 0 (Nat.zero_le _) start init (by simpa using ct)
  refine ⟨t,?_,fun j=>f.val j j.isLt,⟨f.regs,f.data_,by rw [f.wr,ad],by rw [f.rd,bs],
    f.samples,f.coins,f.output⟩⟩
  simpa [cost,Nat.add_assoc] using ht

end SeparatedGMM.MachineAffineGramMap
