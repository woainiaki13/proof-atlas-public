import SeparatedGMM.MachineAffineGramMap

/-! Each iteration computes the coefficient of a previously normalized row
against the original sketch column, then subtracts its contribution from the
current residual. The residual is updated in place. -/
namespace SeparatedGMM.MachineAffineGramStep
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffineScan
open MachineAffineMoments MachineAffinePower MachineGaussianBatch MachineAffineGramMap
open scoped BigOperators Matrix

def dotSetup (left right : ℕ) : List Assignment :=
  [.copy 300 left,.copy 301 right,.copy 302 right,.const 303 9,.const 304 9,.copy 305 240,.const 306 0]
def dot (left right : ℕ) := Stmt.seq (assignments (dotSetup left right)) (reduce .dot)
def dotCost (D : ℕ) := 56+reduceCost .dot D

structure DotFrame (s t : State) : Prop where
  regs : ∀ j, j<300 → t.ints j=s.ints j
  data_ : ∀ j, 9≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem dotExec {d n D} (xs : List Bool) (tape : Tape d n) (s : State) (left right : ℕ)
    (_lr : left<300) (rr : right<300) (x y : Point D) (dim : s.ints 240=D)
    (xsafe : 9≤s.ints left) (ysafe : 9≤s.ints right)
    (hx : inVec s (s.ints left) x) (hy : inVec s (s.ints right) y) :
    ∃ t, Executes xs tape (dot left right) s t (dotCost D) ∧ t.reals 0=x ⬝ᵥ y ∧ DotFrame s t := by
  let a := assigned s (dotSetup left right)
  have ns (j : ℕ) (hj : j<300) (k : ℕ) (hk : 300≤k) : j≠k := by omega
  have aregs (j : ℕ) (hj : j<300) : a.ints j=s.ints j := by
    simp [a,assigned,dotSetup,Assignment.act,setI,write,ns _ hj]
  have left_ : a.ints 300=s.ints left := rfl
  have right_ : a.ints 301=s.ints right := by simp [a,assigned,dotSetup,Assignment.act,setI,write,ns _ rr]
  have dummy : a.ints 302=s.ints right := by simp [a,assigned,dotSetup,Assignment.act,setI,write,ns _ rr]
  have ready : Ready a := by
    refine ⟨?_,rfl⟩; intro i; fin_cases i
    · exact left_ ▸ xsafe
    · exact right_ ▸ ysafe
    · exact dummy ▸ ysafe
    · exact le_rfl
    · exact le_rfl
  have cnt : a.ints 305=D := by simpa [a,assigned,dotSetup,Assignment.act,setI,write] using dim
  obtain ⟨t,ex,fr,_,val⟩ := reduceExec xs tape .dot D a ready cnt
  refine ⟨t,(assignmentsExec xs tape (dotSetup left right) s).seq ex,?_,
    ⟨fun j hj=>(fr.ints j (by omega) (Or.inl hj) (by omega)).trans (aregs j hj),
      fun j hj=>fr.data_ j hj,fr.samples,fr.coins,fr.output⟩⟩
  unfold inVec at hx hy
  simpa [termAt,Kernel.term,left_,right_,show a.reals=s.reals by rfl,hx,hy,dotProduct] using val

def vectorSetup (dst src : ℕ) : List Assignment :=
  [.copy 250 dst,.copy 251 src,.const 252 0,.const 253 8,.copy 254 240]
def vector (op : Op) (dst src : ℕ) := Stmt.seq (assignments (vectorSetup dst src)) (loop op)
def vecCost (op : Op) (D : ℕ) := 40+cost op D

structure VectorFrame (s t : State) (base D : ℕ) : Prop where
  regs : ∀ j, j<250 ∨ 254<j → t.ints j=s.ints j
  data_ : ∀ j, j≠8 → (j<base ∨ base+D≤j) → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem vectorExec {d n D} (xs : List Bool) (tape : Tape d n) (s : State) (op : Op) (dst src : ℕ)
    (_dr : dst<250 ∨ 254<dst) (sr : src<250 ∨ 254<src)
    (x y : Point D) (dim : s.ints 240=D) (xd : 9≤s.ints dst) (ys : 9≤s.ints src)
    (hx : inVec s (s.ints dst) x) (hy : inVec s (s.ints src) y)
    (sep : s.ints dst=s.ints src ∨ apart (s.ints src) D (s.ints dst) D) :
    ∃ t, Executes xs tape (vector op dst src) s t (vecCost op D) ∧
      inVec t (s.ints dst) (fun j=>op.eval (x j) (y j) (s.reals 0)) ∧
      t.ints 251=s.ints src+D ∧ VectorFrame s t (s.ints dst) D := by
  let a := assigned s (vectorSetup dst src)
  have ne (j : ℕ) (hi : j<250 ∨ 254<j) (k : ℕ) (hk : 250≤k) (hk' : k≤254) : j≠k := by omega
  have wr : a.ints 250=s.ints dst := rfl
  have rd : a.ints 251=s.ints src := by simp [a,assigned,vectorSetup,Assignment.act,setI,write,ne _ sr]
  have frame (j : ℕ) (hj : j<250 ∨ 254<j) : a.ints j=s.ints j := by
    simp [a,assigned,vectorSetup,Assignment.act,setI,write,ne _ hj]
  have ly : Layout a := ⟨wr ▸ xd,rd ▸ ys,rfl,rfl⟩
  have ct : a.ints 254=D := by simpa [a,assigned,vectorSetup,Assignment.act,setI,write] using dim
  obtain ⟨t,ex,val,fr⟩ := loopExec xs tape a op x y (s.ints dst) (s.ints src) (s.reals 0)
    ly wr rd ct hx hy rfl sep
  exact ⟨t,(assignmentsExec xs tape (vectorSetup dst src) s).seq ex,val,fr.rd.trans (by rw [rd]),
    ⟨fun j hj=>(fr.regs _ (by omega) (by omega) (by omega)).trans (frame j hj),fr.data_,
      fr.samples,fr.coins,fr.output⟩⟩

def remove := Stmt.seq (dot 262 261) (.seq (vector .remove 260 262) (.prim (.icopy 262 251) rfl))
def removeCost (D : ℕ) := dotCost D + (vecCost .remove D+8)

structure RemoveFrame (s t : State) (base D : ℕ) : Prop where
  regs : ∀ j, j<300 → (j<250 ∨ 254<j) → j≠262 → t.ints j=s.ints j
  data_ : ∀ j, 9≤j → (j<base ∨ base+D≤j) → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem removeExec {d n D} (xs : List Bool) (tape : Tape d n) (s : State)
    (w z q : Point D) (dim : s.ints 240=D)
    (ww : 9≤s.ints 260) (zz : 9≤s.ints 261) (qq : 9≤s.ints 262)
    (hw : inVec s (s.ints 260) w) (hz : inVec s (s.ints 261) z) (hq : inVec s (s.ints 262) q)
    (sep : apart (s.ints 262) D (s.ints 260) D) :
    ∃ t, Executes xs tape remove s t (removeCost D) ∧
      inVec t (s.ints 260) (fun j=>w j-(q ⬝ᵥ z)*q j) ∧
      t.ints 262=s.ints 262+D ∧ RemoveFrame s t (s.ints 260) D := by
  obtain ⟨a,ha,av,fa⟩ := dotExec xs tape s 262 261 (by decide) (by decide) q z dim qq zz hq hz
  have reg (j : ℕ) (hj : j<300) := fa.regs j hj
  have ax : inVec a (a.ints 260) w := by
    intro i; rw [reg _ (by decide),fa.data_ _ (by omega)]; exact hw i
  have aq : inVec a (a.ints 262) q := by
    intro i; rw [reg _ (by decide),fa.data_ _ (by omega)]; exact hq i
  obtain ⟨b,hb,bv,bptr,fb⟩ := vectorExec xs tape a .remove 260 262 (Or.inr (by decide)) (Or.inr (by decide))
    w q ((reg _ (by decide)).trans dim) (by rwa [reg _ (by decide)]) (by rwa [reg _ (by decide)]) ax aq
    (Or.inr (by rwa [reg _ (by decide),reg _ (by decide)]))
  let t := setI b 262 (b.ints 251)
  have hc : Executes xs tape (.prim (.icopy 262 251) rfl) b t 8 := .prim rfl
  refine ⟨t,ha.seq (hb.seq hc),?_,?_,⟨?_,?_,fb.samples.trans fa.samples,fb.coins.trans fa.coins,
    fb.output.trans fa.output⟩⟩
  · change inVec b _ _
    simpa only [Op.eval,av,reg 260 (by decide)] using bv
  · simp [t,setI,write,bptr,reg 262 (by decide)] 
  · intro j hj sep_ d262
    exact (show t.ints j=b.ints j by simp [t,setI,write,d262]).trans ((fb.regs j sep_).trans (reg j hj))
  · intro j hj om
    exact (fb.data_ j (by omega) (by simpa only [reg 260 (by decide)] using om)).trans (fa.data_ j hj)

end SeparatedGMM.MachineAffineGramStep
