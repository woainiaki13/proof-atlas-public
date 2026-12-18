import SeparatedGMM.MachineScalar
import SeparatedGMM.MachineTensorRow
import SeparatedGMM.TrainingViews

/-! A complex matrix-entry kernel for compact tensor products and empirical
symmetric cross-Grams. Both output coordinates are computed from the original
operands before either is written. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineBilinearCell
open Machine MachineInput MachineCompiler MachineSigns MachineScalar MachineTensorRow

abbrev F := Expr 11
abbrev E := F × F
def plus (a b : F) : F := .bin .add a b
def minus (a b : F) : F := .bin .sub a b
def times (a b : F) : F := .bin .mul a b
def arg (i j : Fin 11) : E := (.var i,.var j)
def prod (x y : E) : E := (minus (times x.1 y.1) (times x.2 y.2),plus (times x.1 y.2) (times x.2 y.1))
def conjugate (x : E) : E := (x.1,minus (.rat 0) x.2)
def add (x y : E) : E := (plus x.1 y.1,plus x.2 y.2)
def scale (w : F) (x : E) : E := (times w x.1,times w x.2)

def tensor := prod (arg 0 1) (arg 4 5)
def gram := add (arg 8 9) (scale (.var 10)
  (add (prod (arg 0 1) (conjugate (arg 6 7))) (prod (arg 2 3) (conjugate (arg 4 5)))))

def ptr (i : Fin 11) := 50+i.val
def features (s : State) (i : Fin 11) := realReg s (ptr i)
def val (op : E) (y : Fin 11 → ℝ) : ℂ := ⟨op.1.eval y,op.2.eval y⟩
def item (v : Fin 11 → ℝ) (a b : Fin 11) : ℂ := ⟨v a,v b⟩

theorem tensorSpec (a : Fin 11 → ℝ) : val tensor a=item a 0 1*item a 4 5 := by
  apply Complex.ext <;> simp [val,tensor,prod,arg,plus,minus,times,Expr.eval,Bin.val,item,Complex.mul_re,Complex.mul_im]

theorem gramSpec (a : Fin 11 → ℝ) : val gram a=item a 8 9 + (a 10 : ℝ) •
    (item a 0 1*conj (item a 6 7)+item a 2 3*conj (item a 4 5)) := by
  apply Complex.ext <;> simp [val,gram,add,scale,conjugate,prod,arg,plus,minus,times,Expr.eval,Bin.val,item,Complex.mul_re,Complex.mul_im]
  all_goals ring

def code (op : E) := Stmt.seq (MachineScalar.compile ptr 100 0 op.1) (.seq (MachineScalar.compile ptr 110 10 op.2)
  (.seq (.prim (.copy 58 100) rfl) (.prim (.copy 59 110) rfl)))
def cost (op : E) := op.1.cost+(op.2.cost+16)
abbrev fit (op : E) := op.1.width≤10 ∧ op.2.width≤20

theorem tensorFit : fit tensor := by decide
theorem gramFit : fit gram := by decide

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (op : E) (fits : fit op)
    (hi : ∀ i : Fin 11,30≤s.ints (ptr i)) (distinct : s.ints 58≠s.ints 59) :
    ∃ t, Executes xs tape (code op) s t (cost op) ∧
      t.reals (s.ints 58)=(val op (features s)).re ∧ t.reals (s.ints 59)=(val op (features s)).im ∧
      (∀ j,j<100 → t.ints j=s.ints j) ∧
      (∀ j,30≤j → j≠s.ints 58 → j≠s.ints 59 → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  have lower (i : Fin 11) : ptr i<100 := by unfold ptr; omega
  obtain ⟨w1,w2⟩ := fits
  obtain ⟨a,ha,fa⟩ := MachineScalar.compileExec xs tape ptr (features s) op.1 100 0 s
    (fun i=>Or.inl (lower i)) (fun i=>Or.inr (by have := hi i; omega)) (fun _=>rfl)
  have ai (j : ℕ) (h : j<100) := fa.ints j (Or.inl h)
  have av (i : Fin 11) : realReg a (ptr i)=features s i := by
    change a.reals (a.ints (ptr i))=_
    rw [ai _ (lower i),fa.reals _ (Or.inr (by have := hi i; omega))]; rfl
  obtain ⟨b,hb,fb⟩ := MachineScalar.compileExec xs tape ptr (features s) op.2 110 10 a
    (fun i=>Or.inl (by have := lower i; omega))
    (fun i=>by rw [ai _ (lower i)]; exact Or.inr (by have := hi i; omega)) av
  let c := setR b 58 (realReg b 100)
  let t := setR c 59 (realReg c 110)
  have hc : Executes xs tape (.prim (.copy 58 100) rfl) b c 8 := .prim rfl
  have ht : Executes xs tape (.prim (.copy 59 110) rfl) c t 8 := .prim rfl
  have bi (j : ℕ) (hj : j<100) := (fb.ints j (Or.inl (by omega))).trans (ai j hj)
  have b100 := (fb.ints 100 (Or.inl (by decide))).trans fa.points
  have re := (fb.reals 0 (Or.inl (by decide))).trans fa.value
  have l1 : 30≤s.ints 58 := hi 8
  refine ⟨t,ha.seq (hb.seq (hc.seq ht)),?_,?_,bi,?_,fb.samples.trans fa.samples,fb.coins.trans fa.coins,fb.output.trans fa.output⟩
  · simp [t,c,setR,realReg,write,bi 58 (by decide),bi 59 (by decide),distinct,b100,re,val]
  · simp [t,c,setR,realReg,write,bi 58 (by decide),bi 59 (by decide),show 10≠s.ints 58 by omega,fb.points,fb.value,val]
  · intro j hj h58 h59
    change write c.reals (c.ints 59) _ j=_
    simp [c,setR,write,bi 59 (by decide),bi 58 (by decide),h58,h59]
    exact (fb.reals _ (Or.inr (by omega))).trans (fa.reals _ (Or.inr (by omega)))

end SeparatedGMM.MachineBilinearCell
