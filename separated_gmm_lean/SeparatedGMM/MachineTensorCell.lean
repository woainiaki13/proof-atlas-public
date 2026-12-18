import SeparatedGMM.MachineScalar
import SeparatedGMM.MachineLoop
import SeparatedGMM.MachineGaussianBatch
import SeparatedGMM.TensorProgram

/-! A literal real-arithmetic kernel computing a complex triple product and
accumulating it for the compact Jacobi coefficient tensor. The coefficient,
signal and previous-level coordinates are read via pairs of address registers. -/
namespace SeparatedGMM.MachineTensorCell
open Machine MachineCompiler MachineInput MachineSigns MachineScalar MachineGaussianBatch

private abbrev F := Expr 8
private def v (i : Fin 8) : F := .var i
private def mul (x y : F) : F := .bin .mul x y
private def add (x y : F) : F := .bin .add x y
private def sub (x y : F) : F := .bin .sub x y

private def uRe := sub (mul (v 2) (v 4)) (mul (v 3) (v 5))
private def uIm := add (mul (v 2) (v 5)) (mul (v 3) (v 4))
def realPart := add (v 6) (sub (mul (v 0) uRe) (mul (v 1) uIm))
def imagPart := add (v 7) (add (mul (v 0) uIm) (mul (v 1) uRe))

def ptr : Fin 8 → ℕ := ![50,51,52,53,54,55,60,61]
def complexAt (s : State) (a b : ℕ) : ℂ := ⟨realReg s a,realReg s b⟩
def value (s : State) := complexAt s 60 61+complexAt s 50 51*(complexAt s 52 53*complexAt s 54 55)

theorem reEq (s : State) : realPart.eval (fun i=>realReg s (ptr i))=(value s).re := by
  simp [realPart,uRe,uIm,mul,add,sub,v,Expr.eval,Bin.val,ptr,value,complexAt,Complex.mul_re,Complex.mul_im]

theorem imEq (s : State) : imagPart.eval (fun i=>realReg s (ptr i))=(value s).im := by
  simp [imagPart,uRe,uIm,mul,add,sub,v,Expr.eval,Bin.val,ptr,value,complexAt,Complex.mul_re,Complex.mul_im]

def mac := Stmt.seq (MachineScalar.compile ptr 100 2 realPart) (.seq (MachineScalar.compile ptr 110 10 imagPart)
  (.seq (.prim (.copy 60 100) rfl) (.prim (.copy 61 110) rfl)))
def cost := realPart.cost+(imagPart.cost+16)

theorem macExec {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (p60 : s.ints 60=0) (p61 : s.ints 61=1)
    (array : ∀ j, 50≤j → j≤55 → 30≤s.ints j) :
    ∃ t, Executes xs tape mac s t cost ∧ t.reals 0=(value s).re ∧ t.reals 1=(value s).im ∧
      (∀ j, j<100 → t.ints j=s.ints j) ∧ (∀ j, 30≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  have rd (i : Fin 8) : ptr i<100 := by fin_cases i <;> decide
  have inp (i : Fin 8) : s.ints (ptr i) ≤ 1 ∨ 30 ≤ s.ints (ptr i) := by
    fin_cases i
    all_goals first | exact Or.inr (array _ (by decide) (by decide))
                    | exact Or.inl (p60.trans_le (by decide))
                    | exact Or.inl p61.le
  have widths : realPart.width≤8 ∧ imagPart.width≤16 := by decide
  obtain ⟨a,ha,ar⟩ := MachineScalar.compileExec xs tape ptr (fun i=>realReg s (ptr i)) realPart 100 2 s
    (fun i=>Or.inl (rd i)) (fun i=>by have := inp i; unfold outside; omega) (fun _=>rfl)
  have ai (j : ℕ) (hj : j<100) := ar.ints j (Or.inl hj)
  have av (i : Fin 8) : realReg a (ptr i)=realReg s (ptr i) := by
    change a.reals (a.ints (ptr i))=_
    rw [ai _ (rd i),ar.reals _ (by have := inp i; unfold outside; omega)]
    rfl
  obtain ⟨b,hb,br⟩ := MachineScalar.compileExec xs tape ptr (fun i=>realReg s (ptr i)) imagPart 110 10 a
    (fun i=>Or.inl (by have := rd i; omega))
    (fun i=>by rw [ai _ (rd i)]; have := inp i; unfold outside; omega) av
  let c := setR b 60 (realReg b 100)
  let t := setR c 61 (realReg c 110)
  have hc : Executes xs tape (.prim (.copy 60 100) rfl) b c 8 := .prim rfl
  have ht : Executes xs tape (.prim (.copy 61 110) rfl) c t 8 := .prim rfl
  have bi (j : ℕ) (hj : j<100) := (br.ints j (Or.inl (by omega))).trans (ai j hj)
  have b60 : b.ints 60=0 := (bi 60 (by decide)).trans p60
  have b61 : b.ints 61=1 := (bi 61 (by decide)).trans p61
  have b100 : b.ints 100=2 := (br.ints 100 (Or.inl (by decide))).trans ar.points
  have b2 : b.reals 2=(value s).re := (br.reals 2 (Or.inl (by decide))).trans (ar.value.trans (reEq s))
  have b10 : b.reals 10=(value s).im := br.value.trans (imEq s)
  refine ⟨t,ha.seq (hb.seq (hc.seq ht)),?_,?_,bi,?_,br.samples.trans ar.samples,br.coins.trans ar.coins,
    br.output.trans ar.output⟩
  · simp [t,c,setR,realReg,write,b60,b61,b100,b2]
  · simp [t,c,setR,realReg,write,b60,b61,br.points,b10]
  · intro j hj
    have r := (br.reals j (Or.inr (by omega))).trans (ar.reals j (Or.inr (by omega)))
    simp [t,c,setR,write,b60,b61,show j≠0 by omega,show j≠1 by omega,r]

end SeparatedGMM.MachineTensorCell
