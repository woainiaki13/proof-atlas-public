import SeparatedGMM.MachinePointwise
import SeparatedGMM.MachinePairStats

/-! Lower one real or imaginary coordinate pass of (z ± gG)/S to the
pointwise register loop. The same buffer coordinates handle the unperturbed
fresh-test signal when g=0. -/
noncomputable section
namespace SeparatedGMM.MachineViewPart
open Machine MachineCompiler MachineInput MachineSigns MachineScalar MachineGaussianBatch MachinePointwise MachinePairStats

def formula (plus : Bool) : F :=
  let diff := Expr.bin Bin.sub (.var 0) (.var 1)
  let noise := Expr.bin Bin.mul (.var 3) (.var 2)
  .bin .mul (.var 4) (.bin (if plus then .add else .sub) diff noise)

def result (plus : Bool) (inv gain a b g : ℝ) := inv*((a-b)+(if plus then gain*g else -(gain*g)))

def inputs (imag plus : Bool) : List Assignment :=
  [.copy 50 (if imag then 47 else 21),.copy 51 (if imag then 48 else 22),.copy 52 (if imag then 49 else 23),
   .copy 53 24,.copy 54 25,.copy 55 (if plus then 26 else 27),.copy 56 20] ++
    (if imag then [.inc 55] else [])

def code (imag plus : Bool) := Stmt.seq (assignments (inputs imag plus)) (MachinePointwise.code (formula plus))
def cost (imag plus : Bool) (r : ℕ) := 8*(inputs imag plus).length+((formula plus).cost+72)*r+8

structure Bank (s : State) (r : ℕ) (X Y G gain inv P M : ℕ) : Prop where
  count : s.ints 20=r
  Xr : s.ints 21=X
  Yr : s.ints 22=Y
  Gr : s.ints 23=G
  gain : s.ints 24=gain
  inv : s.ints 25=inv
  plus : s.ints 26=P
  minus : s.ints 27=M
  Xi : s.ints 47=X+r
  Yi : s.ints 48=Y+r
  Gi : s.ints 49=G+r

theorem Bank.carry {s t : State} {r X Y G gain inv P M : ℕ} (b : Bank s r X Y G gain inv P M)
    (h : ∀ j, j<50 → t.ints j=s.ints j) : Bank t r X Y G gain inv P M := by
  cases b; constructor <;> rw [h _ (by decide)] <;> assumption

def offset (imag : Bool) (r : ℕ) := if imag then r else 0
def dest (imag plus : Bool) (P M : ℕ) := (if plus then P else M)+imag.toNat

structure Frame (s t : State) (D r : ℕ) : Prop where
  regs : ∀ j, j<50 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → (∀ i : Fin r, j≠D+2*i) → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem partExec {d n r} (xs : List Bool) (tape : Tape d n) (imag plus : Bool) (s : State)
    (X Y G gain inv P M : ℕ) (b : Bank s r X Y G gain inv P M)
    (lx : 30≤X) (ly : 30≤Y) (lg : 30≤G) (lgain : 30≤gain) (linv : 30 ≤ inv)
    (bx : X+2*r≤P) (by_ : Y+2*r≤P) (bg : G+2*r≤P) (bgain : gain<P) (binv : inv<P) (order : P+2*r≤M) :
    let A := offset imag r
    let D := dest imag plus P M
    ∃ t, Executes xs tape (code imag plus) s t (cost imag plus r) ∧ Frame s t D r ∧
      (∀ i : Fin r, t.reals (D+2*i)=result plus (s.reals inv) (s.reals gain)
        (s.reals (X+A+i)) (s.reals (Y+A+i)) (s.reals (G+A+i))) := by
  intro A D
  let a := assigned s (inputs imag plus)
  have route : a.ints 50=X+A ∧ a.ints 51=Y+A ∧ a.ints 52=G+A ∧ a.ints 53=gain ∧ a.ints 54=inv ∧ a.ints 55=D ∧ a.ints 56=r := by
    cases imag <;> cases plus <;> simp [a,inputs,assigned,Assignment.act,setI,write,A,D,offset,dest,
      b.Xr,b.Yr,b.Gr,b.gain,b.inv,b.plus,b.minus,b.Xi,b.Yi,b.Gi,b.count]
  obtain ⟨p50,p51,p52,p53,p54,p55,p56⟩ := route
  have ad := assignedData (inputs imag plus) s
  have ar : a.reals=s.reals := ad.1
  have ai (j : ℕ) (hi : j<50) : a.ints j=s.ints j := by
    have lower (i : ℕ) (h : 50 ≤ i) : j≠i := by omega
    cases imag <;> cases plus <;> simp [a,assigned,inputs,Assignment.act,setI,write,lower]
  have width : (formula plus).width≤28 := by cases plus <;> decide
  have boundA : A≤r := by cases imag <;> simp [A,offset]
  have boundD : P≤D := by cases plus <;> cases imag <;> simp [D,dest] <;> omega
  have safe : Safe a := by
    intro j lo hi; interval_cases j <;> simp [p50,p51,p52,p53,p54,p55] <;> omega
  obtain ⟨t,run,moved,vals⟩ := mapExec xs tape (formula plus) r a width safe
    (by unfold safePrefix; rw [p50,p51,p52,p53,p54,p55]; omega) p56
  refine ⟨t,?_,⟨fun j hi=>(moved.regs j (by omega) (Or.inl hi) (by omega) (by omega)).trans (ai j hi),
    fun j lo h=>(moved.reals j lo (by simpa [p55] using h)).trans (congrFun ar j),
    moved.samples.trans ad.2.2.1,moved.coins.trans ad.2.2.2.1,moved.output.trans ad.2.2.2.2⟩,?_⟩
  · convert (assignmentsExec xs tape (inputs imag plus) s).seq run using 1
  · intro i
    rw [←p55,vals]
    cases plus <;> simp [formula,result,MachinePointwise.coord,Expr.eval,Bin.val,realReg,p50,p51,p52,p53,p54,ar,sub_eq_add_neg]

end SeparatedGMM.MachineViewPart
