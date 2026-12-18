import SeparatedGMM.MachineAffineEmpirical

/-! A single program from the public input registers and the current observation
cursor to all empirical mean/covariance entries, with a public polynomial cap. -/
namespace SeparatedGMM.MachineAffineObserved
open Machine MachineCompiler MachineSchedule MachineAffineSchedule MachineAffineEmpirical
open MachineAffineBatch MachineAffineScan MachineAffineMoments MachineAffineColumns
open MachineAffineTranspose MachineNormalProgram

def code := Stmt.seq prepare (.seq MachineAffineEmpirical.read moments)
def cost (x : Fin 5 → ℕ) := prepareCost.eval x + (readCost (x 0) (batchCount.eval x)+
  momentsCost (x 0) (batchCount.eval x))

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (x : Fin 5 → ℕ)
    (regs : ∀ i : Fin 5, s.ints i=x i) (dim : x 0=d) (hd : 0<d)
    (hN : 0<batchCount.eval x) (cap : s.samples+batchCount.eval x≤n) :
    let N := batchCount.eval x
    let X := rows tape s.samples N cap
    ∃ t, Executes xs tape code s t (cost x) ∧
      (∀ j : Fin d, t.reals (means d (x 1) N+j)=AffineFit.origin X j) ∧
      (∀ i j : Fin d, t.reals (cov d (x 1) N+i.val*d+j)=AffineFit.covariance X i j) ∧
      (∀ j, 10<j → j < base d (x 1) → t.reals j=s.reals j) ∧
      (∀ i : Fin 5, t.ints i=x i) ∧ Stored t d (x 1) N ∧
      t.samples=s.samples+N ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro N X
  obtain ⟨a,ha,sa,weight,mem,input,ast⟩ := prepareExec xs tape s x regs hN
  rw [dim] at sa
  have dimA : a.ints 0=d := (input 0).trans dim
  have capA : a.samples+N≤n := by rw [ast.samples]; exact cap
  obtain ⟨b,hb,bx,br,bi,obs,coins,out,pos⟩ := readExec xs tape a sa dimA hN capA
  have sb : Stored b d (x 1) N := by
    cases sa
    constructor <;> rw [bi _ (by decide)] <;> assumption
  have dimB : b.ints 0=d := (bi 0 (by decide)).trans dimA
  have wt : b.reals 10=(N:ℝ)⁻¹ := (br 10 (by unfold base; omega)).trans weight
  have arr (j : Fin d) (i : Fin N) : b.reals (transposed d (x 1) N+j.val*N+i.val)=X i j := by
    simpa only [rows,X,ast.samples] using bx j i
  obtain ⟨t,ht,origin,matrix,tr,ti,ts⟩ := momentsExec xs tape b sb dimB hd hN X arr wt
  have last : Stored t d (x 1) N := by
    cases sb
    constructor <;> rw [ti _ (by decide)] <;> assumption
  refine ⟨t,?_,origin,matrix,?_,fun i=>(ti i (by omega)).trans ((bi i (by omega)).trans (input i)),
    last,?_,ts.coins.trans (coins.trans ast.coins),ts.output.trans (out.trans ast.output),
    ts.inputPos.trans (pos.trans ast.inputPos)⟩
  · simpa [code,cost,dim,N] using ha.seq (hb.seq ht)
  · intro j hj hi
    exact (tr j (by omega) hi).trans ((br j hi).trans (mem j hj))
  · rw [ts.samples,obs,ast.samples]

private def costs : Expr 5 :=
  let D : Expr 5 := .var 0
  let N := batchCount
  let plus := @Expr.plus 5
  let mt := @Expr.times 5
  let nat := @Expr.nat 5
  let reduction (f : Kernel) := plus (mt (nat (unitCost f+24)) N) (nat 16)
  let col (f : Kernel) := plus (mt (plus (reduction f) (nat 72)) D) (nat 8)
  let read := plus (plus (mt (plus (nat 48) (mt (nat 36) D)) N)
    (mt (plus (mt (plus (nat 56) (mt (nat 32) D)) N) (nat 56)) D)) (nat 72)
  let mat := plus (mt (plus (plus (col .centeredProduct) (mt (nat 32) N)) (nat 72)) D) (nat 8)
  plus prepareCost (plus read (plus (plus (col .sum) mat) (nat 152)))

theorem costPolynomial : ∃ B a : ℕ, ∀ T (x : Fin 5 → ℕ), 1≤T → (∀ i,x i≤T) → cost x≤B*T^a := by
  obtain ⟨B,a,h⟩ := polynomialBound costs
  refine ⟨B,a,fun T x ht hx=>?_⟩
  exact h T x ht hx

end SeparatedGMM.MachineAffineObserved
