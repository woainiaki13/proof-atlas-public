import SeparatedGMM.MachineAffineCovariance
import SeparatedGMM.MachineNormalProgram
import SeparatedGMM.AffineSchedule

/-! Public sizes, nonoverlapping buffers and reciprocal sample count for the
affine fit. The work area begins after the Gaussian sketch output at cell 30. -/
namespace SeparatedGMM.MachineAffineSchedule
open Machine MachineCompiler MachineInput MachineSigns MachineSchedule MachinePublicTape MachineGaussianBatch
open MachineAffineTranspose

def batchCount : Expr 5 :=
  let d : Expr 5 := .var 0
  let k : Expr 5 := .var 1
  let s : Expr 5 := .var 2
  let R : Expr 5 := .var 3
  let tol := Expr.times (.times (.nat 2000000) s) (R.power 2)
  let group := Expr.times (.times (.nat 1000) (.plus (.plus (.nat 1) k) (.times (.times k d) (.plus d (.nat 3))))) (tol.power 2)
  .times (.times (.nat 2) s) group

theorem countEq (x : Fin 5 → ℕ) : batchCount.eval x = AffineSampling.sampleSize (x 1) (x 0) (x 2) (x 3) := by
  simp [batchCount,Expr.eval,AffineSampling.sampleSize,AffineSampling.groupSize,AffineSampling.toleranceDen]

def base (d k : ℕ) := 32+d*k
def transposed (d k N : ℕ) := base d k+d*N
def means (d k N : ℕ) := transposed d k N+d*N
def cov (d k N : ℕ) := means d k N+d

def table : List (Expr 5) :=
  let d : Expr 5 := .var 0
  let b := Expr.plus (.nat 32) (.times d (.var 1))
  let size := Expr.times d batchCount
  let t := Expr.plus b size
  let o := Expr.plus t size
  let c := Expr.plus o d
  [batchCount,b,t,o,c,.plus c (.times d d)]

structure Stored (s : State) (d k N : ℕ) : Prop where
  count : s.ints 200=N
  raw : s.ints 201=base d k
  transposed_ : s.ints 202=transposed d k N
  origin : s.ints 203=means d k N
  covariance : s.ints 204=cov d k N
  tail : s.ints 205=cov d k N+d*d

def reciprocal := Stmt.seq (MachineCast.cast 6 10) (.seq (assignments [.const 307 10,.const 308 9])
  (.prim (.div 307 308 307) rfl))

theorem reciprocalExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (m : ℕ)
    (count : s.ints 6=m) (positive : 0<m) :
    ∃ t, Executes xs tape reciprocal s t (32*m+72) ∧ t.reals 10=(m:ℝ)⁻¹ ∧
      (∀ j, 10<j → t.reals j=s.reals j) ∧ (∀ j, j<49 → t.ints j=s.ints j) ∧ Streams s t := by
  obtain ⟨a,ha,den,one,regs,mem,sc,bc,out⟩ := MachineCast.castExec xs tape s 6 10 (by decide)
  rw [count] at ha den
  let b := assigned a [.const 307 10,.const 308 9]
  let t := setR b 307 (realReg b 308/realReg b 307)
  have ne : b.reals (b.ints 307)≠0 := by change a.reals 10≠0; rw [den]; exact_mod_cast positive.ne'
  have ht : Executes xs tape (.prim (.div 307 308 307) rfl) b t 8 := by
    apply Executes.prim; simp [step,place,t,setR,realReg,ne]
  refine ⟨t,?_,?_,?_,?_,⟨sc,bc,out,?_⟩⟩
  · convert ha.seq ((assignmentsExec xs tape [.const 307 10,.const 308 9] a).seq ht) using 1
  · change write a.reals 10 (a.reals 9/a.reals 10) 10=_
    simp [write,one,den]
  · intro j hj
    change write a.reals 10 _ j=_
    simp [write,show j≠10 by omega,mem j (by omega) (by omega)]
  · intro j hj
    simp [t,b,setR,assigned,Assignment.act,setI,write,show j≠307 by omega,show j≠308 by omega,regs j hj]
  · change a.inputPos=s.inputPos
    exact MachineAffineFrame.inputPos ha (by decide)

def prepare := Stmt.seq (compileExpr 6 batchCount) (.seq reciprocal (compileList 200 table))

def prepareCost : Expr 5 := .plus batchCount.cost (.plus (.plus (.times (.nat 32) batchCount) (.nat 72)) (costList table))

theorem prepareExec {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (x : Fin 5 → ℕ) (regs : ∀ j : Fin 5, s.ints j=x j) (positive : 0<batchCount.eval x) :
    ∃ t, Executes xs tape prepare s t (prepareCost.eval x) ∧
      Stored t (x 0) (x 1) (batchCount.eval x) ∧ t.reals 10=(batchCount.eval x:ℝ)⁻¹ ∧
      (∀ j,10<j → t.reals j=s.reals j) ∧ (∀ j : Fin 5, t.ints j=x j) ∧ Streams s t := by
  obtain ⟨a,ha,va,ia,da⟩ := compileExprExec xs tape batchCount 6 (by decide) x s regs
  obtain ⟨b,hb,weight,mem,bi,st⟩ := reciprocalExec xs tape a _ va positive
  have input (j : Fin 5) : b.ints j=x j := (bi j (by omega)).trans ((ia j (by omega)).trans (regs j))
  obtain ⟨t,ht,vals,ti,dt⟩ := compileListExec xs tape table 200 (by decide) x b input
  refine ⟨t,ha.seq (hb.seq ht),?_,dt.1 ▸ weight,
    fun j hj=>(congrFun dt.1 j).trans ((mem j hj).trans (congrFun da.1 j)),fun j=>(ti j (by omega)).trans (input j),
    ⟨dt.2.2.1.trans (st.samples.trans da.2.2.1),dt.2.2.2.1.trans (st.coins.trans da.2.2.2.1),
      dt.2.2.2.2.trans (st.output.trans da.2.2.2.2),dt.2.1.trans (st.inputPos.trans da.2.1)⟩⟩
  have v (j : Fin 6) := vals (show Fin table.length from j)
  constructor
  · exact v 0
  · exact v 1
  · exact v 2
  · exact v 3
  · exact v 4
  · exact v 5

theorem costPolynomial : ∃ B a : ℕ, ∀ T (x : Fin 5 → ℕ), 1≤T → (∀ j,x j≤T) →
    prepareCost.eval x≤B*T^a := polynomialBound prepareCost
end SeparatedGMM.MachineAffineSchedule
