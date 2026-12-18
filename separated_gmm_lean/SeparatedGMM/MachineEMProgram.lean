import SeparatedGMM.MachineEMSample
import SeparatedGMM.ObservedEM
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Fixed register code for the centered arithmetic EM pass. Parameters occupy
the public output region (base in integer register 9) in the order weight,
coordinates, standard deviation. The moment panel has the same row shape.
Program space and all five loop bounds are independent of the observations. -/
namespace SeparatedGMM.MachineEMProgram
open Machine MachineCompiler MachineEMLoops MachineEMArith

private def ops (l : List Block) : Block := l.foldr Block.seq Block.skip
private def put (i : ℕ) (q : ℚ) := Block.op (.literal i q)
private def cp (dst src : ℕ) := Block.op (.copy dst src)
private def addr (dst src : ℕ) := Block.op (.move dst src)
private def incp (p : ℕ) := Block.op (.bump p)
private def add (v a b : ℕ) := Block.op (.plus v a b)
private def req (v : ℕ) := Block.op (.requirePos v)
private def bad := Block.op .fail
private def forD := Block.bounded .dim
private def forK := Block.bounded .comps
private def forN := Block.bounded .batch

/- Scalar cells are placed at 0 through 22. The incoming parameter buffer
begins above 22. Cursor 40 stores its base, 41 the moment base, 42 the
observation base, and 43 the score base. All pointers address the real bank. -/
private def nextRow (p : ℕ) := ops [incp p, forD (incp p), incp p]
private def scalePtr (dst row : ℕ) := ops [addr dst row,incp dst,forD (incp dst)]

def setup : Block := ops [
  ops ((List.range 23).map fun j => .op (.point j j)),
  put 0 0, put 1 1, put 16 2, put 2 0, forN (add 2 2 1), put 3 0, forD (add 3 3 1),
  req 2, req 3, .op (.fromPublic 40 9), addr 41 40, forK (nextRow 41),
  addr 42 41, forK (nextRow 42), addr 43 42, forD (incp 43)]

/-- Clear all k(d+2) sufficient statistics, validate the incoming weights and
scales and compute the smallest old standard deviation. Both comparisons for
the weight sum are exact. -/
def initializeRound : Block := ops [
  put 1 1,addr 46 41,forK (ops [put 46 0,incp 46,forD (ops [put 46 0,incp 46]),put 46 0,incp 46]),
  addr 45 40,scalePtr 49 45,cp 4 49,put 21 0,
  forK (ops [req 45,add 21 21 45,scalePtr 49 45,req 49,.le 49 4 (cp 4 49) .skip,
    addr 45 49,incp 45]),
  .le 21 1 .skip bad,.le 1 21 .skip bad]

/-- Cursor 45 is the weight, 48 enumerates its mean, and 47 enumerates x.
The old scale is in scalar 12. Cell 7 receives the sum of squared standardized
coordinates and cell 6 is the current standardized coordinate. -/
def coordinate : Block := command coordOps
def squaredRadius : Block := MachineEMRadius.code

/-- Cell 8 obtains the Gaussian radial approximation from u in cell 7.
Only the integer precision H controls the doubling and squaring loops. -/
def radial : Block := .op .kernel

def scores : Block := MachineEMScorePanel.code

/-- The second scan accumulates the same normalized observation responsibility
in A, every coordinate of B, and C. -/
def accumulate : Block := MachineEMAccumulatePanel.code

/-- Form the empirical averages, then write the new weight, each translated
mean, and the positive square root of the centered variance in place. -/
def updateRows : Block := ops [addr 45 40,addr 46 41,forK (ops [
  scalePtr 49 45,cp 12 49,command finalizeWeightOps,req 19,cp 45 19,incp 45,incp 46,put 17 0,
  forD (ops [command finalizeMeanOps,incp 45,incp 46]),
  command finalizeScaleOps,incp 45,incp 46])]

def roundCode : Block := ops [initializeRound,
  forN MachineEMSample.code,updateRows]
def refinement : Block := ops [setup,.bounded .rounds roundCode]
def code := refinement.compile 0

def counts (d k N H T : ℕ) : Bound → ℕ
  | .dim => d | .comps => k | .batch => N | .precision => H | .rounds => T

theorem observationCap (d k N H T : ℕ) : refinement.reads (counts d k N H T)=N*T := by
  simp [refinement,roundCode,setup,initializeRound,scores,accumulate,updateRows,
    nextRow,scalePtr,ops,List.range_succ,Block.reads,Op.reads,forD,forN,
    forK,put,cp,addr,incp,add,req,bad,counts,command,coordOps,normalizeOps,
    finalizeWeightOps,finalizeMeanOps,finalizeScaleOps,MachineEMScore.finishScore,
    MachineEMScore.prefixOps,MachineEMScore.scoreOps,MachineEMRadius.code,MachineEMRadius.setup,
    MachineEMRadius.body,MachineEMRadius.contribution,MachineEMObservation.component,
    MachineEMObservation.half,MachineEMScorePanel.code,MachineEMScorePanel.setup,MachineEMScorePanel.body,
    MachineEMScorePanel.bump,MachineEMLayout.scalePointer,MachineEMLayout.advanceByDimension,MachineEMMomentCell.mass, MachineEMMomentCell.coordinate,
    MachineEMMomentCell.radial,MachineEMMomentScan.code,MachineEMMomentScan.body,MachineEMSample.code,
    MachineEMAccumulatePanel.code,MachineEMAccumulatePanel.setup,MachineEMAccumulateRow.code,
    MachineEMAccumulateRow.init,MachineEMAccumulateRow.massOps,MachineEMAccumulateRow.finalize,Scalar.op]

theorem observationFloor (d k N H T : ℕ) : refinement.minReads (counts d k N H T)=N*T := by
  simp [refinement,roundCode,setup,initializeRound,scores,accumulate,updateRows,
    nextRow,scalePtr,ops,List.range_succ,Block.minReads,Op.reads,forD,forN,
    forK,put,cp,addr,incp,add,req,bad,counts,command,coordOps,normalizeOps,
    finalizeWeightOps,finalizeMeanOps,finalizeScaleOps,MachineEMScore.finishScore,
    MachineEMScore.prefixOps,MachineEMScore.scoreOps,MachineEMRadius.code,MachineEMRadius.setup,
    MachineEMRadius.body,MachineEMRadius.contribution,MachineEMObservation.component,
    MachineEMObservation.half,MachineEMScorePanel.code,MachineEMScorePanel.setup,MachineEMScorePanel.body,
    MachineEMScorePanel.bump,MachineEMLayout.scalePointer,MachineEMLayout.advanceByDimension,MachineEMMomentCell.mass, MachineEMMomentCell.coordinate,
    MachineEMMomentCell.radial,MachineEMMomentScan.code,MachineEMMomentScan.body,MachineEMSample.code,
    MachineEMAccumulatePanel.code,MachineEMAccumulatePanel.setup,MachineEMAccumulateRow.code,
    MachineEMAccumulateRow.init,MachineEMAccumulateRow.massOps,MachineEMAccumulateRow.finalize,Scalar.op]

/-- A fixed natural-coefficient polynomial for every fixed bounded block.
The single argument bounds all public counts simultaneously. -/
noncomputable def costPolynomial : Block → Polynomial ℕ
  | .skip => 0
  | .op .kernel => 64*Polynomial.X+128
  | .op _ => 48+4*Polynomial.X
  | .seq a b => costPolynomial a+costPolynomial b
  | .le _ _ a b => 16+costPolynomial a+costPolynomial b
  | .bounded _ a => (costPolynomial a+24)*Polynomial.X+16

theorem cost_le_polynomial (b : Block) (d U : ℕ) (N : Bound → ℕ) (hd : d≤U)
    (hb : ∀ i,N i≤U) : b.cost d N ≤ (costPolynomial b).eval U := by
  induction b with
  | skip => simp [Block.cost,costPolynomial]
  | op a => have hp := hb .precision; cases a <;> simp [Block.cost,costPolynomial] <;> omega
  | seq a b ha hb' => simpa [Block.cost,costPolynomial] using Nat.add_le_add ha hb'
  | le x y a b ha hb' =>
    simp [Block.cost,costPolynomial]; omega
  | bounded i a ha =>
    simp only [Block.cost,costPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_ofNat]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right ha 24) (hb i)) 16

/-- On every numerical sample history the concrete strict-arithmetic code is
safe with N*T available observations and charges at most this fixed polynomial.
A failed division, nonpositive updated scale, or invalid row raises the same
integer flag tested by the public output routine. -/
theorem refinementExec {d k N H T n} (xs : List Bool) (tape : Tape d n) (s : State)
    (sc : ∀ i, s.ints i.reg=counts d k N H T i) (cap : s.samples+N*T≤n) :
    ∃ u c, Executes xs tape code s u c ∧
      c≤(costPolynomial refinement).eval (d+k+N+H+T) ∧ u.samples≤s.samples+N*T ∧ Frame 0 s u := by
  obtain ⟨u,c,ex,bc,sm,fr⟩ := boundedExec xs tape refinement 0 (counts d k N H T) s sc
    (by rwa [observationCap])
  rw [observationCap] at sm
  exact ⟨u,c,ex,bc.trans (cost_le_polynomial _ _ _ _ (by omega) (by intro i; cases i <;> simp [counts] <;> omega)),sm,fr⟩

/-- Every history consumes exactly the scheduled number of fresh samples,
including histories whose validity flag was already raised. -/
theorem exactFreshReads {d k N H T n} (xs : List Bool) (tape : Tape d n) (s : State)
    (sc : ∀ i,s.ints i.reg=counts d k N H T i) (cap : s.samples+N*T≤n) :
    ∃ u c, Executes xs tape code s u c ∧ c≤(costPolynomial refinement).eval (d+k+N+H+T) ∧
      u.samples=s.samples+N*T ∧ Frame 0 s u := by
  obtain ⟨u,c,ex,bc,le_,fr,ge_⟩ := boundedReadsExec xs tape refinement 0 _ s sc (by rwa [observationCap])
  rw [observationCap] at le_
  rw [observationFloor] at ge_
  exact ⟨u,c,ex,bc.trans (cost_le_polynomial _ _ _ _ (by omega) (by intro i; cases i <;> simp [counts] <;> omega)),
    le_antisymm le_ ge_,fr⟩

end SeparatedGMM.MachineEMProgram
