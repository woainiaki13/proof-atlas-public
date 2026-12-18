import SeparatedGMM.EMRecovery
import SeparatedGMM.MachineEMProgram
import SeparatedGMM.MachineSchedule

/-! The public EM schedule as integer-register code. The same formulas drive the
finite-sample probability theorem and the bounded register loops. -/
namespace SeparatedGMM.EMSchedule
open Machine MachineCompiler MachineNatural MachineSchedule MachineEMLoops EMRecovery

abbrev E := Expr 5
local instance (n : ℕ) : OfNat E n := ⟨.nat n⟩
local instance : Add E := ⟨.plus⟩
local instance : Mul E := ⟨.times⟩

private def d : E := .var 0
private def k : E := .var 1
private def s : E := .var 2
private def R : E := .var 3
private def t : E := .var 4

def rounds : E := d*t
private def L : E := 5+4*s+8*d*R
private def V : E := 2*L.power 2+32*d*(d+2)
private def K : E := 10*(d+1)
private def U : E := 128*d*(K+1)*s*t*d
private def G : E := 4*K.power 2*V
def batch : E := 100*k*(d+2)*(rounds+1)*(G+1)*U.power 2
private def W : E := 100*batch*(rounds+1)*(d+2).power 2
private def energy : E := 2*s+4*d*R+1+2*W
def squares : E := 4*energy+(1600*k*U+4)

def bound : Bound → E
  | .dim => d | .comps => k | .batch => batch | .precision => squares | .rounds => rounds

private theorem eadd (a b : E) (x : Fin 5 → ℕ) : (a+b).eval x=a.eval x+b.eval x := rfl
private theorem emul (a b : E) (x : Fin 5 → ℕ) : (a*b).eval x=a.eval x*b.eval x := rfl

theorem bound_eq (x : Fin 5 → ℕ) (i : Bound) :
    (bound i).eval x = MachineEMProgram.counts (x 0) (x 1) (samples (x 0) (x 1) (x 2) (x 3) (x 4))
      (squarings (x 0) (x 1) (x 2) (x 3) (x 4)) (iterations (x 0) (x 4)) i := by
  cases i <;> simp [bound,MachineEMProgram.counts,d,k,s,R,t,L,V,K,U,G,batch,W,energy,squares,rounds,
    eadd,emul,Expr.eval,samples,iterations,squarings,EMSampling.precision,EMSampling.energyCap,
    units,cutoff,EMSampling.limit,EMSampling.secondBound,EMTransition.varCap,EMTransition.factor]

def setup := Stmt.seq (compileExpr 171 batch) (.seq (compileExpr 172 squares) (compileExpr 173 rounds))
def setupCost : E := batch.cost+(squares.cost+rounds.cost)

theorem setupExec {ambient n} (xs : List Bool) (tape : Tape ambient n) (x : Fin 5 → ℕ) (a : State)
    (regs : ∀ i : Fin 5, a.ints i.val=x i) :
    ∃ z, Executes xs tape setup a z (setupCost.eval x) ∧
      (∀ i, z.ints i.reg=(bound i).eval x) ∧ (∀ j<171, z.ints j=a.ints j) ∧ SameData a z := by
  obtain ⟨b,ab,bev,bl,bd⟩ := compileExprExec xs tape batch 171 (by decide) x a regs
  have br (i : Fin 5) := (bl i (by omega)).trans (regs i)
  obtain ⟨c,bc,cev,cl,cd⟩ := compileExprExec xs tape squares 172 (by decide) x b br
  have cr (i : Fin 5) := (cl i (by omega)).trans (br i)
  obtain ⟨z,cz,zev,zl,zd⟩ := compileExprExec xs tape rounds 173 (by decide) x c cr
  have low (j : ℕ) (hj : j<171) := (zl j (by omega)).trans ((cl j (by omega)).trans (bl j hj))
  refine ⟨z,ab.seq (bc.seq cz),?_,low,bd.trans (cd.trans zd)⟩
  intro i; cases i with
  | dim => exact (low 0 (by decide)).trans (regs 0)
  | comps => exact (low 1 (by decide)).trans (regs 1)
  | batch => exact (zl 171 (by decide)).trans ((cl 171 (by decide)).trans bev)
  | precision => exact (zl 172 (by decide)).trans cev
  | rounds => exact zev

/-- Every charge in a fixed bounded code block admits a public polynomial expression. -/
def codeCost : Block → E
  | .skip => 0
  | .op .kernel => 64*squares+128
  | .op _ => 48+4*d
  | .seq a b => codeCost a+codeCost b
  | .le _ _ a b => 16+codeCost a+codeCost b
  | .bounded i a => (codeCost a+24)*bound i+16

theorem codeCost_bound (b : Block) (x : Fin 5 → ℕ) :
    b.cost (x 0) (fun i => (bound i).eval x) ≤ (codeCost b).eval x := by
  induction b with
  | skip => rfl
  | op a => cases a <;> rfl
  | seq a b ha hb => exact Nat.add_le_add ha hb
  | le x y a b ha hb =>
    change 16+max _ _ ≤ 16+_+_
    omega
  | bounded i a ha => exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right ha 24)) 16

def code := Stmt.seq setup MachineEMProgram.code
def observations : E := batch*rounds
def publicCost : E := setupCost+codeCost MachineEMProgram.refinement+observations

/-- A single monomial bounds both the executed charges and the requested observations,
using only the sum of the five public input integers. -/
theorem public_bound : ∃ B a : ℕ, ∀ (x : Fin 5 → ℕ),
    (publicCost.eval x) ≤ B*(1+∑ j,x j)^a := by
  obtain ⟨B,a,h⟩ := polynomialBound publicCost
  exact ⟨B,a,fun x => h _ x (by omega) (fun i => (Finset.single_le_sum
    (f:=x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega))⟩

theorem codeExec {ambient n} (xs : List Bool) (tape : Tape ambient n) (x : Fin 5 → ℕ) (a : State)
    (dim : ambient=x 0) (regs : ∀ i : Fin 5, a.ints i.val=x i)
    (room : a.samples+observations.eval x≤n) :
    ∃ z c, Executes xs tape code a z c ∧ c+observations.eval x ≤ publicCost.eval x ∧
      z.samples ≤ a.samples+observations.eval x ∧
      (∀ j<171, j≠10 → z.ints j=a.ints j) ∧ (a.ints 10≠0 → z.ints 10≠0) ∧
      z.outputRev=a.outputRev := by
  obtain ⟨y,ax,counts,low,data⟩ := setupExec xs tape x a regs
  have rd : MachineEMProgram.refinement.reads (fun i => (bound i).eval x) = observations.eval x := by
    simp_rw [bound_eq]
    exact MachineEMProgram.observationCap .. 
  obtain ⟨z,c,ex,cap,rows,fr⟩ := boundedExec xs tape MachineEMProgram.refinement 0
    (fun i => (bound i).eval x) y counts (by rw [rd,data.2.2.1]; exact room)
  rw [rd,data.2.2.1] at rows
  have b := codeCost_bound MachineEMProgram.refinement x
  rw [←dim] at b
  exact ⟨z,setupCost.eval x+c,ax.seq ex,
    Nat.add_le_add_right (Nat.add_le_add_left (cap.trans b) _) _,rows,
    fun j hj ne => (fr.low j (by omega) ne).trans (low j hj),
    fun bad => fr.bad (by rwa [low 10 (by decide)]),fr.output.trans data.2.2.2.2⟩

end SeparatedGMM.EMSchedule
