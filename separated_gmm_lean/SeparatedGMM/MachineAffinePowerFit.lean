import SeparatedGMM.MachineAffinePowerBatch
import SeparatedGMM.MachineAffineGramCheck
import SeparatedGMM.AffineSchedule
import SeparatedGMM.MachineSchedule
import SeparatedGMM.MachineFrame
import SeparatedGMM.MachineAffineFrame

/-! Combined power-sketch, Gram–Schmidt and validity check on physical arrays.
The same finite command handles every dimension and sketch rank. -/
namespace SeparatedGMM.MachineAffinePowerFit
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineAffinePower
open MachineAffinePowerBatch
open scoped Matrix

def gramSetup : List Assignment := [.copy 258 228,.copy 259 225,.copy 263 223]
def code := Stmt.seq MachineAffinePowerBatch.batch (.seq (assignments gramSetup) MachineAffineGramCheck.checkedGram)
def cap (D p m : ℕ) := batchCost D p m + (24+MachineAffineGramCheck.checkedCap D p)

theorem capEq (D p m : ℕ) : cap D p m =
    (96*D^2+104*D+80)*m*p + (152*D+152)*p^2 + (568*D+712)*p + 176 := by
  have dotCost : MachineAffineScan.unitCost .dot=72 := by decide
  simp only [cap,batchCost,columnCost,powerCost,matvecCost,MachineAffinePower.rowCost,
    MachineAffineGramCheck.checkedCap,MachineAffineGram.cap,MachineAffineGram.bodyCap,MachineAffineGramRow.rowCost,
    MachineAffineGramRow.allCost,MachineAffineGramNorm.normalizeCost,MachineAffineGramStep.removeCost,
    MachineAffineGramStep.dotCost,MachineAffineGramStep.vecCost,MachineAffineGramMap.cost,MachineAffineGramMap.Op.cost,
    MachineAffineGramCheck.guardedCap,MachineAffineGramCheck.checkCap,MachineAffineGramCheck.oneCap,
    MachineAffineGramIdentity.identityCost,MachineAffineMoments.reduceCost,dotCost]
  ring

theorem fitExec {d n D p N} (xs : List Bool) (tape : Tape d n) (s : State) (h : p≤D) (sv R : ℕ)
    (X : AffineFit.Draws D N) (G : AffineFit.Seed D p) (L : MachineAffinePowerBatch.Geometry D p) (basis : ℕ)
    (bs : 9≤basis) (bd : apart L.dst (p*D) basis (p*D)) (hA : inMatrix s L.matrix (AffineFit.covariance X))
    (hG : MachineAffineGram.columns s L.src (Matrix.of G))
    (ma : s.ints 239=L.matrix) (dim : s.ints 240=D) (ss : s.ints 224=L.src) (ds : s.ints 225=L.dst)
    (tmp : s.ints 226=L.tmp) (exp : s.ints 227=AffineFit.steps D R (AffineFit.tolerance sv))
    (width : s.ints 228=p) (dest : s.ints 223=basis) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap D p (AffineFit.steps D R (AffineFit.tolerance sv)) ∧
      (∀ i : Fin p, inVec t (basis+i.val*D) (AffineFit.fit h sv R X G i)) ∧
      (∀ j, 9≤j → outside L.src (p*D) j → outside L.tmp D j → outside L.dst (p*D) j →
        outside basis (p*D) j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let m := AffineFit.steps D R (AffineFit.tolerance sv)
  obtain ⟨a,ha,cols,fa⟩ := batchExec xs tape s (AffineFit.covariance X) (Matrix.of G) L m hA hG
    ma dim ss ds tmp exp width
  let b := assigned a gramSetup
  have bs258 : b.ints 258=p := (show b.ints 258=a.ints 228 by rfl).trans
    ((fa.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans width)
  have bs259 : b.ints 259=L.dst := (show b.ints 259=a.ints 225 by rfl).trans
    ((fa.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ds)
  have bs263 : b.ints 263=basis := (show b.ints 263=a.ints 223 by rfl).trans
    ((fa.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans dest)
  have bdim : b.ints 240=D := (fa.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim
  obtain ⟨t,c,ht,bc,val,fr,sc,co,ou⟩ := MachineAffineGramCheck.checkedGramExec xs tape b h
    ((AffineFit.covariance X)^m*Matrix.of G) L.dst basis cols L.dstLo bs bd bdim bs258 bs259 bs263
  refine ⟨t,_,ha.seq ((assignmentsExec xs tape gramSetup a).seq ht),?_,val,?_,sc.trans fa.samples,
    co.trans fa.coins,ou.trans fa.output⟩
  · exact Nat.add_le_add_left (Nat.add_le_add_left bc 24) (batchCost D p m)
  · intro j hj h1 h2 h3 h4
    exact (fr j hj h4).trans (fa.data_ j hj h1 h2 h3)

/-- Public natural-arithmetic expression for the full bound, with variables
dimension, sketch width, inverse weight and scale ratio. -/
def capExpr {v} (d p m : MachineSchedule.Expr v) : MachineSchedule.Expr v :=
  let a := (.plus (.plus (.times (.nat 96) (d.power 2)) (.times (.nat 104) d)) (.nat 80) : MachineSchedule.Expr v)
  let b := (.plus (.times (.nat 152) d) (.nat 152) : MachineSchedule.Expr v)
  let c := (.plus (.times (.nat 568) d) (.nat 712) : MachineSchedule.Expr v)
  .plus (.plus (.plus (.times (.times a m) p) (.times b (p.power 2))) (.times c p)) (.nat 176)

theorem capExprEval {v} (x : Fin v → ℕ) (d p m : MachineSchedule.Expr v) :
    (capExpr d p m).eval x=cap (d.eval x) (p.eval x) (m.eval x) := by
  simp [capEq,capExpr,MachineSchedule.Expr.eval]

def stepExpr {v} (d ratio weight : MachineSchedule.Expr v) : MachineSchedule.Expr v :=
  .times (.times (.times (.nat 1000000000000) ((.plus d (.nat 1) : MachineSchedule.Expr v).power 3))
    ((.plus ratio (.nat 1) : MachineSchedule.Expr v).power 2)) weight

theorem stepExprEval {v} (x : Fin v → ℕ) (d ratio weight : MachineSchedule.Expr v)
    (positive : 0<weight.eval x) :
    (stepExpr d ratio weight).eval x=AffineFit.steps (d.eval x) (ratio.eval x) (AffineFit.tolerance (weight.eval x)) := by
  simp [stepExpr,MachineSchedule.Expr.eval,AffineFit.stepsExact _ _ _ positive]

theorem compiledFrame {d n c} {xs : List Bool} {tape : Tape d n} {s t : State}
    (ex : Executes xs tape code s t c) :
    t.inputPos=s.inputPos ∧ ∀ j, j<229 → t.ints j=s.ints j :=
  ⟨MachineAffineFrame.inputPos ex (by decide),fun j hj=>MachineFrame.intsKeep ex (lo:=229) (by decide) hj⟩

end SeparatedGMM.MachineAffinePowerFit
