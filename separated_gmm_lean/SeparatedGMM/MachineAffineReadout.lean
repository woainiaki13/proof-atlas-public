import SeparatedGMM.MachineAffineReadoutRows
import SeparatedGMM.MachineSchedule

/-! Numerical low-dimensional readout from the materialized mask table and the
row-major projected observations. Masks with no members produce the zero
projected center and the reference origin as their ambient center. -/
namespace SeparatedGMM.MachineAffineReadout
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineAffineTranspose
open MachineAffinePower (inVec)
open AffineSampling

def transposePorts : List Assignment := [.copy 291 454,.copy 286 458,.copy 289 452,.copy 290 451,.copy 287 452]
def code := Stmt.seq (assignments transposePorts) (.seq transpose rows)
def cap (k d p m : ℕ) := 40+(((56+32*p)*m+56)*p+8)+rowsCap k d p m

structure Frame {k d p m : ℕ} (s t : State) (L : Layout k d p m) : Prop where
  regs : ∀ j,j<284 → t.ints j=s.ints j
  io : Streams s t
  mem : ∀ j,30≤j → outside L.transposed (p*m) j → outside L.means (k*p) j →
    outside L.result (k*d) j → t.reals j=s.reals j

theorem readoutExec {D n k d p m} (xs : List Bool) (tape : Tape D n) (s : State)
    (L : Layout k d p m) (P : AffineFit.Plane d p) (X : Fin m → Point p) (scale : ℕ) (reg : Registers L s)
    (mask : ∀ i : Fin k,∀ j : Fin m,s.reals (L.masks+i.val*m+j)=
      if j∈LowReadout.groupAt scale (fun z=>vec (X z)) i then 1 else 0)
    (raw : ∀ i : Fin m,inVec s (L.points+i.val*p) (X i))
    (origin : inVec s L.origin P.1) (basis : ∀ a : Fin p,inVec s (L.basis+a.val*d) (P.2 a)) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap k d p m ∧
      (∀ i : Fin k,inVec t (L.means+i.val*p) (LowReadout.centers k scale X i)) ∧
      (∀ i : Fin k,inVec t (L.result+i.val*d) (AffineFit.liftCenter P (LowReadout.centers k scale X i))) ∧ Frame s t L := by
  let a := assigned s transposePorts
  have b291 : a.ints 291=L.points := reg.points
  have b286 : a.ints 286=L.transposed := reg.transposed
  have b289 : a.ints 289=p := reg.width
  have b290 : a.ints 290=m := reg.size
  have b287 : a.ints 287=p := reg.width
  obtain ⟨b,hb,xx,bm,_,bi,io⟩ := transposeExec xs tape m p p a b289 b290 b287
    (by rw [b291,b286]; exact L.pointsEnd)
  have fixed (j : ℕ) (hj : j<284 ∨ 291<j) : b.ints j=s.ints j := by
    rw [bi j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [a,transposePorts,assigned,Assignment.act,setI,write,show j≠291 by omega,show j≠286 by omega,
      show j≠289 by omega,show j≠290 by omega,show j≠287 by omega]
  have earlier (j : ℕ) (hj : j<L.transposed) : b.reals j=s.reals j := bm j (by rw [b286]; exact Or.inl hj)
  have mat (z : Fin p) (j : Fin d) : b.reals (L.basis+z.val*d+j)=P.2 z j := by
    have e := Nat.mul_le_mul_right d z.isLt
    rw [Nat.succ_mul] at e
    exact (earlier _ (by have := L.basisEnd; have := j.isLt; omega)).trans (basis z j)
  have rows_ (i : Fin k) (j : Fin m) : b.reals (L.masks+i.val*m+j)=
      if j∈LowReadout.groupAt scale (fun z=>vec (X z)) i then 1 else 0 := by
    have e := Nat.mul_le_mul_right m i.isLt
    rw [Nat.succ_mul] at e
    exact (earlier _ (by have := L.masksEnd; have := j.isLt; omega)).trans (mask i j)
  have coords (z : Fin p) (j : Fin m) : b.reals (L.transposed+z.val*m+j)=X j z := by
    rw [←b286,xx,b291]; exact raw j z
  obtain ⟨t,c,ht,bound,vals,fr⟩ := rowsExec xs tape b L P X _ (reg.transfer (fun j lo _=>fixed j (Or.inr (by omega))))
    rows_ coords (fun j=>(earlier _ (by have := L.originEnd; have := j.isLt; omega)).trans (origin j)) mat
  refine ⟨t,_,(assignmentsExec xs tape transposePorts s).seq (hb.seq ht),?_,?_,?_,
    ⟨fun j hj=>(fr.regs j (by omega)).trans (fixed j (Or.inl hj)),
      ⟨fr.io.samples.trans io.samples,fr.io.coins.trans io.coins,fr.io.output.trans io.output,
        fr.io.inputPos.trans io.inputPos⟩,?_⟩⟩
  · change 40+(_+c)≤_
    unfold cap; omega
  · intro i; exact vals.projected i i.isLt
  · intro i; exact vals.ambient i i.isLt
  · intro j lo tr om od
    exact (fr.mem j lo om od).trans (bm j (by rw [b286]; exact tr))

def capExpr {v} (k d p m : MachineSchedule.Expr v) : MachineSchedule.Expr v :=
  let plus := @MachineSchedule.Expr.plus v
  let mul := @MachineSchedule.Expr.times v
  let nat := @MachineSchedule.Expr.nat v
  let tr := plus (mul (plus (mul (plus (nat 56) (mul (nat 32) p)) m) (nat 56)) p) (nat 8)
  let groups := plus (nat 136) (plus (mul (plus (mul (nat 112) m) (nat 152)) p) (nat 8))
  let lifts := plus (plus (plus (mul (mul (nat 56) p) d) (mul (nat 80) p)) (mul (nat 48) d)) (nat 88)
  let advance_ := plus (plus (plus (mul (nat 32) m) (mul (nat 32) p)) (mul (nat 32) d)) (nat 48)
  let one_ := plus (plus (plus groups (nat 48)) lifts) advance_
  plus (plus (nat 40) tr) (plus (mul (plus one_ (nat 24)) k) (nat 40))

theorem capExprEval {v} (x : Fin v → ℕ) (k d p m : MachineSchedule.Expr v) :
    (capExpr k d p m).eval x=cap (k.eval x) (d.eval x) (p.eval x) (m.eval x) := by
  simp only [capExpr,MachineSchedule.Expr.eval,cap,rowsCap,rowCap,MachineAffineReadoutMean.cap,
    MachineAffineReadoutLift.costFormula]

end SeparatedGMM.MachineAffineReadout
