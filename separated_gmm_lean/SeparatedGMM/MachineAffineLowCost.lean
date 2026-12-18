import SeparatedGMM.MachineAffineLowStart
import SeparatedGMM.MachineAnnulusLibrary

/-! A public polynomial credit envelope for the complete finite low-dimensional initializer. -/
namespace SeparatedGMM.MachineAffineLowCost
open MachineSchedule MachineNormalProgram MachinePublicTape MachineAffineFresh MachineAffineLowLayout MachineAffineSchedule

def ann {v} (k m : Expr v) : Expr v :=
  let a := @Expr.plus v
  let b := @Expr.times v
  let c := @Expr.nat v
  let times (z i : ℕ) := b (c z) (m.power i)
  a (a (a (a (a (a (a (a (times 160 6) (times 520 5)) (times 456 4)) (times 264 3)) (times 176 2))
    (b (c 392) m)) (b (b (c 72) k) m)) (b (c 40) k)) (c 128)

theorem annEq {v} (k m : Expr v) (x : Fin v → ℕ) : (ann k m).eval x=MachineAnnulusLibrary.budget (k.eval x) (m.eval x) := by
  rw [MachineAnnulusLibrary.budgetEq]; simp only [ann,Expr.eval,evalPower]

def inputs (q m : Expr 5) : Fin 8 → Expr 5 :=
  ![.var 0,.var 1,.var 2,.var 3,.var 4,m,q,(MachineAffineFresh.table q m)[4]'(by change 4 < 7; decide)]

theorem inputsEq (x : Fin 5 → ℕ) (q m : Expr 5) :
    (fun i=>(inputs q m i).eval x) = args x (m.eval x) (q.eval x)
      (metric (x 0) (x 1) (batchCount.eval x) (m.eval x) (q.eval x)) := by
  funext i; fin_cases i <;> rfl

def one (q m : Expr 5) : Expr 5 :=
  let start : Expr 5 := .plus (.plus (.times (.nat 32) (.var 2)) (.nat 80))
    (.plus (.plus (.nat 24) (substitute (inputs q m) (costList MachineAffineLowLayout.table))) (.nat (8*MachineAffineLowStart.ports.length)))
  .plus (.plus start (ann (.var 1) m)) (MachineAffineReadout.capExpr (.var 1) (.var 0) q m)

def tailCost (x : Fin 5 → ℕ) (d N m p : ℕ) := MachineAffineLowStart.cost x m p (metric d (x 1) N m p)+
  MachineAnnulusLibrary.budget (x 1) m+MachineAffineReadout.cap (x 1) d p m

theorem oneEq (x : Fin 5 → ℕ) (q m : Expr 5) :
    (one q m).eval x=tailCost x (x 0) (batchCount.eval x) (m.eval x) (q.eval x) := by
  simp only [one,tailCost,MachineAffineLowStart.cost,Expr.eval,substituteEval,inputsEq,annEq,MachineAffineReadout.capExprEval]

def tail : Expr 5 := .plus (one (.var 0) (lowCount (.var 0))) (one (.var 1) (lowCount (.var 1)))

theorem bounds (x : Fin 5 → ℕ) (d : ℕ) (rd : x 0=d) :
    let N := AffineSampling.sampleSize (x 1) d (x 2) (x 3)
    let p := min d (x 1)
    tailCost x d N (LowInitializer.sampleCount (x 1) p (x 2)) p ≤ tail.eval x := by
  intro N p
  have cnt : batchCount.eval x=N := by simpa only [rd] using countEq x
  have value (q : Expr 5) (w : q.eval x=p) : (one q (lowCount q)).eval x=tailCost x d N (LowInitializer.sampleCount (x 1) p (x 2)) p := by
    rw [oneEq,lowCountEq,rd,cnt,w]
  change _≤((one (.var 0) (lowCount (.var 0))).eval x+(one (.var 1) (lowCount (.var 1))).eval x)
  by_cases full : d≤x 1
  · exact (value (.var 0) (rd.trans (Nat.min_eq_left full).symm)).ge.trans (Nat.le_add_right _ _)
  · exact (value (.var 1) (Nat.min_eq_right (by omega : x 1≤d)).symm).ge.trans (Nat.le_add_left _ _)

def fuel (A : ℕ) (x : Fin 5 → ℕ) := MachineAffineLowPanel.fuel A x+tail.eval x

theorem polynomial (A : ℕ) : ∃ B a : ℕ, ∀ T (x : Fin 5 → ℕ), 1≤T → (∀ i,x i≤T) → fuel A x≤B*T^a := by
  obtain ⟨B,a,l⟩ := MachineAffineLowPanel.fuelPolynomial A
  obtain ⟨C,b,r⟩ := polynomialBound tail
  refine ⟨B+C,max a b,?_⟩
  intro T x ht hx
  rw [Nat.add_mul]
  exact Nat.add_le_add ((l T x ht hx).trans (Nat.mul_le_mul_left B (pow_le_pow_right₀ ht (le_max_left ..))))
    ((r T x ht hx).trans (Nat.mul_le_mul_left C (pow_le_pow_right₀ ht (le_max_right ..))))
end SeparatedGMM.MachineAffineLowCost
