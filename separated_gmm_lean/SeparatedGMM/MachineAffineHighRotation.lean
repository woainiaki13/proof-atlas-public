import SeparatedGMM.MachineHaarBank

/-! Rotate the entire output of the global affine projection in place in its
shared arena. The original centered/projected rows and every perturbation
remain available to the subsequent scale and phase computations. -/
namespace SeparatedGMM.MachineAffineHighRotation
open Machine MachineCompiler MachineSchedule MachineHaarLayout MachineAffineTranspose
open MachineAffinePower (inVec)
abbrev code := MachineHaarLayout.code

def endAt (raw M p : ℕ) := out raw M p+M*p
def cost (p M : ℕ) := (128*p^2+192*p*M+112*p+120*M+352)+MachineHaarPhysical.cost p M
local infixl:65 " +ₑ " => Expr.plus
local infixl:70 " *ₑ " => Expr.times

def costExpr {v} (p M : Expr v) : Expr v :=
  Expr.nat 152 *ₑ p.power 3 +ₑ Expr.nat 536 *ₑ p.power 2 +ₑ Expr.nat 480 *ₑ p +ₑ Expr.nat 536 +ₑ
    (Expr.nat 120 *ₑ p.power 2 +ₑ Expr.nat 328 *ₑ p +ₑ Expr.nat 184) *ₑ M

theorem costEval {v} (x : Fin v→ℕ) (p M : Expr v) : (costExpr p M).eval x=cost (p.eval x) (M.eval x) := by
  simp only [costExpr,Expr.eval,evalPower,cost,MachineHaarPhysical.costEq]; ring

theorem endEq (raw M p : ℕ) : endAt raw M p=raw+2*M*p+p*p+p := by
  unfold endAt out zeroBase base; ring

abbrev fixed (z : ℕ) := z<240 ∨ (340≤z ∧ z<1242) ∨ 1300≤z

structure Result (s t : State) (p M raw seed : ℕ) (seedLo : 9≤seed) (gap : seed+p*p≤raw)
    (g : Fin (p*p)→ℝ) (X : Fin M→Point p) : Prop where
  rotated : ∀ i : Fin M,inVec t (out raw M p+i.val*p) (TensorPhysicalArray.rotated (HaarGS.fromTape p g) (X i))
  rotation : MachineHaarCache.QR t (cache raw seed M p seedLo gap) g
  zero : inVec t (zeroBase raw M p) (0 : Point p)
  ports : MachineHaarProject.Ports (panel raw seed M p seedLo gap) t
  memory : ∀ j,9≤j → (j<base raw M p ∨ endAt raw M p≤j) → t.reals j=s.reals j
  ints : ∀ j,fixed j → t.ints j=s.ints j
  streams : Streams s t

theorem runFrame {d n} (xs : List Bool) (tape : Tape d n) (s : State) (p M raw seed : ℕ)
    (seedLo : 9≤seed) (gap : seed+p*p≤raw) (dim : s.ints 1240=p) (normal : s.ints 1241=seed)
    (points : s.ints 1244=raw) (count : s.ints 1245=M) (g : Fin (p*p)→ℝ) (X : Fin M→Point p)
    (seeds : ∀ i : Fin (p*p),s.reals (seed+i)=g i) (rows : ∀ i : Fin M,inVec s (raw+i.val*p) (X i)) :
    ∃ t c,Executes xs tape code s t c ∧ c≤cost p M ∧ Result s t p M raw seed seedLo gap g X := by
  let Q:=cache raw seed M p seedLo gap
  let L:=panel raw seed M p seedLo gap
  obtain ⟨a,ex,ap,data_,keep⟩:=setupExec xs tape s p M raw seed seedLo gap dim normal points count
  obtain ⟨t,c,rotate,cap,saved,bank⟩:=MachineHaarPhysical.run xs tape a Q L g X ap
    (fun i=>(congrFun data_.1 _).trans (seeds i)) (fun i j=>(congrFun data_.1 _).trans (rows i j))
    (Or.inl le_rfl) (Or.inl (Nat.le_add_right ..))
  have full : Executes xs tape code s t (setupCost s+c) := ex.seq rotate
  have hi (j : ℕ) (h : 1240≤j) := saved.frame.regs j (Or.inr (by omega))
  refine ⟨t,_,full,by rw [setupCostEq s p M dim count];exact Nat.add_le_add_left cap _,⟨bank,saved.rotation,saved.zero,
    ⟨⟨(hi _ (by decide)).trans ap.dim,(hi _ (by decide)).trans ap.seed,(hi _ (by decide)).trans ap.rotation,
      (hi _ (by decide)).trans ap.origin⟩,(hi _ (by decide)).trans ap.input,(hi _ (by decide)).trans ap.count,(hi _ (by decide)).trans ap.output⟩,?_,?_,
    ⟨saved.frame.samples.trans data_.2.2.1,saved.frame.coins.trans data_.2.2.2.1,saved.frame.output.trans data_.2.2.2.2,
      saved.frame.inputPos.trans data_.2.1⟩⟩⟩
  · intro j lo other
    change j<base raw M p ∨ base raw M p+p*p+p+M*p≤j at other
    exact (saved.memory j lo (by change j<base raw M p ∨ base raw M p+p*p≤j;omega)
      (by change j<base raw M p+p*p ∨ base raw M p+p*p+p≤j;omega)
      (by change j<base raw M p+p*p+p ∨ base raw M p+p*p+p+M*p≤j;omega)).trans (congrFun data_.1 j)
  · intro j hj
    rcases hj with lo | mid | high
    · exact (saved.frame.regs j (by omega)).trans (keep _ (by omega))
    · exact (saved.frame.regs j (by omega)).trans (keep _ (by omega))
    · exact MachineUpperFrame.keep full (bound:=1300) (by decide) high

end SeparatedGMM.MachineAffineHighRotation
