import SeparatedGMM.MachineBasinRegisters
import SeparatedGMM.BasinHistory
import SeparatedGMM.TapeLayout

/-! Verification of the original-space basin pilot on a segment of the
canonical unlabeled history, including its positive-variance fallback. -/
noncomputable section
open MeasureTheory Matrix Set
namespace SeparatedGMM.MachineBasinPilot
open Machine MachineCompiler MachineAffineBatch BasinInitialization BasinNearest

/-- The subarray consumed by the pilot has the specified independent mixture
law, at any fixed initial sample cursor and on any sufficiently long tape. -/
theorem rowsLaw {k d n} (P : Parameters k d) (start N : ℕ) (cap : start+N≤n) :
    MeasurePreserving (fun h : History d n => rows ⟨h.1,h.2⟩ start N cap)
      (historyLaw P n) (Sampling.tape P.law N) := by
  have first : MeasurePreserving Prod.fst (historyLaw P n) (Sampling.tape P.law n) :=
    measurePreserving_fst ..
  exact (measurePreserving_snd ..).comp ((TapeLayout.splitLaw P.law start N).comp
    ((FreshBatches.prefixLaw P.law cap).comp first))

private theorem transfer {k d p n w R C} (P : Parameters k d)
    (U : Matrix (Fin p) (Fin d) ℝ) (orth : U*Uᵀ=1)
    (o : Point d) (c : Fin k → Point d) (τ : Equiv.Perm (Fin k)) (hk : 3≤k)
    (kw : k≤w) (pk : p≤k) (hd : 0<d) (hr : 1≤R) (large : 32≤C)
    (prom : P.Promised w R C) (rough : Rough P c τ)
    (res : ∀ i, AffineFit.error U o (P.center i)≤(P.scale i:ℝ)/100)
    (start : ℕ) (cap : start+pilotSize k w p≤n)
    (G : History d n → Prop)
    (accept : ∀ h, Basin P (estimate U o (by omega) (pilotPositive (by omega) (by omega))
      c (rows ⟨h.1,h.2⟩ start _ cap)) τ → G h) :
    (historyLaw P n).real {h | ¬G h} ≤1/100 := by
  let N := pilotSize k w p
  let E := {X : Fin N → Point d | ¬Basin P (estimate U o (by omega)
    (pilotPositive (by omega) (by omega)) c X) τ}
  let F (h : History d n) := rows ⟨h.1,h.2⟩ start N cap
  have sub : {h | ¬G h} ⊆ F ⁻¹' E := fun h bad hit => bad (accept h hit)
  apply (measureReal_mono (μ:=historyLaw P n) sub).trans
  have measure := (rowsLaw P start N cap).measure_preimage_le E
  exact (ENNReal.toReal_mono (measure_ne_top _ _) measure).trans
    (fixedPilot P U orth o c τ hk kw pk hd hr large prom rough res)

open MachineBasinDispatch

def program := Stmt.seq MachineBasinDispatch.full MachineBasinFit.program

/-- The bound only depends on public sizes. Absolute memory addresses may be
arbitrarily large. -/
def bound (a : Fin 8 → ℕ) :=
  let N := pilotSize (a 0) (a 3) (a 2)
  allocateCost.eval a + cost (a 0) (a 1) N + MachineBasinFit.bound (a 0) (a 1) (a 2) N

structure Final (s t : State) (base k d N : ℕ) : Prop where
  samples : t.samples=s.samples+N
  coins : t.coins=s.coins
  inputPos : t.inputPos=s.inputPos
  output : t.outputRev=s.outputRev
  buffer : t.ints 9=base
  words : t.ints 8=k*(d+2)
  registers : ∀ j, MachineBasinRegisters.protectedReg j → t.ints j=s.ints j
  dim : t.ints 0=s.ints 0

/-- The actual machine consumes the next independent unlabeled sample
block and puts the mathematically specified estimator in its output buffer. -/
theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (dim : s.ints 0=d) (hd : 0<d) (hk : 0<s.ints 1) (hw : 0<s.ints 2)
    (U : Matrix (Fin (s.ints 665)) (Fin d) ℝ) (o : Point d) (c : Fin (s.ints 1) → Point d)
    (safe : Ordered (layoutOf (arguments s)) (s.ints 1) d (s.ints 665) (pilotSize (s.ints 1) (s.ints 2) (s.ints 665)))
    (cap : s.samples+pilotSize (s.ints 1) (s.ints 2) (s.ints 665)≤n)
    (cc : rowMajor s (s.ints 666) c)
    (origin : ∀ j : Fin d,s.reals (s.ints 667+j.val)=o j)
    (matrix : ∀ i : Fin (s.ints 665),∀ j : Fin d,s.reals (s.ints 668+i.val*d+j.val)=U i j) :
    let N := pilotSize (s.ints 1) (s.ints 2) (s.ints 665)
    let L := layoutOf (arguments s)
    ∃ t charge, Executes xs tape program s t charge ∧ charge≤bound (arguments s) ∧
      MachineBasinFit.Result t L.result (estimate U o hk (pilotPositive hk hw) c (rows tape s.samples N cap)) ∧
      Final s t L.result (s.ints 1) d N := by
  intro N L
  let X := rows tape s.samples N cap
  let l (j : Fin N) := nearest hk c (X j)
  obtain ⟨u,eu,book,pre,tables,dr,nr⟩ := fullExec xs tape s dim hk hw c safe cap cc
  have ou (j : Fin d) : u.reals (L.origin+j.val)=o j := (pre.origin safe j).trans (origin j)
  have mat (i : Fin (s.ints 665)) (j : Fin d) : u.reals (L.matrix+i.val*d+j.val)=U i j :=
    (pre.matrix safe i j).trans (matrix i j)
  obtain ⟨t,q,ex,cost_,v,fr⟩ := MachineBasinFit.execute xs tape u L U o l X (pilotPositive hk hw) hd
    book.toPermanent safe tables.labels tables.transposed ou mat nr dr
  refine ⟨t,_,eu.seq ex,?_,v,fr.stable.samples.trans pre.samples,fr.stable.coins.trans pre.coins,
    fr.stable.input.trans pre.inputPos,fr.stable.output.trans pre.output,
    (fr.ints 9 (by decide)).trans book.toPermanent.output,(fr.ints 8 (by decide)).trans book.toPermanent.words,
    (fun _ hj => MachineBasinRegisters.preserved (eu.seq ex) hj),(fr.ints 0 (by decide)).trans (book.inputDim.trans dim.symm)⟩
  change _≤allocateCost.eval (arguments s)+cost (s.ints 1) (s.ints 0) N+MachineBasinFit.bound (s.ints 1) (s.ints 0) (s.ints 665) N
  rw [dim]
  exact Nat.add_le_add_left cost_ _

set_option maxHeartbeats 1200000 in
theorem polynomial : ∃ B e : ℕ,∀ a : Fin 8 → ℕ, bound a ≤ B*(a 0+a 1+a 2+a 3+1)^e := by
  obtain ⟨A,e,h⟩ := fullCostPolynomial
  let b := 2000*2000004^3
  refine ⟨A+b,max e 9,fun a=>?_⟩
  let S := a 0+a 1+a 2+a 3+1
  let N := pilotSize (a 0) (a 3) (a 2)
  have pos : 1≤S := by dsimp [S];omega
  have cube : S≤S^3 := le_self_pow pos (by decide)
  have hk : a 0≤S := by dsimp [S];omega
  have hw : a 3≤S := by dsimp [S];omega
  have ps : a 2+a 3+1≤S := by dsimp [S];omega
  have ncap : N≤2000000*S^3 := by
    change 2*a 3*(1000000*a 0*(a 2+a 3+1))≤_
    calc
      _ ≤ (2*S)*(1000000*S*S) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) ps)
      _ = _ := by ring
  have q : a 0+a 1+a 2+N+1≤2000004*S^3 := by
    have : a 0+a 1+a 2+1≤S := by dsimp [S]; omega
    omega
  have fit : MachineBasinFit.bound (a 0) (a 1) (a 2) N ≤ b*S^9 := by
    calc
      _ ≤ 2000*(2000004*S^3)^3 := (MachineBasinFit.costBound ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q _))
      _ = _ := by
        change 2000*(2000004*S^3)^3=(2000*2000004^3)*S^9
        rw [mul_pow,←pow_mul]; ac_rfl
  change _ ≤ (A+b)*S^(max e 9)
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h a).trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ pos (le_max_left e 9))))
    (fit.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ pos (le_max_right e 9))))

/-- From any fixed correct preceding affine/coarse state, a canonical machine
history misses a valid basin output with probability at most one percent. -/
theorem failure {d n R C} (xs : List Bool) (s : State) (P : Parameters (s.ints 1) d)
    (U : Matrix (Fin (s.ints 665)) (Fin d) ℝ) (orth : U*Uᵀ=1)
    (o : Point d) (c : Fin (s.ints 1) → Point d) (τ : Equiv.Perm (Fin (s.ints 1)))
    (hk : 3≤s.ints 1) (kw : s.ints 1≤s.ints 2) (pk : s.ints 665≤s.ints 1)
    (dim : s.ints 0=d) (hd : 0<d) (hr : 1≤R) (large : 32≤C)
    (prom : P.Promised (s.ints 2) R C) (rough : Rough P c τ)
    (res : ∀ i, AffineFit.error U o (P.center i)≤(P.scale i:ℝ)/100)
    (safe : Ordered (layoutOf (arguments s)) (s.ints 1) d (s.ints 665) (pilotSize (s.ints 1) (s.ints 2) (s.ints 665)))
    (cap : s.samples+pilotSize (s.ints 1) (s.ints 2) (s.ints 665)≤n)
    (cc : rowMajor s (s.ints 666) c)
    (origin : ∀ j : Fin d,s.reals (s.ints 667+j.val)=o j)
    (matrix : ∀ i : Fin (s.ints 665),∀ j : Fin d,s.reals (s.ints 668+i.val*d+j.val)=U i j) :
    let N := pilotSize (s.ints 1) (s.ints 2) (s.ints 665)
    let base := (layoutOf (arguments s)).result
    (historyLaw P n).real {h | ¬∃ t charge q, Executes xs ⟨h.1,h.2⟩ program s t charge ∧
      charge≤bound (arguments s) ∧ MachineBasinFit.Result t base q ∧
      Final s t base (s.ints 1) d N ∧ Basin P q τ} ≤1/100 := by
  intro N base
  apply transfer P U orth o c τ hk kw pk hd hr large prom rough res s.samples cap
  intro h hit
  obtain ⟨t,charge,ex,b,val,fr⟩ := execute xs ⟨h.1,h.2⟩ s dim hd (by omega) (by omega) U o c safe cap cc origin matrix
  exact ⟨t,charge,_,ex,b,val,fr,hit⟩

end SeparatedGMM.MachineBasinPilot
