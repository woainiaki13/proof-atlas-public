import SeparatedGMM.MachineNormalProgram

/-! Total-variation guarantee for the output of a fixed finite program in the
user's exact-real arithmetic model. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SeparatedGMM.MachineNormalLaw
open MachineCompiler MachineSchedule MachineNormalProgram TapeLayout

def accepts (P : Machine.Program) (k d s R t n Q : ℕ) (S : Set (Fin Q → ℝ)) : Set (History d n) :=
  {h | ∃ z ∈ S, SeparatedGMM.output P k d s R t n h=some (List.ofFn z)}

/-- For any fixed public polynomial request q(d,k,s,R,t) there is a *single*
program producing that many jointly near-standard-Gaussian real numbers on
the card's unlabeled source. It halts at a universal polynomial credit limit
and satisfies the uniform TV bound on the entire output vector. -/
theorem polynomialNormalProgram (q : Expr 5) :
    ∃ (P : Machine.Program) (B a : ℕ), 1≤B ∧ 1≤a ∧
      ∀ {k d s R t C : ℕ} (p : Parameters k d), 0<k → 0<d → 0<s → 1≤R → p.Promised s R C →
      let size := d+k+s+R+t
      let n := B*size^a
      let Q := q.eval (vars d k s R t)
      (∀ h : History d n, ∃ z : Fin Q → ℝ, SeparatedGMM.output P k d s R t n h=some (List.ofFn z)) ∧
      ∀ S : Set (Fin Q → ℝ), MeasurableSet S →
        MeasurableSet (accepts P k d s R t n Q S) ∧
        |(historyLaw p n).real (accepts P k d s R t n Q S)-
          (Sampling.tape (gaussianReal 0 1) Q).real S|≤1/100 := by
  obtain ⟨A,hA,stat⟩ := GaussianTape.promisedTape
  obtain ⟨B,a,poly⟩ := polynomialBound (bound A q)
  refine ⟨program (cmd A q),B+1,a+1,by omega,by omega,?_⟩
  intro k d s R t C p hk hd hs hR hp size n Q
  let x := vars d k s R t
  have inputs (i : Fin 5) : x i≤size := by fin_cases i <;> simp [x,vars,size] <;> omega
  have sizePos : 1≤size := by dsimp [size]; omega
  have cap : (bound A q).eval x≤n := (poly size x sizePos inputs).trans
    (Nat.mul_le_mul (Nat.le_succ B) (pow_le_pow_right₀ sizePos (Nat.le_succ a)))
  let L := GaussianTape.rejectCount k Q
  let root := GaussianTape.rootCount A k R Q
  have bnd := boundEval A d k s R t q
  change (bound A q).eval x=32*(d+k+s+R+t)+q.cost.eval x+(MachineNormalGenerator.budget A).eval (extVars x Q)+
    40*Q+152+nObs k Q L+nBits Q root at bnd
  have ho : nObs k Q L≤n := by omega
  have hb : nBits Q root≤n := by omega
  let data := layout k Q L root ho hb (d:=d)
  let model := GaussianTape.output hk ⟨0,hd⟩ R root L Q (GaussianTape.eta Q)
  let out (h : History d n) := model (data h)
  have identity (h : History d n) : SeparatedGMM.output (program (cmd A q)) k d s R t n h=some (List.ofFn (out h)) := by
    obtain ⟨_,_,run⟩ := runExact A d k s R t n q ⟨h.1,h.2⟩ hk hd hR hA cap
    exact run
  refine ⟨fun h => ⟨out h,identity h⟩,?_⟩
  intro S mS
  have m := GaussianTape.outputMeasurable hk ⟨0,hd⟩ R root L Q (GaussianTape.eta Q)
  have mp : MeasurePreserving out (historyLaw p n) (GaussianTape.outputLaw p hk ⟨0,hd⟩ R root L Q (GaussianTape.eta Q)) :=
    (show MeasurePreserving model _ _ from ⟨m,rfl⟩).comp (layoutLaw p Q L root ho hb)
  have event : accepts (program (cmd A q)) k d s R t n Q S=out ⁻¹' S := by
    ext h
    constructor
    · rintro ⟨z,hz,words⟩
      rw [identity h] at words
      change out h∈S
      rwa [List.ofFn_injective (Option.some.inj words)]
    · intro hS
      exact ⟨out h,hS,identity h⟩
  rw [event]
  refine ⟨mp.measurable mS,?_⟩
  have push := congrArg ENNReal.toReal (mp.measure_preimage mS.nullMeasurableSet)
  rw [show (historyLaw p n).real (out ⁻¹' S)=_ from push]
  exact stat p hk ⟨0,hd⟩ Q hs hR hp S mS

end SeparatedGMM.MachineNormalLaw
