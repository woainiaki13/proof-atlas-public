import SeparatedGMM.MachineAffineThin
import SeparatedGMM.MachineAffineGramDispatch

/-! A single finite program for the affine reference on both dimension branches. -/
namespace SeparatedGMM.MachineAffineReference
open Machine MachineCompiler MachineInput MachineSchedule MachineAffineGramDispatch
open MachineAffineThin MachineAffineHistory MachineAffineSchedule MachineTapeLayout

def code (A : ℕ) := dispatch low (MachineAffineThin.code A)
def overhead := Expr.plus MachineAffineGramDispatch.prepareCost (.plus (lowCharge lowCost) (.nat 16))
def fuel (A : ℕ) (x : Fin 5 → ℕ) := overhead.eval x + MachineAffineThin.fuel A x

def consumed (A k d sc R : ℕ) := if d≤k then 0 else AffineFit.seedSize A k d R + AffineSampling.sampleSize k d sc R

/-- The contents of the two output buffers are pointwise equal to the affine reference,
for every physical tape and every initial scratch memory with the specified public registers. -/
theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (A : ℕ) (x : Fin 5 → ℕ)
    (hA : 0<A) (hk : 0<x 1) (hd : 0<d) (hs : 0<x 2) (hR : 0<x 3)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (sc : s.samples=0) (bc : s.coins=0)
    (cap : AffineFit.seedSize A (x 1) d (x 3) + AffineSampling.sampleSize (x 1) d (x 2) (x 3)≤n) :
    let N := AffineSampling.sampleSize (x 1) d (x 2) (x 3)
    let S := AffineFit.seedSize A (x 1) d (x 3)
    let h := reordered N S cap (history tape)
    ∃ t c, Executes xs tape (code A) s t c ∧ c≤fuel A x ∧
      ReferenceOut (k:=x 1) t N (AffineFit.reference A (x 1) d (x 2) (x 3) hk hd h) ∧
      t.samples=consumed A (x 1) d (x 2) (x 3) ∧ t.coins=consumed A (x 1) d (x 2) (x 3) ∧
      (∀ j : Fin 5,t.ints j=x j) ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  intro N S h
  by_cases full : d≤x 1
  · obtain ⟨t,ex,orig,basis_,_,ti,st⟩ := referenceLowExec xs tape s x A hk hd rd full h regs (MachineAffineThin.code A)
    have cnt : batchCount.eval x=N := by simpa only [rd] using countEq x
    rw [cnt] at orig basis_
    refine ⟨t,_,ex,?_,⟨orig,basis_⟩,?_,?_,ti,st.output,st.inputPos⟩
    · simp only [fuel,overhead,Expr.eval]; omega
    · simpa only [consumed,if_pos full] using st.samples.trans sc
    · simpa only [consumed,if_pos full] using st.coins.trans bc
  · have thin : x 1<d := by omega
    obtain ⟨u,pre,p⟩ := MachineAffineGramDispatch.prepareExec xs tape s x regs
    have pub (j : Fin 5) := (p.ints j (by omega)).trans (regs j)
    obtain ⟨t,c,ex,hc,ref,ts,tc,ti,to_,tp⟩ := MachineAffineThin.run xs tape u A x hA hk hd hs hR thin rd pub
      (p.streams.samples.trans sc) (p.streams.coins.trans bc) cap
    have s0 : s.ints 0=d := (regs 0).trans rd
    have s1 : s.ints 1=x 1 := regs 1
    refine ⟨t,_,dispatchHigh pre p (by rwa [s0,s1]) ex,?_,ref,?_,?_,ti,to_.trans p.streams.output,tp.trans p.streams.inputPos⟩
    · simp only [fuel,overhead,Expr.eval]; omega
    · simpa only [consumed,if_neg full] using ts
    · simpa only [consumed,if_neg full] using tc

theorem fuelPolynomial (A : ℕ) : ∃ B a : ℕ, ∀ T (x : Fin 5 → ℕ), 1≤T → (∀ i,x i≤T) → fuel A x≤B*T^a := by
  obtain ⟨B,a,left⟩ := polynomialBound overhead
  obtain ⟨C,b,right⟩ := MachineAffineThin.fuelPolynomial A
  refine ⟨B+C,max a b,?_⟩
  intro T x ht hx
  have l := (left T x ht hx).trans (Nat.mul_le_mul_left B (pow_le_pow_right₀ ht (le_max_left a b)))
  have r := (right T x ht hx).trans (Nat.mul_le_mul_left C (pow_le_pow_right₀ ht (le_max_right a b)))
  unfold fuel; rw [Nat.add_mul]; omega
end SeparatedGMM.MachineAffineReference
