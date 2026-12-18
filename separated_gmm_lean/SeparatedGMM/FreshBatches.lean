import SeparatedGMM.Sampling
import Mathlib.MeasureTheory.Measure.Prod

/-! Adaptive training sees the actual independent tape in order. A bad transition may
be counted only while its previous state is eligible. Different errors can overlap. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SeparatedGMM.FreshBatches
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def pastTape {m n : ℕ} (h : m ≤ n) (x : Fin n → X) (i : Fin m) := x (i.castLE h)

theorem lastJoint (n : ℕ) : MeasurePreserving
    (fun x : Fin (n+1) → X => (fun i : Fin n => x i.castSucc, x (Fin.last n)))
    (Sampling.tape μ (n+1)) ((Sampling.tape μ n).prod μ) := by
  have p := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)
  have hswap : MeasurePreserving Prod.swap (μ.prod (Sampling.tape μ n)) ((Sampling.tape μ n).prod μ) := Measure.measurePreserving_swap
  convert hswap.comp p using 1
  ext x i <;> simp [MeasurableEquiv.piFinSuccAbove,Fin.init]

theorem prefixLaw {n m : ℕ} (h : m ≤ n) : MeasurePreserving (pastTape (X:=X) h)
    (Sampling.tape μ n) (Sampling.tape μ m) := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact MeasurePreserving.id _
  | succ n ih =>
    by_cases hm : m = n+1
    · subst m; exact MeasurePreserving.id _
    · have hmn : m ≤ n := by omega
      exact (ih hmn).comp ((measurePreserving_fst ..).comp (lastJoint μ n))

/-- Joint distribution of all previous samples and the next fresh sample at any
place in one finite tape. A sample may itself contain an entire independent batch. -/
theorem nextGivenPrefix (n : ℕ) (j : Fin n) : MeasurePreserving
    (fun x : Fin n → X => (pastTape (Nat.le_of_lt j.isLt) x, x j))
    (Sampling.tape μ n) ((Sampling.tape μ j.val).prod μ) := by
  exact (lastJoint μ j.val).comp (prefixLaw μ j.isLt)

theorem adaptiveFailure (n : ℕ)
    (eligible : (j : Fin n) → Set (Fin j.val → X))
    (bad : (j : Fin n) → Set ((Fin j.val → X) × X))
    (mEligible : ∀ j, MeasurableSet (eligible j))
    (mBad : ∀ j, MeasurableSet (bad j)) (δ : Fin n → ℝ≥0∞)
    (bound : ∀ j, ∀ prev ∈ eligible j, μ (Prod.mk prev ⁻¹' bad j) ≤ δ j) :
    (Sampling.tape μ n) {x | ∃ j, let prev := pastTape (Nat.le_of_lt j.isLt) x
      prev ∈ eligible j ∧ (prev,x j) ∈ bad j} ≤ ∑ j, δ j := by
  classical
  let S (j : Fin n) := (eligible j ×ˢ (Set.univ : Set X)) ∩ bad j
  have hm (j : Fin n) : MeasurableSet (S j) := ((mEligible j).prod MeasurableSet.univ).inter (mBad j)
  have per (j : Fin n) : ((Sampling.tape μ j.val).prod μ) (S j) ≤ δ j := by
    rw [Measure.prod_apply (hm j)]
    calc
      _ ≤ ∫⁻ _ : Fin j.val → X, δ j ∂Sampling.tape μ j.val := by
        apply lintegral_mono
        intro prev
        by_cases h : prev ∈ eligible j
        · exact (measure_mono (Set.preimage_mono Set.inter_subset_right)).trans (bound j prev h)
        · have emp : Prod.mk prev ⁻¹' S j = ∅ := by ext x; simp [S,h]
          change μ (Prod.mk prev ⁻¹' S j) ≤ δ j
          rw [emp,measure_empty]; exact zero_le _
      _ = δ j := by simp
  let E (j : Fin n) := (fun x : Fin n → X => (pastTape (Nat.le_of_lt j.isLt) x,x j)) ⁻¹' S j
  have event : {x | ∃ j, let prev := pastTape (Nat.le_of_lt j.isLt) x
      prev ∈ eligible j ∧ (prev,x j) ∈ bad j} = ⋃ j, E j := by ext x; simp [E,S]
  rw [event]
  apply (measure_iUnion_fintype_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  exact ((nextGivenPrefix μ n j).measure_preimage (hm j).nullMeasurableSet).trans_le (per j)

end SeparatedGMM.FreshBatches
