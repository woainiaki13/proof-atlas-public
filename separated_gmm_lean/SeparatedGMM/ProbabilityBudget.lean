import SeparatedGMM.Statement
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Failure accounting for adaptive stages and an adaptive consumer of a finite random tape. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SeparatedGMM.ProbabilityBudget
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Failure of stage `i` is charged only on paths that passed all preceding stages. -/
def firstFailure (passed : ℕ → Set Ω) (i : ℕ) : Set Ω :=
  {ω | (∀ j < i, ω ∈ passed j) ∧ ω ∉ passed i}

theorem stoppedFailure (passed : ℕ → Set Ω) (n : ℕ) (err : ℕ → ℝ)
    (h : ∀ i < n, μ.real (firstFailure passed i) ≤ err i) :
    μ.real {ω | ∃ i < n, ω ∉ passed i} ≤ ∑ i ∈ Finset.range n, err i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have inc : {ω | ∃ i < n+1, ω ∉ passed i} ⊆
        {ω | ∃ i < n, ω ∉ passed i} ∪ firstFailure passed n := by
      rintro ω ⟨i,hi,hbad⟩
      by_cases earlier : ∃ j < n, ω ∉ passed j
      · exact Or.inl earlier
      · right
        have ix : i = n := by by_contra hne; exact earlier ⟨i,by omega,hbad⟩
        exact ⟨fun j hj => by by_contra hn; exact earlier ⟨j,hj,hn⟩, ix ▸ hbad⟩
    rw [Finset.sum_range_succ]
    exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
      (add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))))

/-- A consumer may read adaptively and use arbitrary comparisons; agreement of all tape
coordinates enforces the same downstream event for both experiments. -/
theorem tapeEventTransfer {A : Type*} (n : ℕ) (x y : Ω → Fin n → A) (S : Set (Fin n → A))
    (err : Fin n → ℝ) (h : ∀ i, μ.real {ω | x ω i ≠ y ω i} ≤ err i) :
    μ.real (x ⁻¹' S) ≤ μ.real (y ⁻¹' S) + ∑ i, err i := by
  classical
  have inc : x ⁻¹' S ⊆ (y ⁻¹' S) ∪ ⋃ i, {ω | x ω i ≠ y ω i} := by
    intro ω hω
    by_cases he : x ω = y ω
    · exact Or.inl (he ▸ hω : y ω ∈ S)
    · right
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      by_contra! hh
      exact he (funext hh)
  have tail : μ.real (⋃ i, {ω | x ω i ≠ y ω i}) ≤ ∑ i, err i := by
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => h i))
    exact measureReal_iUnion_fintype_le _
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans (add_le_add_left tail _))

/-- The five failure allowances used by the paper leave success probability at least 0.73. -/
theorem paperBudget (passed : ℕ → Set Ω) (out : Set Ω) (hMeas : MeasurableSet out)
    (hOut : ∀ ω, (∀ i < 5, ω ∈ passed i) → ω ∈ out)
    (h0 : μ.real (firstFailure passed 0) ≤ 4/100)
    (h1 : μ.real (firstFailure passed 1) ≤ 13/100)
    (h2 : μ.real (firstFailure passed 2) ≤ 1/100)
    (h3 : μ.real (firstFailure passed 3) ≤ 6/100)
    (h4 : μ.real (firstFailure passed 4) ≤ 3/100) : 73/100 ≤ μ.real out := by
  let err := fun i : ℕ => match i with
    | 0 => (4:ℝ)/100 | 1 => 13/100 | 2 => 1/100 | 3 => 6/100 | _ => 3/100
  have bound := stoppedFailure μ passed 5 err (by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> assumption)
  have inc : outᶜ ⊆ {ω | ∃ i < 5, ω ∉ passed i} := by
    intro ω hω
    by_contra! hall
    exact hω (hOut ω (by simpa using hall))
  have total := measureReal_add_measureReal_compl (μ := μ) hMeas
  rw [measureReal_univ_eq_one] at total
  have bad := (measureReal_mono inc).trans bound
  norm_num [err, Finset.sum_range_succ] at bad
  linarith

end SeparatedGMM.ProbabilityBudget
