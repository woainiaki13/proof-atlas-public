import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationExceptionFifthLog.Combinatorics

theorem Conjectures.Goldbach.KcDeviationExceptionFifthLog : (by
  classical
  exact
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℝ, 3 ≤ X → ((Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)).card ≤ C * Real.sqrt X * Real.exp (-c * (Real.log X) ^ (1/5 : ℝ) * (Real.log (Real.log X)) ^ (4/5 : ℝ))) := by
  obtain ⟨C, hC, hM⟩ : ∃ C : ℝ, 1 ≤ C ∧ KcFifthLog.MomentBound C :=
    Conjectures.Goldbach.KcDeviationMomentInequality
  obtain ⟨a, N₀, ha, hlocal⟩ := KcFifthLog.dyadic_fifth_log hC hM
  exact KcFifthLog.global_bound_of_dyadic (N₀ := N₀) ha hlocal
