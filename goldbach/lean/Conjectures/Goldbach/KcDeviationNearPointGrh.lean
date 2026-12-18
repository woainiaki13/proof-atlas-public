import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointGrh.Assembly
import Conjectures.Goldbach.KcDeviationNearPointGrh.WindowClosure
import Conjectures.Goldbach.KcDeviationNearPointGrh.ThinClosure

theorem Conjectures.Goldbach.KcDeviationNearPointGrh : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ d : ℕ, 2 ≤ d → ∃ (c C : ℝ), 0 < c ∧ 1 ≤ C ∧ ∀ (M h : ℝ), C ≤ M → Real.sqrt M * Real.log M ≤ h → h ≤ M / 10 → let E := 1 / Real.log (2 + min (h / (Real.sqrt M * Real.log M)) (Real.log h)); let err := C * h * E ^ c; let frac := C * E ^ c; ((((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ => Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > err ∨ |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > err)))).card : ℝ) ≤ frac * h ∧ (∀ (M' : ℕ), C ≤ (M' : ℝ) → Even M' → ∀ h' : ℝ, Real.sqrt (M' : ℝ) * Real.log (M' : ℝ) ≤ h' → h' ≤ (M' : ℝ) / 10 → let E' := 1 / Real.log (2 + min (h' / (Real.sqrt (M' : ℝ) * Real.log (M' : ℝ))) (Real.log h')); let err' := C * h' * E' ^ c; let frac' := C * E' ^ c; let Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h' ∧ (let TS := ((Finset.Icc 1 (Nat.floor h')).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (let n : ℤ := (M' : ℤ) - 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat - t)) - (hi - lo) * S n.toNat| > err') ∨ (let n : ℤ := (M' : ℤ) + 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat + t)) - (hi - lo) * S n.toNat| > err')))).card : ℝ) ≤ frac' * Y / Real.log Y))) := by
  apply KcNearPointGRH.frozen_of_large_scale_estimates
  · obtain ⟨D,M0,hD,_hM0,H⟩ := KcNearPointGrh.large_scale_ordinary_window
    exact ⟨1/12,D,M0,by norm_num,hD,H⟩
  · intro d hd
    exact KcNearTrueR75.sampled_shift_complete hd
