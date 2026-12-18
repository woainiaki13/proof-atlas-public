import Main
import Conjectures.Goldbach.KcDeviationNearPointGrh.ProgressionTransfer
import Conjectures.Goldbach.KcDeviationNearPointGrh.Reduction

namespace KcNearPointGRH

theorem normalized_progression {M h D l : ℝ} (hD : 0 ≤ D) (hM : Real.exp 2 ≤ M)
    (hh : Real.sqrt M * Real.log M ≤ h) (hMh : h ≤ M / 10)
    (hψ : Real.exp 64 ≤ scale M h) (hl : l ≤ h) :
    let δ := h / (M * Real.sqrt (scale M h))
    let z := cutoff M h
    (primorial z : ℝ) *
      (D * Real.sqrt M * Real.log M * (1 + l / (M * δ)) + D * M * δ) ≤
      6 * D * h / (z : ℝ) := by
  dsimp only
  obtain ⟨_, _, _, hcost⟩ := smoothing_scales hM hh hMh hψ
  have hbound := mul_le_mul_of_nonneg_left (hcost l hl) hD
  convert hbound using 1 <;> ring

open KcNearPointInterval
open scoped Classical

theorem normalized_pointwise_wheel :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (M h lo hi : ℝ) (s lc rc : Bool),
      16 ≤ M → Real.sqrt M * Real.log M ≤ h → h ≤ M/10 →
      Real.exp 64 ≤ scale M h → M-h/4 ≤ (n:ℝ) → (n:ℝ) ≤ M+h →
      Even n → 0 ≤ lo → lo ≤ hi → hi ≤ h →
      let z := cutoff M h
      let q := primorial z
      |(∑ t ∈ originalInterval h lo hi lc rc, (if t.Coprime q then (q:ℝ)/q.totient else 0) *
        wt (shift s n t)) - (hi-lo) * ((q:ℝ)/(q.totient:ℝ)^2 *
          (Nat.card {c : ZMod q // IsUnit c ∧ IsUnit ((n : ZMod q) - c)} : ℝ))| ≤
        D * h / (z:ℝ) := by
  classical
  obtain ⟨D,hD,hAP⟩ := pointwise_wheel_of_grh LFunction_eq_zero_re
  refine ⟨6*D,by positivity,?_⟩
  intro n M h lo hi s lc rc hM hh hMh hψ hn1 hn2 he hlo hmid hhi
  have hExp : Real.exp 2 ≤ M := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    exact (mul_le_mul h1 h1 (Real.exp_pos _).le (by norm_num)).trans (by linarith)
  obtain ⟨hd1,hd2,hq,_⟩ := smoothing_scales hExp hh hMh hψ
  have hnon : 0 ≤ h := le_trans hlo (hmid.trans hhi)
  have hA := hAP (cutoff M h) n M h lo hi (h/(M*Real.sqrt (scale M h))) s lc rc
    hM hnon hMh hn1 hn2 he hlo hmid hhi hd1 hd2 hq
  exact hA.trans (normalized_progression hD.le hExp hh hMh hψ (by linarith : hi-lo ≤ h))

end KcNearPointGRH