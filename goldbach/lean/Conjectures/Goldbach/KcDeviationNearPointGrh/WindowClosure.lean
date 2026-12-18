import Conjectures.Goldbach.KcDeviationNearPointGrh.ExceptionMarkov
import Conjectures.Goldbach.KcDeviationNearPointGrh.OrdinaryComparison
import Conjectures.Goldbach.KcDeviationNearPointGrh.ProgressionScale

namespace KcNearPointGrh

open KcNearPointGRH KcNearPointWheel
open scoped Classical

private theorem guarded_mul (p : Prop) (d₁ d₂ : Decidable p) (a b : ℝ) :
    @ite ℝ p d₁ a 0 * b = @ite ℝ p d₂ (a * b) 0 := by
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  subst d₂
  cases d₁ with
  | isFalse h =>
    change (0 : ℝ) * b = 0
    simp
  | isTrue h => rfl

private theorem wheelSum_filter (z n : ℕ) (T : Finset ℕ) (s : Bool) :
    wheelSum z n T s =
      ((primorial z : ℝ) / (primorial z).totient) *
      ∑ t ∈ T.filter (fun t => t.Coprime (primorial z)), w (if s then n - t else n + t) := by
  classical
  rw [wheelSum, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  simp only [betaV, V]
  apply guarded_mul

theorem wheelSum_progression_eq (z n : ℕ) (h lo hi : ℝ) (lc rc s : Bool) :
    wheelSum z n (smallPrimes h lo hi lc rc) s =
      ∑ t ∈ KcNearPointInterval.originalInterval h lo hi lc rc,
        (if t.Coprime (primorial z) then (primorial z : ℝ) / (primorial z).totient else 0) *
          KcNearPointInterval.wt (KcNearPointInterval.shift s n t) := by
  classical
  have hI : KcNearPointInterval.originalInterval h lo hi lc rc = smallPrimes h lo hi lc rc := by
    unfold KcNearPointInterval.originalInterval smallPrimes
    apply Finset.filter_congr
    intro t _
    rfl
  rw [hI, wheelSum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [betaV, V, KcNearPointInterval.wt, KcNearPointInterval.shift, w]
  have hmul {a b c d : ℝ} (h₁ : a = c) (h₂ : b = d) : a * b = c * d := by rw [h₁, h₂]
  apply hmul <;> rfl

private theorem comparison_wheel_count :
    ∃ C h0 : ℝ, 1 ≤ C ∧ 0 < h0 ∧ ∀ (M h : ℝ) (z : ℕ),
      0 ≤ h → h0 ≤ h → Real.sqrt M ≤ h → h ≤ M / 10 → 8 ≤ z →
      (primorial z : ℝ) ≤ Real.log h →
      ((wheelComparisonBad M h (C * h * (z : ℝ) ^ (-(1 / 12 : ℝ))) z).card : ℝ) ≤
        C * h * (z : ℝ) ^ (-(1 / 12 : ℝ)) := by
  classical
  obtain ⟨C,h0,hC,hh0,H⟩ := KcNearPointOrdinary.exception_count (1/2) (by norm_num)
  refine ⟨C,h0,hC,hh0,?_⟩
  intro M h z hh hh' hh'' hMh hz hV
  have hz' : (2 : ℝ) ≤ z := by exact_mod_cast (show 2 ≤ z by omega)
  have hVeq : KcNearPointOrdinary.Vz (z : ℝ) = primorial z := by
    simp [KcNearPointOrdinary.Vz, primorial]
  have hCw := H M h (z : ℝ) hh' (by rwa [← Real.sqrt_eq_rpow]) hMh hz'
    (by simpa only [hVeq] using hV) C le_rfl
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hCw
  intro n hn
  obtain ⟨hnI, lo, hi, lc, rc, s, h0lo, hlohi, hhi, hbad⟩ := Finset.mem_filter.mp hn
  have hnI' : Nat.ceil M ≤ n ∧ n ≤ Nat.floor (M + h) :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hnI).1
  have hnNS : n ∈ KcNearPointOrdinary.NSet M h := by
    apply Finset.mem_Icc.mpr
    exact ⟨(Nat.ceil_mono (by linarith : M - h ≤ M)).trans hnI'.1, hnI'.2⟩
  obtain ⟨a,b,ha,hb,hE⟩ := KcNearPointOrdinary.dev_interval (z : ℝ) lo hi lc rc (Nat.floor h)
  refine Finset.mem_filter.mpr ⟨hnNS,a,b,ha,hb,?_⟩
  have hm := (hE n).1
  have hp := (hE n).2
  cases s
  · right
    rw [← hp]
    simpa [trueSum, wheelSum_filter, smallPrimes, Finset.filter_filter, hVeq,
      KcNearPointOrdinary.pw, w, and_comm] using hbad
  · left
    rw [← hm]
    simpa [trueSum, wheelSum_filter, smallPrimes, Finset.filter_filter, hVeq,
      KcNearPointOrdinary.pw, w, and_comm] using hbad

theorem large_scale_ordinary_window :
    ∃ D M0 : ℝ, 0 ≤ D ∧ 0 ≤ M0 ∧ ∀ M h : ℝ, M0 ≤ M →
      Real.sqrt M * Real.log M ≤ h → h ≤ M / 10 →
      Real.exp 64 ≤ scale M h →
      let z : ℝ := cutoff M h
      ((integerExceptions M h (D * h * z ^ (-(1 / 12 : ℝ)))).card : ℝ) ≤
        D * z ^ (-(1 / 12 : ℝ)) * h := by
  classical
  obtain ⟨C,h0,hC,hh0,hWheel⟩ := comparison_wheel_count
  obtain ⟨S0,hS0,hTail⟩ := ordinary_deviation_of_wheel
  obtain ⟨Dap,hDap,hAP⟩ := normalized_pointwise_wheel
  let M0 := S0 + Real.exp 2 + h0 ^ 2
  let D := C + Dap + 1 + 800 * Real.exp 18
  have hSpos : 0 ≤ S0 := by linarith
  have hExppos := (Real.exp_pos (2 : ℝ)).le
  have hM00 : 0 ≤ M0 := by dsimp [M0]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; linarith [hDap, Real.exp_pos (18 : ℝ)]
  refine ⟨D,M0,hD0,hM00,?_⟩
  intro M h hM hh hhM hψ
  have hSM : S0 ≤ M := (show S0 ≤ M0 by dsimp [M0]; nlinarith).trans hM
  have hM16 : 16 ≤ M := hS0.trans hSM
  have hExp : Real.exp 2 ≤ M := (show Real.exp 2 ≤ M0 by dsimp [M0]; nlinarith).trans hM
  obtain ⟨hz8,hV,hzlog,hhroot⟩ := cutoff_ranges hExp hh hhM hψ
  let z := cutoff M h
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hh0' : 0 ≤ h := (Real.sqrt_nonneg M).trans hhroot
  have h0h : h0 ≤ h := ((Real.le_sqrt' hh0).mpr
      ((show h0 ^ 2 ≤ M0 by dsimp [M0]; linarith).trans hM)).trans hhroot
  let a := (z : ℝ) ^ (-(1/12 : ℝ))
  let b := (z : ℝ) ^ (-(1/2 : ℝ))
  let A := C * h * a
  let P := Dap * h / (z : ℝ)
  have hAP' : ∀ n ∈ targetEven M h, ∀ (lo hi : ℝ) (lc rc s : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
      |wheelSum z n (smallPrimes h lo hi lc rc) s - (hi - lo) * SV z n| ≤ P := by
    intro n hn lo hi lc rc s hlo hle hhi
    obtain ⟨hnI, hnE⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnlo,hnhi⟩ := Finset.mem_Icc.mp hnI
    have hlower : (M : ℝ) ≤ n := (Nat.le_ceil M).trans (by exact_mod_cast hnlo)
    have hupper : (n : ℝ) ≤ M + h :=
      (by exact_mod_cast hnhi : (n : ℝ) ≤ (Nat.floor (M+h) : ℝ)).trans
        (Nat.floor_le (by linarith))
    rw [wheelSum_progression_eq]
    exact hAP n M h lo hi s lc rc hM16 hh hhM hψ (by linarith) hupper hnE hlo hle hhi
  have hx := hTail M h hSM hhroot hhM z hz8 hzlog A P hAP'
  have hb_le : b ≤ a :=
    Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
  have hzinv : (z : ℝ)⁻¹ ≤ a := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
  have h1 : P ≤ Dap * h * a := by
    unfold P
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hzinv (mul_nonneg hDap.le hh0')
  have h2 : h * b ≤ h * a := mul_le_mul_of_nonneg_left hb_le hh0'
  have hbound : A + P + h * b ≤ D * h * a := by
    dsimp only [D,A]
    have ht : 0 ≤ 800 * Real.exp 18 * h * a := by dsimp only [a]; positivity
    nlinarith only [h1,h2,ht]
  have hsub : integerExceptions M h (D * h * a) ⊆ integerExceptions M h (A + P + h * b) := by
    intro n hn
    simp only [integerExceptions, Finset.mem_filter] at hn ⊢
    obtain ⟨lo,hi,lc,rc,h0,h1,h2,hd⟩ := hn.2.2
    exact ⟨hn.1,hn.2.1,lo,hi,lc,rc,h0,h1,h2,
      hd.imp (lt_of_le_of_lt hbound) (lt_of_le_of_lt hbound)⟩
  have hw : ((wheelComparisonBad M h A z).card : ℝ) ≤ A :=
    hWheel M h z hh0' h0h hhroot hhM hz8 hV
  have hcTail := mul_le_mul_of_nonneg_left hb_le (show 0 ≤ 800 * Real.exp 18 * h by positivity)
  have hdp : 0 ≤ (Dap + 1) * h * a := by dsimp only [a]; positivity
  calc
    _ ≤ ((integerExceptions M h (A + P + h * b)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ (wheelComparisonBad M h A z).card + 800 * Real.exp 18 * h * b := hx
    _ ≤ D * a * h := by
      dsimp only [D,A] at hw ⊢
      nlinarith only [hw,hcTail,hdp]

end KcNearPointGrh