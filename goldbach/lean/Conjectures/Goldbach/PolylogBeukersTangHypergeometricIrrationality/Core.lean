import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting


section

open Finset

theorem polylog_lcmUpto_dvd_mul_choose (k m : ℕ) (hkm : k ≤ m) :
    Nat.lcmUpto (k + m) ∣ Nat.lcmUpto m * (k + m).choose k := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (Nat.mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero (by omega)))]
  intro p hp
  have hchoose := Nat.factorization_choose' (n := m) (k := k) hp
    (Nat.lt_succ_self (Nat.log p (m + k)))
  rw [Nat.add_comm m k] at hchoose
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero (by omega)),
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp,
    hchoose]
  have hc : Nat.log p (k + m) - Nat.log p m ≤
      #{i ∈ Ico 1 (Nat.log p (k + m) + 1) | p ^ i ≤ k % p ^ i + m % p ^ i} := by
    rw [show Nat.log p (k + m) - Nat.log p m =
        (Ico (Nat.log p m + 1) (Nat.log p (k + m) + 1)).card by
      rw [Nat.card_Ico]
      omega]
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hm : m < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt (by omega)
    have hpow : p ^ i ≤ k + m := Nat.pow_le_of_le_log (by
      by_contra h
      have : Nat.log p (k + m) = 0 := by simp [h]
      omega) (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hi.2⟩, by
      rw [Nat.mod_eq_of_lt (hkm.trans_lt hm), Nat.mod_eq_of_lt hm]
      exact hpow⟩
  simp only [Nat.succ_eq_add_one] at *
  omega

theorem polylog_lcmUpto_le_four_pow_nat (n : ℕ) :
    Nat.lcmUpto n ≤ 4 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> decide
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · rw [show 2 * k = k + k by omega]
      calc
        Nat.lcmUpto (k + k) ≤ Nat.lcmUpto k * (k + k).choose k :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega)))
            (polylog_lcmUpto_dvd_mul_choose k k le_rfl)
        _ ≤ 4 ^ k * 4 ^ k := Nat.mul_le_mul (ih k (by omega)) (by
          rw [← two_mul, show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; rfl]
          exact Nat.choose_le_two_pow (2 * k) k)
        _ = 4 ^ (k + k) := (pow_add _ _ _).symm
    · have h := polylog_lcmUpto_dvd_mul_choose k (k + 1) (by omega)
      rw [show k + (k + 1) = 2 * k + 1 by omega] at h
      calc
        Nat.lcmUpto (2 * k + 1) ≤ Nat.lcmUpto (k + 1) * (2 * k + 1).choose k :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) h
        _ ≤ 4 ^ (k + 1) * 4 ^ k :=
          Nat.mul_le_mul (ih (k + 1) (by omega)) (Nat.choose_middle_le_pow k)
        _ = 4 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega

theorem polylog_lcmUpto_le_four_pow (n : ℕ) :
    (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
  exact_mod_cast polylog_lcmUpto_le_four_pow_nat n

end

section

open Filter in

theorem polylog_lcm_asymptotics :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Real.exp ((1 - ε) * (n : ℝ)) ≤ (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) ∧
      (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) ≤ Real.exp ((1 + ε) * (n : ℝ)) := by
  intro ε hε
  have h := Nat.tendsto_log_lcmUpto_div_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (h.eventually (Ioo_mem_nhds (show 1 - ε < 1 by linarith)
      (show 1 < 1 + ε by linarith)))
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn' : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hn))
  have hbounds := hN n ((le_max_right 1 N).trans hn)
  change 1 - ε < Real.log (Nat.lcmUpto n : ℝ) / n ∧
    Real.log (Nat.lcmUpto n : ℝ) / n < 1 + ε at hbounds
  change Real.exp ((1 - ε) * (n : ℝ)) ≤ (Nat.lcmUpto n : ℝ) ∧
    (Nat.lcmUpto n : ℝ) ≤ Real.exp ((1 + ε) * (n : ℝ))
  have hlog : Real.exp (Real.log (Nat.lcmUpto n : ℝ)) = (Nat.lcmUpto n : ℝ) :=
    Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos n)
  rw [← hlog]
  exact ⟨Real.exp_le_exp.mpr ((lt_div_iff₀ hn').mp hbounds.1).le,
    Real.exp_le_exp.mpr ((div_lt_iff₀ hn').mp hbounds.2).le⟩

end

section

open Filter
open scoped Topology

theorem polylog_exists_decay {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (D : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ n : ℕ, 1 ≤ n ∧ D * δ ^ n < t := by
  have hlim : Tendsto (fun n : ℕ => D * δ ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ₁)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const ht)
  exact ⟨max N 1, le_max_right _ _, hN _ (le_max_left _ _)⟩

theorem polylog_int_abs_ge_one {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  exact_mod_cast Int.one_le_abs hz

theorem polylog_irrationalityCriterion (α : ℝ) (a b : ℕ → ℤ) (δ C M : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hC : 0 < C) (hM : 1 < M)
    (h : ∀ n : ℕ, 1 ≤ n → 0 < |(a n : ℝ) * α + (b n : ℝ)| ∧
      |(a n : ℝ) * α + (b n : ℝ)| ≤ C * δ ^ n ∧ |(a n : ℝ)| ≤ C * M ^ n) :
    Irrational α ∧ ((∀ n : ℕ, 1 ≤ n → a n * b (n + 1) - a (n + 1) * b n ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, ∀ (p : ℤ) (q : ℕ), Q₀ ≤ q →
        ((q : ℝ) ^ (-(1 + Real.log M / (-Real.log δ) + ε))) ≤
          |α - (p : ℝ) / (q : ℝ)|) := by
  constructor
  · rw [irrational_iff_ne_rational]
    intro p q hq hα
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    obtain ⟨n, hn, hsmall⟩ := polylog_exists_decay hδ.le hδ₁ (|(q : ℝ)| * C)
      (show (0 : ℝ) < 1 by norm_num)
    have heq : ((a n * p + b n * q : ℤ) : ℝ) = (q : ℝ) * ((a n : ℝ) * α + (b n : ℝ)) := by
      push_cast
      rw [hα]
      field_simp
    have hne : a n * p + b n * q ≠ 0 := by
      intro hz
      have hzR : ((a n * p + b n * q : ℤ) : ℝ) = 0 := by exact_mod_cast hz
      rw [heq] at hzR
      have hzero := (mul_eq_zero.mp hzR).resolve_left hqR
      simpa [hzero] using (h n hn).1
    have hbound := polylog_int_abs_ge_one hne
    rw [heq, abs_mul] at hbound
    exact (not_lt_of_ge hbound) <| calc
      |(q : ℝ)| * |(a n : ℝ) * α + (b n : ℝ)| ≤ |(q : ℝ)| * (C * δ ^ n) :=
        mul_le_mul_of_nonneg_left (h n hn).2.1 (abs_nonneg _)
      _ < 1 := by simpa only [mul_assoc] using hsmall
  · intro hdet ε hε
    have hMp : 0 < M := lt_trans zero_lt_one hM
    have hL : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ hδ₁)
    obtain ⟨n₀, hn₀, hbase⟩ := polylog_exists_decay hδ.le hδ₁ C
      (show (0 : ℝ) < 1 / 2 by norm_num)
    let A : ℝ := C * M ^ (n₀ + 2)
    have hA : 0 < A := mul_pos hC (pow_pos hMp _)
    have hlim : Tendsto (fun q : ℕ => (q : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    obtain ⟨Q, hQ⟩ := tendsto_atTop_atTop.mp hlim (2 * A)
    refine ⟨max Q 1, ?_⟩
    intro p q hq
    have hq₁ : 1 ≤ q := (le_max_right Q 1).trans hq
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
    have hqP : (0 : ℝ) < q := zero_lt_one.trans_le hqR
    have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hq₁).ne'
    have hlarge := hQ q ((le_max_left Q 1).trans hq)
    let u : ℝ := Real.log (q : ℝ) / (-Real.log δ)
    let k : ℕ := ⌈u⌉₊
    let n : ℕ := n₀ + k
    let r : ℝ := Real.log M / (-Real.log δ)
    have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hqR) hL.le
    have hk : u ≤ (k : ℝ) := Nat.le_ceil u
    have hk' : (k : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one hu).le
    have hn : 1 ≤ n := hn₀.trans (Nat.le_add_right n₀ k)
    have hδu : δ ^ u = (q : ℝ)⁻¹ := by
      rw [Real.rpow_def_of_pos hδ]
      have he : Real.log δ * u = -Real.log (q : ℝ) := by
        dsimp [u]
        field_simp [(Real.log_neg hδ hδ₁).ne]
      rw [he, Real.exp_neg, Real.exp_log hqP]
    have hMk : M ^ k ≤ M * (q : ℝ) ^ r := by
      rw [← Real.rpow_natCast]
      calc
        M ^ (k : ℝ) ≤ M ^ (u + 1) := Real.rpow_le_rpow_of_exponent_le hM.le hk'
        _ = M * (q : ℝ) ^ r := by
          rw [Real.rpow_add hMp, Real.rpow_one, mul_comm]
          congr 1
          rw [Real.rpow_def_of_pos hMp, Real.rpow_def_of_pos hqP]
          congr 1
          dsimp [u, r]
          ring
    have hδk : δ ^ k ≤ (q : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← hδu]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁.le hk
    obtain ⟨m, hnm, hmn, hmne⟩ :
        ∃ m : ℕ, n ≤ m ∧ m ≤ n + 1 ∧ a m * p + b m * (q : ℤ) ≠ 0 := by
      by_cases hnZ : a n * p + b n * (q : ℤ) = 0
      · refine ⟨n + 1, Nat.le_succ n, le_rfl, ?_⟩
        intro hnZ'
        apply hqZ
        refine (mul_eq_zero.mp ?_).resolve_left (hdet n hn)
        calc
          (a n * b (n + 1) - a (n + 1) * b n) * (q : ℤ) =
              a n * (a (n + 1) * p + b (n + 1) * (q : ℤ)) -
                a (n + 1) * (a n * p + b n * (q : ℤ)) := by ring
          _ = 0 := by rw [hnZ, hnZ']; ring
      · exact ⟨n, le_rfl, Nat.le_succ n, hnZ⟩
    have hm := h m (hn.trans hnm)
    have hsmall : (q : ℝ) * |(a m : ℝ) * α + (b m : ℝ)| < 1 / 2 := by
      have hpow : δ ^ m ≤ δ ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁.le (by exact_mod_cast hnm)
      calc
        (q : ℝ) * |(a m : ℝ) * α + (b m : ℝ)| ≤ (q : ℝ) * (C * δ ^ m) :=
          mul_le_mul_of_nonneg_left hm.2.1 hqP.le
        _ ≤ (q : ℝ) * (C * δ ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC.le) hqP.le
        _ ≤ (q : ℝ) * (C * (δ ^ n₀ * (q : ℝ)⁻¹)) := by
          rw [show n = n₀ + k by rfl, pow_add]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hδk (pow_nonneg hδ.le _)) hC.le) hqP.le
        _ = C * δ ^ n₀ := by field_simp
        _ < 1 / 2 := hbase
    have hgrowth : |(a m : ℝ)| ≤ A * (q : ℝ) ^ r := by
      have hpow : M ^ m ≤ M ^ (n + 1) := pow_le_pow_right₀ hM.le hmn
      calc
        |(a m : ℝ)| ≤ C * M ^ m := hm.2.2
        _ ≤ C * M ^ (n + 1) := mul_le_mul_of_nonneg_left hpow hC.le
        _ ≤ C * (M ^ (n₀ + 1) * (M * (q : ℝ) ^ r)) := by
          rw [show n + 1 = n₀ + 1 + k by dsimp [n]; omega, pow_add]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMk (pow_nonneg hMp.le _)) hC.le
        _ = A * (q : ℝ) ^ r := by dsimp [A]; rw [show n₀ + 2 = n₀ + 1 + 1 by omega, pow_succ]; ring
    let E : ℝ := |α - (p : ℝ) / (q : ℝ)|
    have hE : 0 ≤ E := abs_nonneg _
    have hIdentity : ((a m * p + b m * (q : ℤ) : ℤ) : ℝ) =
        (q : ℝ) * ((a m : ℝ) * α + (b m : ℝ)) -
          (a m : ℝ) * ((q : ℝ) * (α - (p : ℝ) / (q : ℝ))) := by
      push_cast
      field_simp
      ring
    have hTriangle :
        (1 : ℝ) ≤ (q : ℝ) * |(a m : ℝ) * α + (b m : ℝ)| + |(a m : ℝ)| * ((q : ℝ) * E) := by
      have hInt := polylog_int_abs_ge_one hmne
      rw [hIdentity] at hInt
      refine hInt.trans ?_
      convert abs_sub_le
        ((q : ℝ) * ((a m : ℝ) * α + (b m : ℝ))) 0
        ((a m : ℝ) * ((q : ℝ) * (α - (p : ℝ) / (q : ℝ)))) using 1
      simp [E, abs_mul, abs_of_pos hqP]
    have hLower : 1 / 2 ≤ (A * (q : ℝ) ^ r * (q : ℝ)) * E := by
      have hHalf : 1 / 2 ≤ |(a m : ℝ)| * ((q : ℝ) * E) := by linarith only [hTriangle, hsmall]
      exact hHalf.trans (by rw [mul_assoc]; exact
        mul_le_mul_of_nonneg_right hgrowth (mul_nonneg hqP.le hE))
    have hUpper : (A * (q : ℝ) ^ r * (q : ℝ)) * (q : ℝ) ^ (-(1 + r + ε)) ≤ 1 / 2 := by
      calc
        (A * (q : ℝ) ^ r * (q : ℝ)) * (q : ℝ) ^ (-(1 + r + ε)) =
            A * ((q : ℝ) ^ r * (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(1 + r + ε))) := by
          rw [Real.rpow_one]
          ring
        _ = A * (q : ℝ) ^ (-ε) := by
          rw [← Real.rpow_add hqP, ← Real.rpow_add hqP]
          congr 2
          ring
        _ = A / (q : ℝ) ^ ε := by rw [Real.rpow_neg hqP.le, div_eq_mul_inv]
        _ ≤ 1 / 2 := (div_le_iff₀ (Real.rpow_pos_of_pos hqP _)).mpr (by linarith only [hlarge])
    exact le_of_mul_le_mul_left (hUpper.trans hLower)
      (mul_pos (mul_pos hA (Real.rpow_pos_of_pos hqP r)) hqP)

end

section

/-
Copyright (c) 2022 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
-- Adapted from dtq1997/zeta2-zeta3-linear-independence, Zeta32/PiSqIrrational.
-- The auxiliary argument uses Cartwright integrals and the final step uses Euler’s value formula.


/-!
# `Real.pi ^ 2` is irrational

The main result of this file is `PolylogCartwright.irrational_pi_sq`.

The proof is Cartwright's integral argument, exactly as in Mathlib's
`Mathlib/Analysis/Real/Pi/Irrational.lean` (the definitions `I`, `sinPoly`, `cosPoly` and the
recursion / evaluation lemmas are copied verbatim, since they are private there). The only new
observation is Niven's: `sinPoly n` is an even polynomial, i.e.
`sinPoly n (θ) = sinPolyY n (θ ^ 2)` for an integer polynomial `sinPolyY n` of degree `≤ n`.
Hence, at `θ = π / 2` (where `cos θ = 0`, `sin θ = 1`),
`I n θ * θ * (θ ^ 2) ^ n = n ! * sinPolyY n (θ ^ 2)`.
If `θ ^ 2 = a / b` with `a, b > 0`, then `b ^ n * sinPolyY n (a / b)` is an integer, equal to
`a ^ n / n ! * θ * I n θ ∈ (0, 2 θ a ^ n / n !]`, which tends to `0`: contradiction.
So `π ^ 2 / 4` is irrational, hence so is `π ^ 2`.
-/


noncomputable section

open intervalIntegral MeasureTheory.MeasureSpace Set Polynomial Real
open scoped Nat

namespace PolylogCartwright.PiSq

/-- The sequence of integrals used for Cartwright's proof of irrationality of `π`. -/
def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

lemma I_zero : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]

lemma recursion' (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * (((n : ℝ) + 1) * (0 ^ n * cos θ))) +
      2 * ((n : ℝ) + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert! (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma recursion (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * ((n : ℝ) + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' (n + 1)]
  push_cast
  ring

lemma I_one : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
  ring

def sinPoly : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • sinPoly (n + 1) + monomial 2 (-4) * sinPoly n

def cosPoly : ℕ → ℤ[X]
  | 0 => 0
  | 1 => monomial 1 (-4)
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • cosPoly (n + 1) + monomial 2 (-4) * cosPoly n

lemma sinPoly_add_cosPoly_eval (θ : ℝ) :
    ∀ n : ℕ,
      I n θ * θ ^ (2 * n + 1) = n ! * ((sinPoly n).eval₂ (Int.castRingHom _) θ * sin θ +
        (cosPoly n).eval₂ (Int.castRingHom _) θ * cos θ)
  | 0 => by simp [sinPoly, cosPoly, I_zero]
  | 1 => by simp [I_one, sinPoly, cosPoly, sub_eq_add_neg]
  | n + 2 => by
      calc I (n + 2) θ * θ ^ (2 * (n + 2) + 1) = I (n + 2) θ * θ ^ 2 * θ ^ (2 * n + 3) := by ring
        _ = 2 * (n + 2) * (2 * n + 3) * (I (n + 1) θ * θ ^ (2 * (n + 1) + 1)) -
            4 * (n + 2) * (n + 1) * θ ^ 2 * (I n θ * θ ^ (2 * n + 1)) := by rw [recursion]; ring
        _ = _ := by simp [sinPoly_add_cosPoly_eval, sinPoly, cosPoly, Nat.factorial_succ]; ring

/-! ### New (Niven): `sinPoly n` is a polynomial in `X ^ 2`. -/

/-- `sinPoly n = sinPolyY n ∘ X ^ 2`: same recursion with `monomial 2` replaced by
`monomial 1`. -/
def sinPolyY : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • sinPolyY (n + 1) + monomial 1 (-4) * sinPolyY n

lemma sinPoly_eval₂_eq (θ : ℝ) :
    ∀ n : ℕ, (sinPoly n).eval₂ (Int.castRingHom ℝ) θ =
      (sinPolyY n).eval₂ (Int.castRingHom ℝ) (θ ^ 2)
  | 0 => by simp [sinPoly, sinPolyY]
  | 1 => by simp [sinPoly, sinPolyY]
  | n + 2 => by
      simp only [sinPoly, sinPolyY, eval₂_add, eval₂_smul, eval₂_mul, eval₂_monomial,
        sinPoly_eval₂_eq θ n, sinPoly_eval₂_eq θ (n + 1)]
      ring

lemma sinPolyY_natDegree_le : ∀ n : ℕ, (sinPolyY n).natDegree ≤ n
  | 0
  | 1 => by simp [sinPolyY]
  | n + 2 => by
    rw [sinPolyY]
    refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
    · exact (sinPolyY_natDegree_le (n + 1)).trans (by simp)
    refine natDegree_mul_le.trans ?_
    have h1 : (monomial 1 (-4 : ℤ)).natDegree ≤ 1 := natDegree_monomial_le _
    have h2 := sinPolyY_natDegree_le n
    omega

lemma is_integer {p : ℤ[X]} (a b : ℤ) {k : ℕ} (hp : p.natDegree ≤ k) :
    ∃ z : ℤ, p.eval₂ (Int.castRingHom ℝ) (a / b) * b ^ k = z := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨p.coeff 0, by simp⟩
    exact ⟨0, by simp [hk.ne']⟩
  refine ⟨∑ i ∈ p.support, p.coeff i * a ^ i * b ^ (k - i), ?_⟩
  conv => lhs; rw [← sum_monomial_eq p]
  rw [eval₂_sum, sum, Finset.sum_mul, Int.cast_sum]
  simp only [eval₂_monomial, eq_intCast, div_pow, Int.cast_mul, Int.cast_pow]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have ik := (le_natDegree_of_mem_supp i hi).trans hp
  rw [mul_assoc, div_mul_comm, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_pow,
    ← pow_sub_mul_pow b ik, ← Int.cast_div_charZero, Int.mul_ediv_cancel _ (pow_ne_zero _ hb),
    ← mul_assoc, mul_right_comm, ← Int.cast_pow]
  exact dvd_mul_left _ _

open Filter

lemma I_pos : 0 < I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

lemma I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg I_pos.le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  have : |1 - x ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  bound [abs_cos_le_one]

lemma not_irrational_exists_rep {x : ℝ} :
    ¬Irrational x → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ x = a / b := by
  rw [Irrational, not_not, mem_range]
  rintro ⟨q, rfl⟩
  exact ⟨q.num, q.den, q.pos, by exact_mod_cast (Rat.num_div_den _).symm⟩

end PolylogCartwright.PiSq

namespace PolylogCartwright

open PolylogCartwright.PiSq Filter

/-- `π ^ 2` is irrational (Niven's variant of Cartwright's argument). -/
theorem irrational_pi_sq : Irrational (π ^ 2) := by
  apply Irrational.of_div_natCast 4
  have h4 : (π ^ 2 / ((4 : ℕ) : ℝ)) = (π / 2) ^ 2 := by push_cast; ring
  rw [h4]
  by_contra h'
  obtain ⟨a, b, hb, h⟩ := not_irrational_exists_rep h'
  have hθ : 0 < π / 2 := pi_div_two_pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have ha : (0 : ℝ) < a := by
    have : 0 < (a : ℝ) / b := h ▸ pow_pos hθ 2
    rwa [lt_div_iff₀ hbR, zero_mul] at this
  have k (n : ℕ) : 0 < (a : ℝ) ^ n / n ! * (π / 2) := by positivity
  have j : ∀ᶠ n : ℕ in atTop, (a : ℝ) ^ n / n ! * (π / 2) * I n (π / 2) < 1 := by
    have hlim := ((FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)).const_mul
      (2 * (π / 2))).eventually_lt_const (show (2 * (π / 2)) * 0 < 1 by simp)
    filter_upwards [hlim] with n hn
    calc (a : ℝ) ^ n / n ! * (π / 2) * I n (π / 2) ≤ (a : ℝ) ^ n / n ! * (π / 2) * 2 :=
          mul_le_mul_of_nonneg_left (I_le _) (k n).le
      _ = 2 * (π / 2) * ((a : ℝ) ^ n / n !) := by ring
      _ < 1 := hn
  obtain ⟨n, hn⟩ := j.exists
  have hn' : 0 < (a : ℝ) ^ n / n ! * (π / 2) * I n (π / 2) := mul_pos (k _) I_pos
  obtain ⟨z, hz⟩ : ∃ z : ℤ,
      (sinPolyY n).eval₂ (Int.castRingHom ℝ) (a / b) * ((b : ℤ) : ℝ) ^ n = z :=
    is_integer a b (sinPolyY_natDegree_le n)
  have e := sinPoly_add_cosPoly_eval (π / 2) n
  rw [cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, add_zero, sinPoly_eval₂_eq, h] at e
  have hpow : (π / 2) ^ (2 * n + 1) = (π / 2) * ((a : ℝ) / b) ^ n := by
    rw [pow_succ, pow_mul, h, mul_comm]
  rw [hpow] at e
  have key : (a : ℝ) ^ n / n ! * (π / 2) * I n (π / 2) =
      (sinPolyY n).eval₂ (Int.castRingHom ℝ) (a / b) * ((b : ℤ) : ℝ) ^ n := by
    have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    have hbn : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hbR n
    rw [div_pow] at e
    push_cast
    field_simp at e ⊢
    linear_combination e
  have : (0 : ℝ) < z ∧ (z : ℝ) < 1 := by
    rw [← hz, ← key]
    exact ⟨hn', hn⟩
  norm_cast at this
  lia

end PolylogCartwright
namespace PolylogCartwright

theorem zeta_two_irrational : Irrational (riemannZeta 2).re := by
  have hz : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [riemannZeta_two]
    push_cast
    rfl
  rw [hz, Complex.ofReal_re]
  simpa using irrational_pi_sq.div_natCast (m := 6) (by norm_num)

end PolylogCartwright

end

end
