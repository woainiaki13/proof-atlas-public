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

import Conjectures.Goldbach.PolylogBeukersTangHypergeometricIrrationality.InfinitudeA

namespace BallRivoalProof
open scoped BigOperators

noncomputable def zetaReal (j : ℕ) : ℝ :=
  ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ j

lemma riemannZeta_nat_eq_zetaReal {j : ℕ} (hj : 2 ≤ j) :
    riemannZeta (j : ℂ) = (zetaReal j : ℂ) := by
  have hj1 : 1 < ((j : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (show 1 < j by omega)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hj1]
  unfold zetaReal
  rw [Complex.ofReal_tsum]
  congr 1; ext m
  push_cast
  rw [Complex.cpow_natCast]

lemma summable_one_div_nat_add_pow {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1 + (k : ℝ)) ^ j) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ j)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  have hshift := (summable_nat_add_iff (k + 1)).mpr hbase
  refine hshift.congr fun m => ?_
  rw [one_div]; congr 1; push_cast; ring

lemma hasSum_one_div_nat_add_pow {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    HasSum (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1 + (k : ℝ)) ^ j)
      (zetaReal j - ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j) := by
  have hsum0 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ j) := by
    simpa using summable_one_div_nat_add_pow hj 0
  have hshift := hsum0.sum_add_tsum_nat_add k
  have hfin : ∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 1) ^ j =
      ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro i1 _ i2 _ h; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨i - 1, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro i _; push_cast; rfl
  have htsum : ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1 + (k : ℝ)) ^ j =
      zetaReal j - ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j := by
    have heq : (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1 + (k : ℝ)) ^ j) =
        (fun m : ℕ => (1 : ℝ) / (((m + k : ℕ) : ℝ) + 1) ^ j) := by
      ext m; push_cast; ring_nf
    rw [heq]
    unfold zetaReal
    linarith
  rw [← htsum]
  exact (summable_one_div_nat_add_pow hj k).hasSum

lemma hasSum_harmonic_diff {n : ℕ} (w : ℕ → ℝ)
    (hsum0 : ∑ k ∈ Finset.range (n + 1), w k = 0) :
    HasSum (fun m : ℕ => ∑ k ∈ Finset.range (n + 1), w k / ((m : ℝ) + 1 + (k : ℝ)))
      (-∑ k ∈ Finset.range (n + 1), w k * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ)) := by
  -- Show finite sums converge to the target and terms are absolutely summable
  have hsummable : Summable (fun m : ℕ =>
      ∑ k ∈ Finset.range (n + 1), w k / ((m : ℝ) + 1 + (k : ℝ))) := by
    have hrew : ∀ m : ℕ,
        ∑ k ∈ Finset.range (n + 1), w k / ((m : ℝ) + 1 + (k : ℝ)) =
        ∑ k ∈ Finset.range (n + 1), w k * (1 / ((m : ℝ) + 1 + (k : ℝ)) - 1 / ((m : ℝ) + 1)) := by
      intro m
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one_div, ← Finset.sum_div, hsum0, zero_div,
        sub_zero]
    rw [show (fun m : ℕ => ∑ k ∈ Finset.range (n + 1), w k / ((m : ℝ) + 1 + (k : ℝ))) =
        (fun m : ℕ => ∑ k ∈ Finset.range (n + 1),
          w k * (1 / ((m : ℝ) + 1 + (k : ℝ)) - 1 / ((m : ℝ) + 1))) from funext hrew]
    apply summable_sum
    intro k _
    have hbound : ∀ m : ℕ,
        ‖w k * (1 / ((m : ℝ) + 1 + (k : ℝ)) - 1 / ((m : ℝ) + 1))‖ ≤
        (|w k| * (k : ℝ)) * (1 / ((m : ℝ) + 1) ^ 2) := by
      intro m
      rw [Real.norm_eq_abs, abs_mul]
      have hdiff : 1 / ((m : ℝ) + 1 + (k : ℝ)) - 1 / ((m : ℝ) + 1) =
          -(k : ℝ) / (((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1)) := by
        have h1 : (m : ℝ) + 1 + (k : ℝ) ≠ 0 := by positivity
        have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      rw [hdiff, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
        abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1))]
      have hden : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        nlinarith
      have hdiv : (k : ℝ) / (((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1)) ≤
          (k : ℝ) / ((m : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity) hden
      calc |w k| * ((k : ℝ) / (((m : ℝ) + 1 + (k : ℝ)) * ((m : ℝ) + 1)))
          ≤ |w k| * ((k : ℝ) / ((m : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
        _ = |w k| * (k : ℝ) * (1 / ((m : ℝ) + 1) ^ 2) := by ring
    exact Summable.of_norm_bounded (((summable_one_div_nat_add_pow (j := 2) (by omega) 0).congr
      (fun m => by simp)).mul_left (|w k| * (k : ℝ))) hbound
  -- Identify the sum via limit of finite sums
  have htend : Filter.Tendsto
      (fun M : ℕ => ∑ m ∈ Finset.range M,
        ∑ k ∈ Finset.range (n + 1), w k / ((m : ℝ) + 1 + (k : ℝ)))
      Filter.atTop
      (nhds (-∑ k ∈ Finset.range (n + 1), w k * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ))) := by
    have hpart : ∀ M : ℕ,
        ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (n + 1), w k / ((m : ℝ) + 1 + (k : ℝ)) =
        (-∑ k ∈ Finset.range (n + 1), w k * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ)) +
        ∑ k ∈ Finset.range (n + 1), w k * ∑ i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / (i : ℝ) := by
      intro M
      rw [Finset.sum_comm]
      have hzero_M : ∑ k ∈ Finset.range (n + 1),
          w k * ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) = 0 := by
        rw [← Finset.sum_mul, hsum0, zero_mul]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range M, w k / ((m : ℝ) + 1 + (k : ℝ)) =
          w k * (-(∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ)) +
            ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) +
            ∑ i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / (i : ℝ)) := by
        intro k _
        have h1 : ∑ m ∈ Finset.range M, w k / ((m : ℝ) + 1 + (k : ℝ)) =
            w k * ∑ i ∈ Finset.Icc (k + 1) (M + k), (1 : ℝ) / (i : ℝ) := by
          have hrew : ∀ m : ℕ, w k / ((m : ℝ) + 1 + (k : ℝ)) =
              w k * ((1 : ℝ) / ((m : ℝ) + 1 + (k : ℝ))) := fun m => by ring
          simp_rw [hrew, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_bij (fun m _ => m + 1 + k) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
          · intro m1 _ m2 _ h; omega
          · intro i hi; simp only [Finset.mem_Icc] at hi
            exact ⟨i - 1 - k, by simp only [Finset.mem_range]; omega, by omega⟩
          · intro m _; push_cast; rfl
        rw [h1]; congr 1
        have hI1 : Finset.Icc 1 (M + k) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (M + k) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd1 : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (M + k)) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hI2 : Finset.Icc 1 (M + k) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (M + k) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd2 : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (M + k)) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsum_eq : (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ)) +
            ∑ i ∈ Finset.Icc (k + 1) (M + k), (1 : ℝ) / (i : ℝ) =
            (∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ)) +
            ∑ i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / (i : ℝ) := by
          rw [← Finset.sum_union hd1, ← hI1, hI2, Finset.sum_union hd2]
        linarith
      rw [Finset.sum_congr rfl hterm]
      simp_rw [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      linarith
    simp_rw [hpart]
    have htail : Filter.Tendsto
        (fun M : ℕ => ∑ k ∈ Finset.range (n + 1),
          w k * ∑ i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / (i : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range (n + 1), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun k _ => ?_
      have hbound : ∀ M : ℕ,
          ‖w k * ∑ i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / (i : ℝ)‖ ≤
          (|w k| * (k : ℝ)) / ((M : ℝ) + 1) := by
        intro M
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / (i : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsum_nn]
        have hsum_le : ∑ i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / (i : ℝ) ≤
            (k : ℝ) / ((M : ℝ) + 1) := by
          calc ∑ i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / (i : ℝ)
              ≤ ∑ _i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / ((M : ℝ) + 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hiM : M + 1 ≤ i := (Finset.mem_Icc.mp hi).1
                exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (by exact_mod_cast hiM)
            _ = ((Finset.Icc (M + 1) (M + k)).card : ℝ) * (1 / ((M : ℝ) + 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = (k : ℝ) / ((M : ℝ) + 1) := by
                rw [Nat.card_Icc]
                have : M + k + 1 - (M + 1) = k := by omega
                rw [this, mul_one_div]
        calc |w k| * ∑ i ∈ Finset.Icc (M + 1) (M + k), (1 : ℝ) / (i : ℝ)
            ≤ |w k| * ((k : ℝ) / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
          _ = |w k| * (k : ℝ) / ((M : ℝ) + 1) := by ring
      have hlim : Filter.Tendsto (fun M : ℕ => (|w k| * (k : ℝ)) / ((M : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := |w k| * (k : ℝ))).mul
            (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1
              tendsto_natCast_atTop_atTop))
      exact squeeze_zero_norm hbound hlim
    simpa using tendsto_const_nhds.add htail
  exact hsummable.hasSum_iff_tendsto_nat.mpr htend

noncomputable def S_BR (a r n : ℕ) : ℝ :=
  ∑' m : ℕ, (R_rat a r n ((m + 1 : ℕ) : ℚ) : ℝ)

lemma S_BR_hasSum_linear_form {a r n : ℕ} (ha : 2 * r + 2 ≤ a) (ha_odd : Odd a) (hn : Even n) :
    HasSum (fun m : ℕ => (R_rat a r n ((m + 1 : ℕ) : ℚ) : ℝ))
      ((-∑ j ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (n + 1),
          (c_BR a r n j k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j) +
       ∑ j ∈ (Finset.Icc 3 a).filter Odd,
          (∑ k ∈ Finset.range (n + 1), (c_BR a r n j k : ℝ)) * zetaReal j) := by
  have heq : ∀ m : ℕ,
      (R_rat a r n ((m + 1 : ℕ) : ℚ) : ℝ) =
      (∑ k ∈ Finset.range (n + 1), (c_BR a r n 1 k : ℝ) / ((m : ℝ) + 1 + (k : ℝ))) +
      ∑ j ∈ Finset.Icc 2 a, ∑ k ∈ Finset.range (n + 1),
        (c_BR a r n j k : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1 + (k : ℝ)) ^ j) := by
    intro m
    have ht : ∀ l ∈ Finset.range (n + 1), ((m + 1 : ℕ) : ℚ) + (l : ℚ) ≠ 0 := by
      intro l _; positivity
    rw [← evalPF_c_BR ha ht]
    unfold evalPF
    push_cast
    have hIcc : Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by simp [pow_one]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [show (fun m : ℕ => (R_rat a r n ((m + 1 : ℕ) : ℚ) : ℝ)) = _ from funext heq]
  have h1 : HasSum (fun m : ℕ => ∑ k ∈ Finset.range (n + 1),
        (c_BR a r n 1 k : ℝ) / ((m : ℝ) + 1 + (k : ℝ)))
      (-∑ k ∈ Finset.range (n + 1),
        (c_BR a r n 1 k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ)) := by
    apply hasSum_harmonic_diff
    have h0 := c_BR_one_sum_zero (r := r) (n := n) ha
    exact_mod_cast h0
  have h2 : HasSum (fun m : ℕ => ∑ j ∈ Finset.Icc 2 a, ∑ k ∈ Finset.range (n + 1),
        (c_BR a r n j k : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1 + (k : ℝ)) ^ j))
      (∑ j ∈ Finset.Icc 2 a, ∑ k ∈ Finset.range (n + 1),
        (c_BR a r n j k : ℝ) * (zetaReal j - ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j)) := by
    apply hasSum_sum
    intro j hj
    apply hasSum_sum
    intro k _
    exact (hasSum_one_div_nat_add_pow (Finset.mem_Icc.mp hj).1 k).mul_left _
  convert h1.add h2 using 1
  -- Simplify RHS by separating zetaReal terms and rational terms, dropping even j
  have hIcc : Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hpow1 : ∑ k ∈ Finset.range (n + 1),
      (c_BR a r n 1 k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ 1 =
      ∑ k ∈ Finset.range (n + 1),
      (c_BR a r n 1 k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) := by
    simp [pow_one]
  rw [hpow1]
  have hzeta_split :
      ∑ j ∈ Finset.Icc 2 a, (∑ k ∈ Finset.range (n + 1), (c_BR a r n j k : ℝ)) * zetaReal j =
      ∑ j ∈ (Finset.Icc 3 a).filter Odd,
        (∑ k ∈ Finset.range (n + 1), (c_BR a r n j k : ℝ)) * zetaReal j := by
    have hsub : (Finset.Icc 3 a).filter Odd ⊆ Finset.Icc 2 a := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
    rw [← Finset.sum_subset hsub]
    intro j hj hjnot
    simp only [Finset.mem_Icc, Finset.mem_filter, not_and] at hj hjnot
    have hjeven : Even j := by
      by_cases h2 : j = 2
      · subst h2; exact even_two
      · exact Nat.not_odd_iff_even.mp (hjnot ⟨by omega, hj.2⟩)
    have h0 : ∑ k ∈ Finset.range (n + 1), c_BR a r n j k = 0 :=
      c_BR_even_sum_zero ha ha_odd hn (by simp only [Finset.mem_Icc]; omega) hjeven
    have h0R : ∑ k ∈ Finset.range (n + 1), (c_BR a r n j k : ℝ) = 0 := by exact_mod_cast h0
    rw [h0R, zero_mul]
  rw [hzeta_split]
  ring

lemma S_BR_integer_linear_form {a r n : ℕ} (ha : 2 * r + 2 ≤ a) (ha_odd : Odd a) (hn : Even n) :
    ∃ (p0 : ℤ) (p : ℕ → ℤ),
      ((commonDenom n : ℝ) ^ a) * S_BR a r n =
        (p0 : ℝ) + ∑ j ∈ (Finset.Icc 3 a).filter Odd, (p j : ℝ) * zetaReal j ∧
      |(p0 : ℝ)| ≤ (commonDenom n : ℝ) ^ a * (a : ℝ) * ((n : ℝ) + 1) ^ 2 *
          ((2 * (a : ℝ) * ((n : ℝ) + 1)) ^ a * (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * n)) ∧
      ∀ j ∈ (Finset.Icc 3 a).filter Odd,
        |(p j : ℝ)| ≤ (commonDenom n : ℝ) ^ a * (a : ℝ) * ((n : ℝ) + 1) ^ 2 *
          ((2 * (a : ℝ) * ((n : ℝ) + 1)) ^ a * (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * n)) := by
  have hS := (S_BR_hasSum_linear_form ha ha_odd hn).tsum_eq
  -- Integrality of p0 and p j in ℚ
  have hp0_int : ∃ z : ℤ,
      -((commonDenom n : ℚ) ^ a *
        ∑ j ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (n + 1),
          c_BR a r n j k * ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ) ^ j) = (z : ℚ) := by
    suffices h : ∃ z : ℤ,
        (commonDenom n : ℚ) ^ a *
          ∑ j ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (n + 1),
            c_BR a r n j k * ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ) ^ j = (z : ℚ) by
      rcases h with ⟨z, hz⟩; exact ⟨-z, by push_cast; linarith⟩
    rw [Finset.mul_sum]
    apply exists_int_sum
    intro j hj
    rw [Finset.mul_sum]
    apply exists_int_sum
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_assoc, Finset.mul_sum]
    apply exists_int_sum
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hdvd : i ∣ commonDenom n := dvd_commonDenom hi'.1 (le_trans hi'.2 hk_le)
    rcases hdvd with ⟨q, hq⟩
    have hi_int : ∃ z : ℤ, (commonDenom n : ℚ) / (i : ℚ) = (z : ℚ) := by
      refine ⟨(q : ℤ), ?_⟩
      have hine : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
      rw [div_eq_iff hine]
      exact_mod_cast hq.trans (mul_comm _ _)
    have hsplit : (commonDenom n : ℚ) ^ a * c_BR a r n j k * ((1 : ℚ) / (i : ℚ) ^ j) =
        ((commonDenom n : ℚ) ^ (a - j) * c_BR a r n j k) *
          ((commonDenom n : ℚ) / (i : ℚ)) ^ j := by
      have hja : a - j + j = a := Nat.sub_add_cancel (Finset.mem_Icc.mp hj).2
      have hpow : (commonDenom n : ℚ) ^ a =
          (commonDenom n : ℚ) ^ (a - j) * (commonDenom n : ℚ) ^ j := by rw [← pow_add, hja]
      rw [hpow, div_pow]; ring
    rw [hsplit]
    exact exists_int_mul (c_BR_int (by omega) j hj k hk_le) (exists_int_pow hi_int j)
  have hpj_int : ∀ j ∈ Finset.Icc 1 a, ∃ z : ℤ,
      (commonDenom n : ℚ) ^ a * ∑ k ∈ Finset.range (n + 1), c_BR a r n j k = (z : ℚ) := by
    intro j hj
    rw [Finset.mul_sum]
    apply exists_int_sum
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hja : a - j + j = a := Nat.sub_add_cancel (Finset.mem_Icc.mp hj).2
    have hsplit : (commonDenom n : ℚ) ^ a * c_BR a r n j k =
        ((commonDenom n : ℚ) ^ (a - j) * c_BR a r n j k) * (commonDenom n : ℚ) ^ j := by
      have hpow : (commonDenom n : ℚ) ^ a =
          (commonDenom n : ℚ) ^ (a - j) * (commonDenom n : ℚ) ^ j := by rw [← pow_add, hja]
      rw [hpow]; ring
    rw [hsplit]
    exact exists_int_mul (c_BR_int (by omega) j hj k hk_le)
      ⟨(commonDenom n : ℤ) ^ j, by push_cast; rfl⟩
  choose p0 hp0 using hp0_int
  let p : ℕ → ℤ := fun j =>
    if hj : j ∈ Finset.Icc 1 a then (hpj_int j hj).choose else 0
  have hp_spec : ∀ j ∈ Finset.Icc 1 a,
      (p j : ℚ) = (commonDenom n : ℚ) ^ a * ∑ k ∈ Finset.range (n + 1), c_BR a r n j k := by
    intro j hj
    simp only [p, dite_eq_left hj]
    exact (hpj_int j hj).choose_spec.symm
  refine ⟨p0, p, ?_, ?_, ?_⟩
  · unfold S_BR
    rw [hS, mul_add, Finset.mul_sum]
    congr 1
    · have hcast := congr_arg (Rat.cast (K := ℝ)) hp0
      push_cast at hcast
      linarith
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ∈ Finset.Icc 1 a := by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
      have hcast := congr_arg (Rat.cast (K := ℝ)) (hp_spec j hj')
      push_cast at hcast
      rw [hcast]; ring
  · set M : ℝ := (2 * (a : ℝ) * ((n : ℝ) + 1)) ^ a * (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * n)
    have hM0 : 0 ≤ M := by positivity
    have hbound_c : ∀ j ∈ Finset.Icc 1 a, ∀ k ≤ n, |(c_BR a r n j k : ℝ)| ≤ M := by
      intro j hj k hk
      have hq := c_BR_bound ha j hj k hk
      have hr : ((|c_BR a r n j k| : ℚ) : ℝ) ≤
          (((2 * (a : ℚ) * ((n : ℚ) + 1)) ^ a *
            (2 : ℚ) ^ ((a + 2 * r ^ 2 + 2 * r) * n) : ℚ) : ℝ) := by exact_mod_cast hq
      simpa [M] using hr
    have hp0R : (p0 : ℝ) = -((commonDenom n : ℝ) ^ a *
        ∑ j ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (n + 1),
          (c_BR a r n j k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j) := by
      have hcast := congr_arg (Rat.cast (K := ℝ)) hp0
      push_cast at hcast; linarith
    rw [hp0R, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (commonDenom n : ℝ) ^ a)]
    have hsum_le : |∑ j ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (n + 1),
          (c_BR a r n j k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j| ≤
        (a : ℝ) * ((n : ℝ) + 1) ^ 2 * M := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 : ∀ j ∈ Finset.Icc 1 a,
          |∑ k ∈ Finset.range (n + 1),
            (c_BR a r n j k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j| ≤
          ((n : ℝ) + 1) ^ 2 * M := by
        intro j hj
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have h2 : ∀ k ∈ Finset.range (n + 1),
            |(c_BR a r n j k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j| ≤
            ((n : ℝ) + 1) * M := by
          intro k hk
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hharm_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j :=
            Finset.sum_nonneg fun _ _ => by positivity
          rw [abs_mul, abs_of_nonneg hharm_nn]
          have hharm : ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j ≤ (n : ℝ) + 1 := by
            calc ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j
                ≤ ∑ _i ∈ Finset.Icc 1 k, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
                  exact div_le_one_of_le₀ (one_le_pow₀ hi1) (by positivity)
              _ = (k : ℝ) := by simp
              _ ≤ (n : ℝ) + 1 := by exact_mod_cast (show k ≤ n + 1 by omega)
          calc |(c_BR a r n j k : ℝ)| * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j
              ≤ M * ((n : ℝ) + 1) := mul_le_mul (hbound_c j hj k hk_le) hharm
                (Finset.sum_nonneg fun _ _ => by positivity) hM0
            _ = ((n : ℝ) + 1) * M := mul_comm _ _
        calc ∑ k ∈ Finset.range (n + 1),
              |(c_BR a r n j k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j|
            ≤ ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) + 1) * M := Finset.sum_le_sum h2
          _ = ((n : ℝ) + 1) ^ 2 * M := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      calc ∑ j ∈ Finset.Icc 1 a,
            |∑ k ∈ Finset.range (n + 1),
              (c_BR a r n j k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j|
          ≤ ∑ _j ∈ Finset.Icc 1 a, ((n : ℝ) + 1) ^ 2 * M := Finset.sum_le_sum h1
        _ = (a : ℝ) * ((n : ℝ) + 1) ^ 2 * M := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : a + 1 - 1 = a := by omega
            rw [this]; ring
    calc (commonDenom n : ℝ) ^ a * |∑ j ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (n + 1),
            (c_BR a r n j k : ℝ) * ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) ^ j|
        ≤ (commonDenom n : ℝ) ^ a * ((a : ℝ) * ((n : ℝ) + 1) ^ 2 * M) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (commonDenom n : ℝ) ^ a * (a : ℝ) * ((n : ℝ) + 1) ^ 2 * M := by ring
  · intro j hj
    have hj' : j ∈ Finset.Icc 1 a := by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
    set M : ℝ := (2 * (a : ℝ) * ((n : ℝ) + 1)) ^ a * (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * n)
    have hM0 : 0 ≤ M := by positivity
    have hbound_c : ∀ k ≤ n, |(c_BR a r n j k : ℝ)| ≤ M := by
      intro k hk
      have hq := c_BR_bound ha j hj' k hk
      have hr : ((|c_BR a r n j k| : ℚ) : ℝ) ≤
          (((2 * (a : ℚ) * ((n : ℚ) + 1)) ^ a *
            (2 : ℚ) ^ ((a + 2 * r ^ 2 + 2 * r) * n) : ℚ) : ℝ) := by exact_mod_cast hq
      simpa [M] using hr
    have hpjR : (p j : ℝ) = (commonDenom n : ℝ) ^ a *
        ∑ k ∈ Finset.range (n + 1), (c_BR a r n j k : ℝ) := by
      have hcast := congr_arg (Rat.cast (K := ℝ)) (hp_spec j hj')
      push_cast at hcast; exact hcast
    rw [hpjR, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (commonDenom n : ℝ) ^ a)]
    have hsum_le : |∑ k ∈ Finset.range (n + 1), (c_BR a r n j k : ℝ)| ≤
        ((n : ℝ) + 1) * M := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ k ∈ Finset.range (n + 1), |(c_BR a r n j k : ℝ)|
          ≤ ∑ _k ∈ Finset.range (n + 1), M :=
            Finset.sum_le_sum fun k hk => hbound_c k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ = ((n : ℝ) + 1) * M := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    have hfac : (1 : ℝ) ≤ (a : ℝ) * ((n : ℝ) + 1) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hstep : ((n : ℝ) + 1) * M ≤ (a : ℝ) * ((n : ℝ) + 1) ^ 2 * M := by
      have hnn : (0 : ℝ) ≤ ((n : ℝ) + 1) * M := by positivity
      calc ((n : ℝ) + 1) * M = 1 * (((n : ℝ) + 1) * M) := (one_mul _).symm
        _ ≤ ((a : ℝ) * ((n : ℝ) + 1)) * (((n : ℝ) + 1) * M) :=
          mul_le_mul_of_nonneg_right hfac hnn
        _ = (a : ℝ) * ((n : ℝ) + 1) ^ 2 * M := by ring
    calc (commonDenom n : ℝ) ^ a * |∑ k ∈ Finset.range (n + 1), (c_BR a r n j k : ℝ)|
        ≤ (commonDenom n : ℝ) ^ a * ((a : ℝ) * ((n : ℝ) + 1) ^ 2 * M) :=
          mul_le_mul_of_nonneg_left (le_trans hsum_le hstep) (by positivity)
      _ = (commonDenom n : ℝ) ^ a * (a : ℝ) * ((n : ℝ) + 1) ^ 2 * M := by ring

/- Section 4: Asymptotic upper and lower bounds on S_BR -/

lemma sum_inv_sq_le_two : ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
  apply Real.tsum_le_of_sum_range_le (fun m => by positivity)
  intro N
  cases N with
  | zero => norm_num
  | succ N' =>
    have hind : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤
        2 - 1 / ((M : ℝ) + 1) := by
      intro M
      induction M with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep : (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
          have heq : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
              1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            field_simp [hk1.ne', hk2.ne']; ring
          rw [heq]
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          nlinarith
        have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        linarith
    have h1 := hind N'
    have hpos : (0 : ℝ) ≤ 1 / ((N' : ℝ) + 1) := by positivity
    linarith

lemma R_rat_nonneg {a r n m : ℕ} : 0 ≤ (R_rat a r n ((m + 1 : ℕ) : ℚ) : ℝ) := by
  unfold R_rat
  push_cast
  by_cases hm : m + 1 ≤ r * n
  · have hmem : m + 1 ∈ Finset.Icc 1 (r * n) := by simp only [Finset.mem_Icc]; omega
    have hzero : ∏ j ∈ Finset.Icc 1 (r * n), ((m : ℝ) + 1 - (j : ℝ)) = 0 :=
      Finset.prod_eq_zero hmem (by push_cast; ring)
    rw [hzero, mul_zero, zero_mul, zero_div]
  · apply div_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · apply Finset.prod_nonneg
          intro j hj
          have hj_le : j ≤ r * n := (Finset.mem_Icc.mp hj).2
          have : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show j ≤ m + 1 by omega)
          linarith
      · apply Finset.prod_nonneg
        intro j _
        positivity
    · apply pow_nonneg
      apply Finset.prod_nonneg
      intro l _
      positivity

lemma S_BR_lower_bound {a r n : ℕ} (hr : 1 ≤ r) (ha : 2 * r + 2 ≤ a) (ha_odd : Odd a)
    (hn : Even n) (hn1 : 1 ≤ n) :
    ((r + 2 : ℝ) * (n : ℝ)) ^ (-(a : ℤ)) *
        ((r : ℝ) ^ (2 * r) / ((3 : ℝ) * ((r : ℝ) + 2)) ^ a) ^ n ≤ S_BR a r n := by
  have hsum : Summable (fun m : ℕ => (R_rat a r n ((m + 1 : ℕ) : ℚ) : ℝ)) :=
    (S_BR_hasSum_linear_form ha ha_odd hn).summable
  have hle : (R_rat a r n (((r * n) + 1 : ℕ) : ℚ) : ℝ) ≤ S_BR a r n :=
    hsum.le_tsum (r * n) (fun m _ => R_rat_nonneg)
  refine le_trans ?_ hle
  unfold R_rat
  push_cast
  -- Evaluate / bound each factor at t = r * n + 1
  have hnum1 : ∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 - (j : ℝ)) =
      ((r * n).factorial : ℝ) := by
    have hbij : ∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 - (j : ℝ)) =
        ∏ i ∈ Finset.Icc 1 (r * n), (i : ℝ) := by
      refine Finset.prod_bij (fun j _ => r * n + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Icc] at hj1 hj2; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi
        exact ⟨r * n + 1 - i, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro j hj
        have hle' : j ≤ r * n + 1 := by simp only [Finset.mem_Icc] at hj; omega
        rw [Nat.cast_sub hle']; push_cast; ring
    rw [hbij]
    generalize r * n = N
    induction N with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
  have hnum2 : ((r : ℝ) * (n : ℝ)) ^ (r * n) ≤
      ∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 + (n : ℝ) + (j : ℝ)) := by
    have h1 : ∏ _j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ)) ≤
        ∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 + (n : ℝ) + (j : ℝ)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro j _
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
    simpa [Finset.prod_const, Nat.card_Icc] using h1
  have hden : (∏ m ∈ Finset.range (n + 1), ((r : ℝ) * (n : ℝ) + 1 + (m : ℝ))) ^ a ≤
      (((r : ℝ) + 2) * (n : ℝ)) ^ (a * (n + 1)) := by
    have h1 : ∏ m ∈ Finset.range (n + 1), ((r : ℝ) * (n : ℝ) + 1 + (m : ℝ)) ≤
        ∏ _m ∈ Finset.range (n + 1), (((r : ℝ) + 2) * (n : ℝ)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro m hm
      have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    rw [Finset.prod_const, Finset.card_range] at h1
    calc (∏ m ∈ Finset.range (n + 1), ((r : ℝ) * (n : ℝ) + 1 + (m : ℝ))) ^ a
        ≤ ((((r : ℝ) + 2) * (n : ℝ)) ^ (n + 1)) ^ a :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) h1 a
      _ = (((r : ℝ) + 2) * (n : ℝ)) ^ (a * (n + 1)) := by rw [← pow_mul, mul_comm (n + 1) a]
  have hfac1 : ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith [pow_le_three_pow_mul_factorial n]
  have hfac2 : (((r : ℝ) * (n : ℝ)) / 3) ^ (r * n) ≤ ((r * n).factorial : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have := pow_le_three_pow_mul_factorial (r * n)
    push_cast at this
    linarith
  have hnum_low :
      ((n : ℝ) / 3) ^ ((a - 2 * r) * n) * (((r : ℝ) * (n : ℝ)) / 3) ^ (r * n) *
          ((r : ℝ) * (n : ℝ)) ^ (r * n) ≤
      (n.factorial : ℝ) ^ (a - 2 * r) *
        (∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 - (j : ℝ))) *
        (∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 + (n : ℝ) + (j : ℝ))) := by
    rw [hnum1]
    have hpow1 : ((n : ℝ) / 3) ^ ((a - 2 * r) * n) ≤ (n.factorial : ℝ) ^ (a - 2 * r) := by
      rw [mul_comm (a - 2 * r) n, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hfac1 _
    exact mul_le_mul (mul_le_mul hpow1 hfac2 (by positivity) (by positivity)) hnum2
      (by positivity) (by positivity)
  have hden_pos : (0 : ℝ) < (∏ m ∈ Finset.range (n + 1), ((r : ℝ) * (n : ℝ) + 1 + (m : ℝ))) ^ a :=
    pow_pos (Finset.prod_pos fun _ _ => by positivity) a
  have hnum_nn : 0 ≤ (n.factorial : ℝ) ^ (a - 2 * r) *
      (∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 - (j : ℝ))) *
      (∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 + (n : ℝ) + (j : ℝ))) := by
    rw [hnum1]; positivity
  have hfrac :
      (((n : ℝ) / 3) ^ ((a - 2 * r) * n) * (((r : ℝ) * (n : ℝ)) / 3) ^ (r * n) *
          ((r : ℝ) * (n : ℝ)) ^ (r * n)) /
        (((r : ℝ) + 2) * (n : ℝ)) ^ (a * (n + 1)) ≤
      ((n.factorial : ℝ) ^ (a - 2 * r) *
        (∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 - (j : ℝ))) *
        (∏ j ∈ Finset.Icc 1 (r * n), ((r : ℝ) * (n : ℝ) + 1 + (n : ℝ) + (j : ℝ)))) /
        (∏ m ∈ Finset.range (n + 1), ((r : ℝ) * (n : ℝ) + 1 + (m : ℝ))) ^ a :=
    div_le_div₀ hnum_nn hnum_low hden_pos hden
  refine le_trans ?_ hfrac
  -- Algebraic simplification of the lower bound expression
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h3_le : (3 : ℝ) ^ (r * n) ≥ (1 : ℝ) := one_le_pow₀ (by norm_num)
  have hexp_n : (a - 2 * r) * n + r * n + r * n = a * n := by
    have : (a - 2 * r) + r + r = a := by omega
    calc (a - 2 * r) * n + r * n + r * n = ((a - 2 * r) + r + r) * n := by ring
      _ = a * n := by rw [this]
  have hexp_3 : (a - 2 * r) * n + r * n + r * n = a * n := hexp_n
  have h3_le' : (3 : ℝ) ^ ((a - 2 * r) * n + r * n) ≤ (3 : ℝ) ^ (a * n) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [zpow_neg, zpow_natCast]
  have hsimp :
      (((n : ℝ) / 3) ^ ((a - 2 * r) * n) * (((r : ℝ) * (n : ℝ)) / 3) ^ (r * n) *
          ((r : ℝ) * (n : ℝ)) ^ (r * n)) /
        (((r : ℝ) + 2) * (n : ℝ)) ^ (a * (n + 1)) =
      ((r : ℝ) ^ (2 * r * n) * (n : ℝ) ^ (a * n)) /
        ((3 : ℝ) ^ ((a - 2 * r) * n + r * n) * (((r : ℝ) + 2) * (n : ℝ)) ^ (a * (n + 1))) := by
    simp_rw [div_pow, mul_pow]
    have hpow_n : (n : ℝ) ^ ((a - 2 * r) * n) * (n : ℝ) ^ (r * n) * (n : ℝ) ^ (r * n) =
        (n : ℝ) ^ (a * n) := by rw [← pow_add, ← pow_add, hexp_n]
    have hpow_r : (r : ℝ) ^ (r * n) * (r : ℝ) ^ (r * n) = (r : ℝ) ^ (2 * r * n) := by
      rw [← pow_add]; congr 1; ring
    have hpow_3 : (3 : ℝ) ^ ((a - 2 * r) * n) * (3 : ℝ) ^ (r * n) =
        (3 : ℝ) ^ ((a - 2 * r) * n + r * n) := by rw [← pow_add]
    field_simp
    rw [← hpow_3, ← hpow_n, ← hpow_r]; ring
  rw [hsimp]
  have hden_eq : (((r : ℝ) + 2) * (n : ℝ)) ^ (a * (n + 1)) =
      (((r : ℝ) + 2) * (n : ℝ)) ^ a * ((r : ℝ) + 2) ^ (a * n) * (n : ℝ) ^ (a * n) := by
    have h1 : a * (n + 1) = a + a * n := by ring
    rw [h1, pow_add, mul_pow ((r : ℝ) + 2) (n : ℝ) (a * n)]; ring
  rw [hden_eq]
  have htarget_eq' : ((((r : ℝ) + 2) * (n : ℝ)) ^ a)⁻¹ *
      ((r : ℝ) ^ (2 * r) / ((3 : ℝ) * ((r : ℝ) + 2)) ^ a) ^ n =
      ((r : ℝ) ^ (2 * r * n) * (n : ℝ) ^ (a * n)) /
      ((3 : ℝ) ^ (a * n) * ((((r : ℝ) + 2) * (n : ℝ)) ^ a * ((r : ℝ) + 2) ^ (a * n) *
        (n : ℝ) ^ (a * n))) := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_pow (3 : ℝ) ((r : ℝ) + 2) (a * n)]
    have hn_ne : (n : ℝ) ^ (a * n) ≠ 0 := by positivity
    field_simp [hn_ne]
  rw [htarget_eq']
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right h3_le' (by positivity)

lemma S_BR_upper_bound {a r n : ℕ} (hr : 1 ≤ r) (ha : 2 * r + 2 ≤ a) (ha_odd : Odd a)
    (hn : Even n) (hn1 : 1 ≤ n) :
    S_BR a r n ≤ 2 * (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a) ^ n := by
  have hterm : ∀ m : ℕ, (R_rat a r n ((m + 1 : ℕ) : ℚ) : ℝ) ≤
      (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a) ^ n *
        ((1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
    intro m
    by_cases hm : m + 1 ≤ r * n
    · unfold R_rat; push_cast
      have hmem : m + 1 ∈ Finset.Icc 1 (r * n) := by simp only [Finset.mem_Icc]; omega
      have hzero : ∏ j ∈ Finset.Icc 1 (r * n), ((m : ℝ) + 1 - (j : ℝ)) = 0 :=
        Finset.prod_eq_zero hmem (by push_cast; ring)
      rw [hzero, mul_zero, zero_mul, zero_div]
      positivity
    · set k := m + 1
      have hkrn : r * n < k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hrn_pos : (0 : ℝ) < (r : ℝ) * (n : ℝ) := by positivity
      have hrn_le_k : (r : ℝ) * (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkrn.le
      unfold R_rat; push_cast
      have hcast_k : (m : ℝ) + 1 = (k : ℝ) := by simp [k]
      simp_rw [hcast_k]
      have hfac : (n.factorial : ℝ) ^ (a - 2 * r) ≤ (n : ℝ) ^ ((a - 2 * r) * n) := by
        rw [mul_comm (a - 2 * r) n, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (factorial_le_pow_self n) _
      have hp1 : ∏ j ∈ Finset.Icc 1 (r * n), ((k : ℝ) - (j : ℝ)) ≤ (k : ℝ) ^ (r * n) := by
        have h1 : ∏ j ∈ Finset.Icc 1 (r * n), ((k : ℝ) - (j : ℝ)) ≤
            ∏ _j ∈ Finset.Icc 1 (r * n), (k : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro j hj
            have : (j : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast le_trans (Finset.mem_Icc.mp hj).2 hkrn.le
            linarith
          · intro j _; linarith [Nat.cast_nonneg (α := ℝ) j]
        simpa [Finset.prod_const, Nat.card_Icc] using h1
      have hp2 : ∏ j ∈ Finset.Icc 1 (r * n), ((k : ℝ) + (n : ℝ) + (j : ℝ)) ≤
          (4 * (k : ℝ)) ^ (r * n) := by
        have h1 : ∏ j ∈ Finset.Icc 1 (r * n), ((k : ℝ) + (n : ℝ) + (j : ℝ)) ≤
            ∏ _j ∈ Finset.Icc 1 (r * n), (4 * (k : ℝ)) := by
          apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
          intro j hj
          have hj_le : (j : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast le_trans (Finset.mem_Icc.mp hj).2 hkrn.le
          have hn_le : (n : ℝ) ≤ (k : ℝ) := by
            have : n ≤ r * n := Nat.le_mul_of_pos_left n (by omega)
            exact_mod_cast le_trans this hkrn.le
          linarith
        simpa [Finset.prod_const, Nat.card_Icc] using h1
      have hden : (k : ℝ) ^ (a * (n + 1)) ≤
          (∏ l ∈ Finset.range (n + 1), ((k : ℝ) + (l : ℝ))) ^ a := by
        have h1 : ∏ _l ∈ Finset.range (n + 1), (k : ℝ) ≤
            ∏ l ∈ Finset.range (n + 1), ((k : ℝ) + (l : ℝ)) := by
          apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
          intro l _; linarith [Nat.cast_nonneg (α := ℝ) l]
        rw [Finset.prod_const, Finset.card_range] at h1
        calc (k : ℝ) ^ (a * (n + 1)) = ((k : ℝ) ^ (n + 1)) ^ a := by rw [← pow_mul, mul_comm]
          _ ≤ (∏ l ∈ Finset.range (n + 1), ((k : ℝ) + (l : ℝ))) ^ a :=
            pow_le_pow_left₀ (by positivity) h1 a
      have hnum_le : (n.factorial : ℝ) ^ (a - 2 * r) *
          (∏ j ∈ Finset.Icc 1 (r * n), ((k : ℝ) - (j : ℝ))) *
          (∏ j ∈ Finset.Icc 1 (r * n), ((k : ℝ) + (n : ℝ) + (j : ℝ))) ≤
          (n : ℝ) ^ ((a - 2 * r) * n) * (k : ℝ) ^ (r * n) * (4 * (k : ℝ)) ^ (r * n) := by
        apply mul_le_mul
        · exact mul_le_mul hfac hp1
            (Finset.prod_nonneg fun j hj => by
              have : (j : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast le_trans (Finset.mem_Icc.mp hj).2 hkrn.le
              linarith)
            (by positivity)
        · exact hp2
        · exact Finset.prod_nonneg fun _ _ => by positivity
        · positivity
      have hstep1 := div_le_div₀ (by positivity) hnum_le (by positivity : (0 : ℝ) < (k : ℝ) ^ (a * (n + 1))) hden
      refine le_trans hstep1 ?_
      -- Simplify (n^((a-2r)n) * k^(rn) * (4k)^(rn)) / k^(a(n+1))
      have hpow_k : (k : ℝ) ^ (a * (n + 1)) =
          (k : ℝ) ^ (2 * r * n) * (k : ℝ) ^ ((a - 2 * r) * n) * (k : ℝ) ^ (a - 2) * (k : ℝ) ^ 2 := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        have h1 : 2 * r * n + (a - 2 * r) * n = a * n := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
        have h2 : a - 2 + 2 = a := by omega
        linarith [show a * (n + 1) = a * n + a by ring]
      have hk_ge_1 : (1 : ℝ) ≤ (k : ℝ) ^ (a - 2) :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
      have hk_ge_rn : ((r : ℝ) * (n : ℝ)) ^ ((a - 2 * r) * n) ≤ (k : ℝ) ^ ((a - 2 * r) * n) :=
        pow_le_pow_left₀ (by positivity) hrn_le_k _
      have hden_low : (k : ℝ) ^ (2 * r * n) * ((r : ℝ) * (n : ℝ)) ^ ((a - 2 * r) * n) * (k : ℝ) ^ 2 ≤
          (k : ℝ) ^ (a * (n + 1)) := by
        rw [hpow_k]
        have h1 : (k : ℝ) ^ (2 * r * n) * ((r : ℝ) * (n : ℝ)) ^ ((a - 2 * r) * n) * 1 * (k : ℝ) ^ 2 ≤
            (k : ℝ) ^ (2 * r * n) * (k : ℝ) ^ ((a - 2 * r) * n) * (k : ℝ) ^ (a - 2) * (k : ℝ) ^ 2 := by
          gcongr
        simpa using h1
      have hstep2 :
          (n : ℝ) ^ ((a - 2 * r) * n) * (k : ℝ) ^ (r * n) * (4 * (k : ℝ)) ^ (r * n) /
            (k : ℝ) ^ (a * (n + 1)) ≤
          (n : ℝ) ^ ((a - 2 * r) * n) * (k : ℝ) ^ (r * n) * (4 * (k : ℝ)) ^ (r * n) /
            ((k : ℝ) ^ (2 * r * n) * ((r : ℝ) * (n : ℝ)) ^ ((a - 2 * r) * n) * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity)
          (by positivity : (0 : ℝ) < (k : ℝ) ^ (2 * r * n) * ((r : ℝ) * (n : ℝ)) ^ ((a - 2 * r) * n) * (k : ℝ) ^ 2)
          hden_low
      refine le_trans hstep2 ?_
      rw [mul_pow (4 : ℝ) (k : ℝ) (r * n), mul_pow (r : ℝ) (n : ℝ) ((a - 2 * r) * n)]
      have hr_pow : (r : ℝ) ^ (2 * r * n) * (r : ℝ) ^ ((a - 2 * r) * n) = (r : ℝ) ^ (a * n) := by
        rw [← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
      have hk2r : (k : ℝ) ^ (r * n) * (k : ℝ) ^ (r * n) = (k : ℝ) ^ (2 * r * n) := by
        rw [← pow_add]; congr 1; ring
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hne1 : (k : ℝ) ^ (2 * r * n) ≠ 0 := by positivity
      have hne2 : (n : ℝ) ^ ((a - 2 * r) * n) ≠ 0 := by positivity
      have hne3 : (r : ℝ) ^ ((a - 2 * r) * n) ≠ 0 := by positivity
      have hne4 : (r : ℝ) ^ (a * n) ≠ 0 := by positivity
      have hne5 : (k : ℝ) ^ 2 ≠ 0 := by positivity
      apply le_of_eq
      field_simp [hne1, hne2, hne3, hne4, hne5]
      rw [← hk2r, ← hr_pow]; ring
  have hsum_L : Summable (fun m : ℕ => (R_rat a r n ((m + 1 : ℕ) : ℚ) : ℝ)) :=
    (S_BR_hasSum_linear_form ha ha_odd hn).summable
  have hsum_R : Summable (fun m : ℕ =>
      (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a) ^ n *
        ((1 : ℝ) / ((m : ℝ) + 1) ^ 2)) :=
    ((summable_one_div_nat_add_pow (j := 2) (by omega) 0).congr (fun m => by simp)).mul_left _
  calc S_BR a r n
      ≤ ∑' m : ℕ, (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a) ^ n *
          ((1 : ℝ) / ((m : ℝ) + 1) ^ 2) := hsum_L.tsum_le_tsum hterm hsum_R
    _ = (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a) ^ n *
          ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := tsum_mul_left
    _ ≤ (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a) ^ n * 2 :=
          mul_le_mul_of_nonneg_left sum_inv_sq_le_two (by positivity)
    _ = 2 * (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a) ^ n := mul_comm _ _

/- Section 5: Dirichlet Simultaneous Approximation and Nesterenko Criterion -/

lemma dirichlet_simultaneous {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ M ^ k ∧
      ∃ v : Fin k → ℤ, ∀ i, |(u : ℝ) * α i - (v i : ℝ)| ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let box : Fin (M ^ k + 1) → (Fin k → Fin M) := fun x i =>
    ⟨Int.toNat ⌊(M : ℝ) * Int.fract ((x.val : ℝ) * α i)⌋, by
      have hf0 : 0 ≤ Int.fract ((x.val : ℝ) * α i) := Int.fract_nonneg _
      have hf1 : Int.fract ((x.val : ℝ) * α i) < 1 := Int.fract_lt_one _
      have hmul_lt : (M : ℝ) * Int.fract ((x.val : ℝ) * α i) < (M : ℝ) := by nlinarith
      have hfl_lt : ⌊(M : ℝ) * Int.fract ((x.val : ℝ) * α i)⌋ < (M : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hmul_lt)
      have hfl_nn : 0 ≤ ⌊(M : ℝ) * Int.fract ((x.val : ℝ) * α i)⌋ :=
        Int.floor_nonneg.mpr (by positivity)
      omega⟩
  have hcard : Fintype.card (Fin k → Fin M) < Fintype.card (Fin (M ^ k + 1)) := by
    simp [Fintype.card_fun, Fintype.card_fin]
  obtain ⟨x, y, hxy, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have horder : x.val < y.val ∨ y.val < x.val := by
    have : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    omega
  suffices hgen : ∀ a b : Fin (M ^ k + 1), a.val < b.val → box a = box b →
      ∃ u : ℕ, 1 ≤ u ∧ u ≤ M ^ k ∧
        ∃ v : Fin k → ℤ, ∀ i, |(u : ℝ) * α i - (v i : ℝ)| ≤ 1 / (M : ℝ) by
    rcases horder with hlt | hlt
    · exact hgen x y hlt hbox
    · exact hgen y x hlt hbox.symm
  intro a b hab heq
  refine ⟨b.val - a.val, by omega, by omega,
    fun i => ⌊(b.val : ℝ) * α i⌋ - ⌊(a.val : ℝ) * α i⌋, fun i => ?_⟩
  have hsame : (box a i).val = (box b i).val := congr_arg (fun f => (f i).val) heq
  have hfl_eq : ⌊(M : ℝ) * Int.fract ((a.val : ℝ) * α i)⌋ =
      ⌊(M : ℝ) * Int.fract ((b.val : ℝ) * α i)⌋ := by
    have ha_nn : 0 ≤ ⌊(M : ℝ) * Int.fract ((a.val : ℝ) * α i)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hMpos.le (Int.fract_nonneg _))
    have hb_nn : 0 ≤ ⌊(M : ℝ) * Int.fract ((b.val : ℝ) * α i)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hMpos.le (Int.fract_nonneg _))
    dsimp [box] at hsame
    omega
  set q : ℤ := ⌊(M : ℝ) * Int.fract ((a.val : ℝ) * α i)⌋
  have ha1 : (q : ℝ) ≤ (M : ℝ) * Int.fract ((a.val : ℝ) * α i) := Int.floor_le _
  have ha2 : (M : ℝ) * Int.fract ((a.val : ℝ) * α i) < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hb1 : (q : ℝ) ≤ (M : ℝ) * Int.fract ((b.val : ℝ) * α i) := hfl_eq ▸ Int.floor_le _
  have hb2 : (M : ℝ) * Int.fract ((b.val : ℝ) * α i) < (q : ℝ) + 1 :=
    hfl_eq ▸ Int.lt_floor_add_one _
  have hdiff_eq : ((b.val - a.val : ℕ) : ℝ) * α i -
      ((⌊(b.val : ℝ) * α i⌋ - ⌊(a.val : ℝ) * α i⌋ : ℤ) : ℝ) =
      Int.fract ((b.val : ℝ) * α i) - Int.fract ((a.val : ℝ) * α i) := by
    rw [Nat.cast_sub hab.le, Int.cast_sub, Int.fract, Int.fract]
    ring
  rw [hdiff_eq, abs_le]
  constructor
  · have hmul : -1 ≤ (M : ℝ) * (Int.fract ((b.val : ℝ) * α i) - Int.fract ((a.val : ℝ) * α i)) := by
      linarith
    have hdiv : -(1 / (M : ℝ)) = (-1 : ℝ) / (M : ℝ) := by ring
    rw [hdiv, div_le_iff₀ hMpos]
    linarith
  · have hmul : (M : ℝ) * (Int.fract ((b.val : ℝ) * α i) - Int.fract ((a.val : ℝ) * α i)) ≤ 1 := by
      linarith
    exact (le_div_iff₀ hMpos).mpr (by linarith)

lemma irrational_dist_pos {θ : ℝ} (hθ : Irrational θ) (M0 : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℕ, 1 ≤ u → u ≤ M0 → ∀ z : ℤ, δ ≤ |(u : ℝ) * θ - (z : ℝ)| := by
  by_cases hM0 : M0 = 0
  · refine ⟨1, zero_lt_one, fun u hu1 hu2 => by omega⟩
  · let dist : ℕ → ℝ := fun u =>
      min (Int.fract ((u : ℝ) * θ)) (1 - Int.fract ((u : ℝ) * θ))
    have hdist_pos : ∀ u ∈ Finset.Icc 1 M0, 0 < dist u := by
      intro u hu
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hne0 : (u : ℚ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
      have hirr : Irrational ((u : ℝ) * θ) := by
        simpa using hθ.ratCast_mul hne0
      have hf_ne0 : Int.fract ((u : ℝ) * θ) ≠ 0 := by
        intro hf0
        have hfl : (u : ℝ) * θ = (⌊(u : ℝ) * θ⌋ : ℝ) := by
          linarith [Int.fract_add_floor ((u : ℝ) * θ)]
        exact hirr ⟨(⌊(u : ℝ) * θ⌋ : ℚ), by exact_mod_cast hfl.symm⟩
      have hf_pos : 0 < Int.fract ((u : ℝ) * θ) :=
        lt_of_le_of_ne (Int.fract_nonneg _) hf_ne0.symm
      have hf_lt1 : Int.fract ((u : ℝ) * θ) < 1 := Int.fract_lt_one _
      exact lt_min hf_pos (sub_pos.mpr hf_lt1)
    have hne : (Finset.Icc 1 M0).Nonempty := ⟨1, by simp only [Finset.mem_Icc]; omega⟩
    refine ⟨(Finset.Icc 1 M0).inf' hne dist, ?_, fun u hu1 hu2 z => ?_⟩
    · rw [Finset.lt_inf'_iff]
      exact hdist_pos
    · have hle_d : (Finset.Icc 1 M0).inf' hne dist ≤ dist u :=
        Finset.inf'_le dist (by simp only [Finset.mem_Icc]; omega)
      refine le_trans hle_d ?_
      have hfl := Int.fract_add_floor ((u : ℝ) * θ)
      by_cases hz : z ≤ ⌊(u : ℝ) * θ⌋
      · have hzR : (z : ℝ) ≤ (⌊(u : ℝ) * θ⌋ : ℝ) := by exact_mod_cast hz
        have hnonneg : 0 ≤ (u : ℝ) * θ - (z : ℝ) := by linarith [Int.fract_nonneg ((u : ℝ) * θ)]
        rw [abs_of_nonneg hnonneg]
        exact le_trans (min_le_left _ _) (by linarith)
      · have hz1 : ⌊(u : ℝ) * θ⌋ + 1 ≤ z := by omega
        have hzR : (⌊(u : ℝ) * θ⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz1
        have hneg : (u : ℝ) * θ - (z : ℝ) ≤ 0 := by linarith [Int.fract_lt_one ((u : ℝ) * θ)]
        rw [abs_of_nonpos hneg]
        exact le_trans (min_le_right _ _) (by linarith)

lemma nesterenko_criterion {d : ℕ} (hd : 2 ≤ d) (ω : Fin d → ℝ)
    (hω0 : ω ⟨0, by omega⟩ = 1) (hω1 : Irrational (ω ⟨1, by omega⟩))
    {A1 A2 B c1 c2 C : ℝ} (hA1 : 0 < A1) (hA2 : 0 < A2) (hA12 : A1 ≤ A2) (hA2_lt : A2 < 1)
    (hB : 0 < B) (hc1 : 0 < c1) (hc2 : 0 < c2) (hC : 0 < C)
    (hcrit : B ^ (d - 1) * A2 < (A1 / A2) ^ (d - 1))
    (N0 : ℕ) (q : ℕ → Fin d → ℤ)
    (hq_bound : ∀ m ≥ N0, ∀ i, |(q m i : ℝ)| ≤ C * B ^ m)
    (hq_lin : ∀ m ≥ N0,
      c1 * A1 ^ m ≤ |∑ i : Fin d, (q m i : ℝ) * ω i| ∧
      |∑ i : Fin d, (q m i : ℝ) * ω i| ≤ c2 * A2 ^ m) : False := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hA12_le1 : (A1 / A2) ^ (d - 1) ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hA2).mpr hA12)
  have hBA2_lt1 : B ^ (d - 1) * A2 < 1 := lt_of_lt_of_le hcrit hA12_le1
  -- Find M1 ≥ N0 so that for all m ≥ M1 both asymptotic inequalities hold
  set K_err : ℝ := ((d : ℝ) * C) ^ (d - 1) * (4 * c2 / A2)
  set K_low : ℝ := (c1 * A2 / (4 * c2)) ^ (d - 1)
  have hK_low_pos : 0 < K_low := by positivity
  have hlim1 : Filter.Tendsto (fun m : ℕ => K_err * (B ^ (d - 1) * A2) ^ m)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := K_err)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hBA2_lt1)
  have hratio_lt1 : (B ^ (d - 1) * A2) / (A1 / A2) ^ (d - 1) < 1 :=
    (div_lt_one (by positivity)).mpr hcrit
  have hlim2 : Filter.Tendsto
      (fun m : ℕ => K_err * ((B ^ (d - 1) * A2) / (A1 / A2) ^ (d - 1)) ^ m)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := K_err)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt1)
  have hev1 : ∀ᶠ m in Filter.atTop, K_err * (B ^ (d - 1) * A2) ^ m < (1 / 4 : ℝ) ^ (d - 1) :=
    hlim1.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ m in Filter.atTop,
      K_err * ((B ^ (d - 1) * A2) / (A1 / A2) ^ (d - 1)) ^ m < K_low :=
    hlim2.eventually (gt_mem_nhds hK_low_pos)
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨M1a, hM1a⟩ := hev1
  obtain ⟨M1b, hM1b⟩ := hev2
  set M1 := max N0 (max M1a M1b)
  -- Pick M0 large enough that any u > M0 satisfies u * c2 * A2 ^ M1 ≥ 1 / 4
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / (4 * c2 * A2 ^ M1))
  -- Pick M large enough so Dirichlet's u must exceed M0
  obtain ⟨δ, hδ_pos, hδ⟩ := irrational_dist_pos hω1 M0
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 1 (1 / δ))
  have hM1_ge : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    exact_mod_cast this.le
  let α : Fin (d - 1) → ℝ := fun i => ω ⟨i.val + 1, by omega⟩
  obtain ⟨u, hu1, hu_le, v, hv⟩ := dirichlet_simultaneous hd1 α M hM1_ge
  have hu_gt : M0 < u := by
    by_contra hle
    push Not at hle
    have h1 := hδ u hu1 hle (v ⟨0, by omega⟩)
    have h2 := hv ⟨0, by omega⟩
    dsimp [α] at h2
    have hM_inv : 1 / (M : ℝ) < δ := by
      have hgt : 1 / δ < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      rw [div_lt_iff₀ hMpos]
      have := (div_lt_iff₀ hδ_pos).mp hgt
      linarith
    linarith
  -- Choose smallest m ≥ N0 such that u * c2 * A2 ^ m < 1 / 4
  have hex_m : ∃ m : ℕ, N0 ≤ m ∧ (u : ℝ) * c2 * A2 ^ m < 1 / 4 := by
    have hlim : Filter.Tendsto (fun m : ℕ => (u : ℝ) * c2 * A2 ^ m) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (u : ℝ) * c2)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hA2.le hA2_lt)
    have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨m0, hm0⟩ := hev
    exact ⟨max N0 m0, le_max_left _ _, hm0 _ (le_max_right _ _)⟩
  classical
  set m := Nat.find hex_m
  have hm_spec : N0 ≤ m ∧ (u : ℝ) * c2 * A2 ^ m < 1 / 4 := Nat.find_spec hex_m
  have hm_gt_M1 : M1 < m := by
    by_contra hle
    push Not at hle
    have hpow : A2 ^ M1 ≤ A2 ^ m := pow_le_pow_of_le_one hA2.le hA2_lt.le hle
    have huM0 : (M0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_gt
    have h1 : 1 / 4 < (M0 : ℝ) * c2 * A2 ^ M1 := by
      have hden : 0 < 4 * c2 * A2 ^ M1 := by positivity
      have := (div_lt_iff₀ hden).mp hM0
      linarith
    have h2 : (M0 : ℝ) * c2 * A2 ^ M1 ≤ (u : ℝ) * c2 * A2 ^ m := by
      have : (M0 : ℝ) * c2 * A2 ^ M1 ≤ (u : ℝ) * c2 * A2 ^ M1 := by
        nlinarith [mul_pos hc2 (pow_pos hA2 M1)]
      exact le_trans this (mul_le_mul_of_nonneg_left hpow (by positivity))
    linarith [hm_spec.2]
  have hm_ge_N0 : N0 ≤ m := hm_spec.1
  have hm_pos : 1 ≤ m := by omega
  have hm_pred : (1 / 4 : ℝ) ≤ (u : ℝ) * c2 * A2 ^ (m - 1) := by
    by_contra hlt
    push Not at hlt
    have hmin := Nat.find_min hex_m (show m - 1 < m by omega)
    exact hmin ⟨by omega, hlt⟩
  -- Define full integer vector uvec : Fin d → ℤ with uvec 0 = u, uvec (i+1) = v i
  let uvec : Fin d → ℤ := fun i =>
    if hi : i.val = 0 then (u : ℤ) else v ⟨i.val - 1, by omega⟩
  set S_int : ℤ := ∑ i : Fin d, q m i * uvec i
  set L : ℝ := ∑ i : Fin d, (q m i : ℝ) * ω i
  have hdiff_bound : |(S_int : ℝ) - (u : ℝ) * L| ≤ (d : ℝ) * C * B ^ m / (M : ℝ) := by
    have heq : (S_int : ℝ) - (u : ℝ) * L =
        ∑ i : Fin d, (q m i : ℝ) * ((uvec i : ℝ) - (u : ℝ) * ω i) := by
      simp only [S_int, L, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i : Fin d,
        |(q m i : ℝ) * ((uvec i : ℝ) - (u : ℝ) * ω i)| ≤ C * B ^ m / (M : ℝ) := by
      intro i
      rw [abs_mul]
      have happrox : |(uvec i : ℝ) - (u : ℝ) * ω i| ≤ 1 / (M : ℝ) := by
        have hi_lt : i.val < d := i.isLt
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [hi0]
          simp only [uvec, ↓reduceDIte, Int.cast_natCast, hω0, mul_one, sub_self, abs_zero]
          positivity
        · simp only [uvec, dite_eq_right hi]
          have hvi := hv ⟨i.val - 1, by omega⟩
          have hi_eq : (⟨(i.val - 1) + 1, by omega⟩ : Fin d) = i :=
            Fin.ext (show (i.val - 1) + 1 = i.val by omega)
          dsimp [α] at hvi
          rw [hi_eq] at hvi
          rwa [abs_sub_comm]
      calc |(q m i : ℝ)| * |(uvec i : ℝ) - (u : ℝ) * ω i|
          ≤ (C * B ^ m) * (1 / (M : ℝ)) :=
            mul_le_mul (hq_bound m hm_ge_N0 i) happrox (abs_nonneg _) (by positivity)
        _ = C * B ^ m / (M : ℝ) := by ring
    calc ∑ i : Fin d, |(q m i : ℝ) * ((uvec i : ℝ) - (u : ℝ) * ω i)|
        ≤ ∑ _i : Fin d, C * B ^ m / (M : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * C * B ^ m / (M : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  -- Bound M^(d-1) from below using u ≤ M^(d-1) and u * c2 * A2^(m-1) ≥ 1/4
  have hM_pow_low : 1 / (4 * c2 * A2 ^ (m - 1)) ≤ (M : ℝ) ^ (d - 1) := by
    have hu_leR : (u : ℝ) ≤ (M : ℝ) ^ (d - 1) := by exact_mod_cast hu_le
    have h1 : 1 / (4 * c2 * A2 ^ (m - 1)) ≤ (u : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact le_trans h1 hu_leR
  have herr_pow : ((d : ℝ) * C * B ^ m / (M : ℝ)) ^ (d - 1) ≤
      K_err * (B ^ (d - 1) * A2) ^ m := by
    rw [div_pow, mul_pow, ← pow_mul, mul_comm m (d - 1), pow_mul]
    have hA2_eq : A2 ^ m = A2 * A2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hinv : 1 / (M : ℝ) ^ (d - 1) ≤ 4 * c2 * A2 ^ (m - 1) := by
      rw [div_le_iff₀ (by positivity)]
      have hpos : (0 : ℝ) < 4 * c2 * A2 ^ (m - 1) := by positivity
      have := (div_le_iff₀ hpos).mp hM_pow_low
      linarith
    have hdiv_le : ((d : ℝ) * C) ^ (d - 1) * (B ^ (d - 1)) ^ m / (M : ℝ) ^ (d - 1) ≤
        ((d : ℝ) * C) ^ (d - 1) * (B ^ (d - 1)) ^ m * (4 * c2 * A2 ^ (m - 1)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    refine le_trans hdiv_le (le_of_eq ?_)
    dsimp [K_err]
    rw [mul_pow (B ^ (d - 1)) A2 m, hA2_eq]
    field_simp [hA2.ne']
  -- Deduce |(S_int : ℝ) - u * L| < 1 / 4, hence S_int = 0
  have herr_lt : |(S_int : ℝ) - (u : ℝ) * L| < 1 / 4 := by
    have hpow_lt : ((d : ℝ) * C * B ^ m / (M : ℝ)) ^ (d - 1) < (1 / 4 : ℝ) ^ (d - 1) :=
      lt_of_le_of_lt herr_pow (hM1a m (by omega))
    have hbase_lt : (d : ℝ) * C * B ^ m / (M : ℝ) < 1 / 4 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hge (d - 1)
      linarith
    exact lt_of_le_of_lt hdiff_bound hbase_lt
  have huL_lt : |(u : ℝ) * L| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u)]
    calc (u : ℝ) * |L| ≤ (u : ℝ) * (c2 * A2 ^ m) :=
          mul_le_mul_of_nonneg_left (hq_lin m hm_ge_N0).2 (Nat.cast_nonneg u)
      _ = (u : ℝ) * c2 * A2 ^ m := by ring
      _ < 1 / 4 := hm_spec.2
  have hS_zero : S_int = 0 := by
    have habs : |(S_int : ℝ)| < 1 / 2 := by
      have htri : |(S_int : ℝ)| ≤ |(S_int : ℝ) - (u : ℝ) * L| + |(u : ℝ) * L| := by
        simpa [sub_add_cancel] using abs_add_le ((S_int : ℝ) - (u : ℝ) * L) ((u : ℝ) * L)
      linarith
    have hlt1 : |(S_int : ℝ)| < 1 := by linarith
    have hlt1Z : |S_int| < 1 := by exact_mod_cast hlt1
    exact Int.abs_lt_one_iff.mp hlt1Z
  -- Now lower bound |u * L| = |S_int - u * L| and derive contradiction!
  have hlow_uL : (c1 * A2 / (4 * c2)) * (A1 / A2) ^ m ≤ (d : ℝ) * C * B ^ m / (M : ℝ) := by
    have hA2_eq : A2 ^ m = A2 * A2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hu_low : 1 / (4 * c2 * A2 ^ (m - 1)) ≤ (u : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1 : (c1 * A2 / (4 * c2)) * (A1 / A2) ^ m ≤ |(u : ℝ) * L| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u)]
      calc (c1 * A2 / (4 * c2)) * (A1 / A2) ^ m
          = (1 / (4 * c2 * A2 ^ (m - 1))) * (c1 * A1 ^ m) := by
            rw [div_pow, hA2_eq]
            field_simp [hA2.ne', hc2.ne']
        _ ≤ (u : ℝ) * |L| :=
            mul_le_mul hu_low (hq_lin m hm_ge_N0).1 (by positivity) (Nat.cast_nonneg u)
    have h2 : |(u : ℝ) * L| = |(S_int : ℝ) - (u : ℝ) * L| := by
      simp [hS_zero]
    exact le_trans h1 (h2 ▸ hdiff_bound)
  have hlow_pow : K_low * ((A1 / A2) ^ (d - 1)) ^ m ≤ K_err * (B ^ (d - 1) * A2) ^ m := by
    have h1 := pow_le_pow_left₀ (by positivity) hlow_uL (d - 1)
    rw [mul_pow, ← pow_mul, mul_comm m (d - 1), pow_mul] at h1
    exact le_trans h1 herr_pow
  have hcontra := hM1b m (by omega)
  rw [div_pow, ← mul_div_assoc] at hcontra
  have hpos_pow : 0 < ((A1 / A2) ^ (d - 1)) ^ m := by positivity
  have hcontra' := (div_lt_iff₀ hpos_pow).mp hcontra
  linarith

/- Section 6: Finite-dimensional reduction and main theorem -/

lemma basis_starting_with_one {K : ℕ} {W : Submodule ℚ ℝ}
    (h1 : (1 : ℝ) ∈ W) (hdim_le : Module.finrank ℚ W ≤ K + 1)
    (hdim_ge : 2 ≤ Module.finrank ℚ W) :
    ∃ (d : ℕ) (hd2 : 2 ≤ d) (hdK : d ≤ K + 1) (ω : Fin d → ℝ),
      ω ⟨0, by omega⟩ = 1 ∧
      Irrational (ω ⟨1, by omega⟩) ∧
      ∀ w ∈ W, ∃ coeffs : Fin d → ℚ, w = ∑ i : Fin d, (coeffs i : ℝ) * ω i := by
  haveI : FiniteDimensional ℚ W := by
    by_cases hfin : FiniteDimensional ℚ W
    · exact hfin
    · exfalso
      have h0 : Module.finrank ℚ W = 0 := Module.finrank_of_infinite_dimensional hfin
      omega
  set d := Module.finrank ℚ W
  let v0 : W := ⟨1, h1⟩
  have hv0_ne : v0 ≠ 0 := by intro h; have := congr_arg Subtype.val h; norm_num at this
  let U : Submodule ℚ W := Submodule.span ℚ ({v0} : Set W)
  obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
  have hU_dim : Module.finrank ℚ U = 1 := finrank_span_singleton hv0_ne
  have hU'_dim : Module.finrank ℚ U' = d - 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  let bU' : Module.Basis (Fin (d - 1)) ℚ U' :=
    (Module.finBasis ℚ U').reindex (finCongr hU'_dim)
  let ω : Fin d → ℝ := fun i =>
    if hi : i.val = 0 then (1 : ℝ) else ((bU' ⟨i.val - 1, by omega⟩ : U') : W).val
  refine ⟨d, hdim_ge, hdim_le, ω, by simp [ω], ?_, ?_⟩
  · -- Show ω 1 is irrational
    intro ⟨q, hq⟩
    have hmemU : (q • v0 : W) ∈ U := Submodule.smul_mem U q (Submodule.subset_span rfl)
    have hmemU' : ((bU' ⟨0, by omega⟩ : U') : W) ∈ U' := (bU' ⟨0, by omega⟩).property
    have heq_W : ((bU' ⟨0, by omega⟩ : U') : W) = q • v0 := by
      apply Subtype.ext
      change (bU' ⟨0, by omega⟩ : W).val = q • (1 : ℝ)
      have hω1_eq : ω ⟨1, by omega⟩ = ((bU' ⟨0, by omega⟩ : U') : W).val := by simp [ω]
      rw [← hω1_eq, ← hq, Rat.smul_def, mul_one]
    have hzero_W : ((bU' ⟨0, by omega⟩ : U') : W) = 0 := by
      have hinf : ((bU' ⟨0, by omega⟩ : U') : W) ∈ U ⊓ U' := ⟨heq_W ▸ hmemU, hmemU'⟩
      rw [hcompl.inf_eq_bot] at hinf
      exact (Submodule.mem_bot ℚ).mp hinf
    have hzero_U' : bU' ⟨0, by omega⟩ = 0 := Subtype.ext hzero_W
    exact bU'.ne_zero ⟨0, by omega⟩ hzero_U'
  · -- Show every w ∈ W is a ℚ-linear combination of ω
    intro w hw
    have hmem_sup : (⟨w, hw⟩ : W) ∈ U ⊔ U' := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem_sup with ⟨u, hu, u', hu', huu'⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c0, hc0⟩
    let c' : Fin (d - 1) → ℚ := bU'.repr ⟨u', hu'⟩
    let coeffs : Fin d → ℚ := fun i =>
      if hi : i.val = 0 then c0 else c' ⟨i.val - 1, by omega⟩
    refine ⟨coeffs, ?_⟩
    have hu'_eq : (⟨u', hu'⟩ : U') = ∑ j : Fin (d - 1), c' j • bU' j := (bU'.sum_repr _).symm
    have hw_val : w = (c0 : ℝ) * 1 + ∑ j : Fin (d - 1), (c' j : ℝ) * ((bU' j : U') : W).val := by
      have h1' := congr_arg Subtype.val huu'.symm
      dsimp at h1'
      rw [h1', ← hc0]
      have hu'_val : u'.val = ∑ j : Fin (d - 1), (c' j : ℝ) * ((bU' j : U') : W).val := by
        have h2 := congr_arg (fun x : U' => (x : W).val) hu'_eq
        simpa [AddSubmonoidClass.coe_finsetSum, Rat.smul_def] using h2
      rw [hu'_val]
      simp [v0, Rat.smul_def]
    rw [hw_val]
    have hsplit : ∑ i : Fin d, (coeffs i : ℝ) * ω i =
        (coeffs ⟨0, by omega⟩ : ℝ) * ω ⟨0, by omega⟩ +
        ∑ j : Fin (d - 1), (coeffs ⟨j.val + 1, by omega⟩ : ℝ) * ω ⟨j.val + 1, by omega⟩ := by
      have h0 : (Finset.univ : Finset (Fin d)) = insert (⟨0, by omega⟩ : Fin d)
          (Finset.univ.image (fun j : Fin (d - 1) => (⟨j.val + 1, by omega⟩ : Fin d))) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
        have hi_lt : i.val < d := i.isLt
        by_cases hi : i.val = 0
        · left; exact Fin.ext hi
        · right; exact ⟨⟨i.val - 1, by omega⟩, trivial,
            Fin.ext (show (i.val - 1) + 1 = i.val by omega)⟩
      have hnot : (⟨0, by omega⟩ : Fin d) ∉
          Finset.univ.image (fun j : Fin (d - 1) => (⟨j.val + 1, by omega⟩ : Fin d)) := by
        simp [Fin.ext_iff]
      conv_lhs => rw [h0, Finset.sum_insert hnot]
      congr 1
      rw [Finset.sum_image]
      intro j1 _ j2 _ h
      have hval : j1.val + 1 = j2.val + 1 := congr_arg Fin.val h
      exact Fin.ext (by omega)
    rw [hsplit]
    simp only [coeffs, ω, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]

lemma rivoal_aux (K r a : ℕ)
    (hrat_ge : ∀ k ≥ K, ∃ q : ℚ, (q : ℝ) = zetaReal (2 * k + 1))
    (hr_big : 64 * 17160 ^ K + 100 ≤ r)
    (ha_eq : a = 2 * r ^ 3 + 1) : False := by
  have hr64 : 64 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have ha_odd : Odd a := ⟨r ^ 3, ha_eq⟩
  have ha_ge : 2 * r + 2 ≤ a := by
    have h1 : r + 1 ≤ r ^ 3 := by
      calc r + 1 ≤ r * r := by nlinarith
        _ ≤ r * r * r := by nlinarith
        _ = r ^ 3 := by ring
    omega
  -- Define finite-dimensional ℚ-subspace W spanned by 1 and {zetaReal (2k+1) | k < K}
  let gens : Finset ℝ := insert (1 : ℝ) ((Finset.range K).image (fun k => zetaReal (2 * k + 1)))
  let W : Submodule ℚ ℝ := Submodule.span ℚ (gens : Set ℝ)
  have h1_mem : (1 : ℝ) ∈ W := Submodule.subset_span (by simp [gens])
  have hzeta_mem : ∀ j ∈ (Finset.Icc 3 a).filter Odd, zetaReal j ∈ W := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    rcases hj.2 with ⟨k, rfl⟩
    by_cases hk : k < K
    · apply Submodule.subset_span
      simp only [gens, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
        Set.mem_image, Set.mem_Iio]
      right; exact ⟨k, hk, rfl⟩
    · obtain ⟨q, hq⟩ := hrat_ge k (by omega)
      rw [← hq]
      have : (q : ℝ) = q • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
      rw [this]
      exact W.smul_mem q h1_mem
  have hW_fin : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ gens.finite_toSet
  have hdim_le : Module.finrank ℚ W ≤ K + 1 := by
    have h1 := finrank_span_le_card (R := ℚ) (M := ℝ) (gens : Set ℝ)
    have hcard : gens.card ≤ K + 1 := by
      calc gens.card ≤ ((Finset.range K).image (fun k => zetaReal (2 * k + 1))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range K).card + 1 := by gcongr; exact Finset.card_image_le
        _ = K + 1 := by rw [Finset.card_range]
    exact le_trans (by simpa [W] using h1) hcard
  have hdim_pos : 1 ≤ Module.finrank ℚ W := by
    have hne : Nontrivial W := ⟨⟨⟨1, h1_mem⟩, 0, by intro h; have := congr_arg Subtype.val h; norm_num at this⟩⟩
    exact Module.finrank_pos
  -- Define asymptotic constants A1, A2, B (for n = 2*m we square them!)
  set A1_step : ℝ := (r : ℝ) ^ (2 * r) / ((4 : ℝ) * ((r : ℝ) + 2)) ^ a
  set A2_step : ℝ := ((32 : ℝ) ^ a * (4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a
  set B_step : ℝ := (65 : ℝ) ^ a * (2 : ℝ) ^ (2 * r ^ 2 + 2 * r)
  have hA1_pos : 0 < A1_step := by positivity
  have hA2_pos : 0 < A2_step := by positivity
  have hB_pos : 0 < B_step := by positivity
  -- Verify A1_step ≤ A2_step and A2_step < 1 and key parameter inequalities
  have h2r_pow_le : ((2 : ℝ) * (r : ℝ)) ^ (2 * r) ≤ (2 : ℝ) ^ a := by
    have h2r_le : 2 * r ≤ 2 ^ r := by
      have : ∀ t : ℕ, 2 ≤ t → 2 * t ≤ 2 ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => omega
          | succ k' =>
            cases k' with
            | zero => norm_num
            | succ m =>
              have hm := ih (by omega)
              have hpow : 2 ^ (m + 2 + 1) = 2 * 2 ^ (m + 2) := by rw [pow_succ']
              have h2le : 2 ≤ 2 ^ (m + 2) := by
                have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ m + 2 by omega)
                simpa using this
              omega
      exact this r (by omega)
    have h1 : (2 * r) ^ (2 * r) ≤ (2 ^ r) ^ (2 * r) := Nat.pow_le_pow_left h2r_le _
    have h2 : (2 ^ r) ^ (2 * r) = 2 ^ (2 * r ^ 2) := by rw [← pow_mul]; congr 1; ring
    have h3 : 2 * r ^ 2 ≤ a := by
      have : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hnat : (2 * r) ^ (2 * r) ≤ 2 ^ a :=
      le_trans h1 (h2 ▸ Nat.pow_le_pow_right (by norm_num) h3)
    exact_mod_cast hnat
  have hA2_le_simple : A2_step ≤ ((64 : ℝ) / (r : ℝ)) ^ a := by
    dsimp [A2_step]
    have h4r : (4 : ℝ) ^ r * (r : ℝ) ^ (2 * r) = ((2 : ℝ) * (r : ℝ)) ^ (2 * r) := by
      rw [mul_pow, pow_mul (2 : ℝ) 2 r]; norm_num
    rw [mul_assoc, h4r, div_pow]
    have h64 : (64 : ℝ) ^ a = (32 : ℝ) ^ a * (2 : ℝ) ^ a := by rw [← mul_pow]; norm_num
    rw [h64]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2r_pow_le (by positivity))
      (by positivity)
  have hA2_lt1 : A2_step < 1 := by
    refine lt_of_le_of_lt hA2_le_simple ?_
    have hlt : (64 : ℝ) / (r : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 64 < r by omega))
    exact pow_lt_one₀ (by positivity) hlt (by omega)
  have hA1_le_A2 : A1_step ≤ A2_step := by
    dsimp [A1_step, A2_step]
    have hr_le : (r : ℝ) ≤ (4 : ℝ) * ((r : ℝ) + 2) := by linarith
    have hden : (r : ℝ) ^ a ≤ ((4 : ℝ) * ((r : ℝ) + 2)) ^ a := pow_le_pow_left₀ (by positivity) hr_le a
    have hnum : (r : ℝ) ^ (2 * r) ≤ (32 : ℝ) ^ a * (4 : ℝ) ^ r * (r : ℝ) ^ (2 * r) := by
      have h1 : (1 : ℝ) ≤ (32 : ℝ) ^ a * (4 : ℝ) ^ r :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 32))
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) r) (2 * r)]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  -- Asymptotic threshold N_asymp for even n = 2*m ≥ N_asymp
  have hex_N1 : ∃ N1 : ℕ, ∀ n ≥ N1, (((r : ℝ) + 2) * (n : ℝ)) ^ a ≤ (4 / 3 : ℝ) ^ (a * n) := by
    have hlim : Filter.Tendsto (fun n : ℕ => (((r : ℝ) + 2) * (n : ℝ)) / (4 / 3 : ℝ) ^ n)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (4 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) := by
        have := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4 / 3)
        simpa using this
      simpa [mul_div_assoc] using (tendsto_const_nhds (x := (r : ℝ) + 2)).mul h1
    have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N1, hN1⟩ := hev
    refine ⟨N1, fun n hn => ?_⟩
    have hlt := (div_lt_one (by positivity)).mp (hN1 n hn)
    calc (((r : ℝ) + 2) * (n : ℝ)) ^ a ≤ ((4 / 3 : ℝ) ^ n) ^ a :=
          pow_le_pow_left₀ (by positivity) hlt.le a
      _ = (4 / 3 : ℝ) ^ (a * n) := by rw [← pow_mul, mul_comm]
  have hex_N2 : ∃ N2 : ℕ, ∀ n ≥ N2,
      (a : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 * (a : ℝ) * ((n : ℝ) + 1)) ^ a ≤
      (65 / 64 : ℝ) ^ (a * n) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ => ((a : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 * (a : ℝ) * ((n : ℝ) + 1)) ^ a) /
          ((65 / 64 : ℝ) ^ a) ^ n)
        Filter.atTop (nhds 0) := by
      have hgt1 : (1 : ℝ) < (65 / 64 : ℝ) ^ a := one_lt_pow₀ (by norm_num) (by omega)
      have hpow := tendsto_pow_const_div_const_pow_of_one_lt (a + 2) hgt1
      have hshift : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (a + 2) / ((65 / 64 : ℝ) ^ a) ^ n)
          Filter.atTop (nhds 0) := by
        have h1 := hpow.comp (Filter.tendsto_add_atTop_nat 1)
        have h2 : Filter.Tendsto
            (fun n : ℕ => (((65 / 64 : ℝ) ^ a) * (((n + 1 : ℕ) : ℝ) ^ (a + 2) /
              ((65 / 64 : ℝ) ^ a) ^ (n + 1)))) Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (65 / 64 : ℝ) ^ a)).mul h1
        refine h2.congr fun n => ?_
        have hne : (65 / 64 : ℝ) ^ a ≠ 0 := by positivity
        rw [pow_succ' ((65 / 64 : ℝ) ^ a) n, Nat.cast_add, Nat.cast_one,
          ← mul_div_assoc, mul_div_mul_left _ _ hne]
      have hconst : Filter.Tendsto
          (fun n : ℕ => ((a : ℝ) * (2 * (a : ℝ)) ^ a) *
            (((n : ℝ) + 1) ^ (a + 2) / ((65 / 64 : ℝ) ^ a) ^ n))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (a : ℝ) * (2 * (a : ℝ)) ^ a)).mul hshift
      refine hconst.congr fun n => ?_
      rw [mul_pow (2 * (a : ℝ)) ((n : ℝ) + 1) a, pow_add]
      ring
    have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N2, hN2⟩ := hev
    refine ⟨N2, fun n hn => ?_⟩
    have hlt := (div_lt_one (by positivity)).mp (hN2 n hn)
    rw [← pow_mul] at hlt
    exact hlt.le
  obtain ⟨N1, hN1⟩ := hex_N1
  obtain ⟨N2, hN2⟩ := hex_N2
  set N_big := max 2 (max N1 N2)
  -- Check cases: dim W = 1 vs dim W ≥ 2
  by_cases hdim2 : 2 ≤ Module.finrank ℚ W
  · -- Case d ≥ 2: use basis_starting_with_one and nesterenko_criterion
    obtain ⟨d, hd2, hdK, ω, hω0, hω1, hspan⟩ := basis_starting_with_one h1_mem hdim_le hdim2
    -- Express every zetaReal j (j ∈ Icc 3 a, odd) in basis ω
    have hcoeffs : ∀ j ∈ (Finset.Icc 3 a).filter Odd,
        ∃ coeffs : Fin d → ℚ, zetaReal j = ∑ i : Fin d, (coeffs i : ℝ) * ω i :=
      fun j hj => hspan _ (hzeta_mem j hj)
    classical
    let M_rat : ℕ → Fin d → ℚ := fun j =>
      if hj : j ∈ (Finset.Icc 3 a).filter Odd then (hcoeffs j hj).choose else 0
    have hM_spec : ∀ j ∈ (Finset.Icc 3 a).filter Odd,
        zetaReal j = ∑ i : Fin d, (M_rat j i : ℝ) * ω i := by
      intro j hj; simp only [M_rat, dite_eq_left hj]; exact (hcoeffs j hj).choose_spec
    -- Clear denominators of all M_rat j i
    let D_rat : ℕ := ∏ j ∈ (Finset.Icc 3 a).filter Odd, ∏ i : Fin d, (M_rat j i).den
    have hD_pos : 0 < D_rat := by
      apply Finset.prod_pos; intro j _; apply Finset.prod_pos; intro i _; exact (M_rat j i).pos
    have hM_int : ∀ j ∈ (Finset.Icc 3 a).filter Odd, ∀ i : Fin d,
        ∃ z : ℤ, (D_rat : ℚ) * M_rat j i = (z : ℚ) := by
      intro j hj i
      have hdvd : (M_rat j i).den ∣ D_rat :=
        dvd_trans (Finset.dvd_prod_of_mem (fun i' => (M_rat j i').den) (Finset.mem_univ i))
          (Finset.dvd_prod_of_mem (fun j' => ∏ i' : Fin d, (M_rat j' i').den) hj)
      rcases hdvd with ⟨q, hq⟩
      refine ⟨(q : ℤ) * (M_rat j i).num, ?_⟩
      have hqQ : (D_rat : ℚ) = ((M_rat j i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hnum_den : ((M_rat j i).den : ℚ) * M_rat j i = ((M_rat j i).num : ℚ) := by
        set x := M_rat j i
        have hne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
        conv_lhs => rhs; rw [← Rat.num_div_den x]
        exact mul_div_cancel₀ _ hne
      rw [hqQ]
      push_cast
      calc ((M_rat j i).den : ℚ) * (q : ℚ) * M_rat j i
          = (q : ℚ) * (((M_rat j i).den : ℚ) * M_rat j i) := by ring
        _ = (q : ℚ) * ((M_rat j i).num : ℚ) := by rw [hnum_den]
    let M_int : ℕ → Fin d → ℤ := fun j i =>
      if hj : j ∈ (Finset.Icc 3 a).filter Odd then (hM_int j hj i).choose else 0
    have hM_int_spec : ∀ j ∈ (Finset.Icc 3 a).filter Odd, ∀ i : Fin d,
        (M_int j i : ℝ) = (D_rat : ℝ) * (M_rat j i : ℝ) := by
      intro j hj i
      simp only [M_int, dite_eq_left hj]
      have h := congr_arg (Rat.cast (K := ℝ)) (hM_int j hj i).choose_spec
      push_cast at h; exact h.symm
    -- Upper bound constant C_mat for M_int
    set C_mat : ℝ := (D_rat : ℝ) + ∑ j ∈ (Finset.Icc 3 a).filter Odd, ∑ i : Fin d, |(M_int j i : ℝ)|
    have hC_mat_pos : 0 < C_mat := by
      have : (0 : ℝ) < (D_rat : ℝ) := by exact_mod_cast hD_pos
      have : (0 : ℝ) ≤ ∑ j ∈ (Finset.Icc 3 a).filter Odd, ∑ i : Fin d, |(M_int j i : ℝ)| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    -- Build sequence q : ℕ → Fin d → ℤ from n = 2 * m
    have hform : ∀ m : ℕ, ∃ qm : Fin d → ℤ,
        (D_rat : ℝ) * (((commonDenom (2 * m) : ℝ) ^ a) * S_BR a r (2 * m)) =
          ∑ i : Fin d, (qm i : ℝ) * ω i ∧
        (N_big ≤ 2 * m → ∀ i : Fin d, |(qm i : ℝ)| ≤ C_mat * (B_step ^ 2) ^ m) := by
      intro m
      obtain ⟨p0, p, heq, hp0_b, hp_b⟩ :=
        S_BR_integer_linear_form ha_ge ha_odd (even_two_mul m)
      let qm : Fin d → ℤ := fun i =>
        (if i.val = 0 then (D_rat : ℤ) * p0 else 0) +
        ∑ j ∈ (Finset.Icc 3 a).filter Odd, p j * M_int j i
      refine ⟨qm, ?_, ?_⟩
      · rw [heq, mul_add, Finset.mul_sum]
        have hsum_i : ∑ i : Fin d, (qm i : ℝ) * ω i =
            (D_rat : ℝ) * (p0 : ℝ) +
            ∑ j ∈ (Finset.Icc 3 a).filter Odd, (p j : ℝ) * ((D_rat : ℝ) * zetaReal j) := by
          simp only [qm, Int.cast_add, Int.cast_sum, Int.cast_mul, add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp [hω0]
            · intro i _ hi
              have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
              simp [hi0]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hM_spec j hj, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hM_int_spec j hj i]; ring
        rw [hsum_i]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      · intro hN i
        have h2m_bound : (commonDenom (2 * m) : ℝ) ^ a * (a : ℝ) * ((2 * m : ℕ) + 1 : ℝ) ^ 2 *
            ((2 * (a : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) ^ a *
              (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * (2 * m))) ≤ (B_step ^ 2) ^ m := by
          have hD_le : (commonDenom (2 * m) : ℝ) ^ a ≤ (32 : ℝ) ^ (a * (2 * m)) := by
            calc (commonDenom (2 * m) : ℝ) ^ a ≤ ((32 : ℝ) ^ (2 * m)) ^ a :=
                  pow_le_pow_left₀ (by positivity) (by exact_mod_cast commonDenom_le_pow (2 * m)) a
              _ = (32 : ℝ) ^ (a * (2 * m)) := by rw [← pow_mul, mul_comm]
          have hpoly := hN2 (2 * m) (by omega)
          have hstep : (commonDenom (2 * m) : ℝ) ^ a *
              ((a : ℝ) * (((2 * m : ℕ) : ℝ) + 1) ^ 2 * (2 * (a : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) ^ a) *
              (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * (2 * m)) ≤
              (32 : ℝ) ^ (a * (2 * m)) * (65 / 64 : ℝ) ^ (a * (2 * m)) *
              (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * (2 * m)) := by
            gcongr
          refine le_trans (by linarith [show (commonDenom (2 * m) : ℝ) ^ a * (a : ℝ) *
              (((2 * m : ℕ) : ℝ) + 1) ^ 2 *
              ((2 * (a : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) ^ a *
                (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * (2 * m))) =
              (commonDenom (2 * m) : ℝ) ^ a *
              ((a : ℝ) * (((2 * m : ℕ) : ℝ) + 1) ^ 2 * (2 * (a : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) ^ a) *
              (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * (2 * m)) by ring]) (le_trans hstep (le_of_eq ?_))
          dsimp [B_step]
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
          have h2split : (2 : ℝ) ^ ((a + 2 * r ^ 2 + 2 * r) * (2 * m)) =
              (2 : ℝ) ^ (a * (2 * m)) * (2 : ℝ) ^ ((2 * r ^ 2 + 2 * r) * (2 * m)) := by
            rw [← pow_add]; congr 1; ring
          rw [h2split]
          have h65 : (32 : ℝ) ^ (a * (2 * m)) * (65 / 64 : ℝ) ^ (a * (2 * m)) *
              (2 : ℝ) ^ (a * (2 * m)) = (65 : ℝ) ^ (a * (2 * m)) := by
            rw [← mul_pow, ← mul_pow]; norm_num
          calc (32 : ℝ) ^ (a * (2 * m)) * (65 / 64 : ℝ) ^ (a * (2 * m)) *
                ((2 : ℝ) ^ (a * (2 * m)) * (2 : ℝ) ^ ((2 * r ^ 2 + 2 * r) * (2 * m)))
              = ((32 : ℝ) ^ (a * (2 * m)) * (65 / 64 : ℝ) ^ (a * (2 * m)) *
                  (2 : ℝ) ^ (a * (2 * m))) * (2 : ℝ) ^ ((2 * r ^ 2 + 2 * r) * (2 * m)) := by ring
            _ = (65 : ℝ) ^ (a * (2 * m)) * (2 : ℝ) ^ ((2 * r ^ 2 + 2 * r) * (2 * m)) := by rw [h65]
            _ = (65 : ℝ) ^ (a * (2 * m)) * (2 : ℝ) ^ ((2 * r ^ 2 + 2 * r) * (2 * m)) := rfl
        have hp0_le : |(p0 : ℝ)| ≤ (B_step ^ 2) ^ m := le_trans hp0_b (by simpa using h2m_bound)
        have hpj_le : ∀ j ∈ (Finset.Icc 3 a).filter Odd, |(p j : ℝ)| ≤ (B_step ^ 2) ^ m :=
          fun j hj => le_trans (hp_b j hj) (by simpa using h2m_bound)
        simp only [qm, Int.cast_add, Int.cast_sum, Int.cast_mul]
        refine le_trans (abs_add_le _ _) ?_
        have hpart1 : |((if i.val = 0 then (D_rat : ℤ) * p0 else 0 : ℤ) : ℝ)| ≤
            (D_rat : ℝ) * (B_step ^ 2) ^ m := by
          split_ifs
          · rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg D_rat)]
            exact mul_le_mul_of_nonneg_left hp0_le (Nat.cast_nonneg D_rat)
          · simp; positivity
        have hpart2 : |∑ j ∈ (Finset.Icc 3 a).filter Odd, (p j : ℝ) * (M_int j i : ℝ)| ≤
            (∑ j ∈ (Finset.Icc 3 a).filter Odd, ∑ i' : Fin d, |(M_int j i' : ℝ)|) *
              (B_step ^ 2) ^ m := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul]
          have hsingle : |(M_int j i : ℝ)| ≤ ∑ i' : Fin d, |(M_int j i' : ℝ)| :=
            Finset.single_le_sum (f := fun i' : Fin d => |(M_int j i' : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          calc |(p j : ℝ)| * |(M_int j i : ℝ)|
              ≤ (B_step ^ 2) ^ m * (∑ i' : Fin d, |(M_int j i' : ℝ)|) :=
                mul_le_mul (hpj_le j hj) hsingle (abs_nonneg _) (by positivity)
            _ = (∑ i' : Fin d, |(M_int j i' : ℝ)|) * (B_step ^ 2) ^ m := mul_comm _ _
        calc _ ≤ (D_rat : ℝ) * (B_step ^ 2) ^ m +
              (∑ j ∈ (Finset.Icc 3 a).filter Odd, ∑ i' : Fin d, |(M_int j i' : ℝ)|) *
                (B_step ^ 2) ^ m := add_le_add hpart1 hpart2
          _ = C_mat * (B_step ^ 2) ^ m := by dsimp [C_mat]; ring
    choose q hq_eq hq_b using hform
    -- Verify Nesterenko criterion inequality: (B_step^2)^(d-1) * A2_step^2 < (A1_step^2 / A2_step^2)^(d-1)
    have hcrit_step : B_step ^ (d - 1) * A2_step < (A1_step / A2_step) ^ (d - 1) := by
      -- Equivalently (B_step * (A2_step / A1_step))^(d-1) * A2_step < 1
      have hA2_div_A1 : A2_step / A1_step ≤ (132 : ℝ) ^ a * (4 : ℝ) ^ r := by
        dsimp [A1_step, A2_step]
        have hrew : ((32 : ℝ) ^ a * (4 : ℝ) ^ r * (r : ℝ) ^ (2 * r) / (r : ℝ) ^ a) /
            ((r : ℝ) ^ (2 * r) / ((4 : ℝ) * ((r : ℝ) + 2)) ^ a) =
            ((128 : ℝ) * ((r : ℝ) + 2) / (r : ℝ)) ^ a * (4 : ℝ) ^ r := by
          have hne1 : (r : ℝ) ^ (2 * r) ≠ 0 := by positivity
          have hne2 : (r : ℝ) ^ a ≠ 0 := by positivity
          have h128 : (128 : ℝ) ^ a = (32 : ℝ) ^ a * (4 : ℝ) ^ a := by rw [← mul_pow]; norm_num
          rw [div_pow, mul_pow (128 : ℝ) ((r : ℝ) + 2) a, h128, mul_pow (4 : ℝ) ((r : ℝ) + 2) a]
          field_simp [hne1, hne2]
        rw [hrew]
        have hfrac_le : (128 : ℝ) * ((r : ℝ) + 2) / (r : ℝ) ≤ 132 := by
          rw [div_le_iff₀ (by positivity)]
          have : (64 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr64
          linarith
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfrac_le a) (by positivity)
      have hBA_le : B_step * (A2_step / A1_step) ≤ (17160 : ℝ) ^ a := by
        have h1 := mul_le_mul_of_nonneg_left hA2_div_A1 hB_pos.le
        refine le_trans h1 ?_
        dsimp [B_step]
        have h2pow : (2 : ℝ) ^ (2 * r ^ 2 + 2 * r) * (4 : ℝ) ^ r ≤ (2 : ℝ) ^ a := by
          have h4eq : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by rw [pow_mul]; norm_num
          rw [h4eq, ← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          have hle : 2 * r ^ 2 + 4 * r ≤ 2 * r ^ 3 + 1 := by
            have : 4 ≤ r := by omega
            nlinarith
          omega
        calc (65 : ℝ) ^ a * (2 : ℝ) ^ (2 * r ^ 2 + 2 * r) * ((132 : ℝ) ^ a * (4 : ℝ) ^ r)
            = ((65 : ℝ) * 132) ^ a * ((2 : ℝ) ^ (2 * r ^ 2 + 2 * r) * (4 : ℝ) ^ r) := by
              rw [mul_pow]; ring
          _ ≤ ((65 : ℝ) * 132) ^ a * (2 : ℝ) ^ a :=
              mul_le_mul_of_nonneg_left h2pow (by positivity)
          _ = (17160 : ℝ) ^ a := by rw [← mul_pow]; norm_num
      have hpow_lt : (B_step * (A2_step / A1_step)) ^ (d - 1) * A2_step < 1 := by
        have h1 : (B_step * (A2_step / A1_step)) ^ (d - 1) * A2_step ≤
            ((17160 : ℝ) ^ a) ^ (d - 1) * ((64 : ℝ) / (r : ℝ)) ^ a :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hBA_le (d - 1)) hA2_le_simple
            hA2_pos.le (by positivity)
        refine lt_of_le_of_lt h1 ?_
        rw [← pow_mul, mul_comm a (d - 1), pow_mul, ← mul_pow]
        apply pow_lt_one₀ (by positivity) _ (by omega)
        rw [mul_div_assoc', div_lt_one (by positivity)]
        have hpow_le : 17160 ^ (d - 1) ≤ 17160 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hnat_lt : 17160 ^ (d - 1) * 64 < r := by
          calc 17160 ^ (d - 1) * 64 ≤ 17160 ^ K * 64 := Nat.mul_le_mul_right 64 hpow_le
            _ < 64 * 17160 ^ K + 100 := by omega
            _ ≤ r := hr_big
        exact_mod_cast hnat_lt
      have heq1 : (B_step * (A2_step / A1_step)) ^ (d - 1) * A2_step =
          (B_step ^ (d - 1) * A2_step) / (A1_step / A2_step) ^ (d - 1) := by
        generalize B_step = x
        generalize A1_step = y
        generalize A2_step = z
        rw [mul_pow, div_pow, div_pow, div_div_eq_mul_div]
        ring
      rw [heq1, div_lt_one (by positivity)] at hpow_lt
      exact hpow_lt
    have hcrit_sq : (B_step ^ 2) ^ (d - 1) * A2_step ^ 2 < (A1_step ^ 2 / A2_step ^ 2) ^ (d - 1) := by
      have hsq := mul_lt_mul'' hcrit_step hcrit_step (by positivity) (by positivity)
      have hL : (B_step ^ 2) ^ (d - 1) * A2_step ^ 2 =
          (B_step ^ (d - 1) * A2_step) * (B_step ^ (d - 1) * A2_step) := by
        rw [← pow_mul, mul_comm 2 (d - 1), pow_mul]; ring
      have hR : (A1_step ^ 2 / A2_step ^ 2) ^ (d - 1) =
          (A1_step / A2_step) ^ (d - 1) * (A1_step / A2_step) ^ (d - 1) := by
        rw [← div_pow, ← pow_mul, mul_comm 2 (d - 1), pow_mul]; ring
      rw [hL, hR]
      exact hsq
    -- Apply nesterenko_criterion with m ≥ N_big
    apply nesterenko_criterion hd2 ω hω0 hω1
      (A1 := A1_step ^ 2) (A2 := A2_step ^ 2) (B := B_step ^ 2)
      (c1 := (D_rat : ℝ)) (c2 := 2 * (D_rat : ℝ)) (C := C_mat)
      (by positivity) (by positivity) (pow_le_pow_left₀ hA1_pos.le hA1_le_A2 2)
      (pow_lt_one₀ hA2_pos.le hA2_lt1 (by norm_num))
      (by positivity) (by positivity) (by positivity) hC_mat_pos hcrit_sq N_big q
    · intro m hm i
      exact hq_b m (by omega) i
    · intro m hm
      rw [← hq_eq m]
      have hS_pos : 0 ≤ (D_rat : ℝ) * (((commonDenom (2 * m) : ℝ) ^ a) * S_BR a r (2 * m)) := by
        apply mul_nonneg (by positivity)
        apply mul_nonneg (by positivity)
        exact tsum_nonneg fun _ => R_rat_nonneg
      rw [abs_of_nonneg hS_pos]
      constructor
      · have hlow := S_BR_lower_bound hr1 ha_ge ha_odd (even_two_mul m) (by omega)
        have hD1 : (1 : ℝ) ≤ (commonDenom (2 * m) : ℝ) ^ a :=
          one_le_pow₀ (by exact_mod_cast commonDenom_pos (2 * m))
        have hpoly := hN1 (2 * m) (by omega)
        have hstep : A1_step ^ (2 * m) ≤ S_BR a r (2 * m) := by
          refine le_trans ?_ hlow
          dsimp [A1_step]
          rw [zpow_neg, zpow_natCast, div_pow, div_pow, mul_pow (4 : ℝ), mul_pow (3 : ℝ)]
          have h43 : (4 / 3 : ℝ) ^ (a * (2 * m)) = (4 : ℝ) ^ (a * (2 * m)) / (3 : ℝ) ^ (a * (2 * m)) :=
            div_pow _ _ _
          have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < 2 * m by omega)
          have hinv_le : ((4 : ℝ) ^ (a * (2 * m)) / (3 : ℝ) ^ (a * (2 * m)))⁻¹ ≤
              ((((r : ℝ) + 2) * ((2 * m : ℕ) : ℝ)) ^ a)⁻¹ :=
            inv_anti₀ (by positivity) (h43 ▸ hpoly)
          have hrew : ((r : ℝ) ^ (2 * r)) ^ (2 * m) / ((4 : ℝ) ^ a * ((r : ℝ) + 2) ^ a) ^ (2 * m) =
              ((4 : ℝ) ^ (a * (2 * m)) / (3 : ℝ) ^ (a * (2 * m)))⁻¹ *
              (((r : ℝ) ^ (2 * r)) ^ (2 * m) / ((3 : ℝ) ^ a * ((r : ℝ) + 2) ^ a) ^ (2 * m)) := by
            simp_rw [mul_pow, ← pow_mul]
            field_simp
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
        have hsq : (A1_step ^ 2) ^ m = A1_step ^ (2 * m) := by rw [← pow_mul]
        rw [hsq]
        have h1 : A1_step ^ (2 * m) ≤ (commonDenom (2 * m) : ℝ) ^ a * S_BR a r (2 * m) := by
          calc A1_step ^ (2 * m) = 1 * A1_step ^ (2 * m) := (one_mul _).symm
            _ ≤ (commonDenom (2 * m) : ℝ) ^ a * S_BR a r (2 * m) :=
              mul_le_mul hD1 hstep (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · have hup := S_BR_upper_bound hr1 ha_ge ha_odd (even_two_mul m) (by omega)
        have hD_le : (commonDenom (2 * m) : ℝ) ^ a ≤ ((32 : ℝ) ^ a) ^ (2 * m) := by
          calc (commonDenom (2 * m) : ℝ) ^ a ≤ ((32 : ℝ) ^ (2 * m)) ^ a :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast commonDenom_le_pow (2 * m)) a
            _ = ((32 : ℝ) ^ a) ^ (2 * m) := by rw [← pow_mul, ← pow_mul, mul_comm]
        have hprod : (commonDenom (2 * m) : ℝ) ^ a * S_BR a r (2 * m) ≤
            2 * A2_step ^ (2 * m) := by
          calc (commonDenom (2 * m) : ℝ) ^ a * S_BR a r (2 * m)
              ≤ ((32 : ℝ) ^ a) ^ (2 * m) *
                  (2 * (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a) ^ (2 * m)) :=
                mul_le_mul hD_le hup (tsum_nonneg fun _ => R_rat_nonneg) (by positivity)
            _ = 2 * (((32 : ℝ) ^ a) * (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a)) ^ (2 * m) := by
                rw [mul_pow]; ring
            _ = 2 * A2_step ^ (2 * m) := by dsimp [A2_step]; congr 2; ring
        have hsq : (A2_step ^ 2) ^ m = A2_step ^ (2 * m) := by rw [← pow_mul]
        rw [hsq]
        have := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (D_rat : ℝ))
        linarith
  · -- Case dim W = 1: all zetaReal j (j ∈ Icc 3 a, odd) are rational, immediate contradiction!
    have hdim1 : Module.finrank ℚ W = 1 := by omega
    have hW_eq : W = Submodule.span ℚ ({(1 : ℝ)} : Set ℝ) := by
      have hsub : Submodule.span ℚ ({(1 : ℝ)} : Set ℝ) ≤ W :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h1_mem)
      have hfin1 : Module.finrank ℚ (Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)) = 1 :=
        finrank_span_singleton (by norm_num)
      exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [hfin1, hdim1])).symm
    have hrat_all : ∀ j ∈ (Finset.Icc 3 a).filter Odd, ∃ q : ℚ, (q : ℝ) = zetaReal j := by
      intro j hj
      have hmem : zetaReal j ∈ Submodule.span ℚ ({(1 : ℝ)} : Set ℝ) := hW_eq ▸ hzeta_mem j hj
      rcases Submodule.mem_span_singleton.mp hmem with ⟨q, hq⟩
      exact ⟨q, by simpa [Rat.smul_def] using hq⟩
    classical
    let q_val : ℕ → ℚ := fun j =>
      if hj : j ∈ (Finset.Icc 3 a).filter Odd then (hrat_all j hj).choose else 0
    have hq_spec : ∀ j ∈ (Finset.Icc 3 a).filter Odd, (q_val j : ℝ) = zetaReal j := by
      intro j hj; simp only [q_val, dite_eq_left hj]; exact (hrat_all j hj).choose_spec
    let D_rat : ℕ := ∏ j ∈ (Finset.Icc 3 a).filter Odd, (q_val j).den
    have hD_pos : 0 < D_rat :=
      Finset.prod_pos fun j _ => (q_val j).pos
    -- Pick even n large enough that D_rat * 2 * A2_step ^ n < 1
    have hlim : Filter.Tendsto (fun m : ℕ => (D_rat : ℝ) * 2 * (A2_step ^ 2) ^ m)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (D_rat : ℝ) * 2)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (pow_lt_one₀ hA2_pos.le hA2_lt1 (by norm_num)))
    have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨m0, hm0⟩ := hev
    set m := max 1 m0
    have hm_lt : (D_rat : ℝ) * 2 * (A2_step ^ 2) ^ m < 1 := hm0 m (le_max_right _ _)
    obtain ⟨p0, p, heq, _, _⟩ := S_BR_integer_linear_form ha_ge ha_odd (even_two_mul m)
    -- Show D_rat * ((commonDenom (2m))^a * S_BR a r (2m)) is an integer strictly between 0 and 1
    have hint : ∃ z : ℤ,
        (D_rat : ℝ) * ((commonDenom (2 * m) : ℝ) ^ a * S_BR a r (2 * m)) = (z : ℝ) := by
      have hterm : ∀ j ∈ (Finset.Icc 3 a).filter Odd,
          ∃ z : ℤ, (D_rat : ℚ) * (p j : ℚ) * q_val j = (z : ℚ) := by
        intro j hj
        rcases Finset.dvd_prod_of_mem (fun j => (q_val j).den) hj with ⟨q', hq'⟩
        refine ⟨(q' : ℤ) * p j * (q_val j).num, ?_⟩
        have hqQ : (D_rat : ℚ) = ((q_val j).den : ℚ) * (q' : ℚ) := by exact_mod_cast hq'
        have hnum_den : ((q_val j).den : ℚ) * q_val j = ((q_val j).num : ℚ) := by
          set x := q_val j
          have hne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
          conv_lhs => rhs; rw [← Rat.num_div_den x]
          exact mul_div_cancel₀ _ hne
        rw [hqQ]
        push_cast
        calc ((q_val j).den : ℚ) * (q' : ℚ) * (p j : ℚ) * q_val j
            = (q' : ℚ) * (p j : ℚ) * (((q_val j).den : ℚ) * q_val j) := by ring
          _ = (q' : ℚ) * (p j : ℚ) * ((q_val j).num : ℚ) := by rw [hnum_den]
      obtain ⟨z_sum, hz_sum⟩ := exists_int_sum _ _ hterm
      refine ⟨(D_rat : ℤ) * p0 + z_sum, ?_⟩
      rw [heq, mul_add, Finset.mul_sum]
      have hcast := congr_arg (Rat.cast (K := ℝ)) hz_sum
      push_cast at hcast ⊢
      rw [← hcast]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← hq_spec j hj]; ring
    obtain ⟨z, hz⟩ := hint
    have hz_pos : (0 : ℝ) < (z : ℝ) := by
      rw [← hz]
      have hlow := S_BR_lower_bound hr1 ha_ge ha_odd (even_two_mul m) (by omega)
      have hS_pos : 0 < S_BR a r (2 * m) := lt_of_lt_of_le (by positivity) hlow
      have hD_pos' : (0 : ℝ) < (commonDenom (2 * m) : ℝ) ^ a :=
        pow_pos (by exact_mod_cast commonDenom_pos (2 * m)) a
      exact mul_pos (by exact_mod_cast hD_pos) (mul_pos hD_pos' hS_pos)
    have hz_lt1 : (z : ℝ) < 1 := by
      rw [← hz]
      have hup := S_BR_upper_bound hr1 ha_ge ha_odd (even_two_mul m) (by omega)
      have hD_le : (commonDenom (2 * m) : ℝ) ^ a ≤ ((32 : ℝ) ^ a) ^ (2 * m) := by
        calc (commonDenom (2 * m) : ℝ) ^ a ≤ ((32 : ℝ) ^ (2 * m)) ^ a :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast commonDenom_le_pow (2 * m)) a
          _ = ((32 : ℝ) ^ a) ^ (2 * m) := by rw [← pow_mul, ← pow_mul, mul_comm]
      have hprod : (commonDenom (2 * m) : ℝ) ^ a * S_BR a r (2 * m) ≤ 2 * (A2_step ^ 2) ^ m := by
        calc (commonDenom (2 * m) : ℝ) ^ a * S_BR a r (2 * m)
            ≤ ((32 : ℝ) ^ a) ^ (2 * m) *
                (2 * (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a) ^ (2 * m)) :=
              mul_le_mul hD_le hup (tsum_nonneg fun _ => R_rat_nonneg) (by positivity)
          _ = 2 * (((32 : ℝ) ^ a) * (((4 : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (r : ℝ) ^ a)) ^ (2 * m) := by
              rw [mul_pow]; ring
          _ = 2 * A2_step ^ (2 * m) := by dsimp [A2_step]; congr 2; ring
          _ = 2 * (A2_step ^ 2) ^ m := by rw [← pow_mul]
      have := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (D_rat : ℝ))
      linarith
    have hz_posZ : (0 : ℤ) < z := by exact_mod_cast hz_pos
    have hz_lt1Z : z < (1 : ℤ) := by exact_mod_cast hz_lt1
    omega

lemma rivoal_main :
    { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let S_fin : Finset ℕ := hfin.toFinset
  set K := S_fin.sup id + 1
  have hrat_ge : ∀ k ≥ K, ∃ q : ℚ, (q : ℝ) = zetaReal (2 * k + 1) := by
    intro k hk
    by_contra hnot
    have hirr : Irrational (zetaReal (2 * k + 1)) := hnot
    have hmem : k ∈ { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x } := by
      refine ⟨zetaReal (2 * k + 1), hirr, ?_⟩
      have hcast : (2 * (k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast]
      exact riemannZeta_nat_eq_zetaReal (by omega)
    have hmemS : k ∈ S_fin := hfin.mem_toFinset.mpr hmem
    have hle : k ≤ S_fin.sup id := Finset.le_sup (f := id) hmemS
    omega
  exact rivoal_aux K (64 * 17160 ^ K + 100) (2 * (64 * 17160 ^ K + 100) ^ 3 + 1)
    hrat_ge le_rfl rfl

end BallRivoalProof

theorem polylog_infinitely_many_irrational_odd_zeta :
    Set.Infinite {k : ℕ | Odd k ∧ 3 ≤ k ∧ Irrational (riemannZeta (k : ℂ)).re} := by
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨n, ⟨x, hx, heq⟩, hn⟩ := BallRivoalProof.rivoal_main.exists_gt K
  have hcast : ((2 * n + 1 : ℕ) : ℂ) = 2 * (n : ℂ) + 1 := by push_cast; ring
  refine ⟨2 * n + 1, ⟨⟨n, by omega⟩, by omega, ?_⟩, by omega⟩
  simpa only [hcast, heq, Complex.ofReal_re] using hx

