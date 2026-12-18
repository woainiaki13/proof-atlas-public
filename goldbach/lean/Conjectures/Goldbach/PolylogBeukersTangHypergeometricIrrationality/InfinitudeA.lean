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


namespace BallRivoalProof

open scoped BigOperators

/- Section 1: Elementary common denominator bound and factorial bounds -/

def commonDenom (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ (Nat.log p n)

lemma commonDenom_pos (n : ℕ) : 0 < commonDenom n := by
  unfold commonDenom
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.pos _

lemma dvd_commonDenom {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : k ∣ commonDenom n := by
  have hk0 : k ≠ 0 := by omega
  have hD0 : commonDenom n ≠ 0 := (commonDenom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hk0 hD0]
  intro p
  by_cases hp : p.Prime
  · by_cases hpe : k.factorization p = 0
    · simp [hpe]
    · have hpow_dvd : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
      have hpow_le : p ^ (k.factorization p) ≤ k := Nat.le_of_dvd (by omega) hpow_dvd
      have hpow_le_n : p ^ (k.factorization p) ≤ n := le_trans hpow_le hkn
      have hp_le_n : p ≤ n := by
        have h1 : 1 ≤ k.factorization p := Nat.pos_of_ne_zero hpe
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k.factorization p) := Nat.pow_le_pow_right hp.pos h1
          _ ≤ n := hpow_le_n
      have hlog : k.factorization p ≤ Nat.log p n :=
        Nat.le_log_of_pow_le hp.one_lt hpow_le_n
      have hmem : p ∈ (Finset.range (n + 1)).filter Nat.Prime := by
        simp [Finset.mem_filter, Finset.mem_range, hp, Nat.lt_succ_of_le hp_le_n]
      have hdvd_term : p ^ (k.factorization p) ∣ p ^ (Nat.log p n) :=
        Nat.pow_dvd_pow p hlog
      have hdvd_D : p ^ (k.factorization p) ∣ commonDenom n :=
        dvd_trans hdvd_term (Finset.dvd_prod_of_mem _ hmem)
      exact (hp.pow_dvd_iff_le_factorization hD0).mp hdvd_D
  · rw [Nat.factorization_eq_zero_of_not_prime k hp]
    exact Nat.zero_le _

lemma sq_succ_le_eight_pow (s : ℕ) (hs : 1 ≤ s) : (s + 1) ^ 2 ≤ 8 ^ s := by
  induction s with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hih := ih hk
      have hstep : (k + 1 + 1 + 1) ^ 2 ≤ 8 * (k + 1 + 1) ^ 2 := by nlinarith
      calc (k + 1 + 1 + 1) ^ 2 ≤ 8 * (k + 1 + 1) ^ 2 := hstep
        _ ≤ 8 * 8 ^ (k + 1) := Nat.mul_le_mul_left 8 hih
        _ = 8 ^ (k + 1 + 1) := by ring

lemma nat_pow_sqrt_le_eight_pow (n : ℕ) : n ^ Nat.sqrt n ≤ 8 ^ n := by
  by_cases hn : n = 0
  · simp [hn]
  · set s := Nat.sqrt n
    have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hn)
    have hns : n ≤ (s + 1) ^ 2 := le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt n)
    have h1 : n ≤ 8 ^ s := le_trans hns (sq_succ_le_eight_pow s hs1)
    have h2 : n ^ s ≤ (8 ^ s) ^ s := Nat.pow_le_pow_left h1 s
    have h3 : (8 ^ s) ^ s = 8 ^ (s * s) := (pow_mul 8 s s).symm
    have h4 : s * s ≤ n := Nat.sqrt_le n
    exact le_trans h2 (h3 ▸ Nat.pow_le_pow_right (by norm_num) h4)

lemma commonDenom_le_pow (n : ℕ) : commonDenom n ≤ 32 ^ n := by
  by_cases hn : n = 0
  · simp [commonDenom, hn]
  · unfold commonDenom
    set S := (Finset.range (n + 1)).filter Nat.Prime
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ Nat.sqrt n)]
    have hleft : ∏ p ∈ S.filter (fun p => p ≤ Nat.sqrt n), p ^ Nat.log p n ≤ 8 ^ n := by
      have h1 : ∏ p ∈ S.filter (fun p => p ≤ Nat.sqrt n), p ^ Nat.log p n ≤
          ∏ _p ∈ S.filter (fun p => p ≤ Nat.sqrt n), n := by
        apply Finset.prod_le_prod
        intro p _
        exact Nat.pow_log_le_self p hn
      rw [Finset.prod_const] at h1
      have hcard : (S.filter (fun p => p ≤ Nat.sqrt n)).card ≤ Nat.sqrt n := by
        have hsub : S.filter (fun p => p ≤ Nat.sqrt n) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc, S] at hp ⊢
          exact ⟨hp.1.2.one_lt.le, hp.2⟩
        calc (S.filter (fun p => p ≤ Nat.sqrt n)).card
            ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card hsub
          _ = Nat.sqrt n := by simp
      calc ∏ p ∈ S.filter (fun p => p ≤ Nat.sqrt n), p ^ Nat.log p n
          ≤ n ^ (S.filter (fun p => p ≤ Nat.sqrt n)).card := h1
        _ ≤ n ^ Nat.sqrt n := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) hcard
        _ ≤ 8 ^ n := nat_pow_sqrt_le_eight_pow n
    have hright : ∏ p ∈ S.filter (fun p => ¬ p ≤ Nat.sqrt n), p ^ Nat.log p n ≤ 4 ^ n := by
      have h1 : ∏ p ∈ S.filter (fun p => ¬ p ≤ Nat.sqrt n), p ^ Nat.log p n ≤
          ∏ p ∈ S.filter (fun p => ¬ p ≤ Nat.sqrt n), p := by
        apply Finset.prod_le_prod
        intro p hp
        simp only [Finset.mem_filter, not_le, S] at hp
        have hlt : n < p ^ 2 := Nat.sqrt_lt'.mp hp.2
        have hlog_lt : Nat.log p n < 2 := Nat.log_lt_of_lt_pow hn hlt
        have hlog_le : Nat.log p n ≤ 1 := by omega
        calc p ^ Nat.log p n ≤ p ^ 1 := Nat.pow_le_pow_right hp.1.2.pos hlog_le
          _ = p := pow_one p
      have h2 : ∏ p ∈ S.filter (fun p => ¬ p ≤ Nat.sqrt n), p ≤ ∏ p ∈ S, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ S)
        intro p hp _
        exact (Finset.mem_filter.mp hp).2.pos
      have h3 : ∏ p ∈ S, p = primorial n := rfl
      exact le_trans h1 (le_trans h2 (h3 ▸ primorial_le_four_pow n))
    calc (∏ p ∈ S.filter (fun p => p ≤ Nat.sqrt n), p ^ Nat.log p n) *
          (∏ p ∈ S.filter (fun p => ¬ p ≤ Nat.sqrt n), p ^ Nat.log p n)
        ≤ 8 ^ n * 4 ^ n := Nat.mul_le_mul hleft hright
      _ = 32 ^ n := by rw [← mul_pow]; norm_num

lemma factorial_le_pow_self (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hm : (m : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ m := by
      gcongr; exact_mod_cast Nat.le_succ m
    calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ m := by gcongr
      _ ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ m := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by rw [pow_succ']

lemma pow_le_three_pow_mul_factorial (n : ℕ) : (n : ℝ) ^ n ≤ 3 ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ k =>
      set m := k + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have h1 : (1 + 1 / (m : ℝ)) ^ m ≤ 3 := by
        have hstep : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (m : ℝ))]
        have hpow : (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) hstep m
        rw [← Real.exp_nat_mul] at hpow
        have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
        rw [hmul] at hpow
        linarith [Real.exp_one_lt_d9]
      have h2 : ((m + 1 : ℕ) : ℝ) ^ m ≤ 3 * (m : ℝ) ^ m := by
        have hEq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) * (1 + 1 / (m : ℝ)) := by
          push_cast; field_simp
        rw [hEq, mul_pow]
        nlinarith [pow_nonneg hm_pos.le m]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ', pow_succ]
      calc ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * (3 * (m : ℝ) ^ m) := by gcongr
        _ ≤ ((m + 1 : ℕ) : ℝ) * (3 * (3 ^ m * (m.factorial : ℝ))) := by gcongr
        _ = 3 ^ m * 3 * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by ring

/- Section 2: Partial fraction algebra, integrality, and bounds -/

def evalPF (p n : ℕ) (c : ℕ → ℕ → ℚ) (t : ℚ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1), c j k / (t + (k : ℚ)) ^ j

lemma pf_split_single {t a b : ℚ} (hab : a ≠ b) (hta : t + a ≠ 0) (htb : t + b ≠ 0) :
    ∀ j : ℕ, 1 ≤ j →
      1 / ((t + a) ^ j * (t + b)) =
        (-1 : ℚ) ^ j / ((b - a) ^ j * (t + b)) +
        ∑ m ∈ Finset.Icc 1 j, (-1 : ℚ) ^ (j - m) / ((b - a) ^ (j + 1 - m) * (t + a) ^ m) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  intro j hj
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.sub_self, pow_zero]
      field_simp [hba, hta, htb]
      ring
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hih := ih hk
      have hstep : 1 / ((t + a) ^ (k + 1 + 1) * (t + b)) =
          (1 / (t + a)) * (1 / ((t + a) ^ (k + 1) * (t + b))) := by
        rw [pow_succ]; field_simp [hta, htb]
      rw [hstep, hih, mul_add]
      have hbase : (1 / (t + a)) * ((-1 : ℚ) ^ (k + 1) / ((b - a) ^ (k + 1) * (t + b))) =
          (-1 : ℚ) ^ (k + 1 + 1) / ((b - a) ^ (k + 1 + 1) * (t + b)) +
          (-1 : ℚ) ^ (k + 1) / ((b - a) ^ (k + 1 + 1) * (t + a)) := by
        have hba_pow : (b - a) ^ (k + 1) ≠ 0 := pow_ne_zero _ hba
        rw [pow_succ (-1 : ℚ), pow_succ (b - a)]
        field_simp [hba, hba_pow, hta, htb]
        ring
      rw [hbase, add_assoc]
      congr 1
      rw [Finset.mul_sum]
      have hsplit : Finset.Icc 1 (k + 1 + 1) =
          insert 1 (Finset.Icc 2 (k + 1 + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      congr 1
      · simp [pow_one]
      · refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro m1 _ m2 _ h; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm
          exact ⟨m - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          have he1 : k + 1 + 1 - (m + 1) = k + 1 - m := by omega
          have he2 : k + 1 + 1 + 1 - (m + 1) = k + 1 + 1 - m := by omega
          rw [he1, he2, pow_succ (t + a) m]
          field_simp [hta]

def mulPF (p n : ℕ) (u : ℕ → ℕ → ℚ) (v : ℕ → ℚ) (m k : ℕ) : ℚ :=
  if m = p + 1 then u p k * v k
  else if m = 1 then
    (∑ l ∈ (Finset.range (n + 1)).erase k, ∑ j ∈ Finset.Icc 1 p,
      u j k * v l * (-1 : ℚ) ^ (j - 1) / ((l : ℚ) - (k : ℚ)) ^ j) +
    (∑ l ∈ (Finset.range (n + 1)).erase k, ∑ j ∈ Finset.Icc 1 p,
      u j l * v k * (-1 : ℚ) ^ j / ((k : ℚ) - (l : ℚ)) ^ j)
  else if 2 ≤ m ∧ m ≤ p then
    u (m - 1) k * v k +
    ∑ l ∈ (Finset.range (n + 1)).erase k, ∑ j ∈ Finset.Icc m p,
      u j k * v l * (-1 : ℚ) ^ (j - m) / ((l : ℚ) - (k : ℚ)) ^ (j + 1 - m)
  else 0

lemma evalPF_mulPF {p n : ℕ} (hp : 1 ≤ p) (u : ℕ → ℕ → ℚ) (v : ℕ → ℚ) {t : ℚ}
    (ht : ∀ k ∈ Finset.range (n + 1), t + (k : ℚ) ≠ 0) :
    evalPF (p + 1) n (mulPF p n u v) t =
      evalPF p n u t * ∑ l ∈ Finset.range (n + 1), v l / (t + (l : ℚ)) := by
  -- Expand RHS into diagonal (l = k) and off-diagonal (l ≠ k)
  unfold evalPF
  rw [Finset.sum_mul]
  have hRHS :
      ∑ j ∈ Finset.Icc 1 p, (∑ k ∈ Finset.range (n + 1), u j k / (t + (k : ℚ)) ^ j) *
        (∑ l ∈ Finset.range (n + 1), v l / (t + (l : ℚ))) =
      (∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
        u j k * v k / (t + (k : ℚ)) ^ (j + 1)) +
      (∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).erase k,
          u j k * v l * ((-1 : ℚ) ^ j / (((l : ℚ) - (k : ℚ)) ^ j * (t + (l : ℚ))) +
            ∑ m ∈ Finset.Icc 1 j,
              (-1 : ℚ) ^ (j - m) / (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hk]
    congr 1
    · rw [pow_succ, div_mul_div_comm]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      have hklq : (k : ℚ) ≠ (l : ℚ) := by exact_mod_cast hlk.symm
      have h1 := pf_split_single hklq (ht k hk) (ht l (Finset.mem_of_mem_erase hl)) j
        (Finset.mem_Icc.mp hj).1
      have h2 : u j k / (t + (k : ℚ)) ^ j * (v l / (t + (l : ℚ))) =
          u j k * v l * (1 / ((t + (k : ℚ)) ^ j * (t + (l : ℚ)))) := by
        rw [div_mul_div_comm, mul_one_div]
      rw [h2, h1]
  rw [hRHS]
  -- Now split LHS over m = 1, 2 ≤ m ≤ p, m = p + 1
  have hIcc_split : Finset.Icc 1 (p + 1) =
      insert (p + 1) (insert 1 (Finset.Icc 2 p)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  -- Simplify each piece on LHS
  have htop : ∑ k ∈ Finset.range (n + 1), mulPF p n u v (p + 1) k / (t + (k : ℚ)) ^ (p + 1) =
      ∑ k ∈ Finset.range (n + 1), u p k * v k / (t + (k : ℚ)) ^ (p + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mulPF]
  have hmid : ∑ m ∈ Finset.Icc 2 p, ∑ k ∈ Finset.range (n + 1),
      mulPF p n u v m k / (t + (k : ℚ)) ^ m =
      (∑ m ∈ Finset.Icc 2 p, ∑ k ∈ Finset.range (n + 1),
        u (m - 1) k * v k / (t + (k : ℚ)) ^ m) +
      (∑ m ∈ Finset.Icc 2 p, ∑ k ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).erase k, ∑ j ∈ Finset.Icc m p,
          u j k * v l * (-1 : ℚ) ^ (j - m) /
            (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm2 : 2 ≤ m ∧ m ≤ p := Finset.mem_Icc.mp hm
    have hmp : m ≠ p + 1 := by omega
    have hm1 : m ≠ 1 := by omega
    simp only [mulPF, hmp, hm1, hm2, and_self, ↓reduceIte, add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hbot : ∑ k ∈ Finset.range (n + 1), mulPF p n u v 1 k / (t + (k : ℚ)) ^ 1 =
      (∑ k ∈ Finset.range (n + 1), ∑ l ∈ (Finset.range (n + 1)).erase k,
        ∑ j ∈ Finset.Icc 1 p,
          u j k * v l * (-1 : ℚ) ^ (j - 1) / (((l : ℚ) - (k : ℚ)) ^ j * (t + (k : ℚ)))) +
      (∑ k ∈ Finset.range (n + 1), ∑ l ∈ (Finset.range (n + 1)).erase k,
        ∑ j ∈ Finset.Icc 1 p,
          u j l * v k * (-1 : ℚ) ^ j / (((k : ℚ) - (l : ℚ)) ^ j * (t + (k : ℚ)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1p : (1 : ℕ) ≠ p + 1 := by omega
    simp only [mulPF, h1p, ↓reduceIte, pow_one, add_div, Finset.sum_div]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
      rw [div_div]
  rw [htop, hmid, hbot]
  -- Match diagonal terms: top + mid_diag = RHS_diag
  have hdiag :
      (∑ k ∈ Finset.range (n + 1), u p k * v k / (t + (k : ℚ)) ^ (p + 1)) +
      (∑ m ∈ Finset.Icc 2 p, ∑ k ∈ Finset.range (n + 1),
        u (m - 1) k * v k / (t + (k : ℚ)) ^ m) =
      ∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
        u j k * v k / (t + (k : ℚ)) ^ (j + 1) := by
    have h1 : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp; omega)]
    congr 1
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hm' : m - 1 + 1 = m := by omega
      rw [hm']
  -- Match the second part of hbot with the (t + l)⁻1 part of RHS
  have hswap_l :
      (∑ k ∈ Finset.range (n + 1), ∑ l ∈ (Finset.range (n + 1)).erase k,
        ∑ j ∈ Finset.Icc 1 p,
          u j l * v k * (-1 : ℚ) ^ j / (((k : ℚ) - (l : ℚ)) ^ j * (t + (k : ℚ)))) =
      ∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).erase k,
          u j k * v l * ((-1 : ℚ) ^ j / (((l : ℚ) - (k : ℚ)) ^ j * (t + (l : ℚ)))) := by
    -- Swap j to the outside, then swap (k, l)
    trans (∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).erase k,
          u j l * v k * (-1 : ℚ) ^ j / (((k : ℚ) - (l : ℚ)) ^ j * (t + (k : ℚ))))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      -- Rewrite erase as filter and swap k, l
      have hfilt : ∀ f : ℕ → ℕ → ℚ,
          (∑ k ∈ Finset.range (n + 1), ∑ l ∈ (Finset.range (n + 1)).erase k, f k l) =
          ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1), if l = k then 0 else f k l := by
        intro f
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.sum_erase_add _ _ hk]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun l hl => ?_
        simp [(Finset.mem_erase.mp hl).1]
      rw [hfilt, hfilt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases h : k = l
      · subst h; simp
      · have h' : l ≠ k := Ne.symm h
        simp only [h, h', ↓reduceIte]
        ring
  -- Match the (t + k)⁻m terms (m = 1 from hbot + 2 ≤ m ≤ p from hmid) with RHS
  have hswap_m :
      (∑ k ∈ Finset.range (n + 1), ∑ l ∈ (Finset.range (n + 1)).erase k,
        ∑ j ∈ Finset.Icc 1 p,
          u j k * v l * (-1 : ℚ) ^ (j - 1) / (((l : ℚ) - (k : ℚ)) ^ j * (t + (k : ℚ)))) +
      (∑ m ∈ Finset.Icc 2 p, ∑ k ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).erase k, ∑ j ∈ Finset.Icc m p,
          u j k * v l * (-1 : ℚ) ^ (j - m) /
            (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m)) =
      ∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).erase k,
          u j k * v l * ∑ m ∈ Finset.Icc 1 j,
            (-1 : ℚ) ^ (j - m) / (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m) := by
    have hcombine :
        (∑ k ∈ Finset.range (n + 1), ∑ l ∈ (Finset.range (n + 1)).erase k,
          ∑ j ∈ Finset.Icc 1 p,
            u j k * v l * (-1 : ℚ) ^ (j - 1) / (((l : ℚ) - (k : ℚ)) ^ j * (t + (k : ℚ)))) +
        (∑ m ∈ Finset.Icc 2 p, ∑ k ∈ Finset.range (n + 1),
          ∑ l ∈ (Finset.range (n + 1)).erase k, ∑ j ∈ Finset.Icc m p,
            u j k * v l * (-1 : ℚ) ^ (j - m) /
              (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m)) =
        ∑ m ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
          ∑ l ∈ (Finset.range (n + 1)).erase k, ∑ j ∈ Finset.Icc m p,
            u j k * v l * (-1 : ℚ) ^ (j - m) /
              (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m) := by
      have hsplit : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_rhs => rw [hsplit, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun j _ => ?_
      simp [pow_one]
    rw [hcombine]
    -- Bring k, l outside and swap m, j
    trans (∑ k ∈ Finset.range (n + 1), ∑ l ∈ (Finset.range (n + 1)).erase k,
      ∑ m ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc m p,
        u j k * v l * (-1 : ℚ) ^ (j - m) /
          (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    · trans (∑ k ∈ Finset.range (n + 1), ∑ l ∈ (Finset.range (n + 1)).erase k,
        ∑ j ∈ Finset.Icc 1 p,
          u j k * v l * ∑ m ∈ Finset.Icc 1 j,
            (-1 : ℚ) ^ (j - m) / (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m))
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have htri : ∀ f : ℕ → ℕ → ℚ,
            (∑ m ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc m p, f m j) =
            ∑ j ∈ Finset.Icc 1 p, ∑ m ∈ Finset.Icc 1 j, f m j := by
          intro f
          have h1 : ∀ m ∈ Finset.Icc 1 p,
              ∑ j ∈ Finset.Icc m p, f m j =
              ∑ j ∈ Finset.Icc 1 p, if m ≤ j then f m j else 0 := by
            intro m hm
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j; simp only [Finset.mem_Icc, Finset.mem_filter]
            have := Finset.mem_Icc.mp hm; omega
          have h2 : ∀ j ∈ Finset.Icc 1 p,
              ∑ m ∈ Finset.Icc 1 j, f m j =
              ∑ m ∈ Finset.Icc 1 p, if m ≤ j then f m j else 0 := by
            intro j hj
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext m; simp only [Finset.mem_Icc, Finset.mem_filter]
            have := Finset.mem_Icc.mp hj; omega
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          exact Finset.sum_congr rfl fun j hj => (h2 j hj).symm
        rw [htri]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [mul_div_assoc]
      · trans (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 p,
            ∑ l ∈ (Finset.range (n + 1)).erase k,
              u j k * v l * ∑ m ∈ Finset.Icc 1 j,
                (-1 : ℚ) ^ (j - m) / (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m))
        · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        · exact Finset.sum_comm
  -- Combine all parts!
  have hRHS_split :
      (∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).erase k,
          u j k * v l * ((-1 : ℚ) ^ j / (((l : ℚ) - (k : ℚ)) ^ j * (t + (l : ℚ))) +
            ∑ m ∈ Finset.Icc 1 j,
              (-1 : ℚ) ^ (j - m) / (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m))) =
      (∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).erase k,
          u j k * v l * ((-1 : ℚ) ^ j / (((l : ℚ) - (k : ℚ)) ^ j * (t + (l : ℚ))))) +
      (∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (n + 1),
        ∑ l ∈ (Finset.range (n + 1)).erase k,
          u j k * v l * ∑ m ∈ Finset.Icc 1 j,
            (-1 : ℚ) ^ (j - m) / (((l : ℚ) - (k : ℚ)) ^ (j + 1 - m) * (t + (k : ℚ)) ^ m)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hRHS_split, ← hdiag, ← hswap_l, ← hswap_m]
  ring

lemma rat_div_sub_int_mul_commonDenom {n l k : ℕ} (hl : l ≤ n) (hk : k ≤ n) (hlk : l ≠ k) :
    ∃ z : ℤ, (commonDenom n : ℚ) / ((l : ℚ) - (k : ℚ)) = (z : ℚ) := by
  by_cases h : k < l
  · have hdvd : (l - k) ∣ commonDenom n := dvd_commonDenom (by omega) (by omega)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    have hsub : (l : ℚ) - (k : ℚ) = ((l - k : ℕ) : ℚ) := by
      rw [Nat.cast_sub h.le]
    have hne : ((l - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show l - k ≠ 0 by omega)
    rw [hsub, div_eq_iff hne]
    exact_mod_cast hq.trans (mul_comm _ _)
  · have h' : l < k := by omega
    have hdvd : (k - l) ∣ commonDenom n := dvd_commonDenom (by omega) (by omega)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨-(q : ℤ), ?_⟩
    have hsub : (l : ℚ) - (k : ℚ) = -((k - l : ℕ) : ℚ) := by
      rw [Nat.cast_sub h'.le]; ring
    have hne : -((k - l : ℕ) : ℚ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (show k - l ≠ 0 by omega))
    rw [hsub, div_eq_iff hne]
    push_cast
    have hq' : (commonDenom n : ℚ) = (q : ℚ) * ((k - l : ℕ) : ℚ) := by
      exact_mod_cast hq.trans (mul_comm _ _)
    linarith

lemma exists_int_add {x y : ℚ} (hx : ∃ z : ℤ, x = z) (hy : ∃ z : ℤ, y = z) :
    ∃ z : ℤ, x + y = z := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a + b, by push_cast; rfl⟩

lemma exists_int_mul {x y : ℚ} (hx : ∃ z : ℤ, x = z) (hy : ∃ z : ℤ, y = z) :
    ∃ z : ℤ, x * y = z := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a * b, by push_cast; rfl⟩

lemma exists_int_pow {x : ℚ} (hx : ∃ z : ℤ, x = z) (e : ℕ) :
    ∃ z : ℤ, x ^ e = z := by
  rcases hx with ⟨a, rfl⟩; exact ⟨a ^ e, by push_cast; rfl⟩

lemma exists_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact exists_int_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma mulPF_int {p n : ℕ} (hp : 1 ≤ p) (u : ℕ → ℕ → ℚ) (v : ℕ → ℚ)
    (hu : ∀ j ∈ Finset.Icc 1 p, ∀ k ≤ n, ∃ z : ℤ, (commonDenom n : ℚ) ^ (p - j) * u j k = z)
    (hv : ∀ l ≤ n, ∃ z : ℤ, v l = z) :
    ∀ m ∈ Finset.Icc 1 (p + 1), ∀ k ≤ n,
      ∃ z : ℤ, (commonDenom n : ℚ) ^ (p + 1 - m) * mulPF p n u v m k = z := by
  intro m hm k hk
  simp only [Finset.mem_Icc] at hm
  unfold mulPF
  split_ifs with h1 h2 h3
  · subst h1
    simp only [Nat.sub_self, pow_zero, one_mul]
    have hup := hu p (by simp; omega) k hk
    simp only [Nat.sub_self, pow_zero, one_mul] at hup
    exact exists_int_mul hup (hv k hk)
  · subst h2
    rw [mul_add]
    apply exists_int_add
    · rw [Finset.mul_sum]
      apply exists_int_sum
      intro l hl
      have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      rw [Finset.mul_sum]
      apply exists_int_sum
      intro j hj
      have hj_le : j ≤ p := (Finset.mem_Icc.mp hj).2
      have hsplit : (commonDenom n : ℚ) ^ (p + 1 - 1) *
          (u j k * v l * (-1 : ℚ) ^ (j - 1) / ((l : ℚ) - (k : ℚ)) ^ j) =
          ((commonDenom n : ℚ) ^ (p - j) * u j k) * v l * (-1 : ℚ) ^ (j - 1) *
            ((commonDenom n : ℚ) / ((l : ℚ) - (k : ℚ))) ^ j := by
        have hpj : p + 1 - 1 = (p - j) + j := by omega
        rw [hpj, pow_add, div_pow]; ring
      rw [hsplit]
      exact exists_int_mul (exists_int_mul (exists_int_mul (hu j hj k hk) (hv l hl_le))
        ⟨(-1 : ℤ) ^ (j - 1), by push_cast; rfl⟩)
        (exists_int_pow (rat_div_sub_int_mul_commonDenom hl_le hk hlk) j)
    · rw [Finset.mul_sum]
      apply exists_int_sum
      intro l hl
      have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      rw [Finset.mul_sum]
      apply exists_int_sum
      intro j hj
      have hj_le : j ≤ p := (Finset.mem_Icc.mp hj).2
      have hsplit : (commonDenom n : ℚ) ^ (p + 1 - 1) *
          (u j l * v k * (-1 : ℚ) ^ j / ((k : ℚ) - (l : ℚ)) ^ j) =
          ((commonDenom n : ℚ) ^ (p - j) * u j l) * v k * (-1 : ℚ) ^ j *
            ((commonDenom n : ℚ) / ((k : ℚ) - (l : ℚ))) ^ j := by
        have hpj : p + 1 - 1 = (p - j) + j := by omega
        rw [hpj, pow_add, div_pow]; ring
      rw [hsplit]
      exact exists_int_mul (exists_int_mul (exists_int_mul (hu j hj l hl_le) (hv k hk))
        ⟨(-1 : ℤ) ^ j, by push_cast; rfl⟩)
        (exists_int_pow (rat_div_sub_int_mul_commonDenom hk hl_le hlk.symm) j)
  · rw [mul_add]
    apply exists_int_add
    · have hpow : p + 1 - m = p - (m - 1) := by omega
      rw [hpow, ← mul_assoc]
      exact exists_int_mul (hu (m - 1) (by simp only [Finset.mem_Icc]; omega) k hk) (hv k hk)
    · rw [Finset.mul_sum]
      apply exists_int_sum
      intro l hl
      have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      rw [Finset.mul_sum]
      apply exists_int_sum
      intro j hj
      have hj_mem : j ∈ Finset.Icc 1 p := by
        simp only [Finset.mem_Icc] at hj ⊢; omega
      have hsplit : (commonDenom n : ℚ) ^ (p + 1 - m) *
          (u j k * v l * (-1 : ℚ) ^ (j - m) / ((l : ℚ) - (k : ℚ)) ^ (j + 1 - m)) =
          ((commonDenom n : ℚ) ^ (p - j) * u j k) * v l * (-1 : ℚ) ^ (j - m) *
            ((commonDenom n : ℚ) / ((l : ℚ) - (k : ℚ))) ^ (j + 1 - m) := by
        have hjm := Finset.mem_Icc.mp hj
        have hpj : p + 1 - m = (p - j) + (j + 1 - m) := by omega
        rw [hpj, pow_add, div_pow]; ring
      rw [hsplit]
      exact exists_int_mul (exists_int_mul (exists_int_mul (hu j hj_mem k hk) (hv l hl_le))
        ⟨(-1 : ℤ) ^ (j - m), by push_cast; rfl⟩)
        (exists_int_pow (rat_div_sub_int_mul_commonDenom hl_le hk hlk) (j + 1 - m))
  · omega

lemma one_le_abs_nat_sub_rat {l k : ℕ} (hlk : l ≠ k) : (1 : ℚ) ≤ |(l : ℚ) - (k : ℚ)| := by
  by_cases h : k < l
  · rw [abs_of_pos (by exact_mod_cast (show (k : ℚ) < l by exact_mod_cast h) |> sub_pos.mpr)]
    have : (1 : ℕ) + k ≤ l := by omega
    have : (1 : ℚ) + (k : ℚ) ≤ (l : ℚ) := by exact_mod_cast this
    linarith
  · have h' : l < k := by omega
    rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h'))]
    have : (1 : ℕ) + l ≤ k := by omega
    have : (1 : ℚ) + (l : ℚ) ≤ (k : ℚ) := by exact_mod_cast this
    linarith

lemma mulPF_bound {p n : ℕ} (hp : 1 ≤ p) (u : ℕ → ℕ → ℚ) (v : ℕ → ℚ) {M V : ℚ}
    (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hu : ∀ j ∈ Finset.Icc 1 p, ∀ k ≤ n, |u j k| ≤ M)
    (hv : ∀ l ≤ n, |v l| ≤ V) :
    ∀ m ∈ Finset.Icc 1 (p + 1), ∀ k ≤ n,
      |mulPF p n u v m k| ≤ (2 * (p : ℚ) * ((n : ℚ) + 1)) * (M * V) := by
  intro m hm k hk
  simp only [Finset.mem_Icc] at hm
  have hMV : 0 ≤ M * V := mul_nonneg hM hV
  have hcard_erase : (((Finset.range (n + 1)).erase k).card : ℚ) ≤ (n : ℚ) := by
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.card_erase_of_mem hk_mem, Finset.card_range]
    simp
  have hterm_le : ∀ {j a b e : ℕ}, j ∈ Finset.Icc 1 p → a ≤ n → b ≤ n → a ≠ b →
      |u j a * v b * (-1 : ℚ) ^ e / ((b : ℚ) - (a : ℚ)) ^ (e + 1)| ≤ M * V := by
    intro j a b e hj ha hb hab
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_pow]
    have hden : (1 : ℚ) ≤ |(b : ℚ) - (a : ℚ)| ^ (e + 1) :=
      one_le_pow₀ (one_le_abs_nat_sub_rat hab.symm)
    calc |u j a| * |v b| / |(b : ℚ) - (a : ℚ)| ^ (e + 1)
        ≤ |u j a| * |v b| / 1 := div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          zero_lt_one hden
      _ = |u j a| * |v b| := div_one _
      _ ≤ M * V := mul_le_mul (hu j hj a ha) (hv b hb) (abs_nonneg _) hM
  unfold mulPF
  split_ifs with h1 h2 h3
  · rw [abs_mul]
    have hup : |u p k| ≤ M := hu p (by simp; omega) k hk
    have hbase : |u p k| * |v k| ≤ M * V := mul_le_mul hup (hv k hk) (abs_nonneg _) hM
    have hfac : (1 : ℚ) ≤ 2 * (p : ℚ) * ((n : ℚ) + 1) := by
      have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      have hn1 : (1 : ℚ) ≤ (n : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) n]
      nlinarith
    nlinarith
  · calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (n : ℚ) * ((p : ℚ) * (M * V)) + (n : ℚ) * ((p : ℚ) * (M * V)) := by
        apply add_le_add
        · refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc ∑ l ∈ (Finset.range (n + 1)).erase k,
                |∑ j ∈ Finset.Icc 1 p, u j k * v l * (-1 : ℚ) ^ (j - 1) / ((l : ℚ) - (k : ℚ)) ^ j|
              ≤ ∑ _l ∈ (Finset.range (n + 1)).erase k, (p : ℚ) * (M * V) := by
                refine Finset.sum_le_sum fun l hl => ?_
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                calc ∑ j ∈ Finset.Icc 1 p,
                      |u j k * v l * (-1 : ℚ) ^ (j - 1) / ((l : ℚ) - (k : ℚ)) ^ j|
                    ≤ ∑ _j ∈ Finset.Icc 1 p, (M * V) := by
                      refine Finset.sum_le_sum fun j hj => ?_
                      have hl_le : l ≤ n :=
                        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
                      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
                      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_pow]
                      have hden : (1 : ℚ) ≤ |(l : ℚ) - (k : ℚ)| ^ j :=
                        one_le_pow₀ (one_le_abs_nat_sub_rat hlk)
                      calc |u j k| * |v l| / |(l : ℚ) - (k : ℚ)| ^ j
                          ≤ |u j k| * |v l| / 1 := div_le_div_of_nonneg_left
                            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_lt_one hden
                        _ = |u j k| * |v l| := div_one _
                        _ ≤ M * V := mul_le_mul (hu j hj k hk) (hv l hl_le) (abs_nonneg _) hM
                  _ = (p : ℚ) * (M * V) := by
                      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                      have : ((p + 1 - 1 : ℕ) : ℚ) = (p : ℚ) := by simp
                      rw [this]
            _ = (((Finset.range (n + 1)).erase k).card : ℚ) * ((p : ℚ) * (M * V)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℚ) * ((p : ℚ) * (M * V)) :=
                mul_le_mul_of_nonneg_right hcard_erase (by positivity)
        · refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc ∑ l ∈ (Finset.range (n + 1)).erase k,
                |∑ j ∈ Finset.Icc 1 p, u j l * v k * (-1 : ℚ) ^ j / ((k : ℚ) - (l : ℚ)) ^ j|
              ≤ ∑ _l ∈ (Finset.range (n + 1)).erase k, (p : ℚ) * (M * V) := by
                refine Finset.sum_le_sum fun l hl => ?_
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                calc ∑ j ∈ Finset.Icc 1 p,
                      |u j l * v k * (-1 : ℚ) ^ j / ((k : ℚ) - (l : ℚ)) ^ j|
                    ≤ ∑ _j ∈ Finset.Icc 1 p, (M * V) := by
                      refine Finset.sum_le_sum fun j hj => ?_
                      have hl_le : l ≤ n :=
                        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
                      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
                      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_pow]
                      have hden : (1 : ℚ) ≤ |(k : ℚ) - (l : ℚ)| ^ j :=
                        one_le_pow₀ (one_le_abs_nat_sub_rat hlk.symm)
                      calc |u j l| * |v k| / |(k : ℚ) - (l : ℚ)| ^ j
                          ≤ |u j l| * |v k| / 1 := div_le_div_of_nonneg_left
                            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_lt_one hden
                        _ = |u j l| * |v k| := div_one _
                        _ ≤ M * V := mul_le_mul (hu j hj l hl_le) (hv k hk) (abs_nonneg _) hM
                  _ = (p : ℚ) * (M * V) := by
                      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                      have : ((p + 1 - 1 : ℕ) : ℚ) = (p : ℚ) := by simp
                      rw [this]
            _ = (((Finset.range (n + 1)).erase k).card : ℚ) * ((p : ℚ) * (M * V)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℚ) * ((p : ℚ) * (M * V)) :=
                mul_le_mul_of_nonneg_right hcard_erase (by positivity)
      _ ≤ (2 * (p : ℚ) * ((n : ℚ) + 1)) * (M * V) := by
        have hp0 : (0 : ℚ) ≤ (p : ℚ) := by positivity
        nlinarith
  · calc |_ + _| ≤ |u (m - 1) k * v k| + |_| := abs_add_le _ _
      _ ≤ M * V + (n : ℚ) * ((p : ℚ) * (M * V)) := by
        apply add_le_add
        · rw [abs_mul]
          exact mul_le_mul (hu (m - 1) (by simp only [Finset.mem_Icc]; omega) k hk)
            (hv k hk) (abs_nonneg _) hM
        · refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc ∑ l ∈ (Finset.range (n + 1)).erase k,
                |∑ j ∈ Finset.Icc m p,
                  u j k * v l * (-1 : ℚ) ^ (j - m) / ((l : ℚ) - (k : ℚ)) ^ (j + 1 - m)|
              ≤ ∑ _l ∈ (Finset.range (n + 1)).erase k, (p : ℚ) * (M * V) := by
                refine Finset.sum_le_sum fun l hl => ?_
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                calc ∑ j ∈ Finset.Icc m p,
                      |u j k * v l * (-1 : ℚ) ^ (j - m) / ((l : ℚ) - (k : ℚ)) ^ (j + 1 - m)|
                    ≤ ∑ _j ∈ Finset.Icc m p, (M * V) := by
                      refine Finset.sum_le_sum fun j hj => ?_
                      have hl_le : l ≤ n :=
                        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
                      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
                      have hj_mem : j ∈ Finset.Icc 1 p := by
                        simp only [Finset.mem_Icc] at hj ⊢; omega
                      have hjm := Finset.mem_Icc.mp hj
                      have hje : j + 1 - m = (j - m) + 1 := by omega
                      rw [hje]
                      exact hterm_le hj_mem hk hl_le hlk.symm
                  _ = ((Finset.Icc m p).card : ℚ) * (M * V) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (p : ℚ) * (M * V) := by
                      rw [Nat.card_Icc]
                      have hcard_le : ((p + 1 - m : ℕ) : ℚ) ≤ (p : ℚ) := by
                        exact_mod_cast (show p + 1 - m ≤ p by omega)
                      exact mul_le_mul_of_nonneg_right hcard_le hMV
            _ = (((Finset.range (n + 1)).erase k).card : ℚ) * ((p : ℚ) * (M * V)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℚ) * ((p : ℚ) * (M * V)) :=
                mul_le_mul_of_nonneg_right hcard_erase (by positivity)
      _ ≤ (2 * (p : ℚ) * ((n : ℚ) + 1)) * (M * V) := by
        have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
        have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
        have hfac : 1 + (n : ℚ) * (p : ℚ) ≤ 2 * (p : ℚ) * ((n : ℚ) + 1) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hfac hMV]
  · omega

def iterPF (n : ℕ) (v : ℕ → ℕ → ℚ) : ℕ → (ℕ → ℕ → ℚ)
  | 0 => fun _ _ => 0
  | 1 => fun j k => if j = 1 then v 0 k else 0
  | p + 1 => mulPF p n (iterPF n v p) (v p)

lemma evalPF_iterPF {n : ℕ} (v : ℕ → ℕ → ℚ) {t : ℚ}
    (ht : ∀ k ∈ Finset.range (n + 1), t + (k : ℚ) ≠ 0) :
    ∀ p : ℕ, 1 ≤ p →
      evalPF p n (iterPF n v p) t =
        ∏ i ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1), v i k / (t + (k : ℚ)) := by
  intro p hp
  induction p with
  | zero => omega
  | succ p' ih =>
    cases p' with
    | zero =>
      simp [iterPF, evalPF]
    | succ q =>
      have hq : 1 ≤ q + 1 := by omega
      change evalPF (q + 1 + 1) n (mulPF (q + 1) n (iterPF n v (q + 1)) (v (q + 1))) t = _
      rw [evalPF_mulPF hq _ _ ht, ih hq, Finset.prod_range_succ _ (q + 1)]

lemma iterPF_int {n : ℕ} (v : ℕ → ℕ → ℚ) :
    ∀ p : ℕ, 1 ≤ p →
      (∀ i < p, ∀ k ≤ n, ∃ z : ℤ, v i k = z) →
      ∀ j ∈ Finset.Icc 1 p, ∀ k ≤ n,
        ∃ z : ℤ, (commonDenom n : ℚ) ^ (p - j) * iterPF n v p j k = z := by
  intro p hp hv
  induction p with
  | zero => omega
  | succ p' ih =>
    cases p' with
    | zero =>
      intro j hj k hk
      have hj1 : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
      subst hj1
      simpa [iterPF] using hv 0 (by omega) k hk
    | succ q =>
      have hq : 1 ≤ q + 1 := by omega
      exact mulPF_int hq (iterPF n v (q + 1)) (v (q + 1))
        (ih hq fun i hi => hv i (by omega))
        (hv (q + 1) (by omega))

lemma iterPF_bound {n : ℕ} (v : ℕ → ℕ → ℚ) (V : ℕ → ℚ) :
    ∀ p : ℕ, 1 ≤ p →
      (∀ i < p, 0 ≤ V i) →
      (∀ i < p, ∀ k ≤ n, |v i k| ≤ V i) →
      ∀ j ∈ Finset.Icc 1 p, ∀ k ≤ n,
        |iterPF n v p j k| ≤
          (2 * (p : ℚ) * ((n : ℚ) + 1)) ^ p * ∏ i ∈ Finset.range p, V i := by
  intro p hp hV0 hv
  induction p with
  | zero => omega
  | succ p' ih =>
    cases p' with
    | zero =>
      intro j hj k hk
      have hj1 : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
      subst hj1
      have heval : iterPF n v 1 1 k = v 0 k := by simp [iterPF]
      rw [heval, Finset.prod_range_one, pow_one, Nat.cast_one, mul_one]
      have hfac : (1 : ℚ) ≤ 2 * ((n : ℚ) + 1) := by linarith [Nat.cast_nonneg (α := ℚ) n]
      have h0 := hv 0 (by omega) k hk
      have hV0' := hV0 0 (by omega)
      nlinarith
    | succ q =>
      have hq : 1 ≤ q + 1 := by omega
      have hM0 : 0 ≤ (2 * ((q + 1 : ℕ) : ℚ) * ((n : ℚ) + 1)) ^ (q + 1) *
          ∏ i ∈ Finset.range (q + 1), V i := by
        apply mul_nonneg
        · positivity
        · exact Finset.prod_nonneg fun i hi => hV0 i (by have := Finset.mem_range.mp hi; omega)
      have hstep := mulPF_bound hq (iterPF n v (q + 1)) (v (q + 1)) hM0 (hV0 (q + 1) (by omega))
        (ih hq (fun i hi => hV0 i (by omega)) (fun i hi => hv i (by omega)))
        (hv (q + 1) (by omega))
      intro j hj k hk
      refine le_trans (hstep j hj k hk) ?_
      rw [Finset.prod_range_succ _ (q + 1)]
      have hprod_nonneg : 0 ≤ (∏ i ∈ Finset.range (q + 1), V i) * V (q + 1) :=
        mul_nonneg (Finset.prod_nonneg fun i hi => hV0 i (by have := Finset.mem_range.mp hi; omega))
          (hV0 (q + 1) (by omega))
      have hbase_le : 2 * ((q + 1 : ℕ) : ℚ) * ((n : ℚ) + 1) ≤
          2 * ((q + 1 + 1 : ℕ) : ℚ) * ((n : ℚ) + 1) := by
        have hn1 : (0 : ℚ) ≤ (n : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) n]
        push_cast; nlinarith
      have hpow_le : (2 * ((q + 1 : ℕ) : ℚ) * ((n : ℚ) + 1)) ^ (q + 1 + 1) ≤
          (2 * ((q + 1 + 1 : ℕ) : ℚ) * ((n : ℚ) + 1)) ^ (q + 1 + 1) :=
        pow_le_pow_left₀ (by positivity) hbase_le _
      have heq : 2 * ((q + 1 : ℕ) : ℚ) * ((n : ℚ) + 1) *
          (((2 * ((q + 1 : ℕ) : ℚ) * ((n : ℚ) + 1)) ^ (q + 1) *
            ∏ i ∈ Finset.range (q + 1), V i) * V (q + 1)) =
          (2 * ((q + 1 : ℕ) : ℚ) * ((n : ℚ) + 1)) ^ (q + 1 + 1) *
            ((∏ i ∈ Finset.range (q + 1), V i) * V (q + 1)) := by
        rw [pow_succ']; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hpow_le hprod_nonneg

/- Section 2b: Lagrange fraction decomposition, Ball-Rivoal R_rat, uniqueness, symmetry, decay -/

lemma poly_eq_zero_of_eval_zero_on_finset (Q : Polynomial ℚ) (s : Finset ℚ)
    (hdeg : Q.natDegree < s.card) (hzero : ∀ x ∈ s, Q.eval x = 0) : Q = 0 := by
  by_contra hQ
  have hsub : s ⊆ Q.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact hzero x hx
  have hcard : s.card ≤ Q.roots.card :=
    le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le Q.roots)
  have hle := Polynomial.card_roots' Q
  omega

lemma prod_erase_sub_eq (n k : ℕ) (hk : k ≤ n) :
    ∏ m ∈ (Finset.range (n + 1)).erase k, ((m : ℚ) - (k : ℚ)) =
      (-1 : ℚ) ^ k * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
  have hsplit : (Finset.range (n + 1)).erase k = Finset.range k ∪ Finset.Ioc k n := by
    ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ioc k n) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ioc] at hm1 hm2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ m ∈ Finset.range k, ((m : ℚ) - (k : ℚ)) = (-1 : ℚ) ^ k * (k.factorial : ℚ) := by
    have h1 : ∏ m ∈ Finset.range k, ((m : ℚ) - (k : ℚ)) =
        ∏ m ∈ Finset.range k, (-1 : ℚ) * ((k - m : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hmk : m ≤ k := le_of_lt (Finset.mem_range.mp hm)
      rw [Nat.cast_sub hmk]; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hbij : ∏ m ∈ Finset.range k, ((k - m : ℕ) : ℚ) =
        ∏ i ∈ Finset.Icc 1 k, (i : ℚ) := by
      refine Finset.prod_bij (fun m _ => k - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
      · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_range] at hm1 hm2; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi
        exact ⟨k - i, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    clear h1 hbij hsplit hdisj hk
    induction k with
    | zero => simp
    | succ k' ih =>
      have hIcc : Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
  have hright : ∏ m ∈ Finset.Ioc k n, ((m : ℚ) - (k : ℚ)) = ((n - k).factorial : ℚ) := by
    have hbij : ∏ m ∈ Finset.Ioc k n, ((m : ℚ) - (k : ℚ)) =
        ∏ i ∈ Finset.Icc 1 (n - k), (i : ℚ) := by
      refine Finset.prod_bij (fun m _ => m - k) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ioc] at hm; simp only [Finset.mem_Icc]; omega
      · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Ioc] at hm1 hm2; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi
        exact ⟨k + i, by simp only [Finset.mem_Ioc]; omega, by omega⟩
      · intro m hm
        have hkm : k ≤ m := le_of_lt (Finset.mem_Ioc.mp hm).1
        rw [Nat.cast_sub hkm]
    rw [hbij]
    generalize n - k = d
    induction d with
    | zero => simp
    | succ d' ih =>
      have hIcc : Finset.Icc 1 (d' + 1) = insert (d' + 1) (Finset.Icc 1 d') := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
  rw [hleft, hright]

lemma prod_Icc_shift_eq (M n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, ((M + i : ℕ) : ℚ) =
      (n.factorial : ℚ) * (Nat.choose (M + n) n : ℚ) := by
  have hnat : M.factorial * ∏ i ∈ Finset.Icc 1 n, (M + i) = (M + n).factorial := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hadd : M + (k + 1) = (M + k) + 1 := by omega
      rw [hadd, Nat.factorial_succ]
      calc M.factorial * ((M + k + 1) * ∏ i ∈ Finset.Icc 1 k, (M + i))
          = (M + k + 1) * (M.factorial * ∏ i ∈ Finset.Icc 1 k, (M + i)) := by ring
        _ = (M + k + 1) * (M + k).factorial := by rw [ih]
  have hch : Nat.choose (M + n) n * n.factorial * M.factorial = (M + n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ M + n by omega)
    simpa [Nat.add_sub_cancel] using h
  have heq_nat : ∏ i ∈ Finset.Icc 1 n, (M + i) = n.factorial * Nat.choose (M + n) n := by
    have hmul : M.factorial * ∏ i ∈ Finset.Icc 1 n, (M + i) =
        M.factorial * (n.factorial * Nat.choose (M + n) n) := by
      rw [hnat, ← hch]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos M) hmul
  have hcast := congr_arg (Nat.cast (R := ℚ)) heq_nat
  simpa using hcast

lemma lagrange_pf (n : ℕ) (P : Polynomial ℚ) (hdeg : P.natDegree ≤ n) {t : ℚ}
    (ht : ∀ m ∈ Finset.range (n + 1), t + (m : ℚ) ≠ 0) :
    P.eval t / (∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))) =
      ∑ k ∈ Finset.range (n + 1),
        (P.eval (-(k : ℚ)) / ∏ m ∈ (Finset.range (n + 1)).erase k, ((m : ℚ) - (k : ℚ))) /
          (t + (k : ℚ)) := by
  let Q : Polynomial ℚ :=
    P - ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (P.eval (-(k : ℚ)) / ∏ m ∈ (Finset.range (n + 1)).erase k, ((m : ℚ) - (k : ℚ))) *
        ∏ m ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (m : ℚ))
  have hQdeg : Q.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hsum : ∑ m ∈ (Finset.range (n + 1)).erase k,
        (Polynomial.X + Polynomial.C (m : ℚ)).natDegree ≤
        ∑ _m ∈ (Finset.range (n + 1)).erase k, 1 := by
      refine Finset.sum_le_sum fun m _ => ?_
      exact (Polynomial.natDegree_X_add_C (m : ℚ)).le
    refine le_trans hsum ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hk, Finset.card_range]
    omega
  have hQzero : ∀ k ∈ Finset.range (n + 1), Q.eval (-(k : ℚ)) = 0 := by
    intro k hk
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    rw [Finset.sum_eq_single k]
    · have hprod_ne : ∏ m ∈ (Finset.range (n + 1)).erase k, ((m : ℚ) - (k : ℚ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro m hm
        exact sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp hm).1)
      have heq : ∏ m ∈ (Finset.range (n + 1)).erase k, (-(k : ℚ) + (m : ℚ)) =
          ∏ m ∈ (Finset.range (n + 1)).erase k, ((m : ℚ) - (k : ℚ)) := by
        refine Finset.prod_congr rfl fun m _ => by ring
      rw [heq, div_mul_cancel₀ _ hprod_ne, sub_self]
    · intro j hj hjk
      have hk_in : k ∈ (Finset.range (n + 1)).erase j := Finset.mem_erase.mpr ⟨hjk.symm, hk⟩
      have hzero_prod : ∏ m ∈ (Finset.range (n + 1)).erase j, (-(k : ℚ) + (m : ℚ)) = 0 :=
        Finset.prod_eq_zero hk_in (by ring)
      rw [hzero_prod, mul_zero]
    · intro h; exact absurd hk h
  have hQ : Q = 0 := by
    let s : Finset ℚ := (Finset.range (n + 1)).image (fun k : ℕ => -(k : ℚ))
    have hcard : s.card = n + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (n + 1)
      · intro a b hab; simp only [neg_inj, Nat.cast_inj] at hab; exact hab
    apply poly_eq_zero_of_eval_zero_on_finset Q s (by omega)
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    exact hQzero k hk
  have heval0 : Q.eval t = 0 := by rw [hQ, Polynomial.eval_zero]
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    sub_eq_zero] at heval0
  rw [heval0, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hprod_split : ∏ m ∈ Finset.range (n + 1), (t + (m : ℚ)) =
      (t + (k : ℚ)) * ∏ m ∈ (Finset.range (n + 1)).erase k, (t + (m : ℚ)) :=
    (Finset.mul_prod_erase (Finset.range (n + 1)) (fun m => t + (m : ℚ)) hk).symm
  have hne : ∏ m ∈ (Finset.range (n + 1)).erase k, (t + (m : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    exact ht m (Finset.mem_of_mem_erase hm)
  rw [hprod_split, mul_div_mul_right _ _ hne]

def R_rat (a r n : ℕ) (t : ℚ) : ℚ :=
  ((n.factorial : ℚ) ^ (a - 2 * r)) *
    (∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℚ))) *
    (∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℚ) + (j : ℚ))) /
    (∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))) ^ a

def v_BR (r n : ℕ) (i k : ℕ) : ℚ :=
  if i < r then
    (-1 : ℚ) ^ (n + k) * (Nat.choose (k + i * n + n) n : ℚ) * (Nat.choose n k : ℚ)
  else if i < 2 * r then
    (-1 : ℚ) ^ k * (Nat.choose ((i - r + 2) * n - k) n : ℚ) * (Nat.choose n k : ℚ)
  else
    (-1 : ℚ) ^ k * (Nat.choose n k : ℚ)

lemma v_BR_int (r n i k : ℕ) : ∃ z : ℤ, v_BR r n i k = z := by
  unfold v_BR
  split_ifs
  · exact ⟨(-1 : ℤ) ^ (n + k) * (Nat.choose (k + i * n + n) n : ℤ) * (Nat.choose n k : ℤ),
      by push_cast; rfl⟩
  · exact ⟨(-1 : ℤ) ^ k * (Nat.choose ((i - r + 2) * n - k) n : ℤ) * (Nat.choose n k : ℤ),
      by push_cast; rfl⟩
  · exact ⟨(-1 : ℤ) ^ k * (Nat.choose n k : ℤ), by push_cast; rfl⟩

lemma choose_le_two_pow_rat (m k : ℕ) : (Nat.choose m k : ℚ) ≤ (2 : ℚ) ^ m := by
  exact_mod_cast (by
    calc Nat.choose m k ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose m i := by
          by_cases hkm : k ≤ m
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      _ = 2 ^ m := Nat.sum_range_choose m)

lemma v_BR_bound (r n i k : ℕ) (hk : k ≤ n) :
    |v_BR r n i k| ≤ if i < 2 * r then (2 : ℚ) ^ ((r + 2) * n) else (2 : ℚ) ^ n := by
  unfold v_BR
  split_ifs with h1 h2 h3
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hle1 : k + i * n + n ≤ (r + 1) * n := by
      have hi : i + 1 ≤ r := by omega
      calc k + i * n + n ≤ n + i * n + n := by omega
        _ = (i + 2) * n := by ring
        _ ≤ (r + 1) * n := Nat.mul_le_mul_right n (by omega)
    have h1' : (Nat.choose (k + i * n + n) n : ℚ) ≤ (2 : ℚ) ^ ((r + 1) * n) :=
      le_trans (choose_le_two_pow_rat _ _) (pow_le_pow_right₀ (by norm_num) hle1)
    have h2' : (Nat.choose n k : ℚ) ≤ (2 : ℚ) ^ n := choose_le_two_pow_rat n k
    calc (Nat.choose (k + i * n + n) n : ℚ) * (Nat.choose n k : ℚ)
        ≤ (2 : ℚ) ^ ((r + 1) * n) * (2 : ℚ) ^ n :=
          mul_le_mul h1' h2' (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℚ) ^ ((r + 2) * n) := by rw [← pow_add]; congr 1; ring
  · omega
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hle1 : (i - r + 2) * n - k ≤ (r + 1) * n := by
      have hi : i - r + 2 ≤ r + 1 := by omega
      calc (i - r + 2) * n - k ≤ (i - r + 2) * n := Nat.sub_le _ _
        _ ≤ (r + 1) * n := Nat.mul_le_mul_right n hi
    have h1' : (Nat.choose ((i - r + 2) * n - k) n : ℚ) ≤ (2 : ℚ) ^ ((r + 1) * n) :=
      le_trans (choose_le_two_pow_rat _ _) (pow_le_pow_right₀ (by norm_num) hle1)
    have h2' : (Nat.choose n k : ℚ) ≤ (2 : ℚ) ^ n := choose_le_two_pow_rat n k
    calc (Nat.choose ((i - r + 2) * n - k) n : ℚ) * (Nat.choose n k : ℚ)
        ≤ (2 : ℚ) ^ ((r + 1) * n) * (2 : ℚ) ^ n :=
          mul_le_mul h1' h2' (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℚ) ^ ((r + 2) * n) := by rw [← pow_add]; congr 1; ring
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact choose_le_two_pow_rat n k

lemma prod_Icc_mul_split (n : ℕ) (f : ℕ → ℚ) :
    ∀ r : ℕ, ∏ j ∈ Finset.Icc 1 (r * n), f j =
      ∏ s ∈ Finset.range r, ∏ i ∈ Finset.Icc 1 n, f (s * n + i) := by
  intro r
  induction r with
  | zero => simp
  | succ r' ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hsplit : Finset.Icc 1 ((r' + 1) * n) =
        Finset.Icc 1 (r' * n) ∪ Finset.Icc (r' * n + 1) ((r' + 1) * n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]
      have : (r' + 1) * n = r' * n + n := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (r' * n)) (Finset.Icc (r' * n + 1) ((r' + 1) * n)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
    rw [hsplit, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_bij (fun j _ => j - r' * n) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢
      have : (r' + 1) * n = r' * n + n := by ring
      omega
    · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Icc] at hj1 hj2; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      have : (r' + 1) * n = r' * n + n := by ring
      exact ⟨r' * n + i, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have h1 : r' * n + (j - r' * n) = j := by omega
      rw [h1]

lemma eval_factor_A (n : ℕ) {t : ℚ} (ht : ∀ m ∈ Finset.range (n + 1), t + (m : ℚ) ≠ 0) :
    (n.factorial : ℚ) / (∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ k * (Nat.choose n k : ℚ)) / (t + (k : ℚ)) := by
  have h := lagrange_pf n (Polynomial.C (n.factorial : ℚ)) (by simp) ht
  simp only [Polynomial.eval_C] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [prod_erase_sub_eq n k hk_le]
  congr 1
  have hch : (n.factorial : ℚ) =
      (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk_le).symm
  have hf1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hsign : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hne : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hch]
  field_simp [hf1, hf2, hne]
  rw [hsign]; ring

lemma eval_factor_B (s n : ℕ) {t : ℚ} (ht : ∀ m ∈ Finset.range (n + 1), t + (m : ℚ) ≠ 0) :
    (∏ i ∈ Finset.Icc 1 n, (t - ((s * n + i : ℕ) : ℚ))) /
        (∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n + k) * (Nat.choose (k + s * n + n) n : ℚ) * (Nat.choose n k : ℚ)) /
          (t + (k : ℚ)) := by
  let P : Polynomial ℚ := ∏ i ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C ((s * n + i : ℕ) : ℚ))
  have hPdeg : P.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hsum : ∑ i ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C ((s * n + i : ℕ) : ℚ)).natDegree ≤
        ∑ _i ∈ Finset.Icc 1 n, 1 :=
      Finset.sum_le_sum fun _ _ => Polynomial.natDegree_X_sub_C_le _
    refine le_trans hsum ?_
    simp
  have h := lagrange_pf n P hPdeg ht
  have hPt : P.eval t = ∏ i ∈ Finset.Icc 1 n, (t - ((s * n + i : ℕ) : ℚ)) := by
    simp [P, Polynomial.eval_prod]
  rw [← hPt, h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [prod_erase_sub_eq n k hk_le]
  congr 1
  have hPk : P.eval (-(k : ℚ)) =
      (-1 : ℚ) ^ n * ((n.factorial : ℚ) * (Nat.choose (k + s * n + n) n : ℚ)) := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : ∏ i ∈ Finset.Icc 1 n, (-(k : ℚ) - ((s * n + i : ℕ) : ℚ)) =
        ∏ i ∈ Finset.Icc 1 n, (-1 : ℚ) * (((k + s * n) + i : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    rw [prod_Icc_shift_eq (k + s * n) n]
  rw [hPk]
  have hch : (n.factorial : ℚ) =
      (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk_le).symm
  have hf1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hsign : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hne : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hch, pow_add (-1 : ℚ) n k]
  field_simp [hf1, hf2, hne]
  rw [hsign]; ring

lemma eval_factor_C (s n : ℕ) {t : ℚ} (ht : ∀ m ∈ Finset.range (n + 1), t + (m : ℚ) ≠ 0) :
    (∏ i ∈ Finset.Icc 1 n, (t + (((s + 1) * n + i : ℕ) : ℚ))) /
        (∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ k * (Nat.choose ((s + 2) * n - k) n : ℚ) * (Nat.choose n k : ℚ)) /
          (t + (k : ℚ)) := by
  let P : Polynomial ℚ :=
    ∏ i ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (((s + 1) * n + i : ℕ) : ℚ))
  have hPdeg : P.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hsum : ∑ i ∈ Finset.Icc 1 n,
        (Polynomial.X + Polynomial.C (((s + 1) * n + i : ℕ) : ℚ)).natDegree ≤
        ∑ _i ∈ Finset.Icc 1 n, 1 :=
      Finset.sum_le_sum fun _ _ => (Polynomial.natDegree_X_add_C _).le
    refine le_trans hsum ?_
    simp
  have h := lagrange_pf n P hPdeg ht
  have hPt : P.eval t = ∏ i ∈ Finset.Icc 1 n, (t + (((s + 1) * n + i : ℕ) : ℚ)) := by
    simp [P, Polynomial.eval_prod]
  rw [← hPt, h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [prod_erase_sub_eq n k hk_le]
  congr 1
  have hk_le_sn : k ≤ (s + 1) * n := le_trans hk_le (Nat.le_mul_of_pos_left n (by omega))
  have hPk : P.eval (-(k : ℚ)) =
      (n.factorial : ℚ) * (Nat.choose ((s + 2) * n - k) n : ℚ) := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : ∏ i ∈ Finset.Icc 1 n, (-(k : ℚ) + (((s + 1) * n + i : ℕ) : ℚ)) =
        ∏ i ∈ Finset.Icc 1 n, ((((s + 1) * n - k) + i : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Nat.cast_add, Nat.cast_sub hk_le_sn]; ring
    rw [h1, prod_Icc_shift_eq ((s + 1) * n - k) n]
    have h2 : (s + 1) * n - k + n = (s + 2) * n - k := by
      have : (s + 2) * n = (s + 1) * n + n := by ring
      omega
    rw [h2]
  rw [hPk]
  have hch : (n.factorial : ℚ) =
      (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk_le).symm
  have hf1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hsign : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hne : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hch]
  field_simp [hf1, hf2, hne]
  rw [hsign]; ring

def c_BR (a r n : ℕ) : ℕ → ℕ → ℚ := iterPF n (v_BR r n) a

lemma evalPF_c_BR {a r n : ℕ} (ha : 2 * r + 2 ≤ a) {t : ℚ}
    (ht : ∀ m ∈ Finset.range (n + 1), t + (m : ℚ) ≠ 0) :
    evalPF a n (c_BR a r n) t = R_rat a r n t := by
  have ha1 : 1 ≤ a := by omega
  unfold c_BR
  rw [evalPF_iterPF (v_BR r n) ht a ha1]
  have hsplit : Finset.range a =
      Finset.range r ∪ (Finset.Ico r (2 * r) ∪ Finset.Ico (2 * r) a) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd1 : Disjoint (Finset.range r) (Finset.Ico r (2 * r) ∪ Finset.Ico (2 * r) a) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hi1 hi2; omega
  have hd2 : Disjoint (Finset.Ico r (2 * r)) (Finset.Ico (2 * r) a) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2; simp only [Finset.mem_Ico] at hi1 hi2; omega
  rw [hsplit, Finset.prod_union hd1, Finset.prod_union hd2]
  set D := ∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))
  have hB : ∏ i ∈ Finset.range r, ∑ k ∈ Finset.range (n + 1), v_BR r n i k / (t + (k : ℚ)) =
      (∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℚ))) / D ^ r := by
    have h1 : ∀ i ∈ Finset.range r,
        ∑ k ∈ Finset.range (n + 1), v_BR r n i k / (t + (k : ℚ)) =
        (∏ j ∈ Finset.Icc 1 n, (t - ((i * n + j : ℕ) : ℚ))) / D := by
      intro i hi
      have hir : i < r := Finset.mem_range.mp hi
      rw [eval_factor_B i n ht]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [v_BR, hir]
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    exact (prod_Icc_mul_split n (fun j => t - (j : ℚ)) r).symm
  have hC : ∏ i ∈ Finset.Ico r (2 * r), ∑ k ∈ Finset.range (n + 1), v_BR r n i k / (t + (k : ℚ)) =
      (∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℚ) + (j : ℚ))) / D ^ r := by
    have hbij : ∏ i ∈ Finset.Ico r (2 * r), ∑ k ∈ Finset.range (n + 1), v_BR r n i k / (t + (k : ℚ)) =
        ∏ s ∈ Finset.range r, (∏ j ∈ Finset.Icc 1 n, (t + (((s + 1) * n + j : ℕ) : ℚ))) / D := by
      refine Finset.prod_bij (fun i _ => i - r) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
      · intro s hs; simp only [Finset.mem_range] at hs
        exact ⟨s + r, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        rw [eval_factor_C (i - r) n ht]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnr : ¬ i < r := by omega
        have h2r : i < 2 * r := hi.2
        simp [v_BR, hnr, h2r]
    rw [hbij, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [prod_Icc_mul_split n (fun j => t + (n : ℚ) + (j : ℚ)) r]
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
    have : (s + 1) * n + j = n + (s * n + j) := by ring
    rw [this]; push_cast; ring
  have hA : ∏ i ∈ Finset.Ico (2 * r) a, ∑ k ∈ Finset.range (n + 1), v_BR r n i k / (t + (k : ℚ)) =
      (n.factorial : ℚ) ^ (a - 2 * r) / D ^ (a - 2 * r) := by
    have h1 : ∀ i ∈ Finset.Ico (2 * r) a,
        ∑ k ∈ Finset.range (n + 1), v_BR r n i k / (t + (k : ℚ)) =
        (n.factorial : ℚ) / D := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      rw [eval_factor_A n ht]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnr : ¬ i < r := by omega
      have hn2r : ¬ i < 2 * r := by omega
      simp [v_BR, hnr, hn2r]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Nat.card_Ico, div_pow]
  rw [hB, hC, hA]
  unfold R_rat
  have hpow : D ^ r * (D ^ r * D ^ (a - 2 * r)) = D ^ a := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  rw [div_mul_div_comm, div_mul_div_comm, hpow]
  ring

lemma c_BR_int {a r n : ℕ} (ha : 1 ≤ a) :
    ∀ j ∈ Finset.Icc 1 a, ∀ k ≤ n,
      ∃ z : ℤ, (commonDenom n : ℚ) ^ (a - j) * c_BR a r n j k = z :=
  iterPF_int (v_BR r n) a ha fun i _ k _ => v_BR_int r n i k

lemma c_BR_bound {a r n : ℕ} (ha : 2 * r + 2 ≤ a) :
    ∀ j ∈ Finset.Icc 1 a, ∀ k ≤ n,
      |c_BR a r n j k| ≤
        (2 * (a : ℚ) * ((n : ℚ) + 1)) ^ a * (2 : ℚ) ^ ((a + 2 * r ^ 2 + 2 * r) * n) := by
  let V : ℕ → ℚ := fun i => if i < 2 * r then (2 : ℚ) ^ ((r + 2) * n) else (2 : ℚ) ^ n
  have hV0 : ∀ i < a, 0 ≤ V i := by intro i _; dsimp [V]; split_ifs <;> positivity
  have hv : ∀ i < a, ∀ k ≤ n, |v_BR r n i k| ≤ V i := fun i _ k hk => v_BR_bound r n i k hk
  have h := iterPF_bound (v_BR r n) V a (by omega) hV0 hv
  have hprod : ∏ i ∈ Finset.range a, V i = (2 : ℚ) ^ ((a + 2 * r ^ 2 + 2 * r) * n) := by
    have hsplit : Finset.range a = Finset.range (2 * r) ∪ Finset.Ico (2 * r) a := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range (2 * r)) (Finset.Ico (2 * r) a) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
    rw [hsplit, Finset.prod_union hd]
    have h1 : ∏ i ∈ Finset.range (2 * r), V i = ((2 : ℚ) ^ ((r + 2) * n)) ^ (2 * r) := by
      trans (∏ _i ∈ Finset.range (2 * r), (2 : ℚ) ^ ((r + 2) * n))
      · refine Finset.prod_congr rfl fun i hi => by simp [V, Finset.mem_range.mp hi]
      · rw [Finset.prod_const, Finset.card_range]
    have h2 : ∏ i ∈ Finset.Ico (2 * r) a, V i = ((2 : ℚ) ^ n) ^ (a - 2 * r) := by
      trans (∏ _i ∈ Finset.Ico (2 * r) a, (2 : ℚ) ^ n)
      · refine Finset.prod_congr rfl fun i hi => by
          have := (Finset.mem_Ico.mp hi).1
          simp [V, show ¬ i < 2 * r by omega]
      · rw [Finset.prod_const, Nat.card_Ico]
    rw [h1, h2, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have hsub : (a - 2 * r) * n + 2 * r * n = a * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    calc (r + 2) * n * (2 * r) + n * (a - 2 * r)
        = (2 * r ^ 2 + 2 * r) * n + ((a - 2 * r) * n + 2 * r * n) := by ring
      _ = (2 * r ^ 2 + 2 * r) * n + a * n := by rw [hsub]
      _ = (a + 2 * r ^ 2 + 2 * r) * n := by ring
  intro j hj k hk
  rw [← hprod]
  exact h j hj k hk

noncomputable def clearedPoly (a n : ℕ) (u : ℕ → ℕ → ℚ) : Polynomial ℚ :=
  ∑ j ∈ Finset.Icc 1 a, ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (u j k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (a - j) *
      ∏ m ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (m : ℚ)) ^ a

lemma clearedPoly_eval (a n : ℕ) (u : ℕ → ℕ → ℚ) {t : ℚ}
    (ht : ∀ m ∈ Finset.range (n + 1), t + (m : ℚ) ≠ 0) :
    (clearedPoly a n u).eval t =
      (∏ m ∈ Finset.range (n + 1), (t + (m : ℚ)) ^ a) * evalPF a n u t := by
  unfold clearedPoly evalPF
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_prod]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hsplit : ∏ m ∈ Finset.range (n + 1), (t + (m : ℚ)) ^ a =
      (t + (k : ℚ)) ^ a * ∏ m ∈ (Finset.range (n + 1)).erase k, (t + (m : ℚ)) ^ a :=
    (Finset.mul_prod_erase (Finset.range (n + 1)) (fun m => (t + (m : ℚ)) ^ a) hk).symm
  have hja : a - j + j = a := Nat.sub_add_cancel (Finset.mem_Icc.mp hj).2
  have htk : (t + (k : ℚ)) ^ j ≠ 0 := pow_ne_zero j (ht k hk)
  have hpow : (t + (k : ℚ)) ^ a = (t + (k : ℚ)) ^ (a - j) * (t + (k : ℚ)) ^ j := by
    rw [← pow_add, hja]
  rw [hsplit, hpow]
  field_simp [htk]

lemma evalPF_unique {a n : ℕ} (u : ℕ → ℕ → ℚ)
    (hzero : ∀ t : ℚ, 0 < t → evalPF a n u t = 0) :
    ∀ j ∈ Finset.Icc 1 a, ∀ k ≤ n, u j k = 0 := by
  have hH : clearedPoly a n u = 0 := by
    let s : Finset ℚ :=
      (Finset.range ((clearedPoly a n u).natDegree + 1)).image (fun m : ℕ => ((m + 1 : ℕ) : ℚ))
    have hcard : s.card = (clearedPoly a n u).natDegree + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro x y hxy
        have h1 : (x : ℚ) + 1 = (y : ℚ) + 1 := by simpa using hxy
        exact_mod_cast add_right_cancel h1
    apply poly_eq_zero_of_eval_zero_on_finset (clearedPoly a n u) s (by omega)
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    have hpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    have ht : ∀ l ∈ Finset.range (n + 1), ((m + 1 : ℕ) : ℚ) + (l : ℚ) ≠ 0 := by
      intro l _; positivity
    rw [clearedPoly_eval a n u ht, hzero _ hpos, mul_zero]
  intro j hj k hk
  have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hstrong : ∀ d : ℕ, d < a → u (a - d) k = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      -- Factor (X + C k)^d out of clearedPoly a n u = 0
      let lin : Polynomial ℚ := Polynomial.X + Polynomial.C (k : ℚ)
      let Q : Polynomial ℚ :=
        (∑ j ∈ Finset.Icc 1 (a - d),
          Polynomial.C (u j k) * lin ^ (a - j - d) *
            ∏ m ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (m : ℚ)) ^ a) +
        (∑ j ∈ Finset.Icc 1 a, ∑ l ∈ (Finset.range (n + 1)).erase k,
          Polynomial.C (u j l) * (Polynomial.X + Polynomial.C (l : ℚ)) ^ (a - j) *
            lin ^ (a - d) *
            ∏ m ∈ ((Finset.range (n + 1)).erase l).erase k,
              (Polynomial.X + Polynomial.C (m : ℚ)) ^ a)
      have hfactor : clearedPoly a n u = lin ^ d * Q := by
        unfold clearedPoly
        have hsplit_k : ∀ j ∈ Finset.Icc 1 a,
            ∑ l ∈ Finset.range (n + 1),
              Polynomial.C (u j l) * (Polynomial.X + Polynomial.C (l : ℚ)) ^ (a - j) *
                ∏ m ∈ (Finset.range (n + 1)).erase l, (Polynomial.X + Polynomial.C (m : ℚ)) ^ a =
            (Polynomial.C (u j k) * lin ^ (a - j) *
              ∏ m ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (m : ℚ)) ^ a) +
            ∑ l ∈ (Finset.range (n + 1)).erase k,
              Polynomial.C (u j l) * (Polynomial.X + Polynomial.C (l : ℚ)) ^ (a - j) *
                ∏ m ∈ (Finset.range (n + 1)).erase l, (Polynomial.X + Polynomial.C (m : ℚ)) ^ a :=
          fun j _ => (Finset.add_sum_erase _ _ hk_mem).symm
        rw [Finset.sum_congr rfl hsplit_k, Finset.sum_add_distrib]
        dsimp only [Q]
        rw [mul_add]
        congr 1
        · rw [Finset.mul_sum]
          have hsub : Finset.Icc 1 (a - d) ⊆ Finset.Icc 1 a := by
            intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun j hj' => ?_
            have hle : d ≤ a - j := by simp only [Finset.mem_Icc] at hj'; omega
            have hadd : d + (a - j - d) = a - j := Nat.add_sub_of_le hle
            calc Polynomial.C (u j k) * lin ^ (a - j) *
                  ∏ m ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (m : ℚ)) ^ a
                = Polynomial.C (u j k) * (lin ^ d * lin ^ (a - j - d)) *
                  ∏ m ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (m : ℚ)) ^ a := by
                  rw [← pow_add, hadd]
              _ = lin ^ d * (Polynomial.C (u j k) * lin ^ (a - j - d) *
                  ∏ m ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (m : ℚ)) ^ a) := by
                  ring
          · intro j hj' hjnot
            simp only [Finset.mem_Icc] at hj' hjnot
            have hgt : a - d < j := by omega
            have hda : a - j < d := by omega
            have hzero_u : u j k = 0 := by
              have h1 := ih (a - j) hda (by omega)
              have h2 : a - (a - j) = j := by omega
              rwa [h2] at h1
            simp [hzero_u]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hkl : k ∈ (Finset.range (n + 1)).erase l :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1.symm, hk_mem⟩
          rw [← Finset.mul_prod_erase _ _ hkl]
          have hadd : d + (a - d) = a := Nat.add_sub_of_le (le_of_lt hd)
          have hlin : (Polynomial.X + Polynomial.C (k : ℚ)) ^ a = lin ^ d * lin ^ (a - d) := by
            rw [← pow_add, hadd]
          rw [hlin]; ring
      have hQzero : Q = 0 := by
        have hmul0 : lin ^ d * Q = 0 := by rw [← hfactor, hH]
        have hlin_ne : lin ^ d ≠ 0 := by
          apply pow_ne_zero
          intro h0
          have h1 := congr_arg (Polynomial.eval (1 - (k : ℚ))) h0
          simp [lin] at h1
        exact (mul_eq_zero.mp hmul0).resolve_left hlin_ne
      have heval : Q.eval (-(k : ℚ)) = 0 := by rw [hQzero, Polynomial.eval_zero]
      have hlin_eval : lin.eval (-(k : ℚ)) = 0 := by simp [lin]
      have hQeval : Q.eval (-(k : ℚ)) =
          u (a - d) k * ∏ m ∈ (Finset.range (n + 1)).erase k, ((m : ℚ) - (k : ℚ)) ^ a := by
        dsimp only [Q]
        simp only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_prod, hlin_eval,
          zero_pow (by omega : a - d ≠ 0), mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single (a - d)]
        · have hsub0 : a - (a - d) - d = 0 := by omega
          rw [hsub0, pow_zero, mul_one]
          congr 1
          refine Finset.prod_congr rfl fun m _ => ?_
          simp only [Polynomial.eval_X]
          congr 1; ring
        · intro j hj' hjne
          have hpos : a - j - d ≠ 0 := by simp only [Finset.mem_Icc] at hj'; omega
          rw [zero_pow hpos]; ring
        · intro hnot; exfalso; apply hnot; simp only [Finset.mem_Icc]; omega
      rw [hQeval] at heval
      have hprod_ne : ∏ m ∈ (Finset.range (n + 1)).erase k, ((m : ℚ) - (k : ℚ)) ^ a ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro m hm
        exact pow_ne_zero a (sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp hm).1))
      exact (mul_eq_zero.mp heval).resolve_right hprod_ne
  have hj' := Finset.mem_Icc.mp hj
  have h1 := hstrong (a - j) (by omega)
  have h2 : a - (a - j) = j := by omega
  rwa [h2] at h1

lemma R_rat_symm {a r n : ℕ} (ha : Odd a) (hn : Even n) {t : ℚ} :
    R_rat a r n (-t - (n : ℚ)) = -R_rat a r n t := by
  unfold R_rat
  have h1 : ∏ j ∈ Finset.Icc 1 (r * n), (-t - (n : ℚ) - (j : ℚ)) =
      (-1 : ℚ) ^ (r * n) * ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℚ) + (j : ℚ)) := by
    have heq : ∏ j ∈ Finset.Icc 1 (r * n), (-t - (n : ℚ) - (j : ℚ)) =
        ∏ j ∈ Finset.Icc 1 (r * n), (-1 : ℚ) * (t + (n : ℚ) + (j : ℚ)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  have h2 : ∏ j ∈ Finset.Icc 1 (r * n), (-t - (n : ℚ) + (n : ℚ) + (j : ℚ)) =
      (-1 : ℚ) ^ (r * n) * ∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℚ)) := by
    have heq : ∏ j ∈ Finset.Icc 1 (r * n), (-t - (n : ℚ) + (n : ℚ) + (j : ℚ)) =
        ∏ j ∈ Finset.Icc 1 (r * n), (-1 : ℚ) * (t - (j : ℚ)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  have hden : (∏ m ∈ Finset.range (n + 1), (-t - (n : ℚ) + (m : ℚ))) ^ a =
      -(∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))) ^ a := by
    have hbij : ∏ m ∈ Finset.range (n + 1), (-t - (n : ℚ) + (m : ℚ)) =
        ∏ m ∈ Finset.range (n + 1), (-1 : ℚ) * (t + (m : ℚ)) := by
      refine Finset.prod_bij (fun m _ => n - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
      · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_range] at hm1 hm2; omega
      · intro m hm; simp only [Finset.mem_range] at hm
        exact ⟨n - m, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro m hm
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Nat.cast_sub hmn]; ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow, ← pow_mul]
    have hodd : Odd ((n + 1) * a) := Odd.mul (Even.add_one hn) ha
    rw [hodd.neg_one_pow]; ring
  have hsign : (-1 : ℚ) ^ (r * n) * (-1 : ℚ) ^ (r * n) = 1 := by rw [← mul_pow]; norm_num
  rw [h1, h2, hden]
  calc (n.factorial : ℚ) ^ (a - 2 * r) *
        ((-1 : ℚ) ^ (r * n) * ∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℚ) + (j : ℚ))) *
        ((-1 : ℚ) ^ (r * n) * ∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℚ))) /
        -(∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))) ^ a
      = (((-1 : ℚ) ^ (r * n) * (-1 : ℚ) ^ (r * n)) *
        ((n.factorial : ℚ) ^ (a - 2 * r) *
          (∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℚ))) *
          (∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℚ) + (j : ℚ))))) /
        -(∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))) ^ a := by ring
    _ = -((n.factorial : ℚ) ^ (a - 2 * r) *
          (∏ j ∈ Finset.Icc 1 (r * n), (t - (j : ℚ))) *
          (∏ j ∈ Finset.Icc 1 (r * n), (t + (n : ℚ) + (j : ℚ))) /
        (∏ m ∈ Finset.range (n + 1), (t + (m : ℚ))) ^ a) := by rw [hsign, one_mul, div_neg]

lemma c_BR_even_sum_zero {a r n : ℕ} (ha : 2 * r + 2 ≤ a) (ha_odd : Odd a) (hn : Even n)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 a) (hj_even : Even j) :
    ∑ k ∈ Finset.range (n + 1), c_BR a r n j k = 0 := by
  let u : ℕ → ℕ → ℚ := fun j k => (-1 : ℚ) ^ j * c_BR a r n j (n - k) + c_BR a r n j k
  have hu_zero : ∀ t : ℚ, 0 < t → evalPF a n u t = 0 := by
    intro t ht
    have ht1 : ∀ m ∈ Finset.range (n + 1), t + (m : ℚ) ≠ 0 := fun m _ => by positivity
    have ht2 : ∀ m ∈ Finset.range (n + 1), -t - (n : ℚ) + (m : ℚ) ≠ 0 := by
      intro m hm
      have hmn : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      linarith
    have hsplit : evalPF a n u t =
        evalPF a n (c_BR a r n) (-t - (n : ℚ)) + evalPF a n (c_BR a r n) t := by
      unfold evalPF
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hbij : ∑ k ∈ Finset.range (n + 1),
            c_BR a r n j' k / (-t - (n : ℚ) + (k : ℚ)) ^ j' =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ j' * c_BR a r n j' (n - k) / (t + (k : ℚ)) ^ j' := by
        refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨n - k, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro k hk
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hnn : n - (n - k) = k := by omega
          rw [hnn]
          have hsub : -t - (n : ℚ) + (k : ℚ) = (-1 : ℚ) * (t + ((n - k : ℕ) : ℚ)) := by
            rw [Nat.cast_sub hkn]; ring
          have hsign : ((-1 : ℚ) ^ j') ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hsub, mul_pow]
          have hne : (-1 : ℚ) ^ j' ≠ 0 := pow_ne_zero j' (by norm_num)
          have htk : (t + ((n - k : ℕ) : ℚ)) ^ j' ≠ 0 :=
            pow_ne_zero j' (ht1 (n - k) (by simp only [Finset.mem_range]; omega))
          field_simp [hne, htk]
          rw [hsign]; ring
      rw [hbij, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [u]; rw [add_div]
    rw [hsplit, evalPF_c_BR ha ht2, evalPF_c_BR ha ht1, R_rat_symm ha_odd hn, neg_add_cancel]
  have hpoint : ∀ k ≤ n, c_BR a r n j (n - k) + c_BR a r n j k = 0 := by
    intro k hk
    have h := evalPF_unique u hu_zero j hj k hk
    dsimp [u] at h
    rwa [hj_even.neg_one_pow, one_mul] at h
  have hrev : ∑ k ∈ Finset.range (n + 1), c_BR a r n j (n - k) =
      ∑ k ∈ Finset.range (n + 1), c_BR a r n j k := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨n - k, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro _ _; rfl
  have hsum2 : (∑ k ∈ Finset.range (n + 1), c_BR a r n j k) +
      (∑ k ∈ Finset.range (n + 1), c_BR a r n j k) = 0 := by
    calc (∑ k ∈ Finset.range (n + 1), c_BR a r n j k) +
          (∑ k ∈ Finset.range (n + 1), c_BR a r n j k)
        = (∑ k ∈ Finset.range (n + 1), c_BR a r n j (n - k)) +
          (∑ k ∈ Finset.range (n + 1), c_BR a r n j k) := by rw [hrev]
      _ = ∑ k ∈ Finset.range (n + 1), (c_BR a r n j (n - k) + c_BR a r n j k) :=
          (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun k hk => hpoint k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  linarith

lemma c_BR_one_sum_zero {a r n : ℕ} (ha : 2 * r + 2 ≤ a) :
    ∑ k ∈ Finset.range (n + 1), c_BR a r n 1 k = 0 := by
  let Pnum : Polynomial ℚ :=
    Polynomial.C ((n.factorial : ℚ) ^ (a - 2 * r)) *
      (∏ j ∈ Finset.Icc 1 (r * n), (Polynomial.X - Polynomial.C (j : ℚ))) *
      (∏ j ∈ Finset.Icc 1 (r * n), (Polynomial.X + Polynomial.C ((n : ℚ) + (j : ℚ))))
  have hpoly_eq : clearedPoly a n (c_BR a r n) = Pnum := by
    let Q := clearedPoly a n (c_BR a r n) - Pnum
    suffices hQ : Q = 0 from sub_eq_zero.mp hQ
    let s : Finset ℚ := (Finset.range (Q.natDegree + 1)).image (fun m : ℕ => ((m + 1 : ℕ) : ℚ))
    have hcard : s.card = Q.natDegree + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro x y hxy
        have h1 : (x : ℚ) + 1 = (y : ℚ) + 1 := by simpa using hxy
        exact_mod_cast add_right_cancel h1
    apply poly_eq_zero_of_eval_zero_on_finset Q s (by omega)
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    have ht : ∀ l ∈ Finset.range (n + 1), ((m + 1 : ℕ) : ℚ) + (l : ℚ) ≠ 0 := by
      intro l _; positivity
    simp only [Q, Polynomial.eval_sub, sub_eq_zero]
    rw [clearedPoly_eval a n (c_BR a r n) ht, evalPF_c_BR ha ht]
    unfold R_rat
    rw [Finset.prod_pow]
    have hne : (∏ l ∈ Finset.range (n + 1), (((m + 1 : ℕ) : ℚ) + (l : ℚ))) ^ a ≠ 0 :=
      pow_ne_zero a (Finset.prod_ne_zero_iff.mpr fun l hl => ht l hl)
    rw [mul_div_cancel₀ _ hne]
    simp only [Pnum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by ring
  set D := a * (n + 1) - 1
  have hD_gt : 2 * r * n < D := by
    have h1 : 2 * r * n + 2 * n ≤ a * n := by
      have : (2 * r + 2) * n ≤ a * n := Nat.mul_le_mul_right n ha
      linarith
    have h2 : a * (n + 1) = a * n + a := by ring
    omega
  have hPnum_deg : Pnum.natDegree ≤ 2 * r * n := by
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have h1 : (Polynomial.C ((n.factorial : ℚ) ^ (a - 2 * r)) *
        ∏ j ∈ Finset.Icc 1 (r * n), (Polynomial.X - Polynomial.C (j : ℚ))).natDegree ≤ r * n := by
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hsum : ∑ j ∈ Finset.Icc 1 (r * n), (Polynomial.X - Polynomial.C (j : ℚ)).natDegree ≤
          ∑ _j ∈ Finset.Icc 1 (r * n), 1 :=
        Finset.sum_le_sum fun _ _ => Polynomial.natDegree_X_sub_C_le _
      exact le_trans hsum (by simp)
    have h2 : (∏ j ∈ Finset.Icc 1 (r * n),
        (Polynomial.X + Polynomial.C ((n : ℚ) + (j : ℚ)))).natDegree ≤ r * n := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hsum : ∑ j ∈ Finset.Icc 1 (r * n),
          (Polynomial.X + Polynomial.C ((n : ℚ) + (j : ℚ))).natDegree ≤
          ∑ _j ∈ Finset.Icc 1 (r * n), 1 :=
        Finset.sum_le_sum fun _ _ => (Polynomial.natDegree_X_add_C _).le
      exact le_trans hsum (by simp)
    have h3 : r * n + r * n = 2 * r * n := by ring
    omega
  have hcoeff_rhs : Pnum.coeff D = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff_lhs : (clearedPoly a n (c_BR a r n)).coeff D =
      ∑ k ∈ Finset.range (n + 1), c_BR a r n 1 k := by
    unfold clearedPoly
    simp only [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 1]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_assoc, Polynomial.coeff_C_mul]
      set q : Polynomial ℚ := (Polynomial.X + Polynomial.C (k : ℚ)) ^ (a - 1) *
        ∏ m ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (m : ℚ)) ^ a
      have hmonic : q.Monic := by
        apply Polynomial.Monic.mul
        · exact (Polynomial.monic_X_add_C (k : ℚ)).pow (a - 1)
        · exact Polynomial.monic_prod_of_monic _ _ fun m _ =>
            (Polynomial.monic_X_add_C (m : ℚ)).pow a
      have hdegq : q.natDegree = D := by
        have h1 : ((Polynomial.X + Polynomial.C (k : ℚ)) ^ (a - 1)).Monic :=
          (Polynomial.monic_X_add_C _).pow _
        have h2 : (∏ m ∈ (Finset.range (n + 1)).erase k,
            (Polynomial.X + Polynomial.C (m : ℚ)) ^ a).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun m _ => (Polynomial.monic_X_add_C _).pow a
        rw [Polynomial.Monic.natDegree_mul h1 h2,
          Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C _),
          Polynomial.natDegree_X_add_C, mul_one,
          Polynomial.natDegree_prod_of_monic _ _ fun m _ => (Polynomial.monic_X_add_C _).pow a]
        have hsum : ∑ m ∈ (Finset.range (n + 1)).erase k,
            ((Polynomial.X + Polynomial.C (m : ℚ)) ^ a).natDegree = n * a := by
          have : ∀ m ∈ (Finset.range (n + 1)).erase k,
              ((Polynomial.X + Polynomial.C (m : ℚ)) ^ a).natDegree = a := by
            intro m _
            rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C _),
              Polynomial.natDegree_X_add_C, mul_one]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul,
            Finset.card_erase_of_mem hk, Finset.card_range]
          simp
        rw [hsum]
        have : a * (n + 1) = a + n * a := by ring
        omega
      rw [← hdegq, hmonic.coeff_natDegree, mul_one]
    · intro j hj hj1
      refine Finset.sum_eq_zero fun k hk => ?_
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
      have h1 : (Polynomial.C (c_BR a r n j k) *
          (Polynomial.X + Polynomial.C (k : ℚ)) ^ (a - j)).natDegree ≤ a - j := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C _),
          Polynomial.natDegree_X_add_C, mul_one]
      have h2 : (∏ m ∈ (Finset.range (n + 1)).erase k,
          (Polynomial.X + Polynomial.C (m : ℚ)) ^ a).natDegree ≤ n * a := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        have : ∀ m ∈ (Finset.range (n + 1)).erase k,
            ((Polynomial.X + Polynomial.C (m : ℚ)) ^ a).natDegree = a := fun m _ => by
          rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C _),
            Polynomial.natDegree_X_add_C, mul_one]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem hk, Finset.card_range]
        simp
      have hj' := Finset.mem_Icc.mp hj
      have : a * (n + 1) = a + n * a := by ring
      omega
    · intro hnot; exfalso; apply hnot; simp only [Finset.mem_Icc]; omega
  rw [← hcoeff_lhs, hpoly_eq, hcoeff_rhs]

/- Section 3: Series evaluation into real zeta values -/

end BallRivoalProof
