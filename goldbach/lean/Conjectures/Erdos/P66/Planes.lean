import Conjectures.Erdos.P66.Fields
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Union
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/- MathLab, Erdős 66. See Fields for copyright, source and MIT license. -/

/- PrimeDirichlet -/
section
/-! Dirichlet's test with explicit uniform error on any translated interval. -/


noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66.Progression
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem full_period (hχ : χ ≠ 1) (a : ℕ) :
    ∑ n ∈ Ioc a (a+q), χ n = 0 := by
  rw [← χ.sum_eq_zero_of_ne_one hχ]
  refine sum_bij' (fun n _ ↦ (n : ZMod q))
    (fun x _ ↦ (x - (↑(a+1 : ℕ) : ZMod q)).val + (a+1)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
  · intro x _
    have h := (x - (↑(a+1 : ℕ) : ZMod q)).val_lt
    rw [mem_Ioc]
    omega
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    rw [← Nat.cast_sub (show a+1 ≤ n by omega), ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro x _
    rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel]

theorem period_bound (hχ : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b, χ n‖ ≤ q := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b ≤ a+q
    · calc
        _ ≤ ∑ _n ∈ Ioc a b, (1:ℝ) := norm_sum_le_of_le _ (fun n _ ↦ χ.norm_le_one n)
        _ ≤ _ := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          exact_mod_cast (show b-a ≤ q by omega)
    · have h := NeZero.pos q
      rw [← sum_Ioc_consecutive _ (by omega : a ≤ b-q) (by omega : b-q ≤ b)]
      have he : (∑ n ∈ Ioc (b-q) b, χ n) = 0 := by
        simpa only [Nat.sub_add_cancel (by omega : q ≤ b)] using full_period hχ (b-q)
      rw [he, add_zero]
      exact ih (b-q) (by omega)

/-- A real decreasing weight against a character whose period sums to zero. -/
theorem dirichlet_bound (hχ : χ ≠ 1) {a b : ℕ} (hab : a ≤ b) {f : ℕ → ℝ}
    (hf : ∀ n > a, 0 ≤ f n) (hm : ∀ n > a, f (n+1) ≤ f n) :
    ‖∑ n ∈ Ioc a b, χ n * (f n : ℂ)‖ ≤ (q:ℝ) * f (a+1) := by
  have hp : ‖(∑ n ∈ Ioc a b, χ n * (f n : ℂ)) -
      (∑ n ∈ Ioc a b, χ n) * (f (b+1) : ℂ)‖ ≤
      (q:ℝ) * (f (a+1) - f (b+1)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hterm : ‖(∑ n ∈ Ioc a (b+1), χ n) * ((f (b+1) : ℂ) - (f (b+1+1) : ℂ))‖ ≤
          (q:ℝ) * (f (b+1) - f (b+1+1)) := by
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hm _ (by omega)))]
        exact mul_le_mul_of_nonneg_right (period_bound hχ _ _) (sub_nonneg.mpr (hm _ (by omega)))
      apply le_trans _ ((norm_add_le _ _).trans (add_le_add ih hterm) |>.trans (le_of_eq ?_))
      · exact le_of_eq (congrArg norm (by rw [sum_Ioc_succ_top hab, sum_Ioc_succ_top hab]; ring))
      · ring
  have he : ‖(∑ n ∈ Ioc a b, χ n) * (f (b+1) : ℂ)‖ ≤ (q:ℝ) * f (b+1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf _ (by omega))]
    exact mul_le_mul_of_nonneg_right (period_bound hχ _ _) (hf _ (by omega))
  exact le_trans (norm_le_norm_sub_add _ _) ((add_le_add hp he).trans (le_of_eq (by ring)))

end Erdos66.Progression
end
end

/- PrimeLValue -/
section
/-! Partial summation at real part one, using continuity from the right. -/


noncomputable section
open Finset Filter Real DirichletCharacter
open scoped Topology Classical
namespace Erdos66.Progression
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem weighted_log_bound (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, χ n * (log n : ℂ) / n‖ ≤ 2 * (q:ℝ) := by
  let f := fun n : ℕ ↦ (1 + log n) / (n:ℝ)
  have hm : ∀ n > 0, f (n+1) ≤ f n := by
    intro n hn
    have hp : 0 < (n : ℝ) := by positivity
    have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have h := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h
    simp only [f, Nat.cast_add, Nat.cast_one]
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith [log_nonneg h1]
  have h₁ := dirichlet_bound (f := f) hχ (Nat.zero_le N)
    (fun n hn ↦ div_nonneg (add_nonneg zero_le_one
      (log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ)))) (Nat.cast_nonneg _)) hm
  have h₂ := dirichlet_bound hχ (Nat.zero_le N) (f := fun n ↦ (n:ℝ)⁻¹)
    (fun n _ ↦ by positivity) (fun n hn ↦ by
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ n))
  refine le_trans ?_ ((norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_)))
  · refine le_of_eq (congrArg norm ?_)
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [f, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_mul_inv]
    ring
  · simp [f, two_mul]

def partialL (χ : DirichletCharacter ℂ q) (a : ℕ) (σ : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 a, χ n * (((n:ℝ)^σ)⁻¹ : ℝ)

omit [NeZero q] in
theorem partialL_continuous (χ : DirichletCharacter ℂ q) (a : ℕ) :
    Continuous (partialL χ a) := by
  unfold partialL
  refine continuous_finsetSum _ fun n hn ↦ ?_
  have h := (mem_Ioc.mp hn).1
  apply continuous_const.mul
  apply Complex.continuous_ofReal.comp
  exact ((continuous_const (y := (n:ℝ))).rpow continuous_id
    (fun _ ↦ Or.inl (by positivity))).inv₀ (fun _ ↦ by positivity)

theorem partialL_tendsto (χ : DirichletCharacter ℂ q) {σ : ℝ} (hs : 1 < σ) :
    Tendsto (fun a ↦ partialL χ a σ) atTop (𝓝 (LFunction χ σ)) := by
  have h : 1 < (σ : ℂ).re := by simpa
  rw [LFunction_eq_LSeries χ h]
  have hsum := (χ.LSeriesSummable_of_one_lt_re h).LSeriesHasSum
  have ht := (show HasSum _ _ from hsum).tendsto_sum_nat
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr fun a ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons,
    LSeries.term_zero, zero_add]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [LSeries.term_of_ne_zero (mem_Ioc.mp hn).1.ne', Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, div_eq_mul_inv]

theorem partialL_tail (hχ : χ ≠ 1) (a : ℕ) {σ : ℝ} (hs : 1 < σ) :
    ‖LFunction χ σ - partialL χ a σ‖ ≤ (q:ℝ) / (↑a + 1) := by
  apply le_of_tendsto ((partialL_tendsto χ hs).sub_const (partialL χ a σ)).norm
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [partialL, partialL, ← sum_Ioc_consecutive _ (Nat.zero_le a) hb, add_sub_cancel_left]
  have hm : ∀ n > a, (((n+1:ℕ):ℝ)^σ)⁻¹ ≤ ((n:ℝ)^σ)⁻¹ := by
    intro n hn
    have hn' : 0 < n := by omega
    exact inv_anti₀ (by positivity) (rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_succ n) (zero_le_one.trans hs.le))
  apply (dirichlet_bound hχ hb (f := fun n ↦ ((n:ℝ)^σ)⁻¹) (fun n _ ↦ by positivity) hm).trans
  rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply inv_anti₀ (by positivity)
  simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ (a:ℝ)+1 by simp) hs.le

theorem L_one_tail (hχ : χ ≠ 1) (a : ℕ) :
    ‖LFunction χ 1 - ∑ n ∈ Ioc 0 a, χ n / (n:ℂ)‖ ≤ (q:ℝ) / (↑a + 1) := by
  have h : Continuous (fun σ : ℝ ↦ ‖LFunction χ σ - partialL χ a σ‖) :=
    (((differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal).sub
      (partialL_continuous χ a)).norm
  have he := le_of_tendsto (h.continuousAt (x := (1:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ))))
    (eventually_mem_nhdsWithin.mono fun _ hu ↦ partialL_tail hχ a (Set.mem_Ioi.mp hu))
  simpa only [partialL, rpow_one, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_one, div_eq_mul_inv] using he

end Erdos66.Progression
end
end

/- PrimeTwist -/
section
/-! The nonprincipal logarithmic sums are uniformly bounded. -/


noncomputable section
open Finset Filter Real DirichletCharacter
open ArithmeticFunction hiding log id
open scoped Topology Classical
namespace Erdos66.Progression
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem hyperbola_sum {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    ∑ d ∈ Ioc 0 N, ∑ k ∈ Ioc 0 (N / d), f d k =
      ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, f d (n/d) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.1*p.2,p.1⟩) (fun p _ ↦ ⟨p.2,p.1/p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
    obtain ⟨hd,_⟩ := mem_Ioc.mp h₁
    obtain ⟨hk,hk'⟩ := mem_Ioc.mp h₂
    have h := Nat.mul_pos hd hk
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨h,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hk'⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,h.ne'⟩⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
    obtain ⟨hn,hn'⟩ := mem_Ioc.mp h₁
    have hd := Nat.pos_of_mem_divisors h₂
    have hdn := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h₂)
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd,hdn.trans hn'⟩,mem_Ioc.mpr
      ⟨Nat.div_pos hdn hd, Nat.div_le_div_right hn'⟩⟩
  · intro p hp
    have hd := (mem_Ioc.mp (mem_sigma.mp hp).1).1
    simp only [Nat.mul_div_cancel_left _ hd]
  · intro p hp
    have hd := Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2
    simp only [Nat.mul_div_cancel' hd]
  · intro p hp
    have hd := (mem_Ioc.mp (mem_sigma.mp hp).1).1
    simp only [Nat.mul_div_cancel_left _ hd]

def twist (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  χ n * (vonMangoldt n : ℂ) / (n:ℂ)

omit [NeZero q] in
theorem twist_log_identity (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, twist χ d * (∑ k ∈ Ioc 0 (N/d), χ k / (k:ℂ)) =
      ∑ n ∈ Ioc 0 N, χ n * (log n : ℂ) / (n:ℂ) := by
  simp_rw [mul_sum]
  rw [hyperbola_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← vonMangoldt_sum, Complex.ofReal_sum, mul_sum, sum_div]
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hd
  rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hd)]
  simp only [twist, Nat.cast_mul, map_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem twist_error_term (hχ : χ ≠ 1) {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    ‖twist χ d * (LFunction χ 1 - ∑ k ∈ Ioc 0 (N/d), χ k / (k:ℂ))‖ ≤
      (q:ℝ) / N * vonMangoldt d := by
  have he : ‖twist χ d‖ ≤ vonMangoldt d / (d:ℝ) := by
    rw [twist, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
       abs_of_nonneg vonMangoldt_nonneg]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)) (by positivity)
  rw [norm_mul]
  refine le_trans (mul_le_mul he (L_one_tail hχ (N/d)) (norm_nonneg _)
    (div_nonneg vonMangoldt_nonneg (by positivity))) ?_
  have h₁ : (N:ℝ) < d * (((N/d : ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ N hd
  calc
    _ = (q:ℝ) / (d * (((N/d : ℕ):ℝ)+1)) * vonMangoldt d := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (by positivity) h₁.le) vonMangoldt_nonneg

theorem twist_error (hχ : χ ≠ 1) {N : ℕ} (hN : 0 < N) :
    ‖(∑ d ∈ Ioc 0 N, twist χ d) * LFunction χ 1 -
      ∑ n ∈ Ioc 0 N, χ n * (log n : ℂ) / (n:ℂ)‖ ≤ (q:ℝ) * (log 4+4) := by
  rw [← twist_log_identity, sum_mul, ← sum_sub_distrib]
  have h := Chebyshev.psi_le_const_mul_self (x := (N:ℝ)) (Nat.cast_nonneg _)
  rw [Chebyshev.psi, Nat.floor_natCast] at h
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, (q:ℝ) / N * vonMangoldt d := by
      apply norm_sum_le_of_le
      intro d hd
      rw [← mul_sub]
      exact twist_error_term hχ (mem_Ioc.mp hd).1 hN
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ (q:ℝ)/N * ((log 4+4)*N) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

def twistBound (χ : DirichletCharacter ℂ q) :=
  ((q:ℝ) * (log 4+4) + 2*q) / ‖LFunction χ 1‖

theorem twist_bound (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ d ∈ Ioc 0 N, twist χ d‖ ≤ twistBound χ := by
  rw [twistBound, le_div_iff₀ (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hχ)), ← norm_mul]
  by_cases hN : 0 < N
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add (twist_error hχ hN)
      (weighted_log_bound hχ N))
  · have h := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    rw [show N = 0 by omega, Ioc_self, sum_empty, zero_mul, norm_zero]
    positivity

end Erdos66.Progression
end
end

/- PrimePrincipal -/
section
/-! The principal character supplies arbitrarily large mass on a fixed number
of successive geometric intervals, uniformly in the initial endpoint. -/


noncomputable section
open Finset Filter Real Chebyshev
open ArithmeticFunction hiding log id
open scoped Topology Classical
namespace Erdos66.Progression

theorem theta_lower : ∀ᶠ n : ℕ in atTop, log 2 / 2 * n ≤ θ n := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  have hl : 0 < log 2 := log_pos one_lt_two
  have hl' := isLittleO_log_id_atTop.bound (by positivity : (0:ℝ) < log 2 / 8)
  have hx : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), hx.eventually hl',
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C / (log 2 / 4)))] with n hn hlog hs
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)] at hlog
  have h₁ := (le_abs_self _).trans hlog
  have h₂ : C ≤ √(n:ℝ) * (log 2 / 4) :=
    (div_le_iff₀ (by positivity : 0 < log 2 / 4)).mp hs
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg (n:ℝ))
  rw [mul_right_comm _ (log 2 / 4), mul_self_sqrt (Nat.cast_nonneg _)] at h₃
  linarith [psi_ge n, hC n, mul_le_mul_of_nonneg_left hn' hl.le]

def principal (q n : ℕ) : ℝ :=
  if IsUnit (n : ZMod q) then vonMangoldt n / n else 0

theorem principal_nonneg (q n : ℕ) : 0 ≤ principal q n := by
  unfold principal
  split_ifs
  · exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  · exact le_rfl

theorem theta_difference {N M : ℕ} (hle : N ≤ M) :
    θ M - θ N = ∑ p ∈ Ioc N M with p.Prime, log p := by
  simp only [theta, Nat.floor_natCast, sum_filter]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le N) hle, add_sub_cancel_left]

theorem theta_le_principal {q N M : ℕ} (hq : 0 < q) (hN : q ≤ N) (hle : N ≤ M) :
    θ M - θ N ≤ M * ∑ n ∈ Ioc N M, principal q n := by
  rw [theta_difference hle, sum_filter, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp hp
  by_cases hpr : p.Prime
  · have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr
      (hpr.coprime_iff_not_dvd.mpr (fun h ↦
        (Nat.not_le_of_gt (hN.trans_lt hp₁)) (Nat.le_of_dvd hq h)))
    have hpp : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    simp only [hpr, principal, hu, ↓reduceIte, vonMangoldt_apply_prime]
    rw [← mul_div_assoc, le_div_iff₀ hpp, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂)
      (log_nonneg (by exact_mod_cast hpr.pos))
  · simp only [hpr, ↓reduceIte]
    exact mul_nonneg (Nat.cast_nonneg _) (principal_nonneg _ _)

theorem geometric_lower (q : ℕ) (hq : 0 < q) :
    ∃ K : ℕ, 1 < K ∧ ∀ᶠ N : ℕ in atTop,
      log 2 / 4 ≤ ∑ n ∈ Ioc N (K*N), principal q n := by
  have hl : 0 < log 2 / 4 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((log 4 + 4) / (log 2 / 4))
  let K := k+2
  have hK : 1 < K := by omega
  have hk' : log 4 + 4 ≤ (K:ℝ) * (log 2 / 4) := by
    rw [← div_le_iff₀ hl]
    exact hk.le.trans (by exact_mod_cast (show k ≤ K by omega))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp theta_lower
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop n₀] with N hN hN'
  have hle := Nat.le_mul_of_pos_left N (show 0 < K by omega)
  have hp : 0 < (↑(K*N : ℕ) : ℝ) := by exact_mod_cast (show 0 < K*N by omega)
  rw [← mul_le_mul_iff_right₀ hp]
  refine le_trans ?_ (theta_le_principal hq hN hle)
  have hupper := (theta_le_psi N).trans (psi_le_const_mul_self (Nat.cast_nonneg N))
  have hlower := hn₀ (K*N) (hN'.trans hle)
  rw [Nat.cast_mul] at hlower ⊢
  linarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) N)]

theorem principal_growth {q : ℕ} (hq : 0 < q) (Z : ℝ) :
    ∃ C : ℕ, 1 < C ∧ ∀ᶠ N : ℕ in atTop, Z < ∑ n ∈ Ioc N (C*N), principal q n := by
  obtain ⟨K,hK,hh⟩ := geometric_lower q hq
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hh
  have hsteps (k N : ℕ) (hN : N₀ ≤ N) :
      k * (log 2 / 4) ≤ ∑ n ∈ Ioc N (K^k*N), principal q n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := Nat.le_mul_of_pos_left N (pow_pos (show 0 < K by omega) k)
      have h₂ := Nat.le_mul_of_pos_left (K^k*N) (show 0 < K by omega)
      rw [pow_succ', mul_assoc, ← sum_Ioc_consecutive _ h₁ h₂, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hN₀ (K^k*N) (hN.trans h₁))
  obtain ⟨k,hk⟩ := exists_nat_gt (Z / (log 2 / 4))
  refine ⟨K^(k+1), one_lt_pow₀ hK (by omega), ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  refine lt_of_lt_of_le ?_ (hsteps (k+1) N hN)
  rw [← div_lt_iff₀ (by positivity : (0:ℝ) < log 2 / 4)]
  exact hk.trans_le (by exact_mod_cast Nat.le_succ k)

end Erdos66.Progression
end
end

/- PrimeInterval -/
section
/-! Bounded multiplicative gaps for primes in every fixed reduced residue class.
    No uniformity in the modulus is required. -/


noncomputable section
open Finset Filter Real DirichletCharacter
open ArithmeticFunction hiding log id
open ArithmeticFunction.vonMangoldt
open scoped Topology Classical
namespace Erdos66
namespace Progression
variable {q : ℕ} [NeZero q] {a : ZMod q}

theorem principal_term (ha : IsUnit a) (n : ℕ) :
    (1 : DirichletCharacter ℂ q) a⁻¹ * twist 1 (q := q) n = (principal q n : ℂ) := by
  have hi : IsUnit a⁻¹ := IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit _ ha)
  rw [MulChar.one_apply hi, one_mul, twist, principal]
  split_ifs with hu
  · rw [MulChar.one_apply hu, one_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, Complex.ofReal_zero]

theorem orthogonal (ha : IsUnit a) (n : ℕ) :
    (↑(q.totient : ℝ) * ↑(residueClass a n / (n:ℝ)) : ℂ) - (principal q n : ℂ) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * twist χ n := by
  apply sub_eq_iff_eq_add.mpr
  rw [← principal_term ha, sum_erase_add _ _ (mem_univ _), Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, residueClass_apply ha,
    ← mul_div_assoc, mul_inv_cancel_left₀ (by exact_mod_cast
      (Nat.totient_pos.mpr (NeZero.pos q)).ne' : (q.totient:ℂ) ≠ 0), sum_div]
  exact sum_congr rfl fun χ _ ↦ by unfold twist; ring

def characterError (q : ℕ) [NeZero q] : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, 2 * twistBound χ

theorem class_error (ha : IsUnit a) {N M : ℕ} (hne : N ≤ M) :
    |(q.totient:ℝ) * (∑ n ∈ Ioc N M, residueClass a n / n) -
      ∑ n ∈ Ioc N M, principal q n| ≤ characterError q := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, mul_sum, ← sum_sub_distrib, Complex.ofReal_sum]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, orthogonal ha]
  rw [sum_comm]
  apply norm_sum_le_of_le
  intro χ hχ
  have hne' := (mem_erase.mp hχ).1
  rw [← mul_sum, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  have he := sum_Ioc_consecutive (twist χ) (Nat.zero_le N) hne
  rw [show ∑ n ∈ Ioc N M, twist χ n = (∑ n ∈ Ioc 0 M, twist χ n) -
    ∑ n ∈ Ioc 0 N, twist χ n by rw [← he, add_sub_cancel_left], two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (twist_bound hne' M) (twist_bound hne' N))

def powerMass (a : ZMod q) : ℝ :=
  ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / n

omit [NeZero q] in
theorem class_mass_implies_prime {N M : ℕ}
    (h : powerMass a < ∑ n ∈ Ioc N M, residueClass a n / n) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≤ M ∧ (p : ZMod q) = a := by
  by_contra! hno
  apply not_le_of_gt h
  have h0 : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else residueClass a n) / n := by
    intro n
    apply div_nonneg _ (Nat.cast_nonneg _)
    split_ifs
    · exact le_rfl
    · exact residueClass_nonneg _ _
  refine le_trans ?_ ((summable_residueClass_non_primes_div a).sum_le_tsum
    (Ioc N M) (fun n _ ↦ h0 n))
  apply sum_le_sum
  intro n hn
  split_ifs with hpr
  · have he := hno n hpr (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
    simp [residueClass, he]
  · exact le_rfl

end Progression

open Progression in
theorem eventual_prime_AP_interval {q a : ℕ} (hq : 0 < q) (h : a.Coprime q) :
    ∃ C : ℕ, 1 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≤ C * N ∧ p ≡ a [MOD q] := by
  let : NeZero q := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime a q).mpr h
  obtain ⟨C,hC,hh⟩ := principal_growth hq
    ((q.totient:ℝ) * powerMass (a : ZMod q) + characterError q)
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with N hN
  have he := (abs_le.mp (class_error hu (Nat.le_mul_of_pos_left N
    (show 0 < C by omega)))).1
  have hm : powerMass (a : ZMod q) < ∑ n ∈ Ioc N (C*N), residueClass (a : ZMod q) n / n := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) q.totient)
    linarith
  obtain ⟨p,hp,hp₁,hp₂,hp₃⟩ := class_mass_implies_prime hm
  exact ⟨p,hp,hp₁,hp₂,(ZMod.natCast_eq_natCast_iff p a q).mp hp₃⟩

end Erdos66
end
end

/- PrimeScale -/
section
/-! Both uses of the progression lemma, with constants chosen before the scale. -/


noncomputable section
open Filter
open scoped Classical
namespace Erdos66

theorem scaled_power_bracket {D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (L : ℕ) : ∀ᶠ Q : ℕ in atTop, ∃ n ≥ L, D * n^d ≤ Q ∧ Q < D * (n+1)^d := by
  have hm : StrictMono (fun n : ℕ ↦ D * n^d) :=
    fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h hd.ne') hD
  filter_upwards [eventually_ge_atTop (D * L^d)] with Q hQ
  have hh : ∃ n : ℕ, Q < D * (n+1)^d := ⟨Q, (Nat.lt_succ_self Q).trans_le (hm.id_le _)⟩
  let n := Nat.find hh
  have h : Q < D * (n+1)^d := Nat.find_spec hh
  have hL : L < n+1 := hm.lt_iff_lt.mp (hQ.trans_lt h)
  refine ⟨n,by omega,?_,h⟩
  by_cases h0 : n = 0
  · rw [h0, zero_pow hd.ne', mul_zero]
    exact Nat.zero_le _
  · have hh' : ¬ Q < D * (n-1+1)^d := Nat.find_min hh (show n-1 < n by omega)
    rwa [show n-1+1 = n by omega, not_lt] at hh'

theorem ap_auxiliary {q a A d : ℕ} (hq : 0 < q) (ha : a.Coprime q) (hA : 0 < A) (hd : 0 < d) :
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ L ≤ p ∧ A*n < p^d ∧ p^d ≤ K*n := by
  obtain ⟨C,hC,hh⟩ := eventual_prime_AP_interval hq ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  have hC' : 0 < C := by omega
  refine ⟨C^d*A,by positivity,fun L ↦ ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ A*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hA) tendsto_id
  filter_upwards [ht.eventually (scaled_power_bracket (D := 1) one_pos hd (max N L))] with n hn
  obtain ⟨b,hb,hlo,hhi⟩ := hn
  rw [one_mul] at hlo hhi
  obtain ⟨p,hp,hbp,hpc,hmod⟩ := hN b ((le_max_left _ _).trans hb)
  refine ⟨p,hp,hmod,((le_max_right _ _).trans hb).trans hbp.le,?_,?_⟩
  · exact hhi.trans_le (Nat.pow_le_pow_left (by omega) _)
  · rw [mul_assoc]
    have h := Nat.pow_le_pow_left hpc d
    rw [mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ hlo)

theorem ap_inner_period {q a A d : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (hA : 0 < A) (hd : 0 < d) :
    ∃ K : ℕ, 1 < K ∧ ∀ L : ℕ, ∀ᶠ Q : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ L ≤ p ∧ A*p^d ≤ Q ∧ Q < K*(A*p^d) := by
  obtain ⟨C,hC,hh⟩ := eventual_prime_AP_interval hq ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  have hC' : 0 < C := by omega
  refine ⟨C^d,one_lt_pow₀ hC hd.ne',fun L ↦ ?_⟩
  filter_upwards [scaled_power_bracket (D := A*C^d) (by positivity) hd (max N L)] with Q hQ
  obtain ⟨b,hb,hlo,hhi⟩ := hQ
  obtain ⟨p,hp,hbp,hpc,hmod⟩ := hN b ((le_max_left _ _).trans hb)
  refine ⟨p,hp,hmod,((le_max_right _ _).trans hb).trans hbp.le,?_,?_⟩
  · rw [mul_assoc, ← mul_pow] at hlo
    exact (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hpc d)).trans hlo
  · rw [mul_left_comm, ← mul_assoc]
    exact hhi.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end Erdos66
end
end

/- AlgebraProgression -/
section
/-!
Section 2. The family, order, bounds and number of bins are all fixed
before the large prime. Only the auxiliary primes need the prescribed
progression. The final specialization uses the same one at both primes.
-/


namespace Erdos66.Radicals

open Filter

theorem ratio_coloring_split {I : Type} [Fintype I] {a b : I → ℕ} {q u k : ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hq : 0 < q) (hu : u.Coprime q)
    (hk : 0 < k)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ u [MOD q] → ∀ i, SquareMod p (a i * b i)) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, SquareMod p (a i * b i)) → ∃ n : ℕ, ∃ C : ZMod p → Fin n,
        n ^ (k ^ 2) ≤ L * p ∧ RatioBound a b k C := by
  obtain ⟨M, β, c, hβ, hsplit⟩ := family (fun i ↦ a i * b i) (fun i ↦ Nat.mul_pos (ha i) (hb i))
  let w : Coefficients M a b := ⟨β, c, fun i ↦ (hβ i).1, fun i ↦ (hβ i).2⟩
  obtain ⟨H, hH⟩ := w.bounded
  obtain ⟨F, hF⟩ := eventually_atTop.mp (w.regular ha hb)
  obtain ⟨K, _, hK⟩ := ap_auxiliary hq hu (Nat.mul_pos (by decide : 0 < 2) M.radius_pos)
    (pow_pos hk 2)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hK (max F 3))
  refine ⟨M.factor (k ^ 2) H K + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_gt_atTop 2, eventually_gt_atTop ((M.C * max B 2) ^ M.D)]
    with p hp hsize
  intro _ hsplitp
  obtain ⟨N, hN, hps, hpl⟩ := M.width (max B 2) (le_max_right _ _) hsize
  obtain ⟨l, hprime, hlmod, hl, hls, hlK⟩ := hB N ((le_max_left _ _).trans hN)
  let : Fact l.Prime := ⟨hprime⟩
  have hl' : 2 < l := (le_max_right F 3).trans hl
  have hpSplit := hsplit p hp hsplitp
  have hlSplit := hsplit l hl' (hs l hlmod)
  obtain ⟨ev, _⟩ := hpSplit
  obtain ⟨j⟩ := M.ne
  rw [mul_assoc] at hls
  obtain ⟨C, hc⟩ := Model.controlled_coloring (ev j) hp hps hpl
    ((le_max_right _ _).trans hN) hl' hls hlK hlSplit H
  refine ⟨_, C, ?_, w.ratio_bound hH (hF l ((le_max_left _ _).trans hl)) hc⟩
  exact (Model.count_le hps hlK H).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem ratio_coloring {I : Type} [Fintype I] {a b : I → ℕ} {q u k : ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hq : 0 < q) (hu : u.Coprime q)
    (hk : 0 < k)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ u [MOD q] → ∀ i, SquareMod p (a i * b i)) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ u [MOD q] →
      ∃ n : ℕ, ∃ C : ZMod p → Fin n, n ^ (k ^ 2) ≤ L * p ∧ RatioBound a b k C := by
  obtain ⟨L, hL, h⟩ := ratio_coloring_split ha hb hq hu hk hs
  refine ⟨L, hL, ?_⟩
  filter_upwards [h] with p hp
  exact fun hmod ↦ hp (hs p hmod)

end Erdos66.Radicals
end

/- SlopeQR -/
section
/-! The auxiliary modulus for split radicals and the distinguished odd primes. -/


noncomputable section
open scoped Classical
namespace Erdos66.Slope
variable {p : ℕ} [Fact p.Prime]

theorem reciprocal {r : ℕ} [Fact r.Prime] (h8 : p ≡ 1 [MOD 8]) (hr : r ≠ 2) :
    quadraticChar (ZMod p) (r : ZMod p) = quadraticChar (ZMod r) (p : ZMod r) := by
  have h4 : p % 4 = 1 := h8.of_dvd (by decide : 4 ∣ 8)
  simpa only [legendreSym, Int.cast_natCast] using
    (legendreSym.quadratic_reciprocity_one_mod_four h4 hr).symm

theorem character_one (h8 : p ≡ 1 [MOD 8]) {n : ℕ} (hn : 0 < n)
    (he : p ≡ 1 [MOD n]) : quadraticChar (ZMod p) (n : ZMod p) = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · rw [h1, Nat.cast_one, map_one]
    by_cases hp : n.Prime
    · by_cases he' : n = 2
      · subst n
        have h8' : p % 8 = 1 := h8
        have hp2 := (Fact.out : p.Prime).two_le
        have h2 : (2 : ZMod p) ≠ 0 := by
          have h : ¬ p ∣ 2 := fun h ↦ by
            have := Nat.le_of_dvd (by decide : 0 < 2) h
            omega
          simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)
        rw [Nat.cast_ofNat, quadraticChar_one_iff_isSquare h2]
        exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl h8')
      · have : Fact n.Prime := ⟨hp⟩
        rw [reciprocal h8 he', (ZMod.natCast_eq_natCast_iff _ _ _).mpr he, Nat.cast_one, map_one]
    · obtain ⟨a,b,ha,hb,heq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
      subst n
      have ha' := Nat.pos_of_mul_pos_right hn
      have hb' := Nat.pos_of_mul_pos_left hn
      rw [Nat.cast_mul, map_mul, ih a ha (by positivity) (he.of_dvd (dvd_mul_right _ _)),
        ih b hb (by positivity) (he.of_dvd (dvd_mul_left _ _)), mul_one]

theorem split_of_progression (n : ℕ) (h : p ≡ 1 [MOD 8*n]) (hn : 0 < n) :
    IsSquare (n : ZMod p) := by
  have hχ := character_one (h.of_dvd (dvd_mul_right _ _)) hn (h.of_dvd (dvd_mul_left _ _))
  by_cases hz : (n : ZMod p) = 0
  · rw [hz]
    exact IsSquare.zero
  exact (quadraticChar_one_iff_isSquare hz).mp hχ

omit [Fact p.Prime] in
theorem choose_symbol (hp : p.Prime) (hp2 : p ≠ 2) {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
    ∃ a : ℕ, a.Coprime p ∧ ∀ [Fact p.Prime], quadraticChar (ZMod p) (a : ZMod p) = ε := by
  have : Fact p.Prime := ⟨hp⟩
  rcases he with rfl | rfl
  · exact ⟨1,Nat.coprime_one_left _, by intro; rw [Nat.cast_one, map_one]⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' hc
  refine ⟨(a : ZMod p).val, (ZMod.isUnit_iff_coprime _ _).mp ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact a.isUnit
  · intro
    rwa [ZMod.natCast_zmod_val]

end Erdos66.Slope
end
end

/- AlgebraSymmetry -/
section
/-!
Section 2. A single coloring for every list selected from a fixed finite
family of positive rational squares. Only the auxiliary prime is confined
to a progression. The center, offset and all signs may vary after coloring.
-/


namespace Erdos66

open Filter Finset

namespace Radicals

variable {I : Type} {a b : I → ℕ} {p k : ℕ}

theorem ratio_coloring_all [Fintype I] (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, SquareMod p (a i * b i)) → ∃ n : ℕ, ∃ C : ZMod p → Fin n,
        n ^ (k ^ 2) ≤ L * p ∧ RatioBound a b k C := by
  let N := ∏ i, a i * b i
  have hN : 0 < N := prod_pos (fun i _ ↦ Nat.mul_pos (ha i) (hb i))
  apply ratio_coloring_split ha hb (Nat.mul_pos (by decide : 0 < 8) hN)
    (Nat.coprime_one_left _) hk
  intro l _ hl i
  have hd : a i * b i ∣ N := dvd_prod_of_mem _ (mem_univ i)
  have hχ := Slope.character_one (hl.of_dvd (dvd_mul_right 8 N))
    (Nat.mul_pos (ha i) (hb i)) (hl.of_dvd (hd.trans (dvd_mul_left _ _)))
  have hn : ((a i * b i : ℕ) : ZMod l) ≠ 0 := by
    intro hz
    rw [hz, quadraticChar_zero] at hχ
    exact zero_ne_one hχ
  obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hn).mp hχ
  exact ⟨r, fun h ↦ hn (by rw [hr, h, zero_mul]), by rw [sq, ← hr]⟩

theorem cast_fraction {K : Type} [DivisionRing K] {q : ℚ} (hq : 0 < q) :
    (q : K) = (q.num.natAbs : K) / q.den := by
  rw [Rat.cast_def, ← Int.cast_natCast q.num.natAbs, Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]

theorem eventually_units [Fintype I] (ha : ∀ i, 0 < a i) :
    ∀ᶠ p : ℕ in atTop, ∀ i, (a i : ZMod p) ≠ 0 := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_gt_atTop (a i)] with p hp
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt (ha i) hp)

variable [Fact p.Prime]

theorem product_split {m n : ℕ} (hm : (m : ZMod p) ≠ 0) (hn : (n : ZMod p) ≠ 0)
    (hs : IsSquare ((m : ZMod p) / n)) : SquareMod p (m * n) := by
  obtain ⟨r, hr⟩ := hs
  have he : (r * n) ^ 2 = (m : ZMod p) * n := by
    rw [mul_pow, sq r, ← hr]
    field_simp
  refine ⟨r * n, ?_, by rw [Nat.cast_mul, he]⟩
  intro hz
  exact mul_ne_zero hm hn (by rw [← he, hz, zero_pow (by decide : 2 ≠ 0)])

theorem pair_split (hs : ∀ i, SquareMod p (a i * b i)) (i : I × I) :
    SquareMod p ((a i.1 * b i.2) * (b i.1 * a i.2)) := by
  obtain ⟨x, hx, hx'⟩ := hs i.1
  obtain ⟨y, hy, hy'⟩ := hs i.2
  refine ⟨x * y, mul_ne_zero hx hy, ?_⟩
  rw [mul_pow, hx', hy', ← Nat.cast_mul, mul_mul_mul_comm (a i.1) (b i.2), mul_comm (b i.2)]

theorem pair_bound {ι : Type} {C : ZMod p → ι} {J : Type} (hk : 0 < k)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hu : ∀ i, (a i : ZMod p) ≠ 0)
    (hc : RatioBound (fun i : I × I ↦ a i.1 * b i.2) (fun i ↦ b i.1 * a i.2) k C)
    (T : Finset J) (f : J → I) (r : J → ZMod p) (t z : ZMod p) (hz : z ≠ 0)
    (he : ∀ i ∈ T, (b (f i) : ZMod p) * (r i) ^ 2 = a (f i) * z ^ 2)
    (hi : ∀ i ∈ T, ∀ j ∈ T, a (f i) * b (f j) = a (f j) * b (f i) → i = j)
    (hr : ∀ i ∈ T, C (t + r i) = C (t - r i)) : T.card < k := by
  by_cases h : T.Nonempty
  · obtain ⟨j, hj⟩ := h
    have hj0 : r j ≠ 0 := by
      intro h0
      apply mul_ne_zero (hu (f j)) (pow_ne_zero 2 hz)
      rw [← he j hj, h0, zero_pow (by decide : 2 ≠ 0), mul_zero]
    apply hc T (fun i ↦ (f i, f j)) t (r j) r hj0 (hr j hj) hr
    · intro i h
      simp only [Nat.cast_mul]
      calc
        _ = (a (f j) : ZMod p) * (b (f i) * r i ^ 2) := by ring
        _ = (a (f i) : ZMod p) * (a (f j) * z ^ 2) := by rw [he i h]; ring
        _ = _ := by rw [← he j hj]; ring
    · intro i h v hv heq
      apply hi i h v hv
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (hb (f j)) (ha (f j)))
      rw [mul_mul_mul_comm, heq, mul_mul_mul_comm]
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact hk

end Radicals

open Radicals

/-- One coloring controls every sublist of pairwise distinct rational squares.
The exponent bound on the palette is given in integral form. -/
theorem symmetric_coloring {I : Type} [Fintype I] {q : I → ℚ} {k : ℕ}
    (hq : ∀ i, 0 < q i) (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, IsSquare (q i : ZMod p)) → ∃ n : ℕ, ∃ C : ZMod p → Fin n,
        n ^ (k ^ 2) ≤ L * p ∧
        ∀ {J : Type} (T : Finset J) (f : J → I) (r : J → ZMod p) (t z : ZMod p),
          z ≠ 0 → Set.InjOn (q ∘ f) ↑T → (∀ i ∈ T, r i ^ 2 = (q (f i) : ZMod p)) →
          #(T.filter fun i ↦ C (t + r i * z) = C (t - r i * z)) < k := by
  let a := fun i ↦ (q i).num.natAbs
  let b := fun i ↦ (q i).den
  have ha (i : I) : 0 < a i := Int.natAbs_pos.mpr (Rat.num_pos.mpr (hq i)).ne'
  have hb (i : I) : 0 < b i := (q i).pos
  have hq' (i : I) : (a i : ℚ) / b i = q i := by
    simpa only [Rat.cast_id] using (cast_fraction (K := ℚ) (hq i)).symm
  obtain ⟨L, hL, hs⟩ := ratio_coloring_all
    (fun i : I × I ↦ Nat.mul_pos (ha i.1) (hb i.2))
    (fun i ↦ Nat.mul_pos (hb i.1) (ha i.2)) hk
  refine ⟨L, hL, ?_⟩
  filter_upwards [hs, eventually_units ha, eventually_units hb] with p hp hua hub
  intro _ hsplit
  have hu (i : I) : SquareMod p (a i * b i) :=
    product_split (hua i) (hub i) (by rw [← cast_fraction (hq i)]; exact hsplit i)
  obtain ⟨n, C, hn, hc⟩ := hp (pair_split hu)
  refine ⟨n, C, hn, ?_⟩
  intro J T f r t z hz hi hr
  apply pair_bound hk ha hb hua hc _ f (fun i ↦ r i * z) t z hz
  · intro i h
    rw [mul_pow, hr i (mem_filter.mp h).1, cast_fraction (hq (f i))]
    change (b (f i) : ZMod p) * (a (f i) / (b (f i) : ZMod p) * z ^ 2) = _
    have h0 := hub (f i)
    field_simp
  · intro i h j hj he
    apply hi (mem_filter.mp h).1 (mem_filter.mp hj).1
    change q (f i) = q (f j)
    rw [← hq', ← hq', div_eq_div_iff (by exact_mod_cast (hb (f i)).ne')
      (by exact_mod_cast (hb (f j)).ne')]
    exact_mod_cast he
  · exact fun i h ↦ (mem_filter.mp h).2

end Erdos66
end

/- RemotePlanes -/
section
/-! The common plane and initial segment conventions of §§3 and 4.2. -/


open Finset
open scoped Classical

noncomputable section

namespace Erdos66.Remote

abbrev Planes (F : Type*) := Fin 16 → F × F

abbrev Shifts (F : Type*) := Fin 16 → Planes F → F × F

variable {F : Type*}

def Prefix (l : ℕ) (x y : Planes F) : Prop :=
  ∀ i : Fin 16, i.val < l → x i = y i

def PrefixShift (f : Shifts F) : Prop :=
  ∀ (i : Fin 16) (x y : Planes F), Prefix i.val x y → f i x = f i y

variable [Field F]

def planarWord (E : (i : Fin 16) → ℕ → Finset (F × F)) (f : Shifts F)
    (U : Planes F ≃ₗ[F] Planes F) (idx : Fin 16 → ℕ) (x : Planes F) : Prop :=
  ∀ i, U x i - f i (U x) ∈ E i (idx i)

def accepts (D : Fin 16 → Finset (F × F)) (f : Shifts F) (x : Planes F) : Prop :=
  ∀ i, x i - f i x ∈ D i

theorem planarWord_accepts {E : (i : Fin 16) → ℕ → Finset (F × F)} {f : Shifts F}
    {U : Planes F ≃ₗ[F] Planes F} {idx m : Fin 16 → ℕ} {x : Planes F}
    (hm : ∀ i, idx i < m i) (hw : planarWord E f U idx x) :
    accepts (fun i ↦ (range (m i)).biUnion (E i)) f (U x) :=
  fun i ↦ mem_biUnion.mpr ⟨idx i, mem_range.mpr (hm i), hw i⟩

end Erdos66.Remote
end
end

/- RemoteDecoder -/
section
/-! The two properties of raw decoding needed by the tests in §4.3. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

structure Decoder (F : Type*) [Field F] (q : ℕ) where
  π : ℕ → Planes F
  H : Finset (Planes F)
  K : ℕ
  borrow : ∀ x < q, ∀ y < q, ∃ h ∈ H, π (x+y) - π y - h = π x
  size : ∀ a : Planes F, ((range q).filter (fun x ↦ π x = a)).card ≤ K

end Erdos66.Remote
end
end

/- DigitsProjection -/
section
/-! Raw digits for the sixteen planes. The initial factor M includes
all slope indices and the buffer. No assumption on either summand being
in the accepted word set is needed for the borrow formula. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Raw
open Remote

def pos (p M f j : ℕ) := M * (p*f)^j

def tail (p M f x j : ℕ) := x / pos p M f j

def value (p M f x j : ℕ) : ZMod p := tail p M f x j

def proj (p M f x : ℕ) : Planes (ZMod p) :=
  fun i ↦ (value p M f x (2*i.val), value p M f x (2*i.val+1))

def carry (x y d : ℕ) : Bool := decide (d ≤ x % d + y % d)

def shifts (p : ℕ) : Finset (Planes (ZMod p)) :=
  (univ : Finset (Planes Bool)).image
    (fun b i ↦ (((b i).1.toNat : ZMod p), ((b i).2.toNat : ZMod p)))

theorem shifts_card (p : ℕ) : #(shifts p) ≤ 2^32 := by
  refine card_image_le.trans ?_
  change #(univ : Finset (Fin 16 → Bool × Bool)) ≤ 2^32
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact le_rfl

variable {p M f K Q : ℕ}

theorem pos_pos (hp : 0 < p) (hM : 0 < M) (hf : 0 < f) (j : ℕ) :
    0 < pos p M f j := Nat.mul_pos hM (pow_pos (Nat.mul_pos hp hf) _)

theorem div_add (x y : ℕ) {d : ℕ} (hd : 0 < d) :
    (x+y)/d = x/d+y/d+(carry x y d).toNat := by
  rw [Nat.add_div hd]
  by_cases h : d ≤ x % d + y % d <;> simp [carry, h]

theorem value_add (hp : 0 < p) (hM : 0 < M) (hf : 0 < f) (x y j : ℕ) :
    value p M f (x+y) j - value p M f y j - (carry x y (pos p M f j)).toNat =
      value p M f x j := by
  unfold value tail
  rw [div_add x y (pos_pos hp hM hf j), Nat.cast_add, Nat.cast_add, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]

theorem borrow (hp : 0 < p) (hM : 0 < M) (hf : 0 < f) (x y : ℕ) :
    ∃ h ∈ shifts p, proj p M f (x+y) - proj p M f y - h = proj p M f x := by
  let b : Planes Bool := fun i ↦ (carry x y (pos p M f (2*i.val)),
    carry x y (pos p M f (2*i.val+1)))
  refine ⟨_, mem_image_of_mem _ (mem_univ b), ?_⟩
  funext i
  exact Prod.ext (value_add hp hM hf x y (2*i.val))
    (value_add hp hM hf x y (2*i.val+1))

def fillers (p M f : ℕ) (hf : 0 < f) (x : ℕ) : Fin 32 → Fin f :=
  fun j ↦ ⟨(tail p M f x j.val / p) % f, Nat.mod_lt _ hf⟩

theorem tail_succ (p M f x j : ℕ) :
    tail p M f x (j+1) = tail p M f x j / p / f := by
  simp only [tail, pos, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_assoc]

theorem value_eq {x y : ℕ} (he : proj p M f x = proj p M f y)
    {j : ℕ} (hj : j < 32) : value p M f x j = value p M f y j := by
  let i : Fin 16 := ⟨j/2, by omega⟩
  have H := congrFun he i
  rcases (show j = 2*i.val ∨ j = 2*i.val+1 by unfold i; simp; omega) with h | h
  · rw [h]
    exact congrArg Prod.fst H
  · rw [h]
    exact congrArg Prod.snd H

theorem eq_of_mod_div {a b d : ℕ} (hm : a % d = b % d) (hd : a/d = b/d) : a = b := by
  calc
    _ = a % d + d*(a/d) := (Nat.mod_add_div _ _).symm
    _ = b := by rw [hm, hd, Nat.mod_add_div]

theorem tail_eq (hf : 0 < f) {x y : ℕ} (he : proj p M f x = proj p M f y)
    (hfill : fillers p M f hf x = fillers p M f hf y)
    (ht : tail p M f x 32 = tail p M f y 32) :
    ∀ j ≤ 32, tail p M f x j = tail p M f y j := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | of_succ j hj ih =>
    rw [tail_succ, tail_succ] at ih
    have H : tail p M f x j % p = tail p M f y j % p :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mp (value_eq he hj)
    have hval := congrArg Fin.val (congrFun hfill ⟨j,hj⟩)
    exact eq_of_mod_div H (eq_of_mod_div hval ih)
  | self => exact ht

theorem size (hp : 0 < p) (hM : 0 < M) (hf : 0 < f)
    (hQ : Q ≤ K * pos p M f 32) (a : Planes (ZMod p)) :
    #((range Q).filter (fun x ↦ proj p M f x = a)) ≤ K * (M * f^32) := by
  let T := range K ×ˢ range M ×ˢ (univ : Finset (Fin 32 → Fin f))
  have hc : #T = K*(M*f^32) := by
    simp [T]
  rw [← hc]
  refine card_le_card_of_injOn (fun x ↦ (tail p M f x 32, x % M, fillers p M f hf x)) ?_ ?_
  · intro x hx
    have hlt := (mem_range.mp (mem_filter.mp hx).1).trans_le hQ
    exact mk_mem_product (mem_range.mpr ((Nat.div_lt_iff_lt_mul (pos_pos hp hM hf 32)).mpr hlt))
      (mk_mem_product (mem_range.mpr (Nat.mod_lt x hM)) (mem_univ _))
  · intro x hx y hy hxy
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have ht := tail_eq hf he (congrArg (fun t ↦ t.2.2) hxy) (congrArg Prod.fst hxy) 0
      (Nat.zero_le _)
    simp only [tail, pos, pow_zero, Nat.mul_one] at ht
    exact eq_of_mod_div (congrArg (fun t ↦ t.2.1) hxy) ht

def decoder (p M f K Q : ℕ) [hp : Fact p.Prime] (hM : 0 < M) (hf : 0 < f)
    (hQ : Q ≤ K * pos p M f 32) : Decoder (ZMod p) Q where
  π := proj p M f
  H := shifts p
  K := K * (M * f^32)
  borrow x _ y _ := borrow hp.out.pos hM hf x y
  size a := by
    refine le_trans (le_of_eq ?_) (size hp.out.pos hM hf hQ a)
    exact congrArg Finset.card (filter_congr_decidable (range Q) (fun x ↦ proj p M f x = a) _)

end Erdos66.Digit.Raw
end
end

/- AlgebraParabola -/
section
/-!
Section 4.1. Ordered pairs on two complete parabolas with a common
sum of slope parameters. The origin is still allowed in this file.
-/


open Finset

namespace Erdos66

variable {F : Type*} [Field F] {u v H a b : F}

/-- Completing the square is reversible, including the double-root case. -/
theorem parabola_discriminant (hu : u ≠ 0) (hv : v ≠ 0) (hH : H ≠ 0)
    (hs : u + v = H) (a b x : F) :
    x ^ 2 / u + (a - x) ^ 2 / v = b ↔
      (H * x / u - a) ^ 2 = (v / u) * (H * b - a ^ 2) := by
  have he : (H * x / u - a) ^ 2 - (v / u) * (H * b - a ^ 2) =
      H * v / u * (x ^ 2 / u + (a - x) ^ 2 / v - b) := by
    subst H
    field_simp
    ring
  rw [← sub_eq_zero (a := (H * x / u - a) ^ 2), he,
    mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero hH hv) hu), sub_eq_zero]

theorem parabola_normalized_square (hu : u ≠ 0) (hv : v ≠ 0) (hH : H ≠ 0)
    (hs : u + v = H) (a b x : F) :
    x ^ 2 / u + (a - x) ^ 2 / v = b ↔
      (x / u - a / H) ^ 2 = (v / u) * (H * b - a ^ 2) / H ^ 2 := by
  have he : x / u - a / H = (H * x / u - a) / H := by field_simp
  rw [he, div_pow, div_left_inj₀ (pow_ne_zero 2 hH)]
  exact parabola_discriminant hu hv hH hs a b x

theorem parabola_pair_symmetric (hu : u ≠ 0) (hv : v ≠ 0) (hH : H ≠ 0)
    (hs : u + v = H) {x y : F} (hxy : x ≠ y)
    (hx : x ^ 2 / u + (a - x) ^ 2 / v = b)
    (hy : y ^ 2 / u + (a - y) ^ 2 / v = b) :
    y / u - a / H = -(x / u - a / H) ∧ x / u - a / H ≠ 0 := by
  have he := ((parabola_normalized_square hu hv hH hs a b y).mp hy).trans
    ((parabola_normalized_square hu hv hH hs a b x).mp hx).symm
  have hne : y / u - a / H ≠ x / u - a / H :=
    fun h ↦ hxy ((div_left_inj₀ hu).mp (sub_left_inj.mp h)).symm
  have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne
  refine ⟨hneg, fun h ↦ hne ?_⟩
  rw [hneg, h, neg_zero]

section Counting

variable [DecidableEq F] [Fintype F]

theorem quadratic_char_div (v : F) (hu : u ≠ 0) :
    quadraticChar F (v / u) = quadraticChar F u * quadraticChar F v := by
  have h := quadraticChar_sq_one hu
  calc
    _ = quadraticChar F u ^ 2 * quadraticChar F (v / u) := by rw [h, one_mul]
    _ = _ := by rw [pow_two, mul_assoc, ← map_mul, mul_div_cancel₀ _ hu]

/-- The cardinality is that of first abscissae. The other abscissa is uniquely a-x. -/
theorem parabola_card (hF : ringChar F ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hH : H ≠ 0) (hs : u + v = H) (a b : F) :
    ((univ.filter fun x : F ↦ x ^ 2 / u + (a - x) ^ 2 / v = b).card : ℤ) =
      1 + quadraticChar F u * quadraticChar F v * quadraticChar F (H * b - a ^ 2) := by
  let D := (v / u) * (H * b - a ^ 2)
  let f := fun x : F ↦ H * x / u - a
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ ?_, fun z ↦ ⟨(z + a) * u / H, ?_⟩⟩
    · exact mul_left_cancel₀ hH ((div_left_inj₀ hu).mp (sub_left_inj.mp h))
    · unfold f
      field_simp
      ring
  have hc : (univ.filter fun x : F ↦ x ^ 2 / u + (a - x) ^ 2 / v = b).card =
      {x : F | x ^ 2 = D}.toFinset.card := by
    apply card_bijective f hf
    intro x
    simpa only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq] using
      parabola_discriminant hu hv hH hs a b x
  rw [hc, quadraticChar_card_sqrts hF, add_comm]
  unfold D
  rw [map_mul, quadratic_char_div _ hu]

theorem parabola_fixed_sum {ι : Type*} (hF : ringChar F ≠ 2)
    (s : Finset ι) (u v : ι → F) (hH : H ≠ 0)
    (h : ∀ i ∈ s, u i ≠ 0 ∧ v i ≠ 0 ∧ u i + v i = H) (a b : F) :
    (∑ i ∈ s, ((univ.filter fun x : F ↦
      x ^ 2 / u i + (a - x) ^ 2 / v i = b).card : ℤ)) =
      (s.card : ℤ) + (∑ i ∈ s, quadraticChar F (u i) * quadraticChar F (v i)) *
        quadraticChar F (H * b - a ^ 2) := by
  calc
    _ = ∑ i ∈ s, (1 + quadraticChar F (u i) * quadraticChar F (v i) *
        quadraticChar F (H * b - a ^ 2)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hu, hv, hs⟩ := h i hi
      exact parabola_card hF hu hv hH hs _ _
    _ = _ := by rw [sum_add_distrib, ← sum_mul]; simp

/-- Distinct first abscissae on fixed slopes cannot have multiplicity above two. -/
theorem parabola_card_le_two (hF : ringChar F ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hH : H ≠ 0) (hs : u + v = H) (a b : F) :
    (univ.filter fun x : F ↦ x ^ 2 / u + (a - x) ^ 2 / v = b).card ≤ 2 := by
  have he := parabola_card hF hu hv hH hs a b
  rw [← quadratic_char_div _ hu, ← map_mul] at he
  by_cases h : v / u * (H * b - a ^ 2) = 0
  · rw [h, quadraticChar_zero] at he
    omega
  rcases quadraticChar_dichotomy h with hχ | hχ <;> omega

end Counting

/-- Given a sign class and a square-root list, every pair of distinct roots
with matching first labels produces a collision in one common symmetric test.
No independence of the labels or of different slope pairs enters. -/
theorem parabola_group_collisions {ι Color : Type*} {k : ℕ} (hk : 0 < k)
    (C : F → Color) (u v r : ι → F) (ρ a b : F) (s : Finset ι) (hH : H ≠ 0)
    (h : ∀ i ∈ s, u i ≠ 0 ∧ v i ≠ 0 ∧ u i + v i = H ∧ r i ≠ 0 ∧ v i / u i = r i ^ 2 * ρ)
    (hsep : ∀ t z : F, z ≠ 0 → ∀ w ⊆ s,
      (∀ i ∈ w, C (t + r i * z) = C (t - r i * z)) → w.card < k)
    (w : Finset ι) (hw : w ⊆ s)
    (hits : ∀ i ∈ w, ∃ x y : F, x ≠ y ∧
      x ^ 2 / u i + (a - x) ^ 2 / v i = b ∧ y ^ 2 / u i + (a - y) ^ 2 / v i = b ∧
      C (x / u i) = C (y / u i)) :
    w.card < k := by
  rcases w.eq_empty_or_nonempty with hem | ⟨i, hi⟩
  · rw [hem, card_empty]
    exact hk
  obtain ⟨x, y, hxy, hx, hy, _⟩ := hits i hi
  obtain ⟨hu, hv, hs, hr, hρ⟩ := h i (hw hi)
  let z := (x / u i - a / H) / r i
  have hz : z ≠ 0 := div_ne_zero (parabola_pair_symmetric hu hv hH hs hxy hx hy).2 hr
  have hz2 : z ^ 2 = ρ * (H * b - a ^ 2) / H ^ 2 := by
    unfold z
    rw [div_pow, (parabola_normalized_square hu hv hH hs a b x).mp hx, hρ]
    field_simp
  apply hsep (a / H) z hz w hw
  intro j hj
  obtain ⟨x', y', hxy', hx', hy', hc⟩ := hits j hj
  obtain ⟨hu', hv', hs', _, hρ'⟩ := h j (hw hj)
  have hneg := (parabola_pair_symmetric hu' hv' hH hs' hxy' hx' hy').1
  have hsq : (x' / u j - a / H) ^ 2 = (r j * z) ^ 2 := by
    rw [(parabola_normalized_square hu' hv' hH hs' a b x').mp hx', hρ', mul_pow, hz2]
    ring
  have hyx : y' / u j = a / H - (x' / u j - a / H) := by
    rw [eq_sub_iff_add_eq]
    rw [sub_eq_iff_eq_add.mp hneg]
    ring
  rw [hyx] at hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · rw [he, sub_eq_iff_eq_add.mp he, add_comm (r j * z)] at hc
    exact hc
  · rw [he, sub_neg_eq_add, sub_eq_iff_eq_add.mp he, add_comm (-(r j * z)),
      ← sub_eq_add_neg] at hc
    exact hc.symm

end Erdos66
end

/- AlgebraPatch -/
section
/-!
Section 4.1. A deterministic version of the patch argument.
Take the new points on the vertical axis. A finite family of forbidden
linear relations suffices to control all nonzero targets simultaneously.
-/


open Finset

namespace Erdos66

/-- Evaluation can be made faithful on a fixed family of linear forms as long
as there are fewer forms than elements of the coefficient field. -/
theorem exists_faithful_evaluation {J F V : Type*} [Fintype J] [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] (f : J → Module.Dual F V)
    (hc : Fintype.card J < Fintype.card F) :
    ∃ z : V, ∀ i, f i z = 0 → f i = 0 := by
  classical
  let I := {i : J // f i ≠ 0}
  let p := fun i : I ↦ LinearMap.ker (f i.val)
  have hne (i : I) : p i ≠ ⊤ := fun e ↦ i.property (LinearMap.ker_eq_top.mp e)
  have hc' := (Fintype.card_le_of_injective (fun i : I ↦ i.val) Subtype.val_injective).trans_lt hc
  have hcard : (univ : Finset I).card < ENat.card F := by
    rw [card_univ, ENat.card_eq_coe_fintype_card]
    exact_mod_cast hc'
  obtain ⟨z, hz⟩ := Set.ssubset_univ_iff_nonempty_compl.mp
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt univ p hne hcard)
  refine ⟨z, fun i hi ↦ ?_⟩
  by_contra h
  exact hz (Set.mem_iUnion.mpr ⟨⟨i, h⟩, Set.mem_iUnion.mpr ⟨mem_univ _, hi⟩⟩)

namespace Patch

variable {R I F : Type*} [Field F]

noncomputable def form (q : R × Bool) : Module.Dual F (R → F) :=
  if q.2 then LinearMap.proj q.1 else -(LinearMap.proj q.1)

theorem form_opposite (q : R × Bool) (z : R → F) :
    form (q.1, !q.2) z = -form q z := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [form]

section Probe
variable [DecidableEq R]

def probe (F : Type*) [Field F] (q : R × Bool) (i : R) : F :=
  if i = q.1 then (if q.2 then 1 else -1) else 0

theorem at_self (q : R × Bool) : form q (probe F q) = 1 := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [form, probe]

theorem at_other {q r : R × Bool} (hne : r.1 ≠ q.1) : form r (probe F q) = 0 := by
  unfold form
  split <;> simp [probe, hne]

theorem at_distinct {q r : R × Bool} (hne : r ≠ q) :
    form r (probe F q) = 0 ∨ form r (probe F q) = -1 := by
  by_cases h : r.1 = q.1
  · right
    rcases q with ⟨i, b⟩
    rcases r with ⟨j, d⟩
    change j = i at h
    subst j
    cases b <;> cases d <;> simp_all [form, probe]
  · exact Or.inl (at_other h)

end Probe

theorem forms_injective (h2 : (2 : F) ≠ 0) :
    Function.Injective (form (R := R) (F := F)) := by
  classical
  intro q r h
  by_contra hne
  have he : form q (probe F r) = 1 := by rw [h, at_self]
  rcases at_distinct (F := F) hne with hz | hn
  · exact zero_ne_one (hz.symm.trans he)
  · exact h2 (by rw [one_add_one_eq_two.symm, ← eq_neg_iff_add_eq_zero]; exact he.symm.trans hn)

/-- Equal formal two-term sums either cancel or have the same two indices. -/
theorem formal_pair {q r s t : R × Bool} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (h4 : (4 : F) ≠ 0) (h : form (F := F) q + form r = form s + form t)
    (hn : form (F := F) q + form r ≠ 0) : q = s ∨ q = t := by
  classical
  by_contra hc
  obtain ⟨hqs, hqt⟩ := not_or.mp hc
  have he := DFunLike.congr_fun h (probe F q)
  rw [LinearMap.add_apply, LinearMap.add_apply, at_self] at he
  have hr : form r (probe F q) = 0 ∨ form r (probe F q) = 1 := by
    by_cases e : r.1 = q.1
    · right
      rcases q with ⟨i, b⟩
      rcases r with ⟨j, d⟩
      change j = i at e
      subst j
      cases b <;> cases d <;> simp_all [form, probe]
    · exact Or.inl (at_other e)
  rcases hr with hr | hr <;>
    rcases at_distinct (F := F) (Ne.symm hqs) with hs | hs <;>
      rcases at_distinct (F := F) (Ne.symm hqt) with ht | ht <;>
        rw [hr, hs, ht] at he
  all_goals
    first
    | exact (one_ne_zero : (1 : F) ≠ 0) (by linear_combination he)
    | exact h2 (by linear_combination he)
    | exact h3 (by linear_combination he)
    | exact h4 (by linear_combination he)

abbrev Tests (R I : Type*) :=
  (R × Bool) ⊕ ((R × Bool) × (R × Bool)) ⊕
    ((R × Bool) × (R × Bool) × (R × Bool) × (R × Bool)) ⊕
    ((R × Bool) × (R × Bool) × (R × Bool) × I × I × I)

noncomputable def relation (A : I → F) : Tests R I → Module.Dual F (R → F)
  | .inl q => form q
  | .inr (.inl (q, r)) => form q - form r
  | .inr (.inr (.inl (q, r, s, t))) => (form q + form r) - (form s + form t)
  | .inr (.inr (.inr (q, r, s, i, j, l))) =>
    (A j - A l) • form q + (A l - A i) • form r + (A i - A j) • form s

structure Good (A : I → F) (z : R → F) : Prop where
  nz : ∀ q, form q z ≠ 0
  inj : Function.Injective (fun q ↦ form q z)
  pair : ∀ q r s t, form q z + form r z = form s z + form t z →
    form q z + form r z ≠ 0 → q = s ∨ q = t
  triple : ∀ q r s, q.1 ≠ r.1 → q.1 ≠ s.1 → ∀ i j l, A j ≠ A l →
    (A j - A l) * form q z + (A l - A i) * form r z + (A i - A j) * form s z ≠ 0

theorem exists_good [Fintype R] [Fintype I] [Fintype F] (A : I → F)
    (hc : Fintype.card (Tests R I) < Fintype.card F) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (h4 : (4 : F) ≠ 0) : ∃ z : R → F, Good A z := by
  classical
  obtain ⟨z, hz⟩ := exists_faithful_evaluation (relation (R := R) A) hc
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro q he
    have h : form q = (0 : Module.Dual F (R → F)) := hz (.inl q) he
    exact one_ne_zero (by rw [← at_self (F := F) q, h]; rfl)
  · intro q r he
    have h : form q - form r = (0 : Module.Dual F (R → F)) :=
      hz (.inr (.inl (q, r))) (sub_eq_zero.mpr he)
    exact forms_injective h2 (sub_eq_zero.mp h)
  · intro q r s t he hn
    have h : (form q + form r) - (form s + form t) = (0 : Module.Dual F (R → F)) :=
      hz (.inr (.inr (.inl (q, r, s, t)))) (sub_eq_zero.mpr he)
    exact formal_pair h2 h3 h4 (sub_eq_zero.mp h)
      (fun h0 ↦ hn (DFunLike.congr_fun h0 z))
  · intro q r s hqr hqs i j l hne he
    have h := hz (.inr (.inr (.inr (q, r, s, i, j, l)))) he
    have e := DFunLike.congr_fun h (probe F q)
    have hzero : A j - A l = 0 := by
      simpa only [relation, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, at_self,
        at_other hqr.symm, at_other hqs.symm, mul_one, mul_zero, add_zero,
        LinearMap.zero_apply] using e
    exact hne (sub_eq_zero.mp hzero)

section Bounds
variable {A : I → F} {z : R → F}

/-- At most two signed patch points can contribute as the first point of
a patch-patch sum at a nonzero vertical target. -/
theorem Good.pair_bound (h : Good A z) (b : F) (hb : b ≠ 0)
    (s : Finset (R × Bool)) (hs : ∀ q ∈ s, ∃ r, form q z + form r z = b) :
    s.card ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with he | ⟨q, hq⟩
  · simp [he]
  obtain ⟨r, hr⟩ := hs q hq
  refine (card_le_card (t := {q, r}) ?_).trans card_le_two
  intro x hx
  obtain ⟨y, hy⟩ := hs x hx
  exact mem_insert.mpr ((h.pair x y q r (hy.trans hr.symm) (hy ▸ hb)).imp_right
    (fun e ↦ mem_singleton.mpr e))

/-- On a fixed nonvertical target, at most two keys, hence at most four
signed points, can connect to any of the ordinary parabolas. -/
theorem Good.mixed_bound (h : Good A z) (x b : F) (s : Finset (R × Bool))
    (hs : ∀ q ∈ s, ∃ i, form q z + x * A i = b) : s.card ≤ 4 := by
  classical
  have hkeys : (s.image Prod.fst).card ≤ 2 := by
    by_contra! hc
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := two_lt_card_iff.mp hc
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
    obtain ⟨i, hi⟩ := hs q hq
    obtain ⟨j, hj⟩ := hs r hr
    obtain ⟨l, hl⟩ := hs t ht
    have hne : A j ≠ A l := by
      intro e
      rw [e] at hj
      exact hvw (congrArg Prod.fst (h.inj (add_right_cancel (hj.trans hl.symm))))
    apply h.triple q r t huv huw i j l hne
    rw [eq_sub_of_add_eq hi, eq_sub_of_add_eq hj, eq_sub_of_add_eq hl]
    ring
  have hsub : s ⊆ s.image Prod.fst ×ˢ (univ : Finset Bool) := by
    intro q hq
    exact mem_product.mpr ⟨mem_image_of_mem _ hq, mem_univ _⟩
  have hl := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_bool] at hl
  omega

end Bounds

section Slopes
variable [LinearOrder I]

/-- The same key is used at both ends of an unordered pair of slopes. -/
def orient (q : I × I) : (I × I) × Bool :=
  if q.1 < q.2 then (q, true) else (q.swap, false)

theorem orient_injective : Function.Injective (orient (I := I)) := by
  intro q r e
  unfold orient at e
  split at e <;> split at e <;> simp_all

theorem orient_swap (q : I × I) (hq : q.1 ≠ q.2) :
    orient q.swap = ((orient q).1, !(orient q).2) := by
  rcases lt_or_gt_of_ne hq with h | h
  · simp [orient, h, h.not_gt]
  · simp [orient, h, h.not_gt]

noncomputable def value (z : I × I → F) (q : I × I) : F := form (orient q) z

variable {A : I → F} {z : I × I → F}

theorem value_swap (z : I × I → F) (q : I × I) (hq : q.1 ≠ q.2) :
    value z q.swap = -value z q := by
  unfold value
  rw [orient_swap q hq, form_opposite]

theorem Good.value_injective (h : Good A z) : Function.Injective (value z) :=
  h.inj.comp orient_injective

theorem Good.zero_iff (h : Good A z) (q r : I × I) (hq : q.1 ≠ q.2) :
    value z q + value z r = 0 ↔ r = q.swap := by
  rw [add_comm, ← eq_neg_iff_add_eq_zero, ← value_swap z q hq, h.value_injective.eq_iff]

theorem Good.vertical_bound (h : Good A z) (b : F) (hb : b ≠ 0)
    (s : Finset (I × I)) (hs : ∀ q ∈ s, ∃ r, value z q + value z r = b) :
    s.card ≤ 2 := by
  classical
  rw [← card_image_of_injective s orient_injective]
  apply h.pair_bound b hb
  intro q hq
  obtain ⟨q, hmem, rfl⟩ := mem_image.mp hq
  obtain ⟨r, hr⟩ := hs q hmem
  exact ⟨orient r, hr⟩

theorem Good.ordinary_bound (h : Good A z) (x b : F) (s : Finset (I × I))
    (hs : ∀ q ∈ s, ∃ i, value z q + x * A i = b) : s.card ≤ 4 := by
  classical
  rw [← card_image_of_injective s orient_injective]
  apply h.mixed_bound x b
  intro q hq
  obtain ⟨q, hmem, rfl⟩ := mem_image.mp hq
  exact hs q hmem

end Slopes

/-- The size threshold depends only on the number of slopes, uniformly in A. -/
theorem exists_vertical_patch {m p : ℕ} [Fact p.Prime] (hp : 4 < p)
    (hc : Fintype.card (Tests (Fin m × Fin m) (Fin m)) < p) (A : Fin m → ZMod p) :
    ∃ z : Fin m × Fin m → ZMod p, Good A z := by
  have hn (j : ℕ) (hj : 0 < j) (hj' : j ≤ 4) : (j : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hj (hj'.trans_lt hp))
  apply exists_good A
  · rwa [ZMod.card]
  · simpa using hn 2 (by decide) (by decide)
  · simpa using hn 3 (by decide) (by decide)
  · simpa using hn 4 (by decide) (by decide)

end Patch
end Erdos66
end

/- AlgebraSigns -/
section
/-!
Section 4.1. We average over the finite set of all sign strings. Flipping
one endpoint of an off-diagonal pair preserves every other pair at that sum.
This gives an exact exponential moment before the simultaneous estimate.
-/


open Finset Real

namespace Erdos66

def indexPairs (m h : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter fun q ↦ q.1.val + q.2.val = h

@[simp] theorem mem_indexPairs {m h : ℕ} {q : Fin m × Fin m} :
    q ∈ indexPairs m h ↔ q.1.val + q.2.val = h := by
  simp [indexPairs]

namespace Signs

variable {m h : ℕ}

def upper (m h : ℕ) := (indexPairs m h).filter fun q ↦ q.1 < q.2

@[simp] theorem mem_upper {q : Fin m × Fin m} :
    q ∈ upper m h ↔ q.1.val + q.2.val = h ∧ q.1 < q.2 := by
  simp [upper]

theorem upper_card (m h : ℕ) : 2 * (upper m h).card ≤ m := by
  let s := upper m h
  have hf : Set.InjOn Prod.fst (s : Set (Fin m × Fin m)) := by
    intro x hx y hy e
    obtain ⟨ex, _⟩ := mem_upper.mp hx
    obtain ⟨ey, _⟩ := mem_upper.mp hy
    exact Prod.ext e (Fin.ext (by omega))
  have hg : Set.InjOn Prod.snd (s : Set (Fin m × Fin m)) := by
    intro x hx y hy e
    obtain ⟨ex, _⟩ := mem_upper.mp hx
    obtain ⟨ey, _⟩ := mem_upper.mp hy
    exact Prod.ext (Fin.ext (by omega)) e
  have dis : Disjoint (s.image Prod.fst) (s.image Prod.snd) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, e⟩ := mem_image.mp hb
    obtain ⟨ex, lx⟩ := mem_upper.mp hx
    obtain ⟨ey, ly⟩ := mem_upper.mp hy
    omega
  have hle := card_le_univ (s.image Prod.fst ∪ s.image Prod.snd)
  rw [card_union_of_disjoint dis, card_image_of_injOn hf, card_image_of_injOn hg,
    Fintype.card_fin] at hle
  rw [two_mul]
  exact hle

def sign (ω : Fin m → Bool) (i : Fin m) : ℤ := if ω i then 1 else -1

theorem sign_cases (ω : Fin m → Bool) (i : Fin m) : sign ω i = 1 ∨ sign ω i = -1 := by
  unfold sign
  split <;> simp

def flipAt (i : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun ω j := if j = i then !(ω j) else ω j
  invFun ω j := if j = i then !(ω j) else ω j
  left_inv ω := by funext j; by_cases e : j = i <;> simp [e]
  right_inv ω := by funext j; by_cases e : j = i <;> simp [e]

theorem sign_flip_same (i : Fin m) (ω : Fin m → Bool) :
    sign (flipAt i ω) i = -sign ω i := by
  cases e : ω i <;> simp [flipAt, sign, e]

theorem sign_flip_other {i j : Fin m} (h : j ≠ i) (ω : Fin m → Bool) :
    sign (flipAt i ω) j = sign ω j := by simp [flipAt, sign, h]

def term (ω : Fin m → Bool) (q : Fin m × Fin m) : ℝ :=
  (sign ω q.1 : ℝ) * (sign ω q.2 : ℝ)

theorem term_cases (ω : Fin m → Bool) (q : Fin m × Fin m) :
    term ω q = 1 ∨ term ω q = -1 := by
  rcases sign_cases ω q.1 with hx | hx <;>
    rcases sign_cases ω q.2 with hy | hy <;> simp [term, hx, hy]

theorem flip_other_term {x y : Fin m × Fin m} (hx : x ∈ upper m h)
    (hy : y ∈ upper m h) (hne : y ≠ x) (ω : Fin m → Bool) :
    term (flipAt x.1 ω) y = term ω y := by
  obtain ⟨ex, lx⟩ := mem_upper.mp hx
  obtain ⟨ey, ly⟩ := mem_upper.mp hy
  have h₁ : y.1 ≠ x.1 := fun e ↦ hne (Prod.ext e (Fin.ext (by omega)))
  have h₂ : y.2 ≠ x.1 := by omega
  unfold term
  rw [sign_flip_other h₁, sign_flip_other h₂]

theorem paired_exp {u : ℝ} (hu : u = 1 ∨ u = -1) (t q : ℝ) :
    exp (t * (u + q)) + exp (t * (-u + q)) = 2 * cosh t * exp (t * q) := by
  rw [mul_add, mul_add, exp_add, exp_add, cosh_eq]
  rcases hu with rfl | rfl <;> simp only [neg_neg, mul_one, mul_neg] <;> ring

theorem moment (t : ℝ) (s : Finset (Fin m × Fin m)) (hs : s ⊆ upper m h) :
    (∑ ω : Fin m → Bool, exp (t * ∑ q ∈ s, term ω q)) =
      Fintype.card (Fin m → Bool) * (cosh t) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hx : x ∈ upper m h := hs (mem_insert_self _ _)
    have hs' := (insert_subset_iff.mp hs).2
    let f := fun ω : Fin m → Bool ↦ exp (t * ∑ q ∈ insert x s, term ω q)
    let g := fun ω : Fin m → Bool ↦ exp (t * ∑ q ∈ s, term ω q)
    have hf (ω : Fin m → Bool) : f ω + f (flipAt x.1 ω) = 2 * cosh t * g ω := by
      have he : term (flipAt x.1 ω) x = -term ω x := by
        unfold term
        rw [sign_flip_same, sign_flip_other (mem_upper.mp hx).2.ne', Int.cast_neg, neg_mul]
      have hg : (∑ q ∈ s, term (flipAt x.1 ω) q) = ∑ q ∈ s, term ω q :=
        sum_congr rfl fun q hq ↦ flip_other_term hx (hs' hq) (ne_of_mem_of_not_mem hq hxs) ω
      unfold f g
      rw [sum_insert hxs, sum_insert hxs, he, hg]
      exact paired_exp (term_cases ω x) _ _
    have ht := sum_congr (s₁ := univ) rfl (fun ω _ ↦ hf ω)
    rw [sum_add_distrib, Equiv.sum_comp (flipAt x.1) f, ← mul_sum] at ht
    unfold g at ht
    rw [ih hs'] at ht
    rw [card_insert_of_notMem hxs, pow_succ]
    change (∑ ω, f ω) = _
    linarith only [ht]

theorem ordered_sum (ω : Fin m → Bool) (h : ℕ) :
    (∑ q ∈ indexPairs m h, term ω q) =
      2 * (∑ q ∈ upper m h, term ω q) +
        (((indexPairs m h).filter fun q ↦ q.1 = q.2).card : ℝ) := by
  let s := indexPairs m h
  let lower := s.filter fun q ↦ q.2 < q.1
  let diag := s.filter fun q ↦ q.1 = q.2
  have hlower : (∑ q ∈ lower, term ω q) = ∑ q ∈ upper m h, term ω q := by
    refine sum_bij' (fun q _ ↦ q.swap) (fun q _ ↦ q.swap) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨e, l⟩ := mem_filter.mp hq
      exact mem_upper.mpr ⟨(Nat.add_comm _ _).trans (mem_indexPairs.mp e), l⟩
    · intro q hq
      obtain ⟨e, l⟩ := mem_upper.mp hq
      exact mem_filter.mpr ⟨mem_indexPairs.mpr ((Nat.add_comm _ _).trans e), l⟩
    · intro q _; rfl
    · intro q _; rfl
    · intro q _; exact mul_comm _ _
  have hdiag : (∑ q ∈ diag, term ω q) = (diag.card : ℝ) := by
    calc
      _ = ∑ _ ∈ diag, (1 : ℝ) := by
        refine sum_congr rfl fun q hq ↦ ?_
        have e : q.1 = q.2 := (mem_filter.mp hq).2
        rcases sign_cases ω q.2 with he | he <;> simp [term, e, he]
      _ = _ := by simp
  have hdecomp : s = (upper m h ∪ lower) ∪ diag := by
    ext q
    simp only [s, lower, diag, mem_upper, mem_indexPairs, mem_filter, mem_union]
    omega
  have hd₁ : Disjoint (upper m h) lower := by
    apply disjoint_left.mpr
    intro q hq hl
    exact (mem_upper.mp hq).2.not_ge (mem_filter.mp hl).2.le
  have hd₂ : Disjoint (upper m h ∪ lower) diag := by
    apply disjoint_left.mpr
    intro q hq hqd
    have e : q.1 = q.2 := (mem_filter.mp hqd).2
    rcases mem_union.mp hq with hu | hl
    · exact (mem_upper.mp hu).2.ne e
    · exact (mem_filter.mp hl).2.ne e.symm
  change (∑ q ∈ s, term ω q) = _ + (diag.card : ℝ)
  rw [hdecomp, sum_union hd₂, sum_union hd₁, hdiag, hlower, two_mul]

theorem diag_card (m h : ℕ) :
    ((indexPairs m h).filter fun q ↦ q.1 = q.2).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  simp only [mem_filter, mem_indexPairs] at hx hy
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem cosh_power_bound (m n : ℕ) (hm : (1 : ℝ) < m) (hn : 2 * n ≤ m)
    (t : ℝ) (ht : t ^ 2 * (m : ℝ) = 16 * log m) :
    (cosh t) ^ n ≤ (m : ℝ) ^ 4 := by
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm
  have hn' : 2 * (n : ℝ) ≤ m := by exact_mod_cast hn
  calc
    _ ≤ (exp (t ^ 2 / 2)) ^ n :=
      pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq t) n
    _ = exp ((n : ℝ) * (t ^ 2 / 2)) := (exp_nat_mul _ _).symm
    _ ≤ exp ((4 : ℕ) * log m) := by
      apply exp_le_exp.mpr
      norm_num
      nlinarith only [ht, mul_le_mul_of_nonneg_right hn' (sq_nonneg t)]
    _ = _ := by rw [exp_nat_mul, exp_log hm0]

private theorem exists_small_exponential_sum (hm : 2 ≤ m) (t : ℝ)
    (ht : t ^ 2 * (m : ℝ) = 16 * log m) :
    ∃ ω : Fin m → Bool, ∀ h < 2 * m,
      exp (t * ∑ q ∈ upper m h, term ω q) + exp (-t * ∑ q ∈ upper m h, term ω q)
        < (m : ℝ) ^ 8 := by
  let G := fun (ω : Fin m → Bool) (h : ℕ) ↦
    exp (t * ∑ q ∈ upper m h, term ω q) + exp (-t * ∑ q ∈ upper m h, term ω q)
  let N := (Fintype.card (Fin m → Bool) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) < m := by linarith
  have h₁ (h : ℕ) : (∑ ω, G ω h) ≤ N * (m : ℝ) ^ 4 + N * (m : ℝ) ^ 4 := by
    unfold G
    rw [sum_add_distrib, moment _ _ (Subset.refl (upper m h)),
      moment _ _ (Subset.refl (upper m h)), cosh_neg]
    have hle := mul_le_mul_of_nonneg_left (cosh_power_bound m _ hm1 (upper_card m h) t ht) hN.le
    exact add_le_add hle hle
  have h₃ : (4 : ℝ) < (m : ℝ) ^ 3 :=
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < 2 ^ 3) (pow_le_pow_left₀ (by norm_num) hm' 3)
  have hs : (∑ ω, ∑ h ∈ range (2 * m), G ω h) < ∑ _ : Fin m → Bool, (m : ℝ) ^ 8 := by
    rw [sum_comm]
    refine lt_of_le_of_lt (sum_le_sum fun h _ ↦ h₁ h) ?_
    rw [sum_const, sum_const, card_univ, card_range, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    change 2 * (m : ℝ) * (N * _ + N * _) < N * _
    have hp : 0 < N * (m : ℝ) ^ 5 := by positivity
    linarith only [mul_lt_mul_of_pos_left h₃ hp]
  obtain ⟨ω, _, hω⟩ := exists_lt_of_sum_lt hs
  refine ⟨ω, fun h hh ↦ lt_of_le_of_lt ?_ hω⟩
  exact single_le_sum (f := G ω) (fun _ _ ↦ add_nonneg (exp_pos _).le (exp_pos _).le)
    (mem_range.mpr hh)

theorem exists_small_upper (hm : 2 ≤ m) :
    ∃ ω : Fin m → Bool, ∀ h < 2 * m,
      |∑ q ∈ upper m h, term ω q| < 2 * √((m : ℝ) * log m) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm'
  have hl := log_pos hm'
  let t : ℝ := 4 * √(log m) / √m
  have ht : 0 < t := by unfold t; positivity
  have ht₂ : t ^ 2 * (m : ℝ) = 16 * log m := by
    unfold t
    rw [div_pow, mul_pow, sq_sqrt hl.le, sq_sqrt hm0.le, div_mul_cancel₀ _ hm0.ne']
    norm_num
  have hnorm : exp (t * (2 * √((m : ℝ) * log m))) = (m : ℝ) ^ 8 := by
    have h : t * (2 * √((m : ℝ) * log m)) = (8 : ℕ) * log m := by
      unfold t
      rw [sqrt_mul hm0.le]
      field_simp
      rw [sq_sqrt hl.le]
      norm_num
      ring
    rw [h, exp_nat_mul, exp_log hm0]
  obtain ⟨ω, hω⟩ := exists_small_exponential_sum hm t ht₂
  refine ⟨ω, fun h hh ↦ ?_⟩
  specialize hω h hh
  rw [← hnorm, neg_mul, ← mul_neg] at hω
  have hp := exp_lt_exp.mp (lt_of_lt_of_le (lt_add_of_pos_right _ (exp_pos _)) hω.le)
  have hn := exp_lt_exp.mp (lt_of_lt_of_le (lt_add_of_pos_left _ (exp_pos _)) hω.le)
  exact abs_lt.mpr ⟨neg_lt.mp ((mul_lt_mul_iff_right₀ ht).mp hn),
    (mul_lt_mul_iff_right₀ ht).mp hp⟩

end Signs

/-- One fixed sign vector controls all ordinary integer sums, including the diagonal. -/
theorem exists_balanced_signs {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε : Fin m → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ h : ℕ, |((∑ q ∈ indexPairs m h, ε q.1 * ε q.2 : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m) := by
  obtain ⟨ω, hω⟩ := Signs.exists_small_upper hm
  refine ⟨Signs.sign ω, Signs.sign_cases ω, fun h ↦ ?_⟩
  by_cases hh : h < 2 * m
  · push_cast
    change |∑ q ∈ indexPairs m h, Signs.term ω q| ≤ _
    rw [Signs.ordered_sum]
    have hd : (((indexPairs m h).filter fun q ↦ q.1 = q.2).card : ℝ) ≤ 1 := by
      exact_mod_cast Signs.diag_card m h
    have hdn : (0 : ℝ) ≤ ((indexPairs m h).filter fun q ↦ q.1 = q.2).card :=
      Nat.cast_nonneg _
    obtain ⟨hl, hu⟩ := abs_lt.mp (hω h hh)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have he : indexPairs m h = ∅ := by
      ext q
      simp only [mem_indexPairs, notMem_empty, iff_false]
      omega
    rw [he, sum_empty, Int.cast_zero, abs_zero]
    positivity

end Erdos66
end

/- AlgebraPlane -/
section
/-!
Section 4.1. Ordered representations on one plane at a fixed residue of
the sum of the slope indices. The stored point is the first summand.
-/


open Finset Real

namespace Erdos66.Plane

variable {m h : ℕ}

def residues (m h : ℕ) : Finset (Fin m × Fin m) :=
  indexPairs m h ∪ indexPairs m (h + m)

@[simp] theorem mem_residues {q : Fin m × Fin m} :
    q ∈ residues m h ↔ q.1.val + q.2.val = h ∨ q.1.val + q.2.val = h + m := by
  simp [residues]

theorem residues_mod (hh : h < m) (q : Fin m × Fin m) :
    q ∈ residues m h ↔ (q.1.val + q.2.val) % m = h := by
  rw [mem_residues]
  by_cases hq : q.1.val + q.2.val < m
  · rw [Nat.mod_eq_of_lt hq]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem residues_swap {q : Fin m × Fin m} (hq : q ∈ residues m h) :
    q.swap ∈ residues m h := by
  simpa only [mem_residues, Prod.fst_swap, Prod.snd_swap, Nat.add_comm q.2.val] using hq

theorem fst_inj (m h : ℕ) : Set.InjOn Prod.fst (residues m h : Set (Fin m × Fin m)) := by
  intro q hq r hr he
  rw [mem_coe, mem_residues] at hq hr
  exact Prod.ext he (Fin.ext (by omega))

theorem snd_inj (m h : ℕ) : Set.InjOn Prod.snd (residues m h : Set (Fin m × Fin m)) := by
  intro q hq r hr he
  rw [mem_coe, mem_residues] at hq hr
  exact Prod.ext (Fin.ext (by omega)) he

theorem residues_card (hh : h < m) : (residues m h).card = m := by
  have he : (residues m h).image Prod.fst = univ := by
    apply eq_univ_of_forall
    intro i
    by_cases hi : i.val ≤ h
    · refine mem_image.mpr ⟨(i, ⟨h - i.val, by omega⟩), mem_residues.mpr (Or.inl ?_), rfl⟩
      dsimp
      omega
    · refine mem_image.mpr ⟨(i, ⟨h + m - i.val, by omega⟩), mem_residues.mpr (Or.inr ?_), rfl⟩
      dsimp
      omega
  rw [← card_image_of_injOn (fst_inj m h), he, card_univ, Fintype.card_fin]

theorem residues_diagonal (m h : ℕ) :
    ((residues m h).filter fun q ↦ q.1 = q.2).card ≤ 2 := by
  rw [residues, filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (Signs.diag_card m h)
    (Signs.diag_card m (h + m)))

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

def complete (u : Fin m → F) (i : Fin m) : Finset (F × F) :=
  univ.filter fun x ↦ x.2 = x.1 ^ 2 / u i

def ordinary (u : Fin m → F) (i : Fin m) : Finset (F × F) :=
  (complete u i).filter fun x ↦ x.1 ≠ 0

noncomputable def patch (z : Fin m × Fin m → F) (i : Fin m) : Finset (F × F) :=
  (univ.erase i).image fun j ↦ (0, Patch.value z (i, j))

noncomputable def support (u : Fin m → F) (z : Fin m × Fin m → F) (i : Fin m) :
    Finset (F × F) := ordinary u i ∪ patch z i

def reps (S : Finset (Fin m × Fin m)) (A B : Fin m → Finset (F × F)) (n : F × F) :
    Finset ((Fin m × Fin m) × (F × F)) :=
  (S ×ˢ univ).filter fun w ↦ w.2 ∈ A w.1.1 ∧ n - w.2 ∈ B w.1.2

variable {S : Finset (Fin m × Fin m)} {A B : Fin m → Finset (F × F)}
    {u : Fin m → F} {z : Fin m × Fin m → F} {i : Fin m} {x n : F × F}
    {w : (Fin m × Fin m) × (F × F)}

@[simp] theorem mem_complete : x ∈ complete u i ↔ x.2 = x.1 ^ 2 / u i := by
  simp [complete]

@[simp] theorem mem_ordinary :
    x ∈ ordinary u i ↔ x.2 = x.1 ^ 2 / u i ∧ x.1 ≠ 0 := by
  simp [ordinary]

omit [Fintype F] in
theorem mem_patch :
    x ∈ patch z i ↔ ∃ j, j ≠ i ∧ (0, Patch.value z (i, j)) = x := by
  simp [patch]

theorem mem_support : x ∈ support u z i ↔ x ∈ ordinary u i ∨ x ∈ patch z i := mem_union

@[simp] theorem mem_reps :
    w ∈ reps S A B n ↔ w.1 ∈ S ∧ w.2 ∈ A w.1.1 ∧ n - w.2 ∈ B w.1.2 := by
  simp [reps]

omit [Fintype F] in
theorem patch_fst (hx : x ∈ patch z i) : x.1 = 0 := by
  obtain ⟨_, _, rfl⟩ := mem_patch.mp hx
  rfl

theorem support_card (i : Fin m) (good : Patch.Good (fun i ↦ (u i)⁻¹) z) :
    (support u z i).card = Fintype.card F + m - 2 := by
  have ho : (ordinary u i).card = Fintype.card F - 1 := by
    have he : ordinary u i = (univ.erase (0 : F)).image (fun a ↦ (a, a ^ 2 / u i)) := by
      ext x
      rw [mem_ordinary, mem_image]
      constructor
      · rintro ⟨he, hn⟩
        exact ⟨x.1, mem_erase.mpr ⟨hn, mem_univ _⟩, Prod.ext rfl he.symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨rfl, (mem_erase.mp ha).1⟩
    rw [he, card_image_of_injective _ (fun _ _ e ↦ congrArg Prod.fst e),
      card_erase_of_mem (mem_univ _), card_univ]
  have hp : (patch z i).card = m - 1 := by
    have hin : Function.Injective (fun j ↦ ((0 : F), Patch.value z (i, j))) :=
      fun _ _ e ↦ congrArg Prod.snd (good.value_injective (congrArg Prod.snd e))
    rw [patch, card_image_of_injective _ hin, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  have dis : Disjoint (ordinary u i) (patch z i) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_ordinary.mp h₁).2 (patch_fst h₂)
  rw [support, card_union_of_disjoint dis, ho, hp]
  have := Fintype.card_pos (α := F)
  have hm := i.isLt
  omega

theorem ordinary_slope_unique (hinj : Function.Injective u)
    {i j : Fin m} (hi : x ∈ ordinary u i) (hj : x ∈ ordinary u j) : i = j := by
  obtain ⟨he, hn⟩ := mem_ordinary.mp hi
  apply hinj
  rw [div_eq_mul_inv] at he
  have e := (mem_ordinary.mp hj).1
  rw [div_eq_mul_inv] at e
  exact inv_injective (mul_left_cancel₀ (pow_ne_zero 2 hn) (he.symm.trans e))

omit [Fintype F] in
theorem patch_slope_unique (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    {i j : Fin m} (hi : x ∈ patch z i) (hj : x ∈ patch z j) : i = j := by
  obtain ⟨r, _, er⟩ := mem_patch.mp hi
  obtain ⟨s, _, es⟩ := mem_patch.mp hj
  exact congrArg Prod.fst (good.value_injective (congrArg Prod.snd (er.trans es.symm)))

theorem support_slope_unique (hinj : Function.Injective u)
    (good : Patch.Good (fun i ↦ (u i)⁻¹) z) {i j : Fin m}
    (hi : x ∈ support u z i) (hj : x ∈ support u z j) : i = j := by
  rcases mem_support.mp hi with hi | hi <;> rcases mem_support.mp hj with hj | hj
  · exact ordinary_slope_unique hinj hi hj
  · exact ((mem_ordinary.mp hi).2 (patch_fst hj)).elim
  · exact ((mem_ordinary.mp hj).2 (patch_fst hi)).elim
  · exact patch_slope_unique good hi hj

theorem complete_reps_card (S : Finset (Fin m × Fin m)) (u : Fin m → F) (a b : F) :
    (reps S (complete u) (complete u) (a, b)).card =
      ∑ q ∈ S, (univ.filter fun x : F ↦ x ^ 2 / u q.1 + (a - x) ^ 2 / u q.2 = b).card := by
  rw [← card_sigma]
  refine card_bij' (fun w _ ↦ ⟨w.1, w.2.1⟩)
    (fun w _ ↦ (w.1, w.2, w.2 ^ 2 / u w.1.1)) ?_ ?_ ?_ ?_
  · rintro ⟨q, x, y⟩ hw
    simp only [mem_reps, mem_complete, Prod.fst_sub, Prod.snd_sub] at hw
    obtain ⟨hq, rfl, hy⟩ := hw
    exact mem_sigma.mpr ⟨hq, mem_filter.mpr ⟨mem_univ _, add_comm _ _ |>.trans
      (sub_eq_iff_eq_add.mp hy).symm⟩⟩
  · rintro ⟨q, x⟩ hw
    obtain ⟨hq, hx⟩ := mem_sigma.mp hw
    exact mem_reps.mpr ⟨hq, mem_complete.mpr rfl, mem_complete.mpr
      (sub_eq_iff_eq_add.mpr ((mem_filter.mp hx).2.symm.trans (add_comm _ _)))⟩
  · intro w hw
    exact Prod.ext rfl (Prod.ext rfl (mem_complete.mp (mem_reps.mp hw).2.1).symm)
  · intro w _
    rfl

theorem rep_swap_card (A B : Fin m → Finset (F × F)) (n : F × F) (h : ℕ) :
    (reps (residues m h) A B n).card = (reps (residues m h) B A n).card := by
  refine card_bij' (fun w _ ↦ (w.1.swap, n - w.2)) (fun w _ ↦ (w.1.swap, n - w.2))
    ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
    exact mem_reps.mpr ⟨residues_swap e, hy, by rw [sub_sub_cancel]; exact hx⟩
  · intro w hw
    obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
    exact mem_reps.mpr ⟨residues_swap e, hy, by rw [sub_sub_cancel]; exact hx⟩
  · intro w _; simp
  · intro w _; simp

end Erdos66.Plane
end

/- AlgebraPlanePatch -/
section
/-!
Section 4.1. Exact accounting for the origin and the new points.
At every nonzero target at most two old pairs disappear, and the new
points add at most ten ordered pairs across all admissible index pairs.
-/


open Finset

namespace Erdos66.Plane

variable {m h : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {u : Fin m → F} {z : Fin m × Fin m → F}
    {i : Fin m} {x n : F × F} {B : Fin m → Finset (F × F)}

theorem complete_zero (hx : x ∈ complete u i) (he : x.1 = 0) : x = 0 := by
  exact Prod.ext he (by simpa [he] using mem_complete.mp hx)

theorem ordinary_of_complete (hx : x ∈ complete u i) (he : x ≠ 0) : x ∈ ordinary u i :=
  mem_ordinary.mpr ⟨mem_complete.mp hx, fun e ↦ he (complete_zero hx e)⟩

theorem delete_origins (hinj : Function.Injective u) (hn : n ≠ 0) (h : ℕ) :
    (reps (residues m h) (complete u) (complete u) n).card ≤
      (reps (residues m h) (ordinary u) (ordinary u) n).card + 2 := by
  let R := reps (residues m h) (complete u) (complete u) n
  let L := R.filter fun w ↦ w.2 = 0
  let U := R.filter fun w ↦ w.2 = n
  have hl : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    obtain ⟨hw, ew⟩ := mem_filter.mp hw
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    obtain ⟨sw, _, bw⟩ := mem_reps.mp hw
    obtain ⟨sv, _, bv⟩ := mem_reps.mp hv
    rw [ew, sub_zero] at bw
    rw [ev, sub_zero] at bv
    exact Prod.ext (snd_inj m h sw sv (ordinary_slope_unique hinj
      (ordinary_of_complete bw hn) (ordinary_of_complete bv hn))) (ew.trans ev.symm)
  have hu : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    obtain ⟨hw, ew⟩ := mem_filter.mp hw
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    obtain ⟨sw, bw, _⟩ := mem_reps.mp hw
    obtain ⟨sv, bv, _⟩ := mem_reps.mp hv
    rw [ew] at bw
    rw [ev] at bv
    exact Prod.ext (fst_inj m h sw sv (ordinary_slope_unique hinj
      (ordinary_of_complete bw hn) (ordinary_of_complete bv hn))) (ew.trans ev.symm)
  have hs : R ⊆ reps (residues m h) (ordinary u) (ordinary u) n ∪ (L ∪ U) := by
    intro w hw
    by_cases he : w.2 = 0
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hw, he⟩))))
    by_cases hf : w.2 = n
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hw, hf⟩))))
    obtain ⟨s, a, b⟩ := mem_reps.mp hw
    exact mem_union.mpr (Or.inl (mem_reps.mpr
      ⟨s, ordinary_of_complete a he, ordinary_of_complete b (sub_ne_zero.mpr (Ne.symm hf))⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le L U).trans (Nat.add_le_add hl hu)) _))

theorem patch_summand_inj (good : Patch.Good (fun i ↦ (u i)⁻¹) z) (h : ℕ)
    (B : Fin m → Finset (F × F)) (n : F × F) :
    Set.InjOn Prod.snd (reps (residues m h) (patch z) B n :
      Set ((Fin m × Fin m) × (F × F))) := by
  intro w hw v hv he
  obtain ⟨sw, aw, _⟩ := mem_reps.mp hw
  obtain ⟨sv, av, _⟩ := mem_reps.mp hv
  rw [he] at aw
  exact Prod.ext (fst_inj m h sw sv (patch_slope_unique good aw av)) he

theorem patch_ordinary_card (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (h : ℕ) (n : F × F) :
    (reps (residues m h) (patch z) (ordinary u) n).card ≤ 4 := by
  let Q := univ.filter fun q : Fin m × Fin m ↦
    ∃ i, Patch.value z q + n.1 ^ 2 * (u i)⁻¹ = n.2
  have hq : Q.card ≤ 4 := good.ordinary_bound (n.1 ^ 2) n.2 Q
    (fun _ he ↦ (mem_filter.mp he).2)
  let f := fun q ↦ ((0 : F), Patch.value z q)
  refine (card_le_card_of_injOn (t := Q.image f) Prod.snd ?_
    (patch_summand_inj good h (ordinary u) n)).trans (card_image_le.trans hq)
  intro w hw
  obtain ⟨_, ha, hb⟩ := mem_reps.mp hw
  obtain ⟨j, _, e⟩ := mem_patch.mp ha
  have hy := (mem_ordinary.mp hb).1
  rw [← e, Prod.snd_sub, Prod.fst_sub, sub_zero, div_eq_mul_inv] at hy
  exact mem_image.mpr ⟨(w.1.1, j), mem_filter.mpr ⟨mem_univ _, w.1.2,
    (add_comm _ _).trans (sub_eq_iff_eq_add.mp hy).symm⟩, e⟩

theorem patch_patch_card (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (h : ℕ) (hn : n ≠ 0) :
    (reps (residues m h) (patch z) (patch z) n).card ≤ 2 := by
  by_cases hfst : n.1 = 0
  · have hsnd : n.2 ≠ 0 := fun he ↦ hn (Prod.ext hfst he)
    let Q := univ.filter fun q : Fin m × Fin m ↦
      ∃ r, Patch.value z q + Patch.value z r = n.2
    have hq : Q.card ≤ 2 := good.vertical_bound n.2 hsnd Q (fun _ he ↦ (mem_filter.mp he).2)
    let f := fun q ↦ ((0 : F), Patch.value z q)
    refine (card_le_card_of_injOn (t := Q.image f) Prod.snd ?_
      (patch_summand_inj good h (patch z) n)).trans (card_image_le.trans hq)
    intro w hw
    obtain ⟨_, ha, hb⟩ := mem_reps.mp hw
    obtain ⟨j, _, e⟩ := mem_patch.mp ha
    obtain ⟨l, _, e'⟩ := mem_patch.mp hb
    rw [← e] at e'
    have he : n.2 - Patch.value z (w.1.1, j) = Patch.value z (w.1.2, l) :=
      congrArg Prod.snd e'.symm
    exact mem_image.mpr ⟨(w.1.1, j), mem_filter.mpr ⟨mem_univ _, (w.1.2, l),
      (add_comm _ _).trans (sub_eq_iff_eq_add.mp he).symm⟩, e⟩
  · have he : reps (residues m h) (patch z) (patch z) n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨_, ha, hb⟩ := mem_reps.mp hw
      exact hfst ((sub_eq_zero.mp (patch_fst hb)).trans (patch_fst ha))
    simp [he]

theorem support_nonzero_upper (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (h : ℕ) (hn : n ≠ 0) :
    (reps (residues m h) (support u z) (support u z) n).card ≤
      (reps (residues m h) (complete u) (complete u) n).card + 10 := by
  let S := residues m h
  let C := complete u
  let O := ordinary u
  let P := patch z
  have hs : reps S (support u z) (support u z) n ⊆
      reps S C C n ∪ ((reps S P O n ∪ reps S O P n) ∪ reps S P P n) := by
    intro w hw
    obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
    simp only [mem_union, mem_reps]
    rcases mem_support.mp hx with hx | hx <;> rcases mem_support.mp hy with hy | hy
    · exact Or.inl ⟨e, (mem_filter.mp hx).1, (mem_filter.mp hy).1⟩
    · exact Or.inr (Or.inl (Or.inr ⟨e, hx, hy⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨e, hx, hy⟩))
    · exact Or.inr (Or.inr ⟨e, hx, hy⟩)
  have hl := patch_ordinary_card good h n
  have hr : (reps S O P n).card ≤ 4 := (rep_swap_card O P n h).le.trans hl
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hl hr)) (patch_patch_card good h hn))) _))

theorem support_nonzero_lower (hinj : Function.Injective u)
    (z : Fin m × Fin m → F) (h : ℕ) (hn : n ≠ 0) :
    (reps (residues m h) (complete u) (complete u) n).card ≤
      (reps (residues m h) (support u z) (support u z) n).card + 2 := by
  apply (delete_origins hinj hn h).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro w hw
  obtain ⟨e, hx, hy⟩ := mem_reps.mp hw
  exact mem_reps.mpr ⟨e, mem_support.mpr (Or.inl hx), mem_support.mpr (Or.inl hy)⟩

theorem support_zero_mem (good : Patch.Good (fun i ↦ (u i)⁻¹) z) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (q : Fin m × Fin m) (x : F × F) :
    (q, x) ∈ reps (residues m h) (support u z) (support u z) 0 ↔
      q ∈ residues m h ∧ q.1 ≠ q.2 ∧ x = (0, Patch.value z q) := by
  rw [mem_reps]
  constructor
  · rintro ⟨hq, hx, hy⟩
    change x ∈ support u z q.1 at hx
    change 0 - x ∈ support u z q.2 at hy
    rcases mem_support.mp hx with hx | hx <;> rcases mem_support.mp hy with hy | hy
    · obtain ⟨ex, nx⟩ := mem_ordinary.mp hx
      have ey := (mem_ordinary.mp hy).1
      have he : x.1 ^ 2 / u q.1 + (0 - x.1) ^ 2 / u q.2 = 0 := by
        rw [← ex]
        change 0 - x.2 = (0 - x.1) ^ 2 / u q.2 at ey
        rw [← ey, zero_sub, add_neg_cancel]
      have hd := (parabola_discriminant (hu _) (hu _) (hH q.1 q.2) rfl 0 0 x.1).mp he
      have hh := div_ne_zero (mul_ne_zero (hH q.1 q.2) nx) (hu q.1)
      simp only [sub_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sq_eq_zero_iff] at hd
      exact (hh hd).elim
    · have he : 0 - x.1 = 0 := patch_fst hy
      exact ((mem_ordinary.mp hx).2 (sub_eq_zero.mp he).symm).elim
    · have he : 0 - x.1 ≠ 0 := (mem_ordinary.mp hy).2
      exact (he (by rw [patch_fst hx, sub_zero])).elim
    · obtain ⟨j, hj, e⟩ := mem_patch.mp hx
      obtain ⟨l, _, e'⟩ := mem_patch.mp hy
      rw [← e] at e'
      have ep : 0 - Patch.value z (q.1, j) = Patch.value z (q.2, l) :=
        congrArg Prod.snd e'.symm
      have hs := (good.zero_iff (q.1, j) (q.2, l) hj.symm).mp
        ((add_comm _ _).trans (sub_eq_iff_eq_add.mp ep).symm)
      have ej : j = q.2 := (congrArg Prod.fst hs).symm
      subst j
      exact ⟨hq, hj.symm, e.symm⟩
  · rintro ⟨hq, hne, rfl⟩
    refine ⟨hq, mem_support.mpr (Or.inr (mem_patch.mpr ⟨q.2, hne.symm, rfl⟩)),
      mem_support.mpr (Or.inr (mem_patch.mpr ⟨q.1, hne, ?_⟩))⟩
    change (0, Patch.value z q.swap) = 0 - ((0 : F), Patch.value z q)
    rw [Patch.value_swap z q hne, zero_sub]
    exact Prod.ext (neg_zero.symm) rfl

theorem support_zero_card (good : Patch.Good (fun i ↦ (u i)⁻¹) z) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (h : ℕ) :
    (reps (residues m h) (support u z) (support u z) 0).card =
      ((residues m h).filter fun q ↦ q.1 ≠ q.2).card := by
  refine card_bij' (fun w _ ↦ w.1) (fun q _ ↦ (q, 0, Patch.value z q)) ?_ ?_ ?_ ?_
  · rintro ⟨q, x⟩ hw
    obtain ⟨hq, hne, _⟩ := (support_zero_mem good hu hH q x).mp hw
    exact mem_filter.mpr ⟨hq, hne⟩
  · intro q hq
    exact (support_zero_mem good hu hH q _).mpr
      ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2, rfl⟩
  · rintro ⟨q, x⟩ hw
    exact Prod.ext rfl ((support_zero_mem good hu hH q x).mp hw).2.2.symm
  · intro q _
    rfl

end Erdos66.Plane
end

/- AlgebraPlaneFlat -/
section
/-!
Section 4.1. A uniform bound for the ordered sum count, with one sign string
governing both possible integer sums of indices and every planar target.
-/


open Finset Real

namespace Erdos66.Plane

variable {m h : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {u : Fin m → F} {z : Fin m × Fin m → F} {t₀ : F}

omit [DecidableEq F] [Fintype F] in
theorem slope_sum (hs : ∀ i, u i = t₀ + i.val) {q : Fin m × Fin m}
    (hq : q ∈ indexPairs m h) : u q.1 + u q.2 = t₀ + t₀ + h := by
  rw [hs, hs, ← mem_indexPairs.mp hq, Nat.cast_add]
  ring

private theorem char_abs (x : F) : |(quadraticChar F x : ℝ)| ≤ 1 := by
  by_cases e : x = 0
  · simp [e]
  rcases quadraticChar_dichotomy e with h | h <;> simp [h]

theorem complete_index_error (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m)) (h : ℕ) (n : F × F) :
    |((reps (indexPairs m h) (complete u) (complete u) n).card : ℝ) -
      (indexPairs m h).card| ≤ 1 + 4 * √((m : ℝ) * log m) := by
  obtain ⟨a, b⟩ := n
  rcases (indexPairs m h).eq_empty_or_nonempty with he | ⟨q, hq⟩
  · rw [complete_reps_card, he, sum_empty, card_empty, Nat.cast_zero, sub_zero, abs_zero]
    positivity
  have hn : t₀ + t₀ + (h : F) ≠ 0 := by
    rw [← slope_sum hs hq]
    exact hH _ _
  have hc : ((reps (indexPairs m h) (complete u) (complete u) (a, b)).card : ℤ) =
      ((indexPairs m h).card : ℤ) + (∑ q ∈ indexPairs m h,
        quadraticChar F (u q.1) * quadraticChar F (u q.2)) *
        quadraticChar F ((t₀ + t₀ + h) * b - a ^ 2) := by
    rw [complete_reps_card, Nat.cast_sum]
    exact parabola_fixed_sum hF (indexPairs m h) (fun q ↦ u q.1) (fun q ↦ u q.2) hn
      (fun _ hr ↦ ⟨hu _, hu _, slope_sum hs hr⟩) a b
  have hc' := congrArg (Int.cast (R := ℝ)) hc
  rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, Int.cast_mul] at hc'
  rw [hc', add_sub_cancel_left, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (char_abs _)).trans (bal h)

theorem index_disjoint (hh : h < m) :
    Disjoint (indexPairs m h) (indexPairs m (h + m)) := by
  apply disjoint_left.mpr
  intro q hq he
  rw [mem_indexPairs] at hq he
  omega

theorem split_reps {A B : Fin m → Finset (F × F)} (hh : h < m) (n : F × F) :
    (reps (residues m h) A B n).card =
      (reps (indexPairs m h) A B n).card + (reps (indexPairs m (h + m)) A B n).card := by
  have hs : reps (residues m h) A B n =
      reps (indexPairs m h) A B n ∪ reps (indexPairs m (h + m)) A B n := by
    ext w
    simp only [mem_reps, residues, mem_union, or_and_right]
  rw [hs, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hw hv ↦ disjoint_left.mp (index_disjoint hh)
    (mem_reps.mp hw).1 (mem_reps.mp hv).1

theorem complete_residue_error (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m)) (hh : h < m) (n : F × F) :
    |((reps (residues m h) (complete u) (complete u) n).card : ℝ) - m| ≤
      2 + 8 * √((m : ℝ) * log m) := by
  have hsum : (indexPairs m h).card + (indexPairs m (h + m)).card = m :=
    (card_union_of_disjoint (index_disjoint hh)).symm.trans (residues_card hh)
  have hc := congrArg (Nat.cast (R := ℝ)) hsum
  rw [Nat.cast_add] at hc
  rw [split_reps hh, Nat.cast_add]
  obtain ⟨h₁, h₂⟩ := abs_le.mp (complete_index_error hF hs hu hH bal h n)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (complete_index_error hF hs hu hH bal (h + m) n)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The uniform planar count, with explicit constants and the patch at zero. -/
theorem planar_bound (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0) (hinj : Function.Injective u)
    (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m)) (hh : h < m) (n : F × F) :
    |((reps (residues m h) (support u z) (support u z) n).card : ℝ) - m| ≤
      14 + 8 * √((m : ℝ) * log m) := by
  by_cases hn : n = 0
  · subst n
    rw [support_zero_card good hu hH]
    have hc := card_filter_add_card_filter_not (s := residues m h) (fun q ↦ q.1 = q.2)
    rw [residues_card hh] at hc
    have he := congrArg (Nat.cast (R := ℝ)) hc
    rw [Nat.cast_add] at he
    have hd : (((residues m h).filter fun q ↦ q.1 = q.2).card : ℝ) ≤ 2 := by
      exact_mod_cast residues_diagonal m h
    have hpos : (0 : ℝ) ≤ ((residues m h).filter fun q ↦ q.1 = q.2).card :=
      Nat.cast_nonneg _
    have hrt := sqrt_nonneg ((m : ℝ) * log m)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hupp : ((reps (residues m h) (support u z) (support u z) n).card : ℝ) ≤
        (reps (residues m h) (complete u) (complete u) n).card + (10 : ℝ) := by
      exact_mod_cast support_nonzero_upper good h hn
    have hlow : ((reps (residues m h) (complete u) (complete u) n).card : ℝ) ≤
        (reps (residues m h) (support u z) (support u z) n).card + (2 : ℝ) := by
      exact_mod_cast support_nonzero_lower hinj z h hn
    obtain ⟨hl, hr⟩ := abs_le.mp (complete_residue_error hF hs hu hH bal hh n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos66.Plane
end

/- AlgebraLabels -/
section
/-!
Section 4.1. A patch label identifies the point. Two ordinary solutions
sharing an index pair may collide only at two opposite normalized roots.
-/


open Finset

namespace Erdos66.Plane

variable {m k : ℕ} {F ι : Type*} [Field F] [DecidableEq F]

abbrev Row (m : ℕ) (F : Type*) := (Fin m × Fin m) × (F × F)
abbrev Label (m : ℕ) (F ι : Type*) := Fin m × (F ⊕ ι)

def label (u : Fin m → F) (C : F → ι) (i : Fin m) (x : F × F) : Label m F ι :=
  (i, if x.1 = 0 then .inl x.2 else .inr (C (x.1 / u i)))

def pairLabel (u : Fin m → F) (C : F → ι) (n : F × F) (w : Row m F) :
    Label m F ι × Label m F ι :=
  (label u C w.1.1 w.2, label u C w.1.2 (n - w.2))

variable {u : Fin m → F} {z : Fin m × Fin m → F} {C : F → ι}
    {i j : Fin m} {x y n : F × F} {w v : Row m F}

theorem label_distinct (hne : x ≠ y) (he : label u C i x = label u C j y) :
    x.1 ≠ 0 ∧ y.1 ≠ 0 ∧ C (x.1 / u i) = C (y.1 / u j) := by
  by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
  · simp only [label, hx, hy, ite_true, Prod.mk.injEq, Sum.inl.injEq] at he
    exact (hne (Prod.ext (hx.trans hy.symm) he.2)).elim
  · simp [label, hx, hy] at he
  · simp [label, hx, hy] at he
  · refine ⟨hx, hy, ?_⟩
    simpa only [label, hx, hy, ite_false, Sum.inr.injEq] using (Prod.mk.inj he).2

theorem label_fixes_index (he : pairLabel u C n w = pairLabel u C n v) : w.1 = v.1 :=
  congrArg (fun l ↦ (l.1.1, l.2.1)) he

variable [Fintype F] {S : Finset (Fin m × Fin m)}

theorem label_card [Fintype ι] [DecidableEq ι] (u : Fin m → F) (z : Fin m × Fin m → F)
    (C : F → ι) :
    (univ.biUnion fun i ↦ (support u z i).image (label u C i)).card ≤
      m * (m - 1 + Fintype.card ι) := by
  have hi (i : Fin m) : ((support u z i).image (label u C i)).card ≤
      m - 1 + Fintype.card ι := by
    let P := (univ.erase i).image (fun j ↦ ((i, Sum.inl (Patch.value z (i, j))) : Label m F ι))
    let O := univ.image (fun c : ι ↦ ((i, Sum.inr c) : Label m F ι))
    have hsub : (support u z i).image (label u C i) ⊆ P ∪ O := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      rcases mem_support.mp hx with hx | hx
      · exact mem_union.mpr (Or.inr (mem_image.mpr
          ⟨C (x.1 / u i), mem_univ _, by simp [label, (mem_ordinary.mp hx).2]⟩))
      · obtain ⟨j, hj, rfl⟩ := mem_patch.mp hx
        exact mem_union.mpr (Or.inl (mem_image.mpr
          ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, by simp [label]⟩))
    refine (card_le_card hsub).trans ((card_union_le P O).trans
      (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)))
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · rw [card_univ]
  simpa only [card_univ, Fintype.card_fin] using
    card_biUnion_le_card_mul univ (fun i ↦ (support u z i).image (label u C i))
      (m - 1 + Fintype.card ι) (fun i _ ↦ hi i)

theorem collision_ordinary (hw : w ∈ reps S (support u z) (support u z) n)
    (hne : w ≠ v) (he : pairLabel u C n w = pairLabel u C n v) :
    w.2 ∈ ordinary u w.1.1 ∧ n - w.2 ∈ ordinary u w.1.2 := by
  have hxy : w.2 ≠ v.2 := fun h ↦ hne (Prod.ext (label_fixes_index he) h)
  have hyx : n - w.2 ≠ n - v.2 := fun h ↦ hxy (sub_right_inj.mp h)
  have hx := (label_distinct hxy (Prod.mk.inj he).1).1
  have hy := (label_distinct hyx (Prod.mk.inj he).2).1
  obtain ⟨_, hx', hy'⟩ := mem_reps.mp hw
  exact ⟨(mem_support.mp hx').resolve_right (fun hp ↦ hx (patch_fst hp)),
    (mem_support.mp hy').resolve_right (fun hp ↦ hy (patch_fst hp))⟩

private theorem ordinary_equation (hx : w.2 ∈ ordinary u w.1.1)
    (hy : n - w.2 ∈ ordinary u w.1.2) :
    w.2.1 ^ 2 / u w.1.1 + (n.1 - w.2.1) ^ 2 / u w.1.2 = n.2 := by
  have e : n.2 - w.2.2 = (n.1 - w.2.1) ^ 2 / u w.1.2 := (mem_ordinary.mp hy).1
  rw [← (mem_ordinary.mp hx).1, ← e, add_sub_cancel]

theorem fixed_index_two (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (q : Fin m × Fin m) (n : F × F)
    (s : Finset (Row m F)) (hs : ∀ w ∈ s, w.1 = q ∧
      w.2 ∈ ordinary u w.1.1 ∧ n - w.2 ∈ ordinary u w.1.2) : s.card ≤ 2 := by
  have hc := parabola_card_le_two hF (hu _) (hu _) (hH q.1 q.2) rfl n.1 n.2
  refine le_trans ?_ hc
  apply card_le_card_of_injOn (fun w ↦ w.2.1)
  · intro w hw
    obtain ⟨e, hx, hy⟩ := hs w hw
    rw [← e]
    exact mem_filter.mpr ⟨mem_univ _, ordinary_equation hx hy⟩
  · intro w hw v hv h
    obtain ⟨ew, hx, _⟩ := hs w hw
    obtain ⟨ev, hy, _⟩ := hs v hv
    have e := ew.trans ev.symm
    refine Prod.ext e (Prod.ext h ?_)
    change w.2.1 = v.2.1 at h
    rw [(mem_ordinary.mp hx).1, (mem_ordinary.mp hy).1, e, h]

variable [DecidableEq ι]

/-- Maximum weight of a planar ordered label pair. -/
theorem label_weight (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (S : Finset (Fin m × Fin m))
    (z : Fin m × Fin m → F) (C : F → ι) (n : F × F) (L : Label m F ι × Label m F ι) :
    ((reps S (support u z) (support u z) n).filter fun w ↦ pairLabel u C n w = L).card ≤ 2 := by
  let T := (reps S (support u z) (support u z) n).filter fun w ↦ pairLabel u C n w = L
  by_cases hc : T.card ≤ 1
  · exact hc.trans (by decide)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge hc)
  apply fixed_index_two hF hu hH (L.1.1, L.2.1) n
  intro w hw
  obtain ⟨hr, he⟩ := mem_filter.mp hw
  refine ⟨congrArg (fun l ↦ (l.1.1, l.2.1)) he, ?_⟩
  by_cases hwa : w = a
  · exact collision_ordinary hr (fun e ↦ hab (hwa.symm.trans e))
      (he.trans (mem_filter.mp hb).2.symm)
  · exact collision_ordinary hr hwa (he.trans (mem_filter.mp ha).2.symm)

noncomputable def repeated (S : Finset (Fin m × Fin m)) (u : Fin m → F)
    (z : Fin m × Fin m → F) (C : F → ι) (n : F × F) : Finset (Row m F) :=
  let R := reps S (support u z) (support u z) n
  R.filter fun w ↦ ∃ v ∈ R, w ≠ v ∧ pairLabel u C n w = pairLabel u C n v

theorem mem_repeated : w ∈ repeated S u z C n ↔
    w ∈ reps S (support u z) (support u z) n ∧
      ∃ v ∈ reps S (support u z) (support u z) n,
        w ≠ v ∧ pairLabel u C n w = pairLabel u C n v := mem_filter

theorem repeated_card_le_twice (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (S : Finset (Fin m × Fin m))
    (z : Fin m × Fin m → F) (C : F → ι) (n : F × F) :
    (repeated S u z C n).card ≤ ((repeated S u z C n).image Prod.fst).card * 2 := by
  let T := repeated S u z C n
  calc
    _ = ∑ q ∈ T.image Prod.fst, (T.filter fun w ↦ w.1 = q).card :=
      card_eq_sum_card_image Prod.fst T
    _ ≤ ∑ _ ∈ T.image Prod.fst, 2 := by
      refine sum_le_sum fun q _ ↦ fixed_index_two hF hu hH q n _ ?_
      intro w hw
      obtain ⟨hw, he⟩ := mem_filter.mp hw
      obtain ⟨hr, v, _, hne, hc⟩ := mem_repeated.mp hw
      exact ⟨he, collision_ordinary hr hne hc⟩
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- All radii at a fixed integer index sum have squares proportional to v/u.
The proportionality factor is allowed to depend on the target. -/
def Separated (u : Fin m → F) (C : F → ι) (k : ℕ) : Prop :=
  ∀ (j : ℕ) (T : Finset (Fin m × Fin m)), T ⊆ indexPairs m j →
    ∀ (d t : F) (r : Fin m × Fin m → F),
      (∀ q ∈ T, r q ≠ 0 ∧ (r q) ^ 2 = (u q.2 / u q.1) * d) →
      (∀ q ∈ T, C (t + r q) = C (t - r q)) → T.card < k

private theorem repeated_radius {H : F} (hu : ∀ i, u i ≠ 0) (hH : H ≠ 0)
    (hw : w ∈ repeated S u z C n) (hs : u w.1.1 + u w.1.2 = H) :
    ∃ r : F, (r ≠ 0 ∧ r ^ 2 = (u w.1.2 / u w.1.1) * ((H * n.2 - n.1 ^ 2) / H ^ 2)) ∧
      C (n.1 / H + r) = C (n.1 / H - r) := by
  obtain ⟨hr, v, hv, hne, he⟩ := mem_repeated.mp hw
  have hq := label_fixes_index he
  have hxy : w.2 ≠ v.2 := fun e ↦ hne (Prod.ext hq e)
  have hc := (label_distinct hxy (Prod.mk.inj he).1).2.2
  obtain ⟨hwx, hwy⟩ := collision_ordinary hr hne he
  obtain ⟨hvx, hvy⟩ := collision_ordinary hv hne.symm he.symm
  rw [← hq] at hvx hvy hc
  have hneq : w.2.1 ≠ v.2.1 := by
    intro e
    exact hxy (Prod.ext e (by rw [(mem_ordinary.mp hwx).1, (mem_ordinary.mp hvx).1, e]))
  have ey : v.2.1 ^ 2 / u w.1.1 + (n.1 - v.2.1) ^ 2 / u w.1.2 = n.2 := by
    rw [← (mem_ordinary.mp hvx).1, ← show n.2 - v.2.2 =
      (n.1 - v.2.1) ^ 2 / u w.1.2 from (mem_ordinary.mp hvy).1, add_sub_cancel]
  obtain ⟨hneg, hn⟩ := parabola_pair_symmetric (hu _) (hu _) hH hs hneq
    (ordinary_equation hwx hwy) ey
  refine ⟨w.2.1 / u w.1.1 - n.1 / H, ⟨hn, ?_⟩, ?_⟩
  · rw [← mul_div_assoc]
    exact (parabola_normalized_square (hu _) (hu _) hH hs _ _ _).mp
      (ordinary_equation hwx hwy)
  · have hright : n.1 / H - (w.2.1 / u w.1.1 - n.1 / H) = v.2.1 / u w.1.1 := by
      rw [sub_eq_add_neg, ← hneg]
      ring
    rw [hright, add_sub_cancel]
    exact hc

private theorem repeated_index_lt {t₀ : F} (sep : Separated u C k)
    (hs : ∀ i, u i = t₀ + i.val) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (j : ℕ)
    (T : Finset (Fin m × Fin m)) (hT : T ⊆ indexPairs m j)
    (hrep : T ⊆ (repeated S u z C n).image Prod.fst) : T.card < k := by
  let H := t₀ + t₀ + j
  have hr (q : Fin m × Fin m) (hq : q ∈ T) :
      ∃ r : F, (r ≠ 0 ∧ r ^ 2 = (u q.2 / u q.1) * ((H * n.2 - n.1 ^ 2) / H ^ 2)) ∧
        C (n.1 / H + r) = C (n.1 / H - r) := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (hrep hq)
    have e : u w.1.1 + u w.1.2 = H := slope_sum hs (hT hq)
    exact repeated_radius hu (e ▸ hH w.1.1 w.1.2) hw e
  choose! r hr₁ hr₂ using hr
  exact sep j T hT ((H * n.2 - n.1 ^ 2) / H ^ 2) (n.1 / H) r hr₁ hr₂

/-- A collision forces a nonzero discriminant, so all colliding slope pairs
with the same integer index sum already belong to one quadratic sign class.
This yields the factor four, sufficient for the manuscript's factor eight. -/
theorem repeated_mass {t₀ : F} (sep : Separated u C k)
    (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0)
    (z : Fin m × Fin m → F) (h : ℕ) (n : F × F) :
    (repeated (residues m h) u z C n).card ≤ 4 * (k - 1) := by
  let T := (repeated (residues m h) u z C n).image Prod.fst
  have hT : T ⊆ (T ∩ indexPairs m h) ∪ (T ∩ indexPairs m (h + m)) := by
    intro q hq
    obtain ⟨w, hw, e⟩ := mem_image.mp hq
    have hm := (mem_reps.mp (mem_repeated.mp hw).1).1
    rw [e] at hm
    exact mem_union.mpr ((mem_union.mp hm).imp
      (fun a ↦ mem_inter.mpr ⟨hq, a⟩) (fun b ↦ mem_inter.mpr ⟨hq, b⟩))
  have h₁ := repeated_index_lt sep hs hu hH h (T ∩ indexPairs m h)
    inter_subset_right (inter_subset_left (s₁ := T))
  have h₂ := repeated_index_lt sep hs hu hH (h + m) (T ∩ indexPairs m (h + m))
    inter_subset_right (inter_subset_left (s₁ := T))
  have hc := (card_le_card hT).trans (card_union_le _ _)
  apply (repeated_card_le_twice hF hu hH _ _ _ _).trans
  change T.card * 2 ≤ 4 * (k - 1)
  omega

end Erdos66.Plane
end

/- AlgebraLines -/
section
/-! Section 4.1. The two inputs to the projection bound, uniform in all translations. -/


open Finset

namespace Erdos66.Plane

variable {m : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {u : Fin m → F} {i : Fin m} {a b : F × F}

private theorem chord {r s : F} (hi : u i ≠ 0) (hrs : r ≠ s)
    (hr : a + r • b ∈ ordinary u i) (hs : a + s • b ∈ ordinary u i) :
    b.2 * u i = (2 * a.1 + (r + s) * b.1) * b.1 := by
  have er : (a.2 + r * b.2) * u i = (a.1 + r * b.1)^2 :=
    (eq_div_iff hi).mp (mem_ordinary.mp hr).1
  have es : (a.2 + s * b.2) * u i = (a.1 + s * b.1)^2 :=
    (eq_div_iff hi).mp (mem_ordinary.mp hs).1
  apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
  linear_combination er - es

theorem ordinary_line_card (hi : u i ≠ 0) (a b : F × F) (hb : b ≠ 0) :
    (univ.filter fun t : F ↦ a + t • b ∈ ordinary u i).card ≤ 2 := by
  by_contra! hc
  obtain ⟨r, s, t, hr, hs, ht, hrs, hrt, hst⟩ := two_lt_card_iff.mp hc
  have er := chord hi hrs (mem_filter.mp hr).2 (mem_filter.mp hs).2
  have es := chord hi hrt (mem_filter.mp hr).2 (mem_filter.mp ht).2
  have e : b.1 ^ 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hst)
    linear_combination es - er
  have he := sq_eq_zero_iff.mp e
  rw [he, mul_zero] at er
  exact hb (Prod.ext he ((mul_eq_zero.mp er).resolve_right hi))

omit [Fintype F] in
theorem patch_card_le (z : Fin m × Fin m → F) (i : Fin m) : (patch z i).card ≤ m - 1 := by
  unfold patch
  refine card_image_le.trans ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem support_line_card (hi : u i ≠ 0) (z : Fin m × Fin m → F) (a b : F × F)
    (hb : b ≠ 0) :
    (univ.filter fun t : F ↦ a + t • b ∈ support u z i).card ≤ m + 1 := by
  have hp : (univ.filter fun t : F ↦ a + t • b ∈ patch z i).card ≤ m - 1 := by
    refine (card_le_card_of_injOn (t := patch z i) (fun t ↦ a + t • b)
      (fun _ h ↦ (mem_filter.mp h).2) ?_).trans (patch_card_le z i)
    exact fun _ _ _ _ e ↦ smul_left_injective F hb (add_left_cancel e)
  have hsub : (univ.filter fun t : F ↦ a + t • b ∈ support u z i) ⊆
      (univ.filter fun t : F ↦ a + t • b ∈ ordinary u i) ∪
      (univ.filter fun t : F ↦ a + t • b ∈ patch z i) := by
    intro t ht
    simpa only [mem_union, mem_filter, mem_univ, true_and] using
      mem_support.mp (mem_filter.mp ht).2
  have hm := i.isLt
  refine (card_le_card hsub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (ordinary_line_card hi a b hb) hp).trans ?_))
  omega

theorem union_line_card (hu : ∀ i, u i ≠ 0) (z : Fin m × Fin m → F)
    (a b : F × F) (hb : b ≠ 0) :
    (univ.filter fun t : F ↦ a + t • b ∈ univ.biUnion (support u z)).card ≤ m * (m + 1) := by
  let T := fun i ↦ univ.filter fun t : F ↦ a + t • b ∈ support u z i
  have hsub : (univ.filter fun t : F ↦ a + t • b ∈ univ.biUnion (support u z)) ⊆
      univ.biUnion T := by
    intro t ht
    obtain ⟨i, hi, hmem⟩ := mem_biUnion.mp (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
  have hbound := card_biUnion_le_card_mul univ T (m + 1)
    (fun i _ ↦ support_line_card (hu i) z a b hb)
  rw [card_univ, Fintype.card_fin] at hbound
  exact (card_le_card hsub).trans hbound

theorem union_card (u : Fin m → F) (z : Fin m × Fin m → F) :
    (univ.biUnion (support u z)).card ≤ m * (m + 1) * Fintype.card F := by
  have hc (i : Fin m) : (support u z i).card ≤ (m + 1) * Fintype.card F := by
    have ho : (ordinary u i).card ≤ Fintype.card F := by
      rw [← card_univ]
      apply card_le_card_of_injOn Prod.fst (fun _ _ ↦ mem_univ _)
      intro x hx y hy e
      exact Prod.ext e (by rw [(mem_ordinary.mp hx).1, e, (mem_ordinary.mp hy).1])
    have hm : m ≤ m * Fintype.card F := Nat.le_mul_of_pos_right _ Fintype.card_pos
    unfold support
    refine (card_union_le _ _).trans ((Nat.add_le_add ho (patch_card_le z i)).trans ?_)
    rw [Nat.add_mul, one_mul]
    omega
  have hbound := card_biUnion_le_card_mul univ (support u z) ((m + 1) * Fintype.card F)
    (fun i _ ↦ hc i)
  rw [card_univ, Fintype.card_fin, ← mul_assoc] at hbound
  exact hbound

end Erdos66.Plane
end

/- AlgebraChart -/
section
/-!
Sections 3–4.1. The finite plane data used by projection and mixed-radix
counting. Label values may be natural numbers. Only labels used by a point
in its own class count toward the cardinality.
-/


namespace Erdos66.Plane

open Finset

structure Chart (m : ℕ) (F : Type*) [Field F] [DecidableEq F] [Fintype F] where
  E : Fin m → Finset (F × F)
  label : Fin m → (F × F) → ℕ

namespace Chart

variable {m : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]

def rows (A : Chart m F) (h : ℕ) (n : F × F) : Finset (Row m F) :=
  reps (residues m h) A.E A.E n

def code (A : Chart m F) (n : F × F) (w : Row m F) : ℕ × ℕ :=
  (A.label w.1.1 w.2, A.label w.1.2 (n - w.2))

def repeated (A : Chart m F) (h : ℕ) (n : F × F) : Finset (Row m F) :=
  (A.rows h n).filter fun w ↦ ∃ v ∈ A.rows h n, v ≠ w ∧ A.code n v = A.code n w

def labels (A : Chart m F) : Finset ℕ :=
  univ.biUnion fun i ↦ (A.E i).image (A.label i)

def domain (A : Chart m F) : Finset (F × F) := univ.biUnion A.E

structure Good (A : Chart m F) (ε : ℝ) : Prop where
  pos : 0 < m
  card : ∀ i, (A.E i).card = Fintype.card F + m - 2
  flat : ∀ h : ℕ, h < m → ∀ n : F × F,
    |((A.rows h n).card : ℝ) - m| ≤ ε * m
  weight : ∀ h : ℕ, h < m → ∀ (n : F × F) (b : ℕ × ℕ),
    ((A.rows h n).filter fun w ↦ A.code n w = b).card ≤ 2
  mass : ∀ h : ℕ, h < m → ∀ n : F × F, ((A.repeated h n).card : ℝ) ≤ ε * m
  total : A.domain.card ≤ m * (m + 1) * Fintype.card F
  line : ∀ a b : F × F, b ≠ 0 →
    (univ.filter fun t : F ↦ a + t • b ∈ A.domain).card ≤ m * (m + 1)

variable {A : Chart m F} {h : ℕ} {n : F × F} {w : Row m F} {i : Fin m} {x : F × F}

theorem mem_rows :
    w ∈ A.rows h n ↔ w.1 ∈ residues m h ∧ w.2 ∈ A.E w.1.1 ∧ n - w.2 ∈ A.E w.1.2 :=
  mem_reps

theorem mem_repeated :
    w ∈ A.repeated h n ↔ w ∈ A.rows h n ∧
      ∃ v ∈ A.rows h n, v ≠ w ∧ A.code n v = A.code n w := mem_filter

theorem mem_labels (hx : x ∈ A.E i) : A.label i x ∈ A.labels :=
  mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hx⟩

theorem mem_domain (hx : x ∈ A.E i) : x ∈ A.domain :=
  mem_biUnion.mpr ⟨i, mem_univ _, hx⟩

theorem code_mem (hw : w ∈ A.rows h n) : A.code n w ∈ A.labels ×ˢ A.labels :=
  mem_product.mpr ⟨mem_labels (mem_rows.mp hw).2.1, mem_labels (mem_rows.mp hw).2.2⟩

end Chart

end Erdos66.Plane
end

/- AlgebraWords -/
section
/-!
Section 4.2. The first sixteen digits are the slope indices, in increasing
order of significance. The plane coordinates have already been transformed.
-/


namespace Erdos66.Plane

open Remote Finset
open scoped Classical

noncomputable section

abbrev Idx (m : Fin 16 → ℕ) := ∀ i, Fin (m i)

def idxCode (m : Fin 16 → ℕ) : Idx m ≃ Fin (∏ i, m i) := finPiFinEquiv

abbrev ChartWord (m : Fin 16 → ℕ) (F : Type*) := Idx m × Planes F

abbrev WordPair (m : Fin 16 → ℕ) (F : Type*) := ChartWord m F × ChartWord m F

abbrev Letters := (Fin 16 → ℕ) × (Fin 16 → ℕ)

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]

abbrev Atlas (m : Fin 16 → ℕ) (F : Type*) [Field F] [DecidableEq F] [Fintype F] :=
  ∀ i, Chart (m i) F

variable (A : Atlas m F) (f : Shifts F)

def word (x : ChartWord m F) : Prop :=
  ∀ i, x.2 i - f i x.2 ∈ (A i).E (x.1 i)

def words : Finset (ChartWord m F) := univ.filter (word A f)

def wordCode (x : ChartWord m F) (i : Fin 16) : ℕ :=
  (A i).label (x.1 i) (x.2 i - f i x.2)

def wordPairs (t : ℕ) (N : Planes F) : Finset (WordPair m F) :=
  (words A f ×ˢ words A f).filter fun w ↦
    w.1.2 + w.2.2 = N ∧ ((idxCode m w.1.1).val + (idxCode m w.2.1).val) % (∏ i, m i) = t

def codes (w : WordPair m F) : Letters := (wordCode A f w.1, wordCode A f w.2)

def pairLetters (w : WordPair m F) (i : Fin 16) : ℕ × ℕ :=
  ((codes A f w).1 i, (codes A f w).2 i)

def repeatedPairs (t : ℕ) (N : Planes F) : Finset (WordPair m F) :=
  (wordPairs A f t N).filter fun w ↦
    ∃ v ∈ wordPairs A f t N, v ≠ w ∧ codes A f v = codes A f w

variable {A f} {t : ℕ} {N : Planes F} {x : ChartWord m F} {w : WordPair m F}

@[simp] theorem mem_words : x ∈ words A f ↔ word A f x := by
  simp only [words, mem_filter, mem_univ, true_and]

theorem mem_wordPairs : w ∈ wordPairs A f t N ↔
    word A f w.1 ∧ word A f w.2 ∧ w.1.2 + w.2.2 = N ∧
      ((idxCode m w.1.1).val + (idxCode m w.2.1).val) % (∏ i, m i) = t := by
  simp only [wordPairs, mem_filter, mem_product, mem_words, and_assoc]

theorem mem_repeatedPairs : w ∈ repeatedPairs A f t N ↔
    w ∈ wordPairs A f t N ∧
      ∃ v ∈ wordPairs A f t N, v ≠ w ∧ codes A f v = codes A f w := mem_filter

theorem wordCode_mem (hx : word A f x) (i : Fin 16) : wordCode A f x i ∈ (A i).labels :=
  Chart.mem_labels (hx i)

theorem pairLetters_mem (hw : w ∈ wordPairs A f t N) (i : Fin 16) :
    pairLetters A f w i ∈ (A i).labels ×ˢ (A i).labels :=
  mem_product.mpr ⟨wordCode_mem (mem_wordPairs.mp hw).1 i, wordCode_mem (mem_wordPairs.mp hw).2.1 i⟩

end

end Erdos66.Plane
end

