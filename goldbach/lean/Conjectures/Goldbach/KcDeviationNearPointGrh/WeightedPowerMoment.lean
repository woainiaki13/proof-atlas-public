import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace KcNearWeighted

private theorem integral_wave (k : ℤ) (c : ℂ) :
    ∫ t : AddCircle (1 : ℝ), c * fourier k t ∂AddCircle.haarAddCircle =
      if k = 0 then c else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  rw [integral_const_mul, h]
  by_cases hk : k = 0
  · subst k; simp
  · simp [hk, eq_comm]

private theorem wave_integrable (k : ℤ) (c : ℂ) :
    Integrable (fun t : AddCircle (1 : ℝ) => c * fourier k t) AddCircle.haarAddCircle :=
  (continuous_const.mul (fourier (T := (1 : ℝ)) k).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem wave_prod {ι : Type*} (T : Finset ι) (f : ι → ℤ)
    (t : AddCircle (1 : ℝ)) : ∏ i ∈ T, fourier (f i) t = fourier (∑ i ∈ T, f i) t := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [prod_insert hi, sum_insert hi, ih, fourier_add]

private theorem weighted_square {ι : Type*} (T : Finset ι) (f : ι → ℤ)
    (c : ι → ℂ) :
    ((∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, c i * fourier (f i) t‖ ^ 2
        ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
      ∑ i ∈ T, ∑ j ∈ T, if f i = f j then c i * conj (c j) else 0 := by
  classical
  rw [← integral_complex_ofReal]
  have hp (t : AddCircle (1 : ℝ)) :
      ((‖∑ i ∈ T, c i * fourier (f i) t‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ T, ∑ j ∈ T, (c i * conj (c j)) * fourier (f i - f j) t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul, sub_eq_add_neg, fourier_add, fourier_neg]
    ring
  simp_rw [hp]
  rw [integral_finsetSum T (fun i _ => integrable_finsetSum T fun j _ => wave_integrable _ _)]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum T (fun j _ => wave_integrable _ _)]
  simp only [integral_wave, sub_eq_zero]

theorem positive_fibre_square {ι : Type*} (T : Finset ι) (f : ι → ℤ)
    (c : ι → ℂ) (v : ι → ℝ) (B : ℝ) (hcv : ∀ i ∈ T, ‖c i‖ ≤ v i)
    (hB : ∀ i ∈ T, ∑ j ∈ T.filter (fun j => f i = f j), v j ≤ B) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, c i * fourier (f i) t‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤ B * ∑ i ∈ T, v i := by
  classical
  have h := weighted_square T f c
  let U : ℝ := ∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, c i * fourier (f i) t‖ ^ 2
    ∂AddCircle.haarAddCircle
  have hu : U ≤ ‖(U : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
  refine hu.trans ?_
  change ‖((∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, c i * fourier (f i) t‖ ^ 2
    ∂AddCircle.haarAddCircle : ℝ) : ℂ)‖ ≤ _
  rw [h, mul_comm B, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← Finset.sum_filter]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ T.filter (fun j => f i = f j), v i * v j := by
      apply sum_le_sum
      intro j hj
      have hj' := (mem_filter.mp hj).1
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hcv i hi) (hcv j hj') (norm_nonneg _) ((norm_nonneg _).trans (hcv i hi))
    _ = v i * ∑ j ∈ T.filter (fun j => f i = f j), v j := by rw [Finset.mul_sum]
    _ ≤ v i * B := mul_le_mul_of_nonneg_left (hB i hi) ((norm_nonneg _).trans (hcv i hi))

theorem weighted_power_moment {ι : Type*} (T : Finset ι) (f : ι → ℤ) (s : ℕ)
    (c : ι → ℂ) (v : ι → ℝ) (B : ℝ) (hcv : ∀ i ∈ T, ‖c i‖ ≤ v i)
    (hB : ∀ k : ℤ, ∑ x ∈ (Fintype.piFinset (fun _ : Fin s => T)).filter
      (fun x => ∑ j, f (x j) = k), ∏ j, v (x j) ≤ B) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, c i * fourier (f i) t‖ ^ (2 * s)
      ∂AddCircle.haarAddCircle) ≤ B * (∑ i ∈ T, v i) ^ s := by
  classical
  let A := Fintype.piFinset (fun _ : Fin s => T)
  have hp (t : AddCircle (1 : ℝ)) :
      (∑ i ∈ T, c i * fourier (f i) t) ^ s =
        ∑ x ∈ A, (∏ j, c (x j)) * fourier (∑ j, f (x j)) t := by
    have e : (∑ i ∈ T, c i * fourier (f i) t) ^ s =
        ∏ _j : Fin s, ∑ i ∈ T, c i * fourier (f i) t := by simp
    rw [e, Finset.prod_univ_sum]
    exact sum_congr rfl fun x _ => by rw [Finset.prod_mul_distrib, wave_prod]
  have hv : ∑ x ∈ A, ∏ j, v (x j) = (∑ i ∈ T, v i) ^ s := by
    change (∑ x ∈ Fintype.piFinset (fun _ : Fin s => T), ∏ j, v (x j)) = _
    rw [← Finset.prod_univ_sum]
    simp
  have h := positive_fibre_square A (fun x => ∑ j, f (x j)) (fun x => ∏ j, c (x j))
    (fun x => ∏ j, v (x j)) B (fun x hx => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hcv _ (Fintype.mem_piFinset.mp hx j)))
    (fun x _ => by simpa [A, eq_comm] using hB (∑ j, f (x j)))
  rw [hv] at h
  calc
    _ = ∫ t : AddCircle (1 : ℝ),
        ‖∑ x ∈ A, (∏ j, c (x j)) * fourier (∑ j, f (x j)) t‖ ^ 2
        ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change ‖∑ i ∈ T, c i * fourier (f i) t‖ ^ (2 * s) =
          ‖∑ x ∈ A, (∏ j, c (x j)) * fourier (∑ j, f (x j)) t‖ ^ 2
        rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow, hp]
    _ ≤ _ := h

theorem prime_log_mass (T : Finset ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (hT : ∀ r ∈ T, r.Prime ∧ (r : ℝ) ≤ 2 * Y) :
    ∑ r ∈ T, Real.log r ≤ Real.log 4 * (2 * Y) := by
  classical
  have hsub : T ⊆ (Ioc 0 ⌊2 * Y⌋₊).filter Nat.Prime := by
    intro r hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hT r hr).1.pos, (Nat.le_floor (hT r hr).2)⟩, (hT r hr).1⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => Real.log_nonneg (by
    exact_mod_cast (mem_filter.mp hr).2.one_le))).trans
      (Chebyshev.theta_le_log4_mul_x (x := 2 * Y) (by positivity))

theorem prime_power_moment_of_fibres (T : Finset ℕ) (Y B : ℝ) (d s : ℕ)
    (z : ℕ → ℂ) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (hT : ∀ r ∈ T, r.Prime ∧ (r : ℝ) ≤ 2 * Y)
    (hz : ∀ r ∈ T, ‖z r‖ ≤ 1)
    (hF : ∀ k : ℤ, ∑ x ∈ (Fintype.piFinset (fun _ : Fin s => T)).filter
      (fun x => ∑ j, (2 * (x j : ℤ) ^ d) = k), ∏ j, Real.log (x j) ≤ B) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ r ∈ T, (z r * (Real.log r : ℂ)) *
      fourier (2 * (r : ℤ) ^ d) t‖ ^ (2 * s) ∂AddCircle.haarAddCircle) ≤
      B * (Real.log 4 * (2 * Y)) ^ s := by
  have hn {r : ℕ} (hr : r ∈ T) : 0 ≤ Real.log r :=
    Real.log_nonneg (by exact_mod_cast (hT r hr).1.one_le)
  apply le_trans (weighted_power_moment T (fun r => 2 * (r : ℤ) ^ d) s
    (fun r => z r * (Real.log r : ℂ)) (fun r => Real.log r) B _ hF)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg (fun _ hr => hn hr)) (prime_log_mass T Y hY hT) s) hB
  · intro r hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn hr)]
    exact mul_le_of_le_one_left (hn hr) (hz r hr)

theorem prime_power_moment_dyadic (T : Finset ℕ) (Y D : ℝ) (d s : ℕ)
    (z : ℕ → ℂ) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hds : d ≤ s)
    (hT : ∀ r ∈ T, r.Prime ∧ (r : ℝ) ≤ 2 * Y) (hz : ∀ r ∈ T, ‖z r‖ ≤ 1)
    (hf : ∀ k : ℤ, ∑ x ∈ (Fintype.piFinset (fun _ : Fin s => T)).filter
      (fun x => ∑ j, (2 * (x j : ℤ) ^ d) = k), ∏ j, Real.log (x j) ≤ D * Y ^ (s - d)) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ r ∈ T, (z r * (Real.log r : ℂ)) *
      fourier (2 * (r : ℤ) ^ d) t‖ ^ (2 * s) ∂AddCircle.haarAddCircle) ≤
      (D * (2 * Real.log 4) ^ s) * Y ^ (2 * s - d) := by
  have hb := prime_power_moment_of_fibres T Y (D * Y ^ (s - d)) d s z hY
    (mul_nonneg hD (pow_nonneg hY _)) hT hz hf
  refine hb.trans_eq ?_
  rw [show 2 * s - d = (s - d) + s by omega, pow_add,
    show Real.log 4 * (2 * Y) = (2 * Real.log 4) * Y by ring, mul_pow]
  ring


private theorem square_domination {ι : Type*} (T : Finset ι) (f : ι → ℤ)
    (c : ι → ℂ) (v : ι → ℝ) (hcv : ∀ i ∈ T, ‖c i‖ ≤ v i) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, c i * fourier (f i) t‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤
      (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, (v i : ℂ) * fourier (f i) t‖ ^ 2
      ∂AddCircle.haarAddCircle) := by
  classical
  have er : (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, (v i : ℂ) * fourier (f i) t‖ ^ 2
      ∂AddCircle.haarAddCircle) = ∑ i ∈ T, ∑ j ∈ T, if f i = f j then v i * v j else 0 := by
    apply Complex.ofReal_injective
    rw [weighted_square]
    push_cast
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases he : f i = f j <;> simp [he]
  rw [er]
  let U : ℝ := ∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, c i * fourier (f i) t‖ ^ 2
    ∂AddCircle.haarAddCircle
  have hu : U ≤ ‖(U : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
  refine hu.trans ?_
  unfold U
  rw [weighted_square]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  by_cases he : f i = f j
  · simp only [if_pos he, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hcv i hi) (hcv j hj) (norm_nonneg _) ((norm_nonneg _).trans (hcv i hi))
  · simp [he]

theorem weighted_moment_domination {ι : Type*} (T : Finset ι) (f : ι → ℤ) (s : ℕ)
    (c : ι → ℂ) (v : ι → ℝ) (hcv : ∀ i ∈ T, ‖c i‖ ≤ v i) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, c i * fourier (f i) t‖ ^ (2*s)
      ∂AddCircle.haarAddCircle) ≤
      (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, (v i : ℂ) * fourier (f i) t‖ ^ (2*s)
      ∂AddCircle.haarAddCircle) := by
  classical
  let A := Fintype.piFinset (fun _ : Fin s => T)
  have hp (w : ι → ℂ) (t : AddCircle (1 : ℝ)) :
      (∑ i ∈ T, w i * fourier (f i) t) ^ s =
        ∑ x ∈ A, (∏ j, w (x j)) * fourier (∑ j, f (x j)) t := by
    have e : (∑ i ∈ T, w i * fourier (f i) t) ^ s =
        ∏ _j : Fin s, ∑ i ∈ T, w i * fourier (f i) t := by simp
    rw [e, Finset.prod_univ_sum]
    exact sum_congr rfl fun x _ => by rw [Finset.prod_mul_distrib, wave_prod]
  have h := square_domination A (fun x => ∑ j, f (x j)) (fun x => ∏ j, c (x j))
    (fun x => ∏ j, v (x j)) (fun x hx => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hcv _ (Fintype.mem_piFinset.mp hx j)))
  have hx (w : ι → ℂ) : (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ T, w i * fourier (f i) t‖ ^ (2*s)
      ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle (1 : ℝ), ‖∑ x ∈ A, (∏ j, w (x j)) * fourier (∑ j, f (x j)) t‖ ^ 2
        ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change ‖∑ i ∈ T, w i * fourier (f i) t‖ ^ (2*s) =
          ‖∑ x ∈ A, (∏ j, w (x j)) * fourier (∑ j, f (x j)) t‖ ^ 2
      rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow, hp]
  rw [hx c, hx (fun i => (v i : ℂ))]
  push_cast at h
  exact h

end KcNearWeighted
open Finset

namespace KcNearGcdMass

noncomputable def cMass {ι : Type*} (T : Finset ι) (L : ι → ℕ) (w : ι → ℝ) (g : ℕ) : ℝ :=
  ∑ i ∈ T, w i / (g.lcm (L i) : ℕ)

noncomputable def mMass {ι : Type*} (T : Finset ι) (L : ι → ℕ) (w : ι → ℝ) (b : ℕ) : ℝ :=
  ∑ i ∈ T, if b ∣ L i then w i / (L i : ℝ) else 0

theorem gcd_totient (g l : ℕ) (hg : 0 < g) :
    (∑ b ∈ g.divisors, if b ∣ l then (b.totient : ℝ) else 0) = (g.gcd l : ℕ) := by
  classical
  rw [← Finset.sum_filter]
  have he : g.divisors.filter (fun b => b ∣ l) = (g.gcd l).divisors := by
    ext b
    simp only [mem_filter, Nat.mem_divisors, hg.ne', Nat.ne_of_gt (Nat.gcd_pos_of_pos_left l hg),
      ne_eq, not_false_eq_true, and_true, Nat.dvd_gcd_iff]
  rw [he]
  exact_mod_cast Nat.sum_totient (g.gcd l)

theorem mass_identity {ι : Type*} (T : Finset ι) (L : ι → ℕ) (w : ι → ℝ)
    (hL : ∀ i ∈ T, 0 < L i) (g : ℕ) (hg : 0 < g) :
    ∑ b ∈ g.divisors, b.totient * mMass T L w b = g * cMass T L w g := by
  classical
  unfold mMass cMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  have e : (∑ b ∈ g.divisors, (b.totient : ℝ) *
      (if b ∣ L i then w i / (L i : ℝ) else 0)) =
      (∑ b ∈ g.divisors, if b ∣ L i then (b.totient : ℝ) else 0) * (w i / (L i : ℝ)) := by
    rw [Finset.sum_mul]
    exact sum_congr rfl fun b _ => by by_cases hh : b ∣ L i <;> simp [hh]
  rw [e, gcd_totient _ _ hg]
  have hprod : (g.gcd (L i) : ℝ) * (g.lcm (L i) : ℝ) = (g : ℝ) * (L i : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm g (L i)
  have hpos1 : (L i : ℝ) ≠ 0 := by exact_mod_cast (hL i hi).ne'
  have hpos2 : (g.lcm (L i) : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero hg.ne' (hL i hi).ne'
  field_simp [hpos1,hpos2]
  linear_combination w i * hprod

theorem mass_inverted {ι : Type*} (T : Finset ι) (L : ι → ℕ) (w : ι → ℝ)
    (hL : ∀ i ∈ T, 0 < L i) (b : ℕ) (hb : 0 < b) :
    ∑ x ∈ b.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) *
      ((x.2 : ℝ) * cMass T L w x.2) = b.totient * mMass T L w b :=
  ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp (mass_identity T L w hL) b hb

theorem mass_le {ι : Type*} (T : Finset ι) (L : ι → ℕ) (w : ι → ℝ)
    (hL : ∀ i ∈ T, 0 < L i) (b : ℕ) (hb : 0 < b) (H : ℝ)
    (hC : ∀ g ∈ b.divisors, |(g : ℝ) * cMass T L w g| ≤ H) :
    |mMass T L w b| ≤ (b.divisorsAntidiagonal.card : ℝ) * H / b.totient := by
  classical
  have hp : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm |mMass T L w b|, ← abs_of_pos hp, ← abs_mul,
    ← mass_inverted T L w hL b hb]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ b.divisorsAntidiagonal, H := by
      apply sum_le_sum
      intro x hx
      have hm : |(ArithmeticFunction.moebius x.1 : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := x.1)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
        (hC x.2 (Nat.snd_mem_divisors_of_mem_antidiagonal hx))
    _ = _ := by simp

theorem mass_conditioned {ι : Type*} (T : Finset ι) (L : ι → ℕ) (w : ι → ℝ)
    (hL : ∀ i ∈ T, 0 < L i) (b : ℕ) (hb : 0 < b) (G : ℝ) (hG : 0 < G)
    (hC : ∀ g ∈ b.divisors, |(g : ℝ) * cMass T L w g| ≤ (g.divisors.card : ℝ)^2 / G) :
    |mMass T L w b| ≤ (b.divisors.card : ℝ)^3 / (G * b.totient) := by
  have e := mass_le T L w hL b hb ((b.divisors.card : ℝ)^2 / G) (fun g hg => by
    apply (hC g hg).trans
    apply div_le_div_of_nonneg_right _ hG.le
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hb.ne' (Nat.mem_divisors.mp hg).1))
  refine e.trans_eq ?_
  rw [← Nat.map_div_right_divisors, Finset.card_map]
  have hp : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  field_simp [hG.ne', hp.ne'] <;> ring

private theorem coprime_indicator (u v : ℕ) (hu : 0 < u) :
    (∑ c ∈ u.divisors, if c ∣ v then (ArithmeticFunction.moebius c : ℝ) else 0) =
      if u.gcd v = 1 then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have he : u.divisors.filter (fun c => c ∣ v) = (u.gcd v).divisors := by
    ext c
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hu.ne', (Nat.gcd_pos_of_pos_left v hu).ne']
  rw [he]
  have hz : ∑ i ∈ (u.gcd v).divisors, (ArithmeticFunction.moebius i : ℤ) =
      if u.gcd v = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  split_ifs at * with eq <;> exact_mod_cast hz

theorem exact_gcd_indicator (g u l : ℕ) (hg : 0 < g) (hu : 0 < u) :
    (∑ c ∈ u.divisors, if g*c ∣ l then (ArithmeticFunction.moebius c : ℝ) else 0) =
      if (g*u).gcd l = g then 1 else 0 := by
  by_cases h : g ∣ l
  · obtain ⟨v, rfl⟩ := h
    have hh : (g*u).gcd (g*v) = g ↔ u.gcd v = 1 := by
      rw [Nat.gcd_mul_left]
      constructor
      · intro e
        exact Nat.eq_of_mul_eq_mul_left hg (show g * u.gcd v = g * 1 by simpa using e)
      · intro e; simp [e]
    simpa only [Nat.mul_dvd_mul_iff_left hg, hh] using coprime_indicator u v hu
  · have hh : (g*u).gcd l ≠ g := fun e => h (e ▸ Nat.gcd_dvd_right (g*u) l)
    simp only [if_neg hh]
    apply sum_eq_zero
    intro c hc
    exact if_neg (fun hc' => h ((dvd_mul_right g c).trans hc'))

theorem exact_gcd_mass {ι : Type*} (T : Finset ι) (L : ι → ℕ) (w : ι → ℝ)
    (g u : ℕ) (hg : 0 < g) (hu : 0 < u) :
    (∑ c ∈ u.divisors, (ArithmeticFunction.moebius c : ℝ) * mMass T L w (g*c)) =
      ∑ i ∈ T, if (g*u).gcd (L i) = g then w i / (L i : ℝ) else 0 := by
  unfold mMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  have hh :
      (∑ c ∈ u.divisors, (ArithmeticFunction.moebius c : ℝ) *
        (if g*c ∣ L i then w i / (L i : ℝ) else 0)) =
      (∑ c ∈ u.divisors, if g*c ∣ L i then (ArithmeticFunction.moebius c : ℝ) else 0) *
        (w i / (L i : ℝ)) := by
    rw [Finset.sum_mul]
    exact sum_congr rfl fun c _ => by by_cases hc : g*c ∣ L i <;> simp [hc]
  rw [hh, exact_gcd_indicator g u (L i) hg hu]
  by_cases he : (g*u).gcd (L i) = g <;> simp [he]


theorem exact_mass_bound {ι : Type*} (T : Finset ι) (L : ι → ℕ) (w : ι → ℝ)
    (q b u : ℕ) (hb : 0 < b) (hu : 0 < u) (hqu : q = b*u) (G : ℝ) (hG : 0 < G)
    (hM : ∀ n ∈ q.divisors, |mMass T L w n| ≤ (n.divisors.card : ℝ)^3 / (G * n.totient)) :
    |∑ i ∈ T, if q.gcd (L i) = b then w i / (L i : ℝ) else 0| ≤
      (q.divisors.card : ℝ)^4 / (G * b.totient) := by
  subst q
  have hq := Nat.mul_pos hb hu
  rw [← exact_gcd_mass T L w b u hb hu]
  let U : ℝ := ((b*u).divisors.card : ℝ)^3 / (G * b.totient)
  calc
    _ ≤ ∑ c ∈ u.divisors, |(ArithmeticFunction.moebius c : ℝ) * mMass T L w (b*c)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ u.divisors, U := by
      apply Finset.sum_le_sum
      intro c hc
      have hcd : c ∣ u := (Nat.mem_divisors.mp hc).1
      have hbc : b*c ∣ b*u := Nat.mul_dvd_mul_left b hcd
      have hbcpos : 0 < b*c := Nat.mul_pos hb (Nat.pos_of_mem_divisors hc)
      have hbφ : 0 < b.totient := Nat.totient_pos.mpr hb
      have hcφ : 0 < (b*c).totient := Nat.totient_pos.mpr hbcpos
      have hφ : b.totient ≤ (b*c).totient := Nat.le_of_dvd hcφ
        (Nat.totient_dvd_of_dvd (dvd_mul_right b c))
      have hd : (b*c).divisors.card ≤ (b*u).divisors.card :=
        Finset.card_le_card (Nat.divisors_subset_of_dvd hq.ne' hbc)
      have hm : |(ArithmeticFunction.moebius c : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := c)
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hm).trans
      apply (hM _ (Nat.mem_divisors.mpr ⟨hbc,hq.ne'⟩)).trans
      apply div_le_div₀ (by positivity)
      · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd) 3
      · exact mul_pos hG (by exact_mod_cast hbφ)
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hφ) hG.le
    _ ≤ ((b*u).divisors.card : ℝ) * U := by
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by dsimp [U]; positivity)
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hq.ne' (dvd_mul_left u b))
    _ = _ := by dsimp [U]; ring

end KcNearGcdMass

open ZMod Finset

namespace KcNearCompleteGcd

theorem exists_unit_mul_gcd (q l : ℕ) [NeZero q] :
    ∃ u : (ZMod q)ˣ, (l : ZMod q) = (u : ZMod q) * (q.gcd l : ℕ) := by
  let b := q.gcd l
  have hb : 0 < b := Nat.gcd_pos_of_pos_left l (NeZero.pos q)
  obtain ⟨a, (ha : l = b * _)⟩ := Nat.gcd_dvd_right q l
  obtain ⟨n, (hn : q = b * _)⟩ := Nat.gcd_dvd_left q l
  have hc : a.Coprime n := by
    have ee : (b*a).gcd (b*n) = b := by
      rw [← ha, ← hn]
      exact Nat.gcd_comm l q
    rw [Nat.gcd_mul_left] at ee
    exact Nat.eq_of_mul_eq_mul_left hb (show b * a.gcd n = b * 1 by simpa using ee)
  have hnq : n ∣ q := ⟨b,hn.trans (Nat.mul_comm _ _)⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hnq (ZMod.unitOfCoprime a hc)
  rw [ZMod.unitsMap_def, ← Units.val_inj, Units.coe_map, ZMod.coe_unitOfCoprime,
    MonoidHom.coe_ofClass] at hu
  refine ⟨u,?_⟩
  change (l : ZMod q) = (u : ZMod q) * (b : ℕ)
  rw [← ZMod.natCast_zmod_val (u : ZMod q), ha, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff, mul_comm _ b, Nat.ModEq]
  simp only [hn, Nat.mul_mod_mul_left, Nat.mul_right_inj hb.ne']
  rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, ← hu, ZMod.natCast_val, ZMod.castHom_apply]

theorem complete_gcd_layer {A : Type*} [AddCommMonoid A]
    (q l d : ℕ) [NeZero q] (F : ZMod q → A) :
    (∑ x : ZMod q, F (((l : ZMod q) * x)^d)) =
      ∑ x : ZMod q, F ((((q.gcd l : ℕ) : ZMod q) * x)^d) := by
  obtain ⟨u,he⟩ := exists_unit_mul_gcd q l
  let E : Equiv.Perm (ZMod q) := Units.mulLeft u
  have hE : ∀ x, E x = (u : ZMod q) * x := fun _ => rfl
  rw [he]
  calc
    _ = ∑ x : ZMod q, F ((((q.gcd l : ℕ) : ZMod q) * E x)^d) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hE, mul_comm (u : ZMod q), mul_assoc]
    _ = _ := Equiv.sum_comp E (fun x : ZMod q => F ((((q.gcd l : ℕ) : ZMod q) * x)^d))


theorem group_gcd_sum {ι A : Type*} [Semiring A]
    (T : Finset ι) (L : ι → ℕ) (w : ι → A) (K : ℕ → A) (q : ℕ) (hq : 0 < q) :
    (∑ i ∈ T, w i * K (q.gcd (L i))) =
      ∑ b ∈ q.divisors, (∑ i ∈ T, if q.gcd (L i) = b then w i else 0) * K b := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  have hb : q.gcd (L i) ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
  rw [Finset.sum_eq_single_of_mem (q.gcd (L i)) hb]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]

theorem weighted_complete_layer {ι A : Type*} [Semiring A]
    (T : Finset ι) (q d : ℕ) [NeZero q] (L : ι → ℕ) (w : ι → A) (F : ZMod q → A) :
    (∑ i ∈ T, w i * ∑ x : ZMod q, F ((((L i : ℕ) : ZMod q) * x)^d)) =
      ∑ b ∈ q.divisors, (∑ i ∈ T, if q.gcd (L i) = b then w i else 0) *
        ∑ x : ZMod q, F (((b : ZMod q) * x)^d) := by
  calc
    _ = ∑ i ∈ T, w i * ∑ x : ZMod q, F ((((q.gcd (L i) : ℕ) : ZMod q) * x)^d) := by
      exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (complete_gcd_layer q (L i) d F)
    _ = _ := group_gcd_sum T L w (fun b : ℕ => ∑ x : ZMod q, F (((b : ZMod q) * x)^d)) q (NeZero.pos q)


end KcNearCompleteGcd