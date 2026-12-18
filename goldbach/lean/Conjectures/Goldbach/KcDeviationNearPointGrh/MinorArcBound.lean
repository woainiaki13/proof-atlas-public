import Conjectures.Goldbach.KcDeviationNearPointGrh.WeylPhaseTransfer
import Conjectures.Goldbach.KcDeviationNearPointGrh.WeylDecay
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace KcNearMinor

open Finset KcNearDenominator KcNearPhaseTransfer KcNearWeylReplay
open scoped BigOperators

noncomputable def kappa (d : ℕ) : ℝ := 1/(100*(d:ℝ))

noncomputable def rho (d : ℕ) : ℝ := kappa d/((2:ℝ)^(d+8)*(d:ℝ))

noncomputable def sigma (d : ℕ) : ℝ := kappa d/8

noncomputable def saving (d : ℕ) : ℝ := sigma d/(2*((2^(d-1):ℕ):ℝ))

private theorem scales (d : ℕ) (hd : 2 ≤ d) :
    0 < sigma d ∧ sigma d ≤ 1/2 ∧
      0 < saving d ∧ saving d ≤ 1/4 ∧ 2*rho d ≤ saving d/4 := by
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have hk : 0 < kappa d := by unfold kappa; positivity
  have hk1 : kappa d ≤ 1 := by
    unfold kappa
    apply (div_le_iff₀ (by positivity : (0:ℝ)<100*(d:ℝ))).mpr
    linarith
  let p : ℝ := ((2^(d-1):ℕ):ℝ)
  have hp1 : 1 ≤ p := by
    dsimp [p]
    exact_mod_cast (pow_pos (by decide : (0:ℕ)<2) (d-1))
  have hp : 0 < p := by linarith
  have hs : 0 < sigma d := by unfold sigma; positivity
  have hs1 : sigma d ≤ 1/2 := by unfold sigma; linarith
  have he : 0 < saving d := by unfold saving; change 0 < sigma d/(2*p); positivity
  have he1 : saving d ≤ 1/4 := by
    change sigma d/(2*p) ≤ 1/4
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*p)).mpr
    linarith
  have hm : (2:ℝ)^(d+8) = 512*p := by
    have hadd : d+8 = (d-1)+9 := by omega
    rw [hadd, pow_add]
    dsimp [p]
    push_cast
    norm_num
    <;> ring
  refine ⟨hs, hs1, he, he1, ?_⟩
  change 2*(kappa d/((2:ℝ)^(d+8)*(d:ℝ))) ≤ (kappa d/8/(2*p))/4
  rw [hm]
  have hcross : (2:ℝ)/(512*p*(d:ℝ)) ≤ 1/(64*p) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg hp.le (show (0:ℝ) ≤ 4*(d:ℝ)-1 by linarith)]
  calc
    _ = kappa d*(2/(512*p*(d:ℝ))) := by ring
    _ ≤ kappa d*(1/(64*p)) := mul_le_mul_of_nonneg_left hcross hk.le
    _ = _ := by ring

theorem saving_bounds (d : ℕ) (hd : 2 ≤ d) : 0 < saving d ∧ saving d ≤ 1/4 := by
  obtain ⟨_,_,h₁,h₂,_⟩ := scales d hd
  exact ⟨h₁,h₂⟩

private theorem lower_prefix_budget (Y : ℝ) (d l : ℕ) (hd : 2 ≤ d)
    (hY : 4 ≤ Y) (hl : (l:ℝ) ≤ Y^(2*rho d)) :
    2*(l:ℝ) ≤ Y := by
  obtain ⟨_,_,_,he1,hρ⟩ := scales d hd
  have hY0 : 0 < Y := by linarith
  have hv : (l:ℝ) ≤ Y^(1/2:ℝ) :=
    hl.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hs : (2:ℝ) ≤ Y^(1/2:ℝ) := by
    calc
      2 = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt Y := Real.sqrt_le_sqrt hY
      _ = _ := Real.sqrt_eq_rpow _
  calc
    2*(l:ℝ) ≤ Y^(1/2:ℝ)*Y^(1/2:ℝ) := mul_le_mul hs hv (by positivity) (by positivity)
    _ = Y := by rw [← Real.rpow_add hY0, show (1/2:ℝ)+1/2=1 by norm_num, Real.rpow_one]

private theorem prefix_inputs (d N : ℕ) (hd : 2 ≤ d) (Y : ℝ) (hY : 2 ≤ Y)
    (hN : 1 ≤ N) (hNY : (N:ℝ) ≤ 2*Y) (q : ℕ)
    (hq : Y^(3*kappa d/4) < (q:ℝ))
    (hupper : (q:ℝ)/(N:ℝ)^d ≤ Y^(-kappa d/4)) :
    (N:ℝ)^(sigma d) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (N:ℝ)^((d:ℝ)-sigma d) := by
  obtain ⟨hs,_,_,_,_⟩ := scales d hd
  have hY0 : 0 < Y := by linarith
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have he : sigma d+sigma d = kappa d/4 := by unfold sigma; ring
  have hn : (N:ℝ)^(sigma d) ≤ Y^(kappa d/4) := by
    calc
      _ ≤ (2*Y)^(sigma d) := Real.rpow_le_rpow hN0.le hNY hs.le
      _ ≤ (Y*Y)^(sigma d) := Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right hY hY0.le) hs.le
      _ = _ := by rw [Real.mul_rpow hY0.le hY0.le, ← Real.rpow_add hY0, he]
  have hκ : 0 ≤ kappa d := by unfold kappa; positivity
  refine ⟨hn.trans (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hq.le),?_⟩
  have hneg : Y^(-kappa d/4) ≤ (N:ℝ)^(-sigma d) := by
    rw [show -kappa d/4 = -(kappa d/4) by ring, Real.rpow_neg hY0.le, Real.rpow_neg hN0.le]
    exact inv_anti₀ (by positivity) hn
  calc
    (q:ℝ) ≤ Y^(-kappa d/4)*(N:ℝ)^d := (div_le_iff₀ (by positivity)).mp hupper
    _ ≤ (N:ℝ)^(-sigma d)*(N:ℝ)^d := mul_le_mul_of_nonneg_right hneg (by positivity)
    _ = _ := by rw [← Real.rpow_natCast (N:ℝ) d, ← Real.rpow_add hN0]; congr 1; ring

noncomputable def summand (Y : ℝ) (d l : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ (Icc 0 ⌊2*Y⌋₊).filter (fun n : ℕ => Y < (n:ℝ) ∧ (n:ℝ) ≤ 2*Y ∧ l∣n),
    fourier (2*(n:ℤ)^d) (α : AddCircle (1:ℝ))

theorem dyadic_minor (d : ℕ) (hd : 2 ≤ d) :
    ∃ Y₀ C : ℝ, 4 ≤ Y₀ ∧ 0 < C ∧ ∀ (Y α : ℝ) (l : ℕ),
      Y₀ ≤ Y → 0 < l → (l:ℝ) ≤ Y^(2*rho d) →
      offRationalBoxes α (Y^(kappa d)) (2*Y^(kappa d/2-d)) →
      ‖summand Y d l α‖ ≤ C * Y^(1-saving d) := by
  obtain ⟨hs,hs1,he,he1,_⟩ := scales d hd
  obtain ⟨A,hA,happrox⟩ := prescribed_multipliers d hd
  obtain ⟨C,hC,hweyl⟩ := KcNearPointWeylDecay.minor_power_saving d hd (sigma d) hs (by linarith)
  refine ⟨max 4 A,4*C,le_max_left _ _,by positivity,?_⟩
  intro Y α l hYa hl hlY hoff
  have hY : 4 ≤ Y := (le_max_left _ _).trans hYa
  have hY0 : 0 < Y := by linarith
  have hA' : A ≤ Y := (le_max_right _ _).trans hYa
  have h2l := lower_prefix_budget Y d l hd hY hlY
  have hlow := prefix_length_at_floor Y l hl h2l
  have hhigh : (⌊Y⌋₊/l : ℕ) ≤ ⌊2*Y⌋₊/l := Nat.div_le_div_right (Nat.floor_mono (by linarith))
  have hf : ∀ N : ℕ, Y/(2*(l:ℝ)) ≤ (N:ℝ) → (N:ℝ) ≤ 2*Y →
      ‖hua_S d N [] (2*(l:ℝ)^d*α)‖ ≤ (2*C)*Y^(1-saving d) := by
    intro N hNlo hNhi
    have hn0 : 0 < (N:ℝ) := (div_pos hY0 (by positivity)).trans_le hNlo
    have hn : 1 ≤ N := by
      have hn' : 0 < N := by exact_mod_cast hn0
      omega
    obtain ⟨t,_,ht,ht',happ⟩ := happrox Y (N:ℝ) α hA' hoff l hl hlY hNlo
    obtain ⟨hc,ha⟩ := weyl_inputs happ
    obtain ⟨hql,hqu⟩ := prefix_inputs d N hd Y (by linarith) hn hNhi t.den ht ht'
    have hw := hweyl N t.den t.den hn t.pos (le_refl _) t.num hc _ ha hql hqu
    have hnexp : 0 ≤ 1-saving d := by linarith
    have hpow : (N:ℝ)^(1-saving d) ≤ 2*Y^(1-saving d) := by
      calc
        _ ≤ (2*Y)^(1-saving d) := Real.rpow_le_rpow hn0.le hNhi hnexp
        _ = 2^(1-saving d)*Y^(1-saving d) := Real.mul_rpow (by norm_num) hY0.le
        _ ≤ 2*Y^(1-saving d) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc
            _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = _ := Real.rpow_one _
    calc
      _ ≤ C*(N:ℝ)^(1-saving d) := hw
      _ ≤ C*(2*Y^(1-saving d)) := mul_le_mul_of_nonneg_left hpow hC.le
      _ = _ := by ring
  have hmax : ((⌊2*Y⌋₊/l : ℕ):ℝ) ≤ 2*Y := by
    have hdiv : ⌊2*Y⌋₊ / l ≤ ⌊2*Y⌋₊ := Nat.div_le_self _ _
    exact (Nat.cast_le.mpr hdiv).trans (Nat.floor_le (by positivity))
  have hcast : ((⌊Y⌋₊/l : ℕ):ℝ) ≤ ((⌊2*Y⌋₊/l : ℕ):ℝ) := by exact_mod_cast hhigh
  rw [summand, exact_dyadic_prefix Y α l d hY0.le hl]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (2*C)*Y^(1-saving d) + (2*C)*Y^(1-saving d) :=
      by linarith [hf _ (hlow.trans hcast) hmax, hf _ hlow (hcast.trans hmax)]
    _ = _ := by ring

private theorem log_weight_bound {Y ε : ℝ} (hY : 1 ≤ Y) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (2*Y) ≤ (2/ε)*Y^ε := by
  have hY0 : 0 < Y := by linarith
  have h2 : 0 < 2*Y := by positivity
  have hr : Real.log (2*Y)*ε ≤ 2*Y^ε := by
    rw [mul_comm, ← Real.log_rpow h2]
    have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2 ε)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hY0.le] at hsub ⊢
    have hpow : (2:ℝ)^ε ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hε1
    linarith [mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hY0.le ε)]
  exact (mul_le_mul_iff_left₀ hε).mp (by
    calc
      Real.log (2*Y)*ε ≤ 2*Y^ε := hr
      _ = ((2/ε)*Y^ε)*ε := by field_simp)

theorem weighted_minor {ι : Type*} (d : ℕ) (hd : 2 ≤ d) :
    ∃ Y₀ C : ℝ, 4 ≤ Y₀ ∧ 0 < C ∧
      ∀ (Y α : ℝ) (T : Finset ι) (l : ι → ℕ) (v : ι → ℂ),
      Y₀ ≤ Y → (T.card:ℝ) ≤ Y^(2*rho d) →
      (∀ i ∈ T, 0 < l i ∧ (l i:ℝ) ≤ Y^(2*rho d) ∧ ‖v i‖ ≤ 1) →
      offRationalBoxes α (Y^(kappa d)) (2*Y^(kappa d/2-d)) →
      Real.log (2*Y) * ‖∑ i ∈ T, v i * summand Y d (l i) α‖ ≤ C*Y^(1-saving d/2) := by
  obtain ⟨Y₀,C,h₀,hC,h₁⟩ := dyadic_minor d hd
  obtain ⟨_,_,he,he1,hρ⟩ := scales d hd
  let ε := saving d/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith
  refine ⟨Y₀,(2/ε)*C,h₀,by positivity,?_⟩
  intro Y α T l v hY hc hT hb
  have hY1 : 1 ≤ Y := by linarith [h₀.trans hY]
  have hY0 : 0 < Y := by linarith
  have hsum : ‖∑ i ∈ T, v i * summand Y d (l i) α‖ ≤
      (T.card:ℝ)*(C*Y^(1-saving d)) := by
    calc
      _ ≤ ∑ i ∈ T, ‖v i * summand Y d (l i) α‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ T, C*Y^(1-saving d) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hpos,hli,hvi⟩ := hT i hi
        rw [norm_mul]
        exact (mul_le_mul hvi (h₁ Y α (l i) hY hpos hli hb) (norm_nonneg _) zero_le_one).trans
          (one_mul _).le
      _ = _ := by simp [nsmul_eq_mul]
  have hc' : (T.card:ℝ) ≤ Y^ε :=
    hc.trans (Real.rpow_le_rpow_of_exponent_le hY1 hρ)
  calc
    _ ≤ ((2/ε)*Y^ε)*(Y^ε*(C*Y^(1-saving d))) :=
      mul_le_mul (log_weight_bound hY1 hε hε1)
        (hsum.trans (mul_le_mul_of_nonneg_right hc' (by positivity))) (norm_nonneg _)
        (by positivity)
    _ = (2/ε*C)*(Y^ε*Y^ε*Y^(1-saving d)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]
      congr 2
      dsimp [ε]
      ring

theorem selberg_pairs_minor (d : ℕ) (hd : 2 ≤ d) :
    ∃ Y₀ C : ℝ, 4 ≤ Y₀ ∧ 0 < C ∧
      ∀ (Y α : ℝ) (B : ℕ) (lam : ℕ → ℂ),
      Y₀ ≤ Y → (B:ℝ) ≤ Y^(rho d) →
      (∀ i ∈ Icc 1 B, ‖lam i‖ ≤ 1) →
      offRationalBoxes α (Y^(kappa d)) (2*Y^(kappa d/2-d)) →
      Real.log (2*Y) *
        ‖∑ i ∈ (Icc 1 B ×ˢ Icc 1 B), (lam i.1*lam i.2) * summand Y d (i.1.lcm i.2) α‖ ≤
      C*Y^(1-saving d/2) := by
  obtain ⟨Y₀,C,h₀,hC,hmin⟩ := weighted_minor (ι := ℕ × ℕ) d hd
  refine ⟨Y₀,C,h₀,hC,?_⟩
  intro Y α B lam hY hB hlam hminor
  have hY0 : 0 < Y := by linarith [h₀.trans hY]
  have hB2 : (B:ℝ)^2 ≤ Y^(2*rho d) := by
    calc
      _ ≤ (Y^(rho d))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2
      _ = _ := by rw [pow_two, ← Real.rpow_add hY0]; congr 1; ring
  refine hmin Y α (Icc 1 B ×ˢ Icc 1 B) (fun i => i.1.lcm i.2)
    (fun i => lam i.1*lam i.2) hY ?_ ?_ hminor
  · simpa [Finset.card_product, Nat.card_Icc, pow_two] using hB2
  · intro i hi
    obtain ⟨hi1,hi2⟩ := Finset.mem_product.mp hi
    obtain ⟨ha,ha'⟩ := Finset.mem_Icc.mp hi1
    obtain ⟨hb,hb'⟩ := Finset.mem_Icc.mp hi2
    have ha0 : 0 < i.1 := by omega
    have hb0 : 0 < i.2 := by omega
    refine ⟨Nat.lcm_pos ha0 hb0,?_,?_⟩
    · apply le_trans _ hB2
      rw [pow_two, ← Nat.cast_mul]
      exact_mod_cast (Nat.lcm_le_mul ha0 hb0).trans (Nat.mul_le_mul ha' hb')
    · rw [norm_mul]
      exact (mul_le_mul (hlam _ hi1) (hlam _ hi2) (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem selberg_square_expansion (Y α : ℝ) (d B : ℕ) (lam : ℕ → ℂ) :
    (∑ n ∈ (Icc 0 ⌊2*Y⌋₊).filter (fun n : ℕ => Y < (n:ℝ) ∧ (n:ℝ) ≤ 2*Y),
      (∑ i ∈ (Icc 1 B).filter (fun i => i∣n), lam i)^2 *
        fourier (2*(n:ℤ)^d) (α : AddCircle (1:ℝ))) =
    ∑ i ∈ (Icc 1 B ×ˢ Icc 1 B), (lam i.1*lam i.2) * summand Y d (i.1.lcm i.2) α := by
  classical
  let T := Icc 1 B
  let W := (Icc 0 ⌊2*Y⌋₊).filter (fun n : ℕ => Y < (n:ℝ) ∧ (n:ℝ) ≤ 2*Y)
  let F := fun n : ℕ => fourier (2*(n:ℤ)^d) (α : AddCircle (1:ℝ))
  change (∑ n ∈ W, (∑ i ∈ T.filter (fun i => i∣n), lam i)^2 * F n) =
    ∑ i ∈ T ×ˢ T, (lam i.1*lam i.2) * summand Y d (i.1.lcm i.2) α
  calc
    _ = ∑ n ∈ W, ∑ i ∈ T ×ˢ T,
        if i.1.lcm i.2 ∣ n then (lam i.1*lam i.2)*F n else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [pow_two, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_product]
      refine sum_congr rfl (fun a ha => ?_)
      rw [Finset.sum_mul]
      refine sum_congr rfl (fun b hb => ?_)
      simp only [Nat.lcm_dvd_iff]
      by_cases h₁ : a ∣ n <;> by_cases h₂ : b ∣ n <;> simp [h₁,h₂]
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i hi
      unfold summand
      rw [Finset.mul_sum]
      have he : (Icc 0 ⌊2*Y⌋₊).filter (fun n : ℕ =>
          Y < (n:ℝ) ∧ (n:ℝ) ≤ 2*Y ∧ i.1.lcm i.2∣n) =
          W.filter (fun n => i.1.lcm i.2∣n) := by
        ext n
        simp [W, and_assoc]
      rw [he, Finset.sum_filter (s := W) (fun n => i.1.lcm i.2∣n)]

theorem selberg_square_minor (d : ℕ) (hd : 2 ≤ d) :
    ∃ Y₀ C : ℝ, 4 ≤ Y₀ ∧ 0 < C ∧
      ∀ (Y α : ℝ) (B : ℕ) (lam : ℕ → ℂ),
      Y₀ ≤ Y → (B:ℝ) ≤ Y^(rho d) →
      (∀ i ∈ Icc 1 B, ‖lam i‖ ≤ 1) →
      offRationalBoxes α (Y^(kappa d)) (2*Y^(kappa d/2-d)) →
      Real.log (2*Y) *
        ‖∑ n ∈ (Icc 0 ⌊2*Y⌋₊).filter (fun n : ℕ => Y < (n:ℝ) ∧ (n:ℝ) ≤ 2*Y),
          (∑ i ∈ (Icc 1 B).filter (fun i => i∣n), lam i)^2 *
          fourier (2*(n:ℤ)^d) (α : AddCircle (1:ℝ))‖ ≤
      C*Y^(1-saving d/2) := by
  obtain ⟨Y₀,C,h₀,hC,hminor⟩ := selberg_pairs_minor d hd
  refine ⟨Y₀,C,h₀,hC,?_⟩
  intro Y α B lam hy hb hl ha
  rw [selberg_square_expansion]
  exact hminor Y α B lam hy hb hl ha

theorem real_selberg_signal_minor (d : ℕ) (hd : 2 ≤ d) :
    ∃ Y₀ C : ℝ, 4 ≤ Y₀ ∧ 0 < C ∧
      ∀ (Y α : ℝ) (B : ℕ) (lam : ℕ → ℝ),
      Y₀ ≤ Y → (B:ℝ) ≤ Y^(rho d) →
      (∀ i ∈ Icc 1 B, |lam i| ≤ 1) →
      offRationalBoxes α (Y^(kappa d)) (2*Y^(kappa d/2-d)) →
      ‖∑ n ∈ (Icc 0 ⌊2*Y⌋₊).filter (fun n : ℕ => Y < (n:ℝ) ∧ (n:ℝ) ≤ 2*Y),
        ((Real.log (2*Y)*(∑ i ∈ (Icc 1 B).filter (fun i => i∣n), lam i)^2 : ℝ) : ℂ) *
          fourier (2*(n:ℤ)^d) (α : AddCircle (1:ℝ))‖ ≤ C*Y^(1-saving d/2) := by
  obtain ⟨Y₀,C,h₀,hC,hminor⟩ := selberg_square_minor d hd
  refine ⟨Y₀,C,h₀,hC,?_⟩
  intro Y α B lam hy hb hlam ha
  have hlog : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith [h₀.trans hy])
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, mul_assoc]
  rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  exact hminor Y α B (fun i => (lam i:ℂ)) hy hb
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hlam) ha

theorem real_selberg_signal_floor_minor (d : ℕ) (hd : 2 ≤ d) :
    ∃ Y₀ C : ℝ, 4 ≤ Y₀ ∧ 0 < C ∧
      ∀ (Y α : ℝ) (lam : ℕ → ℝ),
      Y₀ ≤ Y →
      let B := ⌊Y^(rho d)⌋₊
      (∀ i ∈ Icc 1 B, |lam i| ≤ 1) →
      offRationalBoxes α (Y^(kappa d)) (2*Y^(kappa d/2-d)) →
      ‖∑ n ∈ (Icc 0 ⌊2*Y⌋₊).filter (fun n : ℕ => Y < (n:ℝ) ∧ (n:ℝ) ≤ 2*Y),
        ((Real.log (2*Y)*(∑ i ∈ (Icc 1 B).filter (fun i => i∣n), lam i)^2 : ℝ) : ℂ) *
          fourier (2*(n:ℤ)^d) (α : AddCircle (1:ℝ))‖ ≤ C*Y^(1-saving d/2) := by
  obtain ⟨Y₀,C,h₀,hC,hminor⟩ := real_selberg_signal_minor d hd
  refine ⟨Y₀,C,h₀,hC,?_⟩
  intro Y α lam hy B hlam ha
  have hy0 : 0 ≤ Y := by linarith [h₀.trans hy]
  exact hminor Y α B lam hy (Nat.floor_le (Real.rpow_nonneg hy0 _)) hlam ha

theorem minor_translate_int {α Q η : ℝ} (a : ℤ) :
    offRationalBoxes (α+(a:ℝ)) Q η ↔ offRationalBoxes α Q η := by
  constructor
  · intro h s b hs hq
    have hh := h s (b+(s:ℤ)*a) hs hq
    push_cast at hh
    rw [show (s:ℝ)*(α+(a:ℝ))-((b:ℝ)+(s:ℝ)*(a:ℝ)) =
      (s:ℝ)*α-(b:ℝ) by ring] at hh
    exact hh
  · intro h s b hs hq
    have hh := h s (b-(s:ℤ)*a) hs hq
    push_cast at hh
    rw [show (s:ℝ)*(α+(a:ℝ))-(b:ℝ) = (s:ℝ)*α-((b:ℝ)-(s:ℝ)*(a:ℝ)) by ring]
    exact hh

theorem minor_circle_sign {α Q η : ℝ} :
    offRationalBoxes (-α) Q η ↔ offRationalBoxes α Q η := by
  constructor
  · intro h
    simpa only [neg_neg] using offRationalBoxes_neg h
  · exact offRationalBoxes_neg

end KcNearMinor
