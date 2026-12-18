import Conjectures.Erdos.P66.Graphs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.Fintype.OfMap

/- MathLab, Erdős 66. See Fields for copyright, source and MIT license. -/

/- AlgebraMargins -/
section
/-!
Section 4.2. Explicit margins. Bernoulli's inequality and
(1−θ)(1+θ) ≤ 1 suffice for both ratios, including the coefficient 110.
-/


namespace Erdos66.Digit.Cut

structure Margin (θ : ℝ) : Prop where
  pos : 0 < θ
  small : θ ≤ 1 / 2000

private theorem shuffle (a b c r i f : ℝ) :
    a * (b * c) * (r * (i * f)) = a * r * (b * i * (c * f)) := by ring

namespace Margin

variable {θ : ℝ} (h : Margin θ)

include h

theorem le_one : θ ≤ 1 := by linarith [h.small]

theorem lower_power (n : ℕ) : 1 - (n : ℝ) * θ ≤ (1 - θ) ^ n := by
  have hh := one_add_mul_le_pow (by linarith [h.small] : -2 ≤ -θ) n
  simpa only [mul_neg, sub_eq_add_neg] using hh

theorem reciprocal_power (n : ℕ) : (1 - (n : ℝ) * θ) * (1 + θ) ^ n ≤ 1 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr h.le_one
  calc
    _ ≤ (1 - θ) ^ n * (1 + θ) ^ n :=
      mul_le_mul_of_nonneg_right (h.lower_power n) (pow_nonneg h0 _)
    _ = ((1 - θ) * (1 + θ)) ^ n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg h1 h0) (by nlinarith [sq_nonneg θ])

theorem power34 : (1 + θ) ^ 34 ≤ 4 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have hh := h.reciprocal_power 34
  norm_num only [Nat.cast_ofNat] at hh
  calc
    _ ≤ (4 * (1 - 34 * θ)) * (1 + θ) ^ 34 :=
      le_mul_of_one_le_left (pow_nonneg h0 _) (by linarith [h.small])
    _ ≤ 4 := by rw [mul_assoc]; exact mul_le_of_le_one_right (by norm_num) hh

theorem low_ratio :
    (1 - 85 * θ) * (1 + θ) ^ 34 ≤ (1 - 2 * θ) * (1 - θ) ^ 49 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have hh := h.reciprocal_power 34
  have hl := h.lower_power 49
  norm_num only [Nat.cast_ofNat] at hh hl
  calc
    _ ≤ ((1 - 51 * θ) * (1 - 34 * θ)) * (1 + θ) ^ 34 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg θ]) (pow_nonneg h0 _)
    _ ≤ 1 - 51 * θ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by linarith [h.small]) hh
    _ ≤ (1 - 2 * θ) * (1 - 49 * θ) := by nlinarith [sq_nonneg θ]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by linarith [h.small])

theorem high_ratio :
    (1 + 2 * θ) * (1 + θ) ^ 49 ≤ (1 + 110 * θ) * (1 - θ) ^ 2 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have hc : 0 ≤ 1 + 110 * θ := by linarith [h.pos]
  have hh := h.reciprocal_power 49
  norm_num only [Nat.cast_ofNat] at hh
  have haux : 1 + 2 * θ ≤ (1 + 110 * θ) * (1 - 51 * θ) := by
    nlinarith [h.pos, mul_nonneg h.pos.le (sub_nonneg.mpr h.small)]
  have hstep : 1 - 51 * θ ≤ (1 - θ) ^ 2 * (1 - 49 * θ) := by
    calc
      _ ≤ (1 - 2 * θ) * (1 - 49 * θ) := by nlinarith [sq_nonneg θ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg θ]) (by linarith [h.small])
  calc
    _ ≤ ((1 + 110 * θ) * ((1 - θ) ^ 2 * (1 - 49 * θ))) * (1 + θ) ^ 49 :=
      mul_le_mul_of_nonneg_right (haux.trans (mul_le_mul_of_nonneg_left hstep hc)) (pow_nonneg h0 _)
    _ ≤ _ := by
      rw [← mul_assoc (1 + 110 * θ), mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hc (sq_nonneg _)) hh

theorem high_ratio_two : (1 + 2 * θ) * (1 + θ) ^ 49 ≤ 2 * (1 - θ) ^ 2 :=
  h.high_ratio.trans (mul_le_mul_of_nonneg_right (by linarith [h.small]) (sq_nonneg _))

theorem scaled_low {r I f : ℝ} (hr : 1 ≤ θ * r) (hr0 : 0 ≤ r) (hI : 0 ≤ I)
    (hf : 1 ≤ θ * f) (hf0 : 0 ≤ f) :
    (1 - 2 * θ) * (1 - θ) ^ 49 * (r * (I * f ^ 33)) ≤
      (r - 2) * ((1 - θ) ^ 16 * I * (f - 1) ^ 33) := by
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr h.le_one
  have h2 : 0 ≤ 1 - 2 * θ := by linarith [h.small]
  have hfr : (1 - θ) * f ≤ f - 1 := by nlinarith
  have hrr : (1 - 2 * θ) * r ≤ r - 2 := by nlinarith
  calc
    _ = ((1 - 2 * θ) * r) * ((1 - θ) ^ 16 * I * ((1 - θ) * f) ^ 33) := by
      rw [show 49 = 16 + 33 by decide, pow_add, mul_pow]
      exact shuffle _ _ _ _ _ _
    _ ≤ _ := mul_le_mul hrr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h1 hf0) hfr _)
        (mul_nonneg (pow_nonneg h1 _) hI))
      (by positivity) ((mul_nonneg h2 hr0).trans hrr)

theorem scaled_high {r I f : ℝ} (hr : 1 ≤ θ * r) (hr0 : 0 ≤ r) (hI : 0 ≤ I)
    (hf : 1 ≤ θ * f) (hf0 : 0 ≤ f) :
    (r + 2) * ((1 + θ) ^ 16 * I * (f + 1) ^ 33) ≤
      (1 + 2 * θ) * (1 + θ) ^ 49 * (r * (I * f ^ 33)) := by
  have h1 := h.pos
  have hfr : f + 1 ≤ (1 + θ) * f := by nlinarith
  have hrr : r + 2 ≤ (1 + 2 * θ) * r := by nlinarith
  calc
    _ ≤ ((1 + 2 * θ) * r) * ((1 + θ) ^ 16 * I * ((1 + θ) * f) ^ 33) :=
      mul_le_mul hrr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfr _)
        (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [show 49 = 16 + 33 by decide, pow_add, mul_pow]
      exact (shuffle _ _ _ _ _ _).symm

end Margin

end Erdos66.Digit.Cut
end

/- AlgebraDensity -/
section
/-!
Section 4.2. The actual density parameter is the square of the truncated
support size divided by Q. Keep the full scale factor r I f^33 throughout.
-/


namespace Erdos66.Digit.Cut

open Finset

variable {θ r b y d₀ d Q μ : ℝ}

theorem support_product {m : Fin 16 → ℕ} {p : ℕ}
    (hm : ∀ i, 2 ≤ m i) (hp : ∀ i, (m i : ℝ) - 2 ≤ θ * p) :
    (p : ℝ) ^ 16 ≤ ((∏ i, (p + m i - 2) : ℕ) : ℝ) ∧
      ((∏ i, (p + m i - 2) : ℕ) : ℝ) ≤ (1 + θ) ^ 16 * (p : ℝ) ^ 16 := by
  have hc (i : Fin 16) : ((p + m i - 2 : ℕ) : ℝ) ≤ (1 + θ) * p := by
    rw [Nat.cast_sub (by have := hm i; omega), Nat.cast_add, Nat.cast_ofNat]
    linarith [hp i]
  rw [Nat.cast_prod]
  constructor
  · calc
      _ = ∏ _ : Fin 16, (p : ℝ) := by rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦
        Nat.cast_le.mpr (by have := hm i; omega))
  · calc
      _ ≤ ∏ _ : Fin 16, ((1 + θ) * p) := prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        (fun i _ ↦ hc i)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, mul_pow]

structure Normalized (θ r b μ : ℝ) : Prop where
  margin : Margin θ
  r0 : 0 ≤ r
  size : 1 ≤ θ * r
  b1 : 1 ≤ b
  lower : (1 - θ) ^ 2 * (r * b) ≤ μ
  upper : μ ≤ (1 + θ) ^ 34 * (r * b)

private theorem low_square (a r b y : ℝ) :
    (a * r * (b * y)) ^ 2 = a ^ 2 * (r * b) * (r * b * y ^ 2) := by ring

private theorem high_square (a r b y : ℝ) :
    (a * r * (a ^ 16 * (b * y))) ^ 2 = a ^ 34 * (r * b) * (r * b * y ^ 2) := by ring

theorem normalized (hθ : Margin θ) (hr : 0 ≤ r) (hs : 1 ≤ θ * r)
    (hb : 1 ≤ b) (hy : 0 ≤ y) (hQ : 0 < Q) (hscale : Q = r * b * y ^ 2)
    (h₀ : b * y ≤ d₀) (h₁ : d₀ ≤ (1 + θ) ^ 16 * (b * y))
    (hlo : (r - 1) * d₀ ≤ d) (hhi : d ≤ (r + 1) * d₀) :
    Normalized θ r b (d ^ 2 / Q) := by
  have hp := hθ.pos
  have hb0 := zero_le_one.trans hb
  have hd₀ := (mul_nonneg hb0 hy).trans h₀
  have hr' : (1 - θ) * r ≤ r - 1 := by nlinarith only [hs]
  have hr0 := mul_nonneg (sub_nonneg.mpr hθ.le_one) hr
  have hl := (mul_le_mul hr' h₀ (mul_nonneg hb0 hy) (hr0.trans hr')).trans hlo
  have h := mul_nonneg hr0 (mul_nonneg hb0 hy)
  refine ⟨hθ, hr, hs, hb, ?_, ?_⟩
  · rw [le_div_iff₀ hQ, hscale, ← low_square]
    exact pow_le_pow_left₀ h hl _
  · rw [div_le_iff₀ hQ, hscale, ← high_square]
    exact pow_le_pow_left₀ (h.trans hl) (hhi.trans
      (mul_le_mul (by nlinarith only [hs]) h₁ hd₀ (by positivity))) _

namespace Normalized

variable (h : Normalized θ r b μ)

include h

theorem base_nonneg : 0 ≤ r * b := mul_nonneg h.r0 (zero_le_one.trans h.b1)

theorem lo : 1 ≤ μ := by
  have hr4 : 4 ≤ r := by nlinarith only [h.margin.small, h.r0, h.size]
  have hs : 1 / 4 ≤ (1 - θ) ^ 2 := by nlinarith only [h.margin.small]
  calc
    _ = (1 / 4 : ℝ) * (4 * 1) := by norm_num
    _ ≤ (1 - θ) ^ 2 * (r * b) := mul_le_mul hs
      (mul_le_mul hr4 h.b1 zero_le_one h.r0) (by norm_num) (sq_nonneg _)
    _ ≤ μ := h.lower

theorem hi {K : ℝ} (hrK : r ≤ K) : μ ≤ 4 * K * b := by
  rw [mul_assoc]
  exact h.upper.trans (mul_le_mul h.margin.power34
    (mul_le_mul_of_nonneg_right hrK (zero_le_one.trans h.b1)) h.base_nonneg (by norm_num))

theorem scale_low :
    (1 - 85 * θ) * μ ≤ (1 - 2 * θ) * (1 - θ) ^ 49 * (r * b) := by
  have h0 : 0 ≤ 1 - 85 * θ := by linarith [h.margin.small]
  refine (mul_le_mul_of_nonneg_left h.upper h0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.margin.low_ratio h.base_nonneg

theorem scale_high :
    (1 + 2 * θ) * (1 + θ) ^ 49 * (r * b) ≤ (1 + 110 * θ) * μ := by
  have h0 : 0 ≤ 1 + 110 * θ := by linarith [h.margin.pos]
  refine (mul_le_mul_of_nonneg_right h.margin.high_ratio h.base_nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.lower h0

end Normalized

end Erdos66.Digit.Cut
end

/- AlgebraOuterScale -/
section
/-! Section 4.2. Normalize the inner estimates and absorb upper and lower errors. -/


namespace Erdos66.Digit

open Finset Cut

namespace Cut.Normalized

variable {θ r I f μ δ R : ℝ}

theorem flat (h : Normalized θ r (I * f ^ 33) μ)
    (hθ : θ = δ / 1000) (hI : 0 ≤ I) (hf0 : 0 ≤ f) (hf : 1 ≤ θ * f)
    (hlo : (r - 2) * ((1 - θ) ^ 16 * I * (f - 1) ^ 33) ≤ R)
    (hhi : R ≤ (r + 2) * ((1 + θ) ^ 16 * I * (f + 1) ^ 33)) :
    |R - μ| ≤ δ * μ := by
  have hl := h.scale_low.trans ((h.margin.scaled_low h.size h.r0 hI hf hf0).trans hlo)
  have hu := hhi.trans ((h.margin.scaled_high h.size h.r0 hI hf hf0).trans h.scale_high)
  have hm := mul_nonneg h.margin.pos.le (zero_le_one.trans h.lo)
  have hd : δ = 1000 * θ := by linarith only [hθ]
  rw [hd, abs_le]
  constructor <;> nlinarith only [hl, hu, hm]

theorem bad (h : Normalized θ r (I * f ^ 33) μ)
    (hθ : θ = δ / 1000) (hI : 0 ≤ I) (hf0 : 0 ≤ f) (hf : 1 ≤ θ * f)
    (hhi : R ≤ (r + 2) * (16 * θ * ((1 + θ) ^ 16 * I * (f + 1) ^ 33))) :
    R ≤ δ * μ := by
  have hμ := zero_le_one.trans h.lo
  have hm : 0 ≤ 16 * θ := mul_nonneg (by norm_num) h.margin.pos.le
  have hu := (h.margin.scaled_high h.size h.r0 hI hf hf0).trans h.scale_high
  have hh : (1 + 110 * θ) * μ ≤ 2 * μ :=
    mul_le_mul_of_nonneg_right (by linarith [h.margin.small]) hμ
  rw [mul_left_comm] at hhi
  refine (hhi.trans (mul_le_mul_of_nonneg_left (hu.trans hh) hm)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hθ, h.margin.pos]) hμ

end Cut.Normalized

namespace Encoding

variable {m : Fin 16 → ℕ} {p Q B K : ℕ} [Fact p.Prime] (E : Encoding m p)
    {θ : ℝ}

theorem norm_scale (hθ : Margin θ) (hm : ∀ i, 2 ≤ m i)
    (hp : ∀ i, (m i : ℝ) - 2 ≤ θ * p) (hB : 1 ≤ θ * B) (hQ : B * E.q ≤ Q)
    (hcard : (E.D E.q).card = I m * E.f ^ 33 * ∏ i, (p + m i - 2))
    (hq : E.q = I m * E.f ^ 33 * p ^ 32) :
    Normalized θ ((Q : ℝ) / E.q) ((I m : ℝ) * (E.f : ℝ) ^ 33)
      (((E.D Q).card : ℝ) ^ 2 / Q) := by
  have hq0 : 0 < (E.q : ℝ) := Nat.cast_pos.mpr E.q_pos
  have hB0 : 0 < B := Nat.pos_of_ne_zero (by
    intro h
    rw [h, Nat.cast_zero, mul_zero] at hB
    exact not_le.mpr zero_lt_one hB)
  have hQ0 : 0 < (Q : ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos hB0 E.q_pos).trans_le hQ)
  have hr : (B : ℝ) ≤ (Q : ℝ) / E.q := (le_div_iff₀ hq0).mpr (by exact_mod_cast hQ)
  have hb : 1 ≤ (I m : ℝ) * (E.f : ℝ) ^ 33 := by
    exact_mod_cast (show 1 ≤ I m * E.f ^ 33 from Nat.mul_pos E.I_pos (pow_pos E.f_pos _))
  obtain ⟨hl, hu⟩ := support_product hm hp
  obtain ⟨hlo, hhi⟩ := E.outer_card Q
  apply normalized (y := (p : ℝ) ^ 16) hθ (by positivity)
    (hB.trans (mul_le_mul_of_nonneg_left hr hθ.pos.le)) hb (by positivity) hQ0 _ _ _ hlo hhi
  · have he : (E.q : ℝ) = (I m : ℝ) * (E.f : ℝ) ^ 33 * ((p : ℝ) ^ 16) ^ 2 := by
      rw [hq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    rw [mul_assoc, ← he, div_mul_cancel₀ _ hq0.ne']
  · rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_left_comm ((1 + θ) ^ 16)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem scale_upper (hK : Q ≤ K * E.q) :
    (Q : ℝ) / E.q ≤ K := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr E.q_pos : 0 < (E.q : ℝ))]
  exact_mod_cast hK

end Encoding

end Erdos66.Digit
end

/- AlgebraOuterEstimates -/
section
/-!
Section 4.2. The outer radix estimates for arbitrary truncation and any
subfamily supported on the exceptional inner pairs.
-/


namespace Erdos66.Digit.Encoding

open Finset Cut

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]

structure OuterEstimates (E : Encoding m p) (Q K : ℕ) (θ δ : ℝ) : Prop where
  lo : 1 ≤ ((E.D Q).card : ℝ) ^ 2 / Q
  hi : ((E.D Q).card : ℝ) ^ 2 / Q ≤ 4 * K * (I m : ℝ) * (E.f : ℝ) ^ 33
  flat : ∀ n < Q, |((E.outer_pairs Q n).card : ℝ) - ((E.D Q).card : ℝ) ^ 2 / Q| ≤
    δ * (((E.D Q).card : ℝ) ^ 2 / Q)
  bad : ∀ n < Q, ∀ T : Finset (ℕ × ℕ), T ⊆ E.outer_pairs Q n →
    ∀ bad : ℕ → Finset (ℕ × ℕ),
      (∀ x ∈ T, (x.1 % E.q, x.2 % E.q) ∈ bad ((x.1 + x.2) % E.q)) →
      (∀ v < E.q, ((bad v).card : ℝ) ≤
        16 * θ * ((1 + θ) ^ 16 * (I m : ℝ) * ((E.f : ℝ) + 1) ^ 33)) →
      (T.card : ℝ) ≤ δ * (((E.D Q).card : ℝ) ^ 2 / Q)

theorem outer_estimates (E : Encoding m p) {δ θ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hθ : θ = δ / 1000)
    (hm : ∀ i, 2 ≤ m i) (hf : 1 ≤ θ * E.f) (hp : ∀ i, (m i : ℝ) - 2 ≤ θ * p)
    {Q B K : ℕ} (hB : 1 ≤ θ * B) (hQ : B * E.q ≤ Q) (hK : Q ≤ K * E.q)
    (hcard : (E.D E.q).card = I m * E.f ^ 33 * ∏ i, (p + m i - 2))
    (hq : E.q = I m * E.f ^ 33 * p ^ 32)
    (hL : ∀ v < E.q, (1 - θ) ^ 16 * (I m : ℝ) * ((E.f : ℝ) - 1) ^ 33 ≤
      ((E.outer_pairs E.q v).card : ℝ))
    (hU : ∀ v < E.q, ((E.outer_pairs E.q v).card : ℝ) ≤
      (1 + θ) ^ 16 * (I m : ℝ) * ((E.f : ℝ) + 1) ^ 33) :
    E.OuterEstimates Q K θ δ := by
  have h : Margin θ := ⟨by linarith, by linarith⟩
  have hn := E.norm_scale h hm hp hB hQ hcard hq
  have hp0 := h.pos
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr h.le_one
  have hf1 : 0 ≤ (E.f : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ E.f from E.f_pos))
  refine ⟨hn.lo, ?_, ?_, ?_⟩
  · rw [mul_assoc (4 * (K : ℝ))]
    exact hn.hi (E.scale_upper hK)
  · intro n hnt
    exact hn.flat hθ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hf
      (E.outer_lower hnt (by positivity) hL) (E.outer_upper hnt (by positivity) hU)
  · intro n hnt T hT bad hm' hU'
    exact hn.bad hθ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hf
      (E.outer_bad hnt T hT bad hm' (by positivity) hU')

end Erdos66.Digit.Encoding
end

/- DigitsTileLabels -/
section
/-! Repeated entries survive the reduction to the inner period. This
argument also includes appended hash labels and a short final copy. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {Q K H B : ℕ}
    {E : Encoding m p} {θ δ : ℝ}

theorem estimates (E : Encoding m p) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hθ : θ = δ/1000) (hm : ∀ i, 2 ≤ m i) (hf : 1 ≤ θ * E.f)
    (hp : ∀ i, (m i : ℝ)-2 ≤ θ*p)
    (hB : 1 ≤ θ*B) (hQ : B*E.q ≤ Q) (hK : Q ≤ K*E.q)
    (hA : ∀ i, (E.A i).Good θ) (hsh : PrefixShift E.shifts) :
    E.OuterEstimates Q K θ δ := by
  have h₀ : 0 ≤ θ := by linarith
  have h₁ : θ ≤ 1 := by linarith
  exact E.outer_estimates hδ hδ' hθ hm hf hp hB hQ hK
    (E.inner_card hA hsh) E.q_eq
    (fun _ ht ↦ (E.inner_bounds hA hsh h₀ h₁ ht).1)
    (fun _ ht ↦ (E.inner_bounds hA hsh h₀ h₁ ht).2)

namespace Labeling

variable (Z : E.Labeling Q K H)

theorem mean_eq : (Z.tile.table Z.tile).mean = (#(E.D Q):ℝ)^2/Q := by rw [sq]; rfl

theorem cyclic_eq {n : ℕ} (hn : n < Q) :
    (Z.tile.table Z.tile).cyclic n false = #(E.outer_pairs Q n) := by
  rw [Block.cyclic_eq_card _ hn]
  rfl

theorem duplicate_bad {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ Z.tile.duplicate n) :
    E.remPair x ∈ E.bad ((x.1+x.2) % E.q) := by
  obtain ⟨hx,y,hy,hne,hs,hl,hr⟩ := mem_filter.mp hx
  exact (show Z.Same y x from ⟨(mem_cyclicPairs.mp hy).1,(mem_cyclicPairs.mp hx).1,
    hs,hl,hr⟩).repeated hne

theorem repeated_bound (h : E.OuterEstimates Q K θ δ)
    (hA : ∀ i, (E.A i).Good θ) (hsh : PrefixShift E.shifts) (h₀ : 0 ≤ θ)
    {n : ℕ} (hn : n < Q) :
    ((Z.tile.table Z.tile).heavy n false : ℝ) ≤ δ * (Z.tile.table Z.tile).mean := by
  rw [Z.mean_eq]
  exact (Nat.cast_le.mpr (Z.tile.heavy_le_duplicate hn)).trans
    (h.bad n hn (Z.tile.duplicate n) (filter_subset _ _) E.bad
      (fun _ hx ↦ Z.duplicate_bad hx) (fun _ hv ↦ E.inner_bad hA hsh h₀ hv))

theorem good (h : E.OuterEstimates Q K θ δ) (hA : ∀ i, (E.A i).Good θ)
    (hsh : PrefixShift E.shifts) (h₀ : 0 ≤ θ)
    (hr : log #(Z.tile.table Z.tile).rows ≤ δ * log Q) :
    Z.tile.Good δ (4*K*(I m:ℝ)*(E.f:ℝ)^33) where
  lo := by rw [Z.mean_eq]; exact h.lo
  hi := by rw [Z.mean_eq]; exact h.hi
  det := Z.deterministic
  edge n _ := Z.edge hA hsh n
  flat n hn := by rw [Z.mean_eq,Z.cyclic_eq hn]; exact h.flat n hn
  repeats _ hn := Z.repeated_bound h hA hsh h₀ hn
  records := hr

def row (n : ℕ) := (Z.tile.table Z.tile).entry n false

theorem row_sum {n : ℕ} (hn : n < Q) :
    (∑ e, ∑ u, ∑ v, Z.row n e u v) = #(E.outer_pairs Q n) := by
  rw [← Z.cyclic_eq hn]
  exact sum_congr rfl fun e _ ↦ (Z.tile.table Z.tile).sum_entries n false e

def maxRows (m : Fin 16 → ℕ) (f K : ℕ) := 8*K*I m*f^33

theorem row_total (h : E.OuterEstimates Q K θ δ) (hδ : δ < 1/2)
    {n : ℕ} (hn : n < Q) :
    (∑ e, ∑ u, ∑ v, Z.row n e u v) ≤ maxRows m E.f K := by
  rw [Z.row_sum hn]
  have h₁ := (abs_le.mp (h.flat n hn)).2
  have h₂ := mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) (zero_le_one.trans h.lo)
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold maxRows
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith [h.hi]

end Labeling
end Erdos66.Digit.Encoding
end
end

/- RemoteDictionary -/
section
/-! A dictionary for each coordinate and one list of the nonzero entries.
The labels need no global inverse. An entry uses only local witnesses for
the preimages of its two labels. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote.Records

theorem slots {X Y : Type*} {S : Finset X} {L : ℕ} (hs : S.card ≤ L)
    (g : Y → X) (hg : ∀ x ∈ S, ∃ y, g y = x) :
    ∃ f : Fin L → Option Y, ∀ x, x ∈ S ↔ ∃ i y, f i = some y ∧ g y = x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin L) by simpa)
  choose b hb using (fun x : S ↦ hg x x.property)
  let f := Function.extend e (fun x ↦ some (b x)) (fun _ ↦ none)
  have he (x : S) : f (e x) = some (b x) := e.injective.extend_apply _ _ _
  refine ⟨f,fun x ↦ ⟨?_,?_⟩⟩
  · intro hx
    let z : S := ⟨x,hx⟩
    exact ⟨e z,b z,he z,hb z⟩
  · rintro ⟨i,y,hy,rfl⟩
    by_cases hi : ∃ z, e z = i
    · obtain ⟨z,rfl⟩ := hi
      rw [he] at hy
      rw [← Option.some.inj hy,hb]
      exact z.property
    · have h0 : f i = none := Function.extend_apply' _ _ _ hi
      simp [h0] at hy

theorem dictionary {X : Type*} {U A : Finset X} {K : ℕ}
    (ha : 0 < A.card) (hu : U ⊆ A) (hk : U.card ≤ K) :
    ∃ d : Fin K → A, ∀ x ∈ U, ∃ i, (d i).val = x := by
  obtain ⟨a,ha⟩ := card_pos.mp ha
  obtain ⟨f,hf⟩ := slots hk (fun y : A ↦ y.val) (fun x hx ↦ ⟨⟨x,hu hx⟩,rfl⟩)
  refine ⟨fun i ↦ (f i).getD ⟨a,ha⟩,?_⟩
  intro x hx
  obtain ⟨i,y,he,rfl⟩ := (hf x).mp hx
  exact ⟨i,by simp [he]⟩

abbrev Dict (K : Fin 16 → ℕ) (A : Fin 16 → Finset (ℕ × ℕ)) :=
  ∀ i, Fin (K i) → A i

abbrev Packet (K : Fin 16 → ℕ) (G : ℕ) (J : Type) :=
  Bool × J × J × (∀ i, Fin (K i)) × Fin (G+1)

abbrev Table (Q : ℕ) := Bool → Fin Q → Fin Q → ℕ

abbrev Data (Q : ℕ) := Bool × Fin Q × Fin Q × ℕ

abbrev Book (K : Fin 16 → ℕ) (A : Fin 16 → Finset (ℕ × ℕ)) (L G : ℕ) (J : Type) :=
  Dict K A × (Fin L → Option (Packet K G J))

variable {J : Type} {Q L G : ℕ} {K : Fin 16 → ℕ} {A : Fin 16 → Finset (ℕ × ℕ)}

def entries (r : Table Q) : Finset (Data Q) :=
  ((univ : Finset (Bool × Fin Q × Fin Q)).filter
    (fun x ↦ 0 < r x.1 x.2.1 x.2.2)).image
      (fun x ↦ (x.1,x.2.1,x.2.2,r x.1 x.2.1 x.2.2))

theorem mem_entries {r : Table Q} {e : Bool} {x y : Fin Q} {n : ℕ} :
    (e,x,y,n) ∈ entries r ↔ 0 < n ∧ r e x y = n := by
  constructor
  · intro h
    obtain ⟨⟨e',x',y'⟩,ha,he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    exact ⟨(mem_filter.mp ha).2,rfl⟩
  · rintro ⟨h,rfl⟩
    exact mem_image.mpr ⟨(e,x,y),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem entries_card (r : Table Q) :
    (entries r).card ≤ ∑ e, ∑ x, ∑ y, r e x y := by
  refine card_image_le.trans ?_
  rw [card_eq_sum_ones,sum_filter]
  have h : (∑ i : Bool × Fin Q × Fin Q, r i.1 i.2.1 i.2.2) = ∑ e, ∑ x, ∑ y, r e x y := by
    simp only [Fintype.sum_prod_type]
  refine le_trans ?_ h.le
  exact sum_le_sum fun _ _ ↦ by split_ifs <;> omega

def unpack (encode : J → (Fin 16 → ℕ) → Fin Q) (d : Dict K A) (z : Packet K G J) :
    Data Q :=
  let u := fun i ↦ (d i (z.2.2.2.1 i)).val
  (z.1,encode z.2.1 (fun i ↦ (u i).1),encode z.2.2.1 (fun i ↦ (u i).2),z.2.2.2.2.val)

def realizes (encode : J → (Fin 16 → ℕ) → Fin Q) (b : Book K A L G J) (r : Table Q) :=
  ∀ a, a ∈ entries r ↔ ∃ i z, b.2 i = some z ∧ unpack encode b.1 z = a

theorem unique {encode : J → (Fin 16 → ℕ) → Fin Q} {b : Book K A L G J} {r r' : Table Q}
    (h : realizes encode b r) (h' : realizes encode b r') : r = r' := by
  funext e x y
  have he (n : ℕ) := (h (e,x,y,n)).trans (h' (e,x,y,n)).symm
  simp only [mem_entries] at he
  by_cases hr : 0 < r e x y
  · exact ((he _).mp ⟨hr,rfl⟩).2.symm
  by_cases hr' : 0 < r' e x y
  · exact ((he _).mpr ⟨hr',rfl⟩).2
  omega

theorem book_exists {U : Fin 16 → Finset (ℕ × ℕ)} {r : Table Q}
    (encode : J → (Fin 16 → ℕ) → Fin Q)
    (ha : ∀ i, 0 < (A i).card) (hu : ∀ i, U i ⊆ A i ∧ (U i).card ≤ K i)
    (hl : (∑ e, ∑ x, ∑ y, r e x y) ≤ L) (hg : ∀ e x y, r e x y ≤ G)
    (hw : ∀ e x y, 0 < r e x y → ∃ a b : J, ∃ u v : Fin 16 → ℕ,
      encode a u = x ∧ encode b v = y ∧ ∀ i, (u i,v i) ∈ U i) :
    ∃ b : Book K A L G J, realizes encode b r := by
  choose d hd using fun i ↦ dictionary (ha i) (hu i).1 (hu i).2
  have h : ∀ z ∈ entries r, ∃ v : Packet K G J, unpack encode d v = z := by
    rintro ⟨e,x,y,n⟩ hz
    obtain ⟨hn,rfl⟩ := mem_entries.mp hz
    obtain ⟨a,b,u,v,hx,hy,huv⟩ := hw e x y hn
    choose t ht using fun i ↦ hd i _ (huv i)
    refine ⟨(e,a,b,t,⟨r e x y,Nat.lt_succ_of_le (hg e x y)⟩),?_⟩
    simp [unpack,ht,hx,hy]
  obtain ⟨f,hf⟩ := slots ((entries_card r).trans hl) (unpack encode d) h
  exact ⟨(d,f),hf⟩

end Erdos66.Remote.Records
end
end

/- RemoteRecords -/
section
/-! Record count in §4.3. A coordinate stores each active pair of planar
labels only once, however many completed digit pairs use it. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote
namespace Records

variable {J : Type} [Fintype J] {Q L G : ℕ} {K : Fin 16 → ℕ} {A : Fin 16 → Finset (ℕ × ℕ)}

theorem book_card (K : Fin 16 → ℕ) (A : Fin 16 → Finset (ℕ × ℕ)) (L G : ℕ) (J : Type)
    [Fintype J] :
    Fintype.card (Book K A L G J) = (∏ i, (A i).card ^ K i) *
      (2*(Fintype.card J*(Fintype.card J*((∏ i, K i)*(G+1))))+1)^L := by
  unfold Book Dict Packet
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_fun,Fintype.card_option]
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_pi,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_coe]

theorem image_le {T : Finset ℕ} {r : ℕ → Table Q}
    {encode : J → (Fin 16 → ℕ) → Fin Q}
    (h : ∀ t ∈ T, ∃ b : Book K A L G J, realizes encode b (r t)) :
    (T.image r).card ≤ Fintype.card (Book K A L G J) := by
  have he : ∀ x : T.image r, ∃ b : Book K A L G J, realizes encode b x.val := by
    intro x
    obtain ⟨t,ht,ht'⟩ := mem_image.mp x.property
    rw [← ht']
    exact h t ht
  choose b hb using he
  have hi : Function.Injective b := by
    intro x y hxy
    have hx := hb x
    rw [hxy] at hx
    exact Subtype.ext (unique hx (hb y))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective b hi

def unitCost (K : Fin 16 → ℕ) (G : ℕ) : ℝ := 2*((↑(∏ i, K i) : ℝ)*(G+1)) + 1

def overhead (K : Fin 16 → ℕ) (L G : ℕ) := 1 + (L : ℝ)*(log (unitCost K G)+2)

theorem unit_one (K : Fin 16 → ℕ) (G : ℕ) : 1 ≤ unitCost K G :=
  le_add_of_nonneg_left (by positivity)

theorem overhead_one (K : Fin 16 → ℕ) (L G : ℕ) : 1 ≤ overhead K L G :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (log_nonneg (unit_one _ _)) (by norm_num)))

theorem packet_cost {N : ℕ} (hN : 0 < N) (K : Fin 16 → ℕ) (L G : ℕ) :
    log (↑((2*(N*(N*((∏ i, K i)*(G+1))))+1)^L : ℕ) : ℝ) ≤
      overhead K L G * (1+log N) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_of_lt hN
  have hn' := zero_lt_one.trans_le hn
  have hu := zero_lt_one.trans_le (unit_one K G)
  have hp : (↑(2*(N*(N*((∏ i,K i)*(G+1))))+1 : ℕ) : ℝ) ≤ unitCost K G * (N:ℝ)^2 := by
    have h2 := one_le_pow₀ hn (n := 2)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    unfold unitCost
    linarith only [h2]
  rw [Nat.cast_pow, log_pow]
  refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hp) (Nat.cast_nonneg _)).trans ?_
  rw [log_mul hu.ne' (by positivity), log_pow,Nat.cast_ofNat, overhead]
  have h0 := log_nonneg hn
  have h1 := log_nonneg (unit_one K G)
  linarith only [h0,Nat.cast_nonneg (α := ℝ) L,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (mul_nonneg h0 h1)]

theorem book_cost [Nonempty J] (ha : ∀ i, 0 < (A i).card) (K : Fin 16 → ℕ) (L G : ℕ) :
    log (Fintype.card (Book K A L G J)) ≤
      (∑ i, (K i : ℝ)*log (A i).card) + overhead K L G * (1+log (Fintype.card J)) := by
  have hd : 0 < ∏ i, (A i).card ^ K i := prod_pos fun i _ ↦ pow_pos (ha i) _
  rw [book_card,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_prod,
    log_prod (by intro i _; exact_mod_cast (pow_pos (ha i) (K i)).ne')]
  simp only [Nat.cast_pow,log_pow]
  refine add_le_add le_rfl ?_
  simpa only [Nat.cast_pow,log_pow] using packet_cost (Fintype.card_pos (α := J)) K L G

theorem log_mono_card {a b : ℕ} (h : a ≤ b) :
    log a ≤ log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.cast_zero,log_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [Nat.cast_zero,log_zero]
    exact log_nonneg (by exact_mod_cast Nat.one_le_of_lt hb)
  exact log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h)

end Records

theorem records_bound (K : Fin 16 → ℕ) (L G : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : Type) [Fintype J] [Nonempty J] (Q : ℕ)
      (A : Fin 16 → Finset (ℕ × ℕ)) (T : Finset ℕ)
      (row : ℕ → Bool → Fin Q → Fin Q → ℕ) (encode : J → (Fin 16 → ℕ) → Fin Q)
      (U : ℕ → Fin 16 → Finset (ℕ × ℕ)),
      (∀ i, 0 < (A i).card) →
      (∀ t ∈ T, ∀ i, U t i ⊆ A i ∧ (U t i).card ≤ K i) →
      (∀ t ∈ T, (∑ e, ∑ x, ∑ y, row t e x y) ≤ L) →
      (∀ t ∈ T, ∀ e x y, row t e x y ≤ G) →
      (∀ t ∈ T, ∀ e x y, 0 < row t e x y → ∃ a b : J, ∃ u v : Fin 16 → ℕ,
        encode a u = x ∧ encode b v = y ∧ ∀ i, (u i,v i) ∈ U t i) →
      log (T.image row).card ≤
        (∑ i, (K i : ℝ)*log (A i).card) + C*(1+log (Fintype.card J)) := by
  refine ⟨Records.overhead K L G,Records.overhead_one K L G,?_⟩
  intro J _ _ Q A T row encode U ha hu hl hg hw
  have hc := Records.image_le (T := T) (r := row) (encode := encode)
    (fun t ht ↦ Records.book_exists encode ha (hu t ht) (hl t ht) (hg t ht) (hw t ht))
  exact (Records.log_mono_card hc).trans (Records.book_cost ha K L G)

end Erdos66.Remote
end
end

/- DigitsDictionary -/
section
/-! The record at a target only needs a dictionary of active letters
at each depth. Its size is bounded by the number of prefixes, even
when many different complete words use the same letter. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {Q K H : ℕ}
    {E : Encoding m p} {θ δ : ℝ}

def depth (m : Fin 16 → ℕ) (i : Fin 16) := ∏ j ∈ Iic i, 2*m j

def capacity (m : Fin 16 → ℕ) (i : Fin 16) := 2^34 * depth m i

def alphabet (E : Encoding m p) (i : Fin 16) := (E.A i).labels ×ˢ (E.A i).labels

theorem labels_pos (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i) (i : Fin 16) :
    0 < #(E.A i).labels := by
  let u : Fin (m i) := ⟨0,E.pos i⟩
  have hc : 0 < #((E.A i).E u) := by
    rw [(hA i).card u, ZMod.card]
    have hp : 0 < p := Fact.out (p := Nat.Prime p) |>.pos
    have hh := hm i
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact card_pos.mpr ⟨_, Chart.mem_labels hx⟩

theorem alphabet_pos (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i) (i : Fin 16) :
    0 < #(E.alphabet i) := by
  rw [alphabet,card_product]
  exact Nat.mul_pos (labels_pos hA hm i) (labels_pos hA hm i)

def unionAll {α : Type*} (A : Finset (ℕ × ℕ)) (F : α → Finset (ℕ × ℕ)) :=
  A.filter (fun c ↦ ∃ i, c ∈ F i)

theorem mem_unionAll {α : Type*} {A : Finset (ℕ × ℕ)} {F : α → Finset (ℕ × ℕ)}
    {x : ℕ × ℕ} : x ∈ unionAll A F ↔ x ∈ A ∧ ∃ i, x ∈ F i := mem_filter

theorem unionAll_size {α : Type*} [Fintype α] (F : α → Finset (ℕ × ℕ)) {k : ℕ}
    {A : Finset (ℕ × ℕ)} (hc : ∀ i, #(F i) ≤ k) :
    unionAll A F ⊆ A ∧ #(unionAll A F) ≤ Fintype.card α * k := by
  constructor
  · exact fun _ h ↦ (mem_unionAll.mp h).1
  · rw [← card_univ]
    refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul univ F k (fun i _ ↦ hc i))
    intro c h
    obtain ⟨i,hi⟩ := (mem_unionAll.mp h).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

def entries (E : Encoding m p) (Q n : ℕ) (i : Fin 16) (h : Bool × Bits) :=
  (E.branches ((n+Q*h.1.toNat) % E.q) h.2).image (fun w ↦ pairLetters E.A E.shifts w i)

def dictionary (E : Encoding m p) (Q n : ℕ) (i : Fin 16) :=
  unionAll (E.alphabet i) (E.entries Q n i)

theorem path_count (k : ℕ) : Fintype.card (Bool × (Fin k → Bool)) = 2^(k+1) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_succ']

theorem dictionary_size (hA : ∀ i, (E.A i).Good θ)
    (hf : PrefixShift E.shifts) (h₁ : θ ≤ 1) (Q n : ℕ) (i : Fin 16) :
    E.dictionary Q n i ⊆ E.alphabet i ∧ #(E.dictionary Q n i) ≤ capacity m i := by
  rw [capacity, ← path_count 33]
  refine unionAll_size (E.entries Q n i) ?_
  intro h
  exact pairLetters_card hA hf h₁ (Nat.mod_lt _ E.I_pos) _ i

theorem membership {x : ℕ × ℕ} (hx : E.atDigit Q x)
    {n : ℕ} {e : Bool} (he : x.1+x.2 = n+Q*e.toNat) (i : Fin 16) :
    (E.letters x.1 i,E.letters x.2 i) ∈ E.entries Q n i (e,E.bitPair x) := by
  have h := hx.branch
  rw [he] at h
  unfold entries
  exact mem_image.mpr ⟨E.readPair x,h,rfl⟩

theorem mem_dictionary {x : ℕ × ℕ} (hx : E.atDigit Q x)
    {n : ℕ} {e : Bool} (he : x.1+x.2 = n+Q*e.toNat) (i : Fin 16) :
    (E.letters x.1 i,E.letters x.2 i) ∈ E.dictionary Q n i := by
  unfold dictionary
  refine mem_unionAll.mpr ⟨?_, (e,E.bitPair x), membership hx he i⟩
  exact pairLetters_mem hx.branch i

namespace Labeling
variable (Z : E.Labeling Q K H)

theorem dictionary_sound (n : ℕ) (e : Bool) (u v : Fin Q)
    (hr : 0 < Z.row n e u v) :
    ∃ a b : Aux m E.f K H, ∃ w z : Fin 16 → ℕ,
      Z.encode a w = u ∧ Z.encode b z = v ∧ ∀ i, (w i,z i) ∈ E.dictionary Q n i := by
  obtain ⟨x,hx,hu,hv⟩ := Labeled.entry_pos.mp hr
  obtain ⟨hs,he⟩ := Block.mem_pairs.mp hx
  have hh : E.atDigit Q x := hs
  exact ⟨Z.aux x.1,Z.aux x.2,E.letters x.1,E.letters x.2,
    (Z.encode_eq hh.lo).trans hu,(Z.encode_eq hh.hi).trans hv,
    mem_dictionary hh (n := n) (e := e) he⟩

theorem rows_eq :
    (Z.tile.table Z.tile).rows = (range Q).image Z.row := by
  ext r
  simp only [Labeled.rows,mem_image]
  rfl

end Labeling

theorem record_control (m : Fin 16 → ℕ) (f K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p Q H : ℕ} [Fact p.Prime] {E : Encoding m p}
      (Z : E.Labeling Q K H) {θ δ : ℝ}, E.f = f →
      (∀ i, 2 ≤ m i) → (∀ i, (E.A i).Good θ) → PrefixShift E.shifts →
      θ ≤ 1 → δ < 1/2 → E.OuterEstimates Q K θ δ →
      log #(Z.tile.table Z.tile).rows ≤
        (∑ i, (capacity m i:ℝ)*log #(E.alphabet i)) +
          C*(1+log (Fintype.card (Aux m E.f K H))) := by
  obtain ⟨C,hC,hr⟩ := records_bound (capacity m) (Labeling.maxRows m f K) (2^16)
  refine ⟨C,hC,?_⟩
  intro p Q H hp E Z θ δ hf hm hA hsh h₁ hδ he
  let _ : Nonempty (Aux m E.f K H) := ⟨Z.aux 0⟩
  rw [Z.rows_eq]
  refine hr (Aux m E.f K H) Q E.alphabet (range Q) Z.row Z.encode (E.dictionary Q)
    (alphabet_pos hA hm) (fun n _ ↦ dictionary_size hA hsh h₁ Q n)
    ?_ (fun n _ ↦ Z.edge hA hsh n) (fun n _ ↦ Z.dictionary_sound n)
  intro n hn
  rw [← hf]
  exact Z.row_total he hδ (mem_range.mp hn)

end Erdos66.Digit.Encoding
end
end

/- DigitsCost -/
section
/-! Dictionary labels contribute a prescribed small multiple of log Q.
Everything else in the record has bounded cost apart from the two
appended hash labels per realized entry. -/


open Finset Real Filter
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime] {Q K H f : ℕ}
    {E : Encoding m p} {θ δ C : ℝ}

theorem alphabet_sum (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i) :
    (∑ i, (capacity m i:ℝ) * log #(E.alphabet i)) =
      2^35 * ∑ i, (depth m i:ℝ) * log #(E.A i).labels := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h₀ : (#(E.A i).labels:ℝ) ≠ 0 := (Nat.cast_pos.mpr (labels_pos hA hm i)).ne'
  rw [capacity, Nat.cast_mul, alphabet, card_product, Nat.cast_mul, log_mul h₀ h₀]
  norm_num
  ring

theorem alphabet_bound (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i)
    (hδ : 0 < δ) (hQ : p ≤ Q)
    (hs : (∑ i, (depth m i:ℝ) * log #(E.A i).labels) ≤ δ / 2^36 * log p) :
    (∑ i, (capacity m i:ℝ) * log #(E.alphabet i)) ≤ δ/2 * log Q := by
  rw [alphabet_sum hA hm]
  refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  have hl := log_le_log (Nat.cast_pos.mpr hp.out.pos) (Nat.cast_le.mpr hQ)
  linarith [mul_le_mul_of_nonneg_left hl hδ.le]

def fixed (m : Fin 16 → ℕ) (f K : ℕ) := I m * f^33 * K * 2

theorem aux_card (m : Fin 16 → ℕ) (f K H : ℕ) :
    Fintype.card (Aux m f K H) = fixed m f K * H := by
  simp only [Aux, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, fixed, Nat.mul_assoc]

theorem aux_cost (hm : ∀ i, 2 ≤ m i) (hf : 0 < f) (hk : 0 < K)
    (hδ : 0 < δ) (hc : 1 ≤ C) :
    ∀ᶠ Q : ℕ in atTop,
    C*(1 + log (Fintype.card (Aux m f K (hashSize Q ^ 2)))) ≤ δ/2 * log Q := by
  have hc₀ := zero_lt_one.trans_le hc
  have hI : 0 < I m := Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (by decide) (hm i)
  have hfix : 0 < fixed m f K := by unfold fixed; positivity
  have hh := eventually_hash_cost (show 0 < δ/(8*C) by positivity)
  have hg := log_nat_atTop.eventually_ge_atTop (C*(1+log (fixed m f K))/(δ/4))
  filter_upwards [hh,hg] with Q hQ hQ'
  have hterm : C*(1+log (fixed m f K)) ≤ log Q * (δ/4) :=
    (div_le_iff₀ (by positivity : 0 < δ/4)).mp hQ'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hQ
  have hp' : (0:ℝ) < hashSize Q := Nat.cast_pos.mpr (hashSize_pos Q)
  rw [aux_card, Nat.cast_mul, Nat.cast_pow, log_mul
    (Nat.cast_pos.mpr hfix).ne' (by positivity), log_pow]
  norm_num
  linarith

end Erdos66.Digit.Encoding
end
end

/- AlgebraChartBuild -/
section
/-!
Section 4.1. Encode a structured label injectively by a natural number.
Only labels of actual points are counted, including individual patch labels.
-/


namespace Erdos66.Plane

open Finset Real

variable {m k n : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]

noncomputable def labelNumber (x : Label m F (Fin n)) : ℕ :=
  (Fintype.equivFin _ x).val

omit [Field F] [DecidableEq F] in
theorem labelNumber_inj :
    Function.Injective (labelNumber (m := m) (F := F) (n := n)) := by
  intro x y h
  exact (Fintype.equivFin _).injective (Fin.ext h)

noncomputable def chart (u : Fin m → F) (z : Fin m × Fin m → F) (C : F → Fin n) :
    Chart m F where
  E := support u z
  label i x := labelNumber (label u C i x)

variable {u : Fin m → F} {z : Fin m × Fin m → F} {C : F → Fin n}

theorem chart_code_eq {s : F × F} {w v : Row m F} :
    (chart u z C).code s w = (chart u z C).code s v ↔
      pairLabel u C s w = pairLabel u C s v := by
  simp only [Chart.code, chart, pairLabel, Prod.mk.injEq, labelNumber_inj.eq_iff]

theorem chart_repeated (u : Fin m → F) (z : Fin m × Fin m → F)
    (C : F → Fin n) (h : ℕ) (s : F × F) :
    (chart u z C).repeated h s = repeated (residues m h) u z C s := by
  ext w
  rw [Chart.mem_repeated, mem_repeated]
  constructor
  · rintro ⟨hw, v, hv, hn, he⟩
    exact ⟨hw, v, hv, Ne.symm hn, (chart_code_eq.mp he).symm⟩
  · rintro ⟨hw, v, hv, hn, he⟩
    exact ⟨hw, v, hv, Ne.symm hn, chart_code_eq.mpr he.symm⟩

theorem chart_weight (hF : ringChar F ≠ 2) (hu : ∀ i, u i ≠ 0)
    (hH : ∀ i j, u i + u j ≠ 0) (z : Fin m × Fin m → F) (C : F → Fin n)
    (h : ℕ) (s : F × F) (b : ℕ × ℕ) :
    (((chart u z C).rows h s).filter fun w ↦ (chart u z C).code s w = b).card ≤ 2 := by
  let A := chart u z C
  let T := (A.rows h s).filter (fun w ↦ A.code s w = b)
  by_cases ht : T.Nonempty
  · obtain ⟨w, hw⟩ := ht
    refine le_trans (card_le_card ?_)
      (label_weight hF hu hH (residues m h) z C s (pairLabel u C s w))
    intro v hv
    obtain ⟨hr, he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hr, chart_code_eq.mp (he.trans (mem_filter.mp hw).2.symm)⟩
  · change T.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp ht, card_empty]
    exact Nat.zero_le _

theorem chart_labels (hm : 0 < m) (u : Fin m → F)
    (z : Fin m × Fin m → F) (C : F → Fin n) :
    (chart u z C).labels.card ≤ m * m * n := by
  let S := univ.biUnion fun i ↦ (support u z i).image (label u C i)
  have hsub : (chart u z C).labels ⊆ S.image labelNumber := by
    intro a ha
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp ha
    obtain ⟨x, hxx, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨label u C i x,
      mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hxx⟩, rfl⟩
  have hl := label_card u z C
  rw [Fintype.card_fin] at hl
  apply ((card_le_card hsub).trans card_image_le).trans (hl.trans _)
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have hn : 0 < n := Nat.zero_lt_of_lt (C 0).isLt
  have hmn := Nat.le_mul_of_pos_left n hm
  have he := Nat.le_mul_of_pos_right (m - 1) hn
  rw [Nat.sub_mul, one_mul] at he
  omega

theorem good_chart {t₀ : F} {ε : ℝ}
    (hm : 0 < m) (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0) (hinj : Function.Injective u)
    (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m))
    (sep : Separated u C k)
    (hflat : 14 + 8 * √((m : ℝ) * log m) ≤ ε * m)
    (hmass : 4 * (k : ℝ) ≤ ε * m) :
    (chart u z C).Good ε := by
  refine ⟨hm, fun i ↦ support_card i good, ?_, fun h _ ↦ chart_weight hF hu hH z C h,
    ?_, union_card u z, union_line_card hu z⟩
  · intro h hh s
    exact (planar_bound hF hs hu hH hinj good bal hh s).trans hflat
  · intro h _ s
    rw [chart_repeated]
    have hc := repeated_mass sep hF hs hu hH z h s
    refine le_trans ?_ hmass
    exact_mod_cast hc.trans (Nat.mul_le_mul_left 4 (Nat.sub_le k 1))

end Erdos66.Plane
end

/- AlgebraSeparation -/
section
/-!
Section 4.1. Normalize slope ratios by a reference pair. Pairs with unequal
character products can never have the required nonzero radii simultaneously.
They can therefore be assigned the square 1 in the fixed radical family.
-/


namespace Erdos66.Plane.Slopes

open Radicals Filter

abbrev Pair (m : ℕ) := Fin m × Fin m

variable {m k p q a : ℕ} {u : Fin m → ℕ} {ε : Fin m → ℤ}

def sign (ε : Fin m → ℤ) (i : Pair m) : ℤ := ε i.1 * ε i.2

def num (u : Fin m → ℕ) (ε : Fin m → ℤ) (w : Pair m × Pair m) : ℕ :=
  if sign ε w.1 = sign ε w.2 then u w.1.2 * u w.2.1 else 1

def den (u : Fin m → ℕ) (ε : Fin m → ℤ) (w : Pair m × Pair m) : ℕ :=
  if sign ε w.1 = sign ε w.2 then u w.1.1 * u w.2.2 else 1

theorem num_pos (hu : ∀ i, 0 < u i) (ε : Fin m → ℤ) (w : Pair m × Pair m) :
    0 < num u ε w := by
  unfold num
  split
  · exact Nat.mul_pos (hu _) (hu _)
  · exact one_pos

theorem den_pos (hu : ∀ i, 0 < u i) (ε : Fin m → ℤ) (w : Pair m × Pair m) :
    0 < den u ε w := by
  unfold den
  split
  · exact Nat.mul_pos (hu _) (hu _)
  · exact one_pos

theorem ratio_distinct {t h : ℕ} (hu : ∀ i, 0 < u i) (ht : ∀ i, u i = t + i.val)
    {i j r : Pair m} (hi : i ∈ indexPairs m h) (hj : j ∈ indexPairs m h)
    (hi' : sign ε i = sign ε r) (hj' : sign ε j = sign ε r)
    (he : num u ε (i, r) * den u ε (j, r) = num u ε (j, r) * den u ε (i, r)) :
    i = j := by
  simp only [num, den, hi', hj', ite_true] at he
  have hp := Nat.mul_pos (hu r.1) (hu r.2)
  have h : u i.2 * u j.1 = u j.2 * u i.1 := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [mul_mul_mul_comm, he, mul_mul_mul_comm]
  have hs : u i.1 + u i.2 = u j.1 + u j.2 := by
    simp only [ht]
    have hi0 := mem_indexPairs.mp hi
    have hj0 := mem_indexPairs.mp hj
    omega
  have he' : (u i.1 + u i.2) * u j.1 = (u j.1 + u j.2) * u i.1 := by
    rw [add_mul, add_mul, h, mul_comm (u i.1)]
  rw [hs] at he'
  have hfst := Nat.eq_of_mul_eq_mul_left (Nat.add_pos_left (hu j.1) _) he'
  rw [ht, ht] at hfst
  have hi0 := mem_indexPairs.mp hi
  have hj0 := mem_indexPairs.mp hj
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

variable [Fact p.Prime]

theorem nonzero (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i) (i : Fin m) :
    (u i : ZMod p) ≠ 0 := by
  intro h
  have hz := hχ i
  rw [h, quadraticChar_zero] at hz
  rcases hε i with h | h <;> omega

theorem square (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i) (w : Pair m × Pair m) :
    SquareMod p (num u ε w * den u ε w) := by
  by_cases h : sign ε w.1 = sign ε w.2
  · have he : quadraticChar (ZMod p) (((num u ε w * den u ε w : ℕ) : ZMod p)) = 1 := by
      simp only [num, den, h, ite_true, Nat.cast_mul, map_mul, hχ]
      calc
        _ = sign ε w.1 * sign ε w.2 := by unfold sign; ring
        _ = sign ε w.2 ^ 2 := by rw [h, sq]
        _ = 1 := by
          unfold sign
          rcases hε w.2.1 with h₁ | h₁ <;> rcases hε w.2.2 with h₂ | h₂ <;>
            simp [h₁, h₂]
    have hn : ((num u ε w * den u ε w : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, quadraticChar_zero] at he
      exact zero_ne_one he
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hn).mp he
    exact ⟨r, fun hr0 ↦ hn (by rw [hr, hr0, zero_mul]), by rw [sq, ← hr]⟩
  · exact ⟨1, one_ne_zero, by simp [num, den, h]⟩

theorem sign_eq {d r : ZMod p} {i : Pair m}
    (hn : ∀ i, (u i : ZMod p) ≠ 0) (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i)
    (hr : r ≠ 0 ∧ r ^ 2 = ((u i.2 : ZMod p) / u i.1) * d) :
    sign ε i * quadraticChar (ZMod p) d = 1 := by
  have hh := quadraticChar_sq_one' hr.1
  rwa [hr.2, map_mul, quadratic_char_div _ (hn _), hχ, hχ] at hh

theorem scale {d z x : ZMod p} {i r : Pair m} (hn : ∀ i, (u i : ZMod p) ≠ 0)
    (hs : sign ε i = sign ε r)
    (hx : x ^ 2 = ((u i.2 : ZMod p) / u i.1) * d)
    (hz : z ^ 2 = ((u r.2 : ZMod p) / u r.1) * d) :
    (den u ε (i, r) : ZMod p) * x ^ 2 = num u ε (i, r) * z ^ 2 := by
  simp only [den, num, hs, ite_true, Nat.cast_mul, hx, hz]
  have hi := hn i.1
  have hr := hn r.1
  field_simp

theorem separated {t : ℕ} {ι : Type} {C : ZMod p → ι}
    (hu : ∀ i, 0 < u i) (ht : ∀ i, u i = t + i.val)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i)
    (hk : 0 < k) (hc : RatioBound (num u ε) (den u ε) k C) :
    Separated (fun i ↦ (u i : ZMod p)) C k := by
  intro h T hT d y r hr he
  by_cases hne : T.Nonempty
  · obtain ⟨j, hj⟩ := hne
    have hn := nonzero hε hχ
    have hsj := sign_eq hn hχ (i := j) (hr j hj)
    have hd : quadraticChar (ZMod p) d ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hsj
      exact zero_ne_one hsj
    have hs (i : Pair m) (hi : i ∈ T) : sign ε i = sign ε j :=
      mul_right_cancel₀ hd ((sign_eq hn hχ (i := i) (hr i hi)).trans hsj.symm)
    apply hc T (fun i ↦ (i, j)) y (r j) r (hr j hj).1 (he j hj) he
    · exact fun i hi ↦ scale hn (hs i hi) (hr i hi).2 (hr j hj).2
    · exact fun i hi v hv ↦ ratio_distinct hu ht (hT hi) (hT hv) (hs i hi) (hs v hv)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact hk

omit [Fact p.Prime] in
theorem coloring {t : ℕ} (hu : ∀ i, 0 < u i) (ht : ∀ i, u i = t + i.val)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hq : 0 < q) (ha : a.Coprime q) (hk : 0 < k)
    (hχ : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∀ i, quadraticChar (ZMod p) (u i) = ε i) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∃ n : ℕ, ∃ C : ZMod p → Fin n, n ^ (k ^ 2) ≤ L * p ∧
        Separated (fun i ↦ (u i : ZMod p)) C k := by
  obtain ⟨L, hL, hc⟩ := ratio_coloring (num_pos hu ε) (den_pos hu ε) hq ha hk
    (fun p _ h ↦ square hε (hχ p h))
  refine ⟨L, hL, ?_⟩
  filter_upwards [hc] with p h
  intro _ hp
  obtain ⟨n, C, hn, hC⟩ := h hp
  exact ⟨n, C, hn, separated hu ht hε (hχ p hp) hk hC⟩

end Erdos66.Plane.Slopes
end

/- SlopeMarkers -/
section
/-! Assign one private prime to each slope, to exponent exactly one.
    All planes use the same family of moduli. -/


noncomputable section
open Finset
open scoped Classical
namespace Erdos66.Slope
variable {I : Type*} [Fintype I]

theorem positive_crt (x r : I → ℕ) (hr : ∀ i, 0 < r i)
    (hpair : ∀ i j, i ≠ j → (r i).Coprime (r j)) :
    ∃ t : ℕ, 0 < t ∧ ∀ i, t ≡ x i [MOD r i] := by
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset x r univ
    (fun i _ ↦ (hr i).ne') (fun i _ j _ hij ↦ hpair i j hij)
  refine ⟨(∏ i, r i) + t, Nat.add_pos_left (prod_pos fun i _ ↦ hr i) _, ?_⟩
  intro i
  have he : r i ∣ ∏ j, r j := dvd_prod_of_mem _ (mem_univ i)
  simpa only [zero_add] using he.modEq_zero_nat.add (ht i (mem_univ _))

theorem large_primes (B : ℕ) :
    ∃ r : I → ℕ, Function.Injective r ∧ ∀ i, (r i).Prime ∧ B < r i := by
  let e := Fintype.equivFin I
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨fun i ↦ Nat.nth Nat.Prime (B + 1 + (e i).val), ?_, ?_⟩
  · intro i j hij
    exact e.injective (Fin.ext (Nat.add_left_cancel (hm.injective hij)))
  · intro i
    exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
      (show B < B + 1 + (e i).val by omega).trans_le (hm.id_le _)⟩

abbrev Idx (m : I → ℕ) := Σ i, Fin (m i)

structure Markers (m : I → ℕ) where
  t : I → ℕ
  r : Idx m → ℕ
  u : Idx m → ℕ
  large : ∀ i, 8 < r i
  prime : ∀ i, (r i).Prime
  inj : Function.Injective r
  pos : ∀ i, 0 < t i
  factor : ∀ i : Idx m, t i.1 + i.2.val = r i * u i
  coprime : ∀ i j, (r i).Coprime (u j)

theorem marker_exists (m : I → ℕ) : Nonempty (Markers m) := by
  obtain ⟨r,hrinj,hr⟩ := large_primes (I := Idx m) (univ.sup m + 8)
  have hrp (i : Idx m) := (hr i).1
  have hrl (i : Idx m) (l : I) : m l < r i :=
    (le_sup (f := m) (mem_univ l)).trans_lt ((Nat.le_add_right _ _).trans_lt (hr i).2)
  let residues := fun l : I ↦ fun i : Idx m ↦ if i.1 = l then r i - i.2.val else 1
  have ht' (l : I) := positive_crt (residues l) (fun i ↦ r i ^ 2)
    (fun i ↦ pow_pos (hrp i).pos _) (fun i j hij ↦
      (((Nat.coprime_primes (hrp i) (hrp j)).mpr (hrinj.ne hij)).pow_left _).pow_right _)
  choose t ht0 ht using ht'
  let z := fun i : Idx m ↦ t i.1 + i.2.val
  have hz (i : Idx m) : z i ≡ r i [MOD r i ^ 2] := by
    have h := (ht i.1 i).add_right i.2.val
    simp only [residues, ↓reduceIte, Nat.sub_add_cancel
      (i.2.isLt.trans (hrl i i.1)).le] at h
    exact h
  have hd (i : Idx m) : r i ∣ z i :=
    Nat.modEq_zero_iff_dvd.mp (((hz i).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
      (dvd_refl (r i)).modEq_zero_nat)
  choose u hu using hd
  have hother (i j : Idx m) (hne : i ≠ j) : ¬ r i ∣ z j := by
    intro h
    by_cases he : i.1 = j.1
    · have h₁ : r i ∣ t j.1 + i.2.val := by
        have : r i ∣ z i := ⟨u i,hu i⟩
        unfold z at this
        rwa [← he]
      have h₂ := Nat.ModEq.add_left_cancel' (t j.1)
        (h₁.modEq_zero_nat.trans h.modEq_zero_nat.symm)
      have hv := h₂.eq_of_lt_of_lt (i.2.isLt.trans (hrl i i.1))
        (j.2.isLt.trans (hrl i j.1))
      apply hne
      obtain ⟨i,a⟩ := i
      obtain ⟨j,b⟩ := j
      dsimp only at he hv
      subst j
      rw [Fin.ext hv]
    · have h₁ := (ht j.1 i).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
      simp only [residues, he, ↓reduceIte] at h₁
      have hd' := Nat.modEq_zero_iff_dvd.mp
        ((h₁.add_right j.2.val).symm.trans h.modEq_zero_nat)
      have := Nat.le_of_dvd (by omega : 0 < 1 + j.2.val) hd'
      have := hrl i j.1
      omega
  refine ⟨⟨t,r,u,fun i ↦ (Nat.le_add_left _ _).trans_lt (hr i).2,hrp,hrinj,ht0,hu,?_⟩⟩
  intro i j
  apply (hrp i).coprime_iff_not_dvd.mpr
  intro h
  by_cases he : i = j
  · subst j
    have he := hz i
    rw [hu i, pow_two] at he
    have hdiv : r i * r i ∣ r i * u i := Nat.mul_dvd_mul_left _ h
    have he' := Nat.modEq_zero_iff_dvd.mp (he.symm.trans hdiv.modEq_zero_nat)
    have hle := Nat.le_of_dvd (hrp i).pos he'
    have := (hrp i).one_lt
    nlinarith
  · apply hother i j he
    rw [hu]
    exact dvd_mul_of_dvd_right h _

end Erdos66.Slope
end
end

/- SlopePrime -/
section
/-! All sixteen arithmetic progressions can realize their signs simultaneously. -/


noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66
open Slope
variable {I : Type*} [Fintype I]

theorem slope_progression (m : I → ℕ) (ε : ∀ i, Fin (m i) → ℤ)
    (hsign : ∀ i j, ε i j = 1 ∨ ε i j = -1) :
    ∃ q a : ℕ, ∃ t : I → ℕ, 0 < q ∧ a.Coprime q ∧ (∀ i, 0 < t i) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] → p ≡ 1 [MOD 8] ∧
        ∀ i (j : Fin (m i)), quadraticChar (ZMod p) ((t i + j.val : ℕ) : ZMod p) = ε i j := by
  obtain ⟨M⟩ := marker_exists m
  have rpos (i : Idx m) := (M.prime i).pos
  have upos (i : Idx m) : 0 < M.u i := by
    have h := Nat.add_pos_left (M.pos i.1) i.2.val
    rw [M.factor] at h
    exact Nat.pos_of_mul_pos_left h
  have odd (i : Idx m) : M.r i ≠ 2 := by have := M.large i; omega
  have hchoose (i : Idx m) := choose_symbol (M.prime i) (odd i) (hsign i.1 i.2)
  choose c hc he using hchoose
  obtain ⟨b,_,hb⟩ := positive_crt c M.r rpos
    (fun i j hij ↦ (Nat.coprime_primes (M.prime i) (M.prime j)).mpr (M.inj.ne hij))
  let R := ∏ i, M.r i
  let D := 8 * ∏ i, M.u i
  have hR : 0 < R := prod_pos fun i _ ↦ rpos i
  have hD : 0 < D := Nat.mul_pos (by decide) (prod_pos fun i _ ↦ upos i)
  have hpair : R.Coprime D := by
    apply Nat.coprime_fintype_prod_left_iff.mpr
    intro i
    exact Nat.Coprime.mul_right ((M.prime i).coprime_iff_not_dvd.mpr
      (fun hd ↦ (M.large i).not_ge (Nat.le_of_dvd (by decide : 0 < 8) hd)))
      (Nat.coprime_fintype_prod_right_iff.mpr (M.coprime i))
  obtain ⟨a,haR,haD⟩ := Nat.chineseRemainder hpair b 1
  have hri (i : Idx m) : M.r i ∣ R := dvd_prod_of_mem _ (mem_univ i)
  have hu (i : Idx m) : M.u i ∣ D := dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) 8
  have hac : a.Coprime (R*D) := by
    apply Nat.Coprime.mul_right
    · apply Nat.coprime_fintype_prod_right_iff.mpr
      intro i
      rw [Nat.coprime_iff_gcd_eq_one, ((haR.of_dvd (hri i)).trans (hb i)).gcd_eq]
      exact hc i
    · rw [Nat.coprime_iff_gcd_eq_one, haD.gcd_eq, Nat.gcd_one_left]
  refine ⟨R*D,a,M.t,Nat.mul_pos hR hD,hac,M.pos, ?_⟩
  intro p hp hpa
  have hpD := (hpa.of_dvd (dvd_mul_left D R)).trans haD
  have hpR := (hpa.of_dvd (dvd_mul_right R D)).trans haR
  have h8 := hpD.of_dvd (show 8 ∣ D from dvd_mul_right _ _)
  refine ⟨h8,fun i j ↦ ?_⟩
  let x : Idx m := ⟨i,j⟩
  have hmod := (hpR.of_dvd (hri x)).trans (hb x)
  have : Fact (M.r x).Prime := ⟨M.prime x⟩
  change quadraticChar (ZMod p) (↑(M.t x.1 + x.2.val) : ZMod p) = ε x.1 x.2
  rw [M.factor x, Nat.cast_mul, map_mul, character_one h8 (upos x) (hpD.of_dvd (hu x)),
    mul_one, reciprocal h8 (odd x), (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod]
  exact he x

theorem balanced_progression (m : I → ℕ) (hm : ∀ i, 2 ≤ m i) :
    ∃ q a : ℕ, ∃ t : I → ℕ, ∃ ε : ∀ i, Fin (m i) → ℤ,
      0 < q ∧ a.Coprime q ∧ (∀ i, 0 < t i) ∧
      (∀ i j, ε i j = 1 ∨ ε i j = -1) ∧
      (∀ i h, |((∑ s ∈ indexPairs (m i) h, ε i s.1 * ε i s.2 : ℤ) : ℝ)| ≤
        1 + 4 * √((m i : ℝ)*log (m i))) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] → p ≡ 1 [MOD 8] ∧
        ∀ i (j : Fin (m i)), quadraticChar (ZMod p) ((t i + j.val : ℕ) : ZMod p) = ε i j := by
  choose ε hε hb using fun i ↦ exists_balanced_signs (hm i)
  obtain ⟨q,a,t,hq,ha,ht,h⟩ := slope_progression m ε hε
  exact ⟨q,a,t,ε,hq,ha,ht,hε,hb,h⟩

end Erdos66
end
end

/- AlgebraPlanes -/
section
/-!
Section 4.1. Construct all finite planes in one progression. The bound on
the number of actual labels is a power inequality with a fixed constant.
-/


namespace Erdos66.Plane

open Filter Finset Real

structure Feasible (m k : ℕ) (ε : ℝ) : Prop where
  length : 2 ≤ m
  layers : 0 < k
  flat : 14 + 8 * √((m : ℝ) * log m) ≤ ε * m
  mass : 4 * (k : ℝ) ≤ ε * m

variable {m k p q a t : ℕ} {ε : ℝ}

theorem slope_regular [Fact p.Prime] (ht : 0 < t) (hp : 2 * (t + m) < p) :
    (∀ i : Fin m, ((t + i.val : ℕ) : ZMod p) ≠ 0) ∧
    (∀ i j : Fin m, ((t + i.val : ℕ) : ZMod p) + ((t + j.val : ℕ) : ZMod p) ≠ 0) ∧
    Function.Injective (fun i : Fin m ↦ ((t + i.val : ℕ) : ZMod p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · intro i j
    rw [← Nat.cast_add]
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · intro i j he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : t + i.val < p),
      ZMod.val_natCast_of_lt (by omega : t + j.val < p)] at h
    exact Fin.ext (by omega)

theorem one_chart (hf : Feasible m k ε) (ht : 0 < t) (hq : 0 < q) (ha : a.Coprime q)
    {σ : Fin m → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hb : ∀ h, |((∑ i ∈ indexPairs m h, σ i.1 * σ i.2 : ℤ) : ℝ)| ≤
      1 + 4 * √((m : ℝ) * log m))
    (hχ : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∀ i : Fin m, quadraticChar (ZMod p) ((t + i.val : ℕ) : ZMod p) = σ i) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∃ A : Chart m (ZMod p), A.Good ε ∧ A.labels.card ^ (k ^ 2) ≤ L * p := by
  let u (i : Fin m) := t + i.val
  have hu : ∀ i, 0 < u i := fun i ↦ Nat.add_pos_left ht _
  obtain ⟨L, hL, hc⟩ := Slopes.coloring hu (t := t) (fun _ ↦ rfl) hσ hq ha hf.layers hχ
  have hm : 0 < m := lt_of_lt_of_le (by decide) hf.length
  refine ⟨(m * m) ^ (k ^ 2) * L, Nat.mul_pos (pow_pos (Nat.mul_pos hm hm) _) hL, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 4, eventually_gt_atTop (2 * (t + m)),
    eventually_gt_atTop (Fintype.card (Patch.Tests (Fin m × Fin m) (Fin m)))] with
    p hcolor hp hsize hpatch
  intro _ hmod
  let U := fun i ↦ (u i : ZMod p)
  obtain ⟨hn, hH, hinj⟩ := slope_regular ht hsize
  obtain ⟨n, C, hn', hC⟩ := hcolor hmod
  obtain ⟨z, hz⟩ := Patch.exists_vertical_patch hp hpatch (fun i ↦ (U i)⁻¹)
  have hs (i : Fin m) : U i = (t : ZMod p) + i.val := Nat.cast_add _ _
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hb' (h : ℕ) :
      |((∑ i ∈ indexPairs m h, quadraticChar (ZMod p) (U i.1) *
        quadraticChar (ZMod p) (U i.2) : ℤ) : ℝ)| ≤ 1 + 4 * √((m : ℝ) * log m) := by
    simp only [U, u, hχ p hmod]
    exact hb h
  refine ⟨chart U z C, good_chart hm hF hs hn hH hinj hz hb' hC hf.flat hf.mass, ?_⟩
  refine (Nat.pow_le_pow_left (chart_labels hm U z C) _).trans ?_
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ hn'

theorem charts {I : Type*} [Fintype I] (m k : I → ℕ)
    (hf : ∀ i, Feasible (m i) (k i) ε) :
    ∃ q a : ℕ, ∃ L : I → ℕ, 0 < q ∧ a.Coprime q ∧ (∀ i, 0 < L i) ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
        ∃ A : ∀ i, Chart (m i) (ZMod p),
          (∀ i, (A i).Good ε) ∧ ∀ i, (A i).labels.card ^ (k i ^ 2) ≤ L i * p := by
  obtain ⟨q, a, t, σ, hq, ha, ht, hσ, hb, hχ⟩ :=
    balanced_progression m (fun i ↦ (hf i).length)
  choose L hL h using fun i ↦ one_chart (hf i) (ht i) hq ha (hσ i) (hb i)
    (fun p _ hp ↦ (hχ p hp).2 i)
  refine ⟨q, a, L, hq, ha, hL, ?_⟩
  filter_upwards [eventually_all.mpr h] with p hp
  intro _ hmod
  choose A hA hsize using fun i ↦ hp i hmod
  exact ⟨A, hA, hsize⟩

end Erdos66.Plane
end

/- AlgebraParameters -/
section
/-!
Sections 4.1 and 4.3. Choose fourth powers m and cube powers k in order.
All prefactors for earlier planes are fixed at the next choice. The resulting
power bounds absorb the constants before the final logarithmic estimate.
-/


namespace Erdos66.Plane

open Filter Finset Real

variable {ε δ : ℝ}

theorem choose_length (hε : 0 < ε) (hδ : 0 < δ) (B : ℝ) :
    ∃ m k : ℕ, Feasible m k ε ∧ B * (2 * m) ≤ δ * (k : ℝ) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (max (30 / ε) (2 * B / δ)))
  obtain ⟨hn2, hn'⟩ := max_lt_iff.mp hn
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hn'
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hs : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have he : 30 ≤ ε * (n : ℝ) := by linarith [(div_lt_iff₀ hε).mp h1]
  have hd : 2 * B ≤ δ * (n : ℝ) ^ 2 := by
    exact le_trans (by linarith [(div_lt_iff₀ hδ).mp h2] : 2 * B ≤ δ * (n : ℝ))
      (mul_le_mul_of_nonneg_left hs hδ.le)
  have hsq : √((n : ℝ) ^ 4 * log ((n : ℝ) ^ 4)) ≤ 2 * n ^ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [Real.log_pow]
    have hlog : Real.log n ≤ (n : ℝ) ^ 2 := by linarith [Real.log_le_sub_one_of_pos hn0]
    calc
      _ ≤ (n : ℝ) ^ 4 * (4 * n ^ 2) :=
        mul_le_mul_of_nonneg_left (by norm_num; linarith) (by positivity)
      _ = _ := by ring
  have hb : 30 * (n : ℝ) ^ 3 ≤ ε * (n : ℝ) ^ 4 := by
    convert mul_le_mul_of_nonneg_right he (show 0 ≤ (n : ℝ) ^ 3 by positivity) using 1
    ring
  refine ⟨n ^ 4, n ^ 3, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have hnat : 2 ≤ n := by exact_mod_cast hn2.le
    exact hnat.trans (Nat.le_self_pow (by decide) _)
  · exact pow_pos (by exact_mod_cast hn0) _
  · push_cast
    have h3 : 1 ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    linarith
  · push_cast
    linarith [show 0 ≤ (n : ℝ) ^ 3 by positivity]
  · push_cast
    convert mul_le_mul_of_nonneg_right hd (show 0 ≤ (n : ℝ) ^ 4 by positivity) using 1 <;> ring

theorem choose_lengths (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ m k : Fin 16 → ℕ, (∀ i, Feasible (m i) (k i) ε) ∧
      ∀ i, ((∏ j ∈ Iic i, 2 * m j : ℕ) : ℝ) ≤ δ * (k i : ℝ) ^ 2 := by
  have step (s : Finset (Fin 16)) :
      ∃ m k : Fin 16 → ℕ, ∀ i ∈ s, Feasible (m i) (k i) ε ∧
        ((∏ j ∈ Iic i, 2 * m j : ℕ) : ℝ) ≤ δ * (k i : ℝ) ^ 2 := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨fun _ ↦ 1, fun _ ↦ 1, by simp⟩
    | insert i s hi ih =>
      obtain ⟨m, k, hmk⟩ := ih
      obtain ⟨a, b, hf, hb⟩ := choose_length hε hδ ((∏ j ∈ Iio i, 2 * m j : ℕ) : ℝ)
      let m' := Function.update m i a
      have hprod (t : Finset (Fin 16)) (ht : ∀ j ∈ t, j < i) :
          ∏ j ∈ t, 2 * m' j = ∏ j ∈ t, 2 * m j := by
        apply prod_congr rfl
        intro j hj
        exact congrArg (2 * ·) (Function.update_of_ne (ht j hj).ne a m)
      refine ⟨m', Function.update k i b, ?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · rw [Function.update_self, show m' j = a from Function.update_self _ _ _, ← insert_Iio,
          prod_insert (by simp), hprod _ (fun _ h ↦ mem_Iio.mp h),
          show m' j = a from Function.update_self _ _ _, mul_comm (2 * a), Nat.cast_mul,
          Nat.cast_mul, Nat.cast_ofNat]
        exact ⟨hf, hb⟩
      · rw [Function.update_of_ne (hi j hj').ne,
          show m' j = m j from Function.update_of_ne (hi j hj').ne _ _,
          hprod _ (fun _ h ↦ (mem_Iic.mp h).trans_lt (hi j hj'))]
        exact hmk j hj'
  obtain ⟨m, k, hm⟩ := step univ
  exact ⟨m, k, fun i ↦ (hm i (mem_univ _)).1, fun i ↦ (hm i (mem_univ _)).2⟩

theorem log_card_bound {n L p k : ℕ} (hL : L ≤ p) (h : n ^ (k ^ 2) ≤ L * p) :
    (k : ℝ) ^ 2 * log n ≤ 2 * log p := by
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, Real.log_zero, mul_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hle : n ^ (k ^ 2) ≤ p ^ 2 :=
    h.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hL)
  have hr : (n : ℝ) ^ (k ^ 2) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hle
  have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _) hr
  simpa only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] using hlog

theorem chosen_charts (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ m : Fin 16 → ℕ, ∃ q a : ℕ, (∀ i, 2 ≤ m i) ∧ 0 < q ∧ a.Coprime q ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
        ∃ A : Atlas m (ZMod p), (∀ i, (A i).Good ε) ∧
          ∑ i, ((∏ j ∈ Iic i, 2 * m j : ℕ) : ℝ) * log (A i).labels.card ≤ δ * log p := by
  obtain ⟨m, k, hf, hk⟩ := choose_lengths hε (by positivity : 0 < δ / 32)
  obtain ⟨q, a, L, hq, ha, _, hcharts⟩ := charts m k hf
  refine ⟨m, q, a, fun i ↦ (hf i).length, hq, ha, ?_⟩
  filter_upwards [hcharts, eventually_all.mpr (fun i ↦ eventually_ge_atTop (L i))] with p hp hL
  intro _ hmod
  obtain ⟨A, hA, hl⟩ := hp hmod
  refine ⟨A, hA, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 16, δ / 32 * (2 * log p) := by
      apply sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_right (hk i) (Real.log_natCast_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_card_bound (hL i) (hl i)) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

end Erdos66.Plane
end

/- DigitsFinite -/
section
/-! From the independent planar and arithmetic inputs to the full
integer construction. The numerator Q can stop anywhere in the last
copy. All thresholds are chosen before any initial segment shift or hash. -/


open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote Encoding

theorem prime_le_outer {m : Fin 16 → ℕ} {p B Q : ℕ} [Fact p.Prime]
    {E : Encoding m p} (hB : 0 < B) (hQ : B*E.q ≤ Q) : p ≤ Q := by
  apply le_trans _ ((Nat.le_mul_of_pos_left E.q hB).trans hQ)
  rw [E.q_eq]
  exact (Nat.le_self_pow (by decide : 32 ≠ 0) p).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos E.I_pos (Nat.pow_pos E.f_pos)))

theorem lengths_small (m : Fin 16 → ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ p : ℕ in atTop, ∀ i, (m i:ℝ)-2 ≤ θ*p := by
  apply eventually_all.mpr
  intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (((m i:ℝ)-2)/θ)] with p hp
  exact (div_le_iff₀' hθ).mp hp

theorem wordInput : WordInput := by
  intro δ hδ hδ'
  let θ := δ/1000
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ ≤ 1 := by unfold θ; linarith
  obtain ⟨m,k,a,hm,hk,ha,hch⟩ := chosen_charts hθ (show 0 < δ/2^36 by positivity)
  obtain ⟨f,hf⟩ := exists_nat_gt (max 2 (1/θ))
  have hf₁ : 2 ≤ f := by
    exact_mod_cast (le_max_left (2:ℝ) _).trans hf.le
  have hf₂ : 1 ≤ θ*f := (div_le_iff₀' hθ).mp ((le_max_right _ _).trans hf.le)
  have hf₀ : 0 < f := by omega
  have hm₀ : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by decide) (hm i)
  refine ⟨θ,hθ,m,f,f,k,a,hm₀,hf₁,hf₀,hk,ha,?_⟩
  intro K hK
  obtain ⟨C,hC,hr⟩ := record_control m f K
  have hI : 0 < I m := prod_pos fun i _ ↦ hm₀ i
  have hl : 1 ≤ 4*K*(I m:ℝ)*(f:ℝ)^33 := by
    exact_mod_cast (show 1 ≤ 4*K*I m*f^33 by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK) hI) (Nat.pow_pos hf₀))
  refine ⟨_,hl,?_⟩
  obtain ⟨Q₀,hcost⟩ := eventually_atTop.1 (aux_cost hm hf₀ hK hδ hC)
  filter_upwards [hch, lengths_small m hθ, eventually_ge_atTop Q₀] with p hch' hp hp₀
  intro inst hpa
  obtain ⟨A,hA,hlog⟩ := hch' hpa
  refine ⟨A,hA,?_⟩
  intro Q hQ hQ' E hef hea hsh g
  have he : E.q = (∏ i, m i)*f^33*p^32 := by rw [E.q_eq,hef]
  rw [← he] at hQ hQ'
  have hpQ := prime_le_outer hf₀ hQ
  have qpos := inst.out.pos.trans_le hpQ
  let Z : E.Labeling Q K (hashSize Q^2) := ⟨qpos,hK,hQ',g⟩
  have hA' : ∀ i, (E.A i).Good θ := by rw [hea]; exact hA
  have hest := E.estimates hδ hδ' rfl hm (by rw [hef]; exact hf₂) hp hf₂ hQ hQ' hA' hsh
  have hd := hr Z hef hm hA' hsh hθ' hδ' hest
  have hterm := alphabet_bound hA' hm hδ hpQ (by rw [hea]; exact hlog)
  have hsmall := hcost Q (hp₀.trans hpQ)
  have hrow : log #(Z.tile.table Z.tile).rows ≤ δ * log Q := by
    rw [hef] at hd
    linarith only [hd,hterm,hsmall]
  have hgood := Z.good hest hA' hsh hθ.le hrow
  rw [hef] at hgood
  refine ⟨Z.tile,rfl,hgood,?_⟩
  intro x hx y hy hxy
  exact Z.hash_eq (Z.tile.lt _ hx) (Z.tile.lt _ hy) hxy

end Erdos66.Digit
end
end

/- RemoteLinear -/
section
/-! Fibers in the weighted projection lemma. The sample space for the
first draw is the full space of linear maps. The singular ones will be
excluded together with the exceptional variance and triple events. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

abbrev Row (F : Type*) (l : ℕ) := Fin l → F × F

variable {F : Type*} {l : ℕ}

theorem row_card (F : Type*) [Fintype F] (l : ℕ) :
    Fintype.card (Row F l) = Fintype.card F ^ (2*l) := by
  unfold Row
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul, sq]

theorem plane_card (F : Type*) [Fintype F] :
    Fintype.card (Planes F) = Fintype.card F ^ 32 := row_card F 16

variable [Field F]

abbrev Endo (F : Type*) [Field F] := Planes F →ₗ[F] Planes F

def trunc (hl : l ≤ 16) : Planes F →ₗ[F] Row F l :=
  LinearMap.pi (fun i : Fin l ↦ LinearMap.proj (i.castLE hl))

theorem trunc_apply (hl : l ≤ 16) (x : Planes F) (i : Fin l) :
    trunc hl x i = x (i.castLE hl) := rfl

theorem trunc_eq_iff (hl : l ≤ 16) (x y : Planes F) : trunc hl x = trunc hl y ↔ Prefix l x y := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i.val,hi⟩
  · intro h
    exact funext fun i ↦ h (i.castLE hl) i.isLt

theorem trunc_surjective (hl : l ≤ 16) :
    Function.Surjective (trunc (F := F) hl) := by
  intro y
  refine ⟨fun i ↦ if h : i.val < l then y ⟨i.val,h⟩ else 0, ?_⟩
  exact funext fun i ↦ by simp [trunc_apply,i.isLt]

theorem exists_functional {x : Planes F} (hx : x ≠ 0) :
    ∃ f : Planes F →ₗ[F] F, f x = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have h : ∃ f : Planes F →ₗ[F] F, f x ≠ 0 := by
    let g : Planes F →ₗ[F] F × F := LinearMap.proj i
    by_cases h1 : (x i).1 = 0
    · refine ⟨(LinearMap.snd F F F).comp g, fun h2 ↦ hi ?_⟩
      exact Prod.ext h1 h2
    · exact ⟨(LinearMap.fst F F F).comp g,h1⟩
  obtain ⟨f,hf⟩ := h
  exact ⟨(f x)⁻¹ • f,inv_mul_cancel₀ hf⟩

theorem interpolate_one {x : Planes F} (hx : x ≠ 0) (a : Planes F) :
    ∃ U : Endo F, U x = a := by
  obtain ⟨f,hf⟩ := exists_functional hx
  exact ⟨f.smulRight a, by rw [LinearMap.smulRight_apply,hf,one_smul]⟩

theorem interpolate_two {x y : Planes F} (hx : x ≠ 0) (hy : ∀ t : F, y ≠ t • x)
    (a b : Planes F) : ∃ U : Endo F, U x = a ∧ U y = b := by
  obtain ⟨f,hf⟩ := exists_functional hx
  let r : Endo F := LinearMap.id - f.smulRight x
  have hr : r x = 0 := by simp [r,hf]
  have hry : r y ≠ 0 := sub_ne_zero.mpr (hy (f y))
  obtain ⟨g,hg⟩ := exists_functional hry
  refine ⟨f.smulRight a + (g.comp r).smulRight (b - f y • a),?_,?_⟩
  · simp [hf,hr]
  · simp [hg]

theorem uniform_fiber {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X]
    [DecidableEq X] [AddCommGroup Ω] [AddCommGroup X] (f : Ω → X) (hs : Function.Surjective f)
    (ha : ∀ x y, f (x+y) = f x + f y) (a : X) :
    (∑ z, if f z = a then uniform Ω z else 0) = 1 / Fintype.card X := by
  let m := fun b ↦ ∑ z, if f z = b then uniform Ω z else 0
  have he (b : X) : m a = m b := by
    obtain ⟨z,hz⟩ := hs (b-a)
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun t ↦ ?_
    have h : f (t+z) = b ↔ f t = a := by rw [ha,hz,← eq_sub_iff_add_eq,sub_sub_cancel]
    change (if f t = a then uniform Ω t else 0) = if f (t+z) = b then uniform Ω (t+z) else 0
    simp only [h,uniform]
  rw [eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  change (∑ _b : X, m a) = 1
  rw [sum_congr rfl (fun b _ ↦ he b)]
  unfold m
  rw [sum_comm]
  simp [uniform_sum]

section
variable [Fintype F] [Fintype (Endo F)]

theorem uniform_value {x : Planes F} (hx : x ≠ 0) (a : Planes F) :
    (∑ U : Endo F, if U x = a then uniform (Endo F) U else 0) =
      1 / (Fintype.card F : ℝ)^32 := by
  simpa only [plane_card, Nat.cast_pow] using
    uniform_fiber (fun U : Endo F ↦ U x) (interpolate_one hx) (fun _ _ ↦ rfl) a

theorem uniform_row (hl : l ≤ 16) {x : Planes F} (hx : x ≠ 0) (a : Row F l) :
    (∑ U : Endo F, if trunc hl (U x) = a then uniform (Endo F) U else 0) =
      1 / (Fintype.card F : ℝ)^(2*l) := by
  have hs : Function.Surjective (fun U : Endo F ↦ trunc hl (U x)) := by
    intro a
    obtain ⟨z,rfl⟩ := trunc_surjective hl a
    obtain ⟨U,hU⟩ := interpolate_one hx z
    exact ⟨U,congrArg (trunc hl) hU⟩
  simpa only [row_card, Nat.cast_pow] using
    uniform_fiber _ hs (fun U V ↦ map_add (trunc hl) (U x) (V x)) a

theorem uniform_two_rows (hl : l ≤ 16) {x y : Planes F}
    (hx : x ≠ 0) (hy : ∀ t : F, y ≠ t • x) (a b : Row F l) :
    (∑ U : Endo F, if trunc hl (U x) = a ∧ trunc hl (U y) = b then uniform (Endo F) U else 0) =
      1 / (Fintype.card F : ℝ)^(4*l) := by
  let f := fun U : Endo F ↦ (trunc hl (U x), trunc hl (U y))
  have hs : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨v,rfl⟩ := trunc_surjective hl a
    obtain ⟨w,rfl⟩ := trunc_surjective hl b
    obtain ⟨U,hx',hy'⟩ := interpolate_two hx hy v w
    exact ⟨U, by simp [f,hx',hy']⟩
  have ha (U V : Endo F) : f (U+V) = f U + f V :=
    Prod.ext (map_add (trunc hl) (U x) (V x)) (map_add (trunc hl) (U y) (V y))
  have h := uniform_fiber f hs ha (a,b)
  rw [Fintype.card_prod,row_card,Nat.cast_mul,Nat.cast_pow,← pow_add,
    show 2*l+2*l=4*l by omega] at h
  simpa only [f,Prod.mk.injEq] using h

end
end Erdos66.Remote
end
end

/- RemoteKernel -/
section
/-! A uniform endomorphism is singular only if it kills at least p−1
nonzero vectors. This event can be discarded in the simultaneous draw. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F]

def killed (U : Endo F) : Finset (Planes F) := (univ.erase 0).filter (fun x ↦ U x = 0)

theorem killed_lower {U : Endo F} (hu : ¬ Function.Injective U) :
    Fintype.card F - 1 ≤ (killed U).card := by
  obtain ⟨x,y,h,hne⟩ := Function.not_injective_iff.mp hu
  let z := x-y
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hu' : U z = 0 := by rw [show z=x-y from rfl, map_sub, h,sub_self]
  obtain ⟨f,hf⟩ := exists_functional hz
  have h' (t : F) : f (t • z) = t := by simp [hf]
  rw [← card_univ, ← card_erase_of_mem (mem_univ (0 : F))]
  refine card_le_card_of_injOn (fun t ↦ t • z) ?_ ?_
  · intro t ht
    have ht' := (mem_erase.mp ht).1
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
    · exact fun he ↦ ht' ((h' t).symm.trans ((congrArg f he).trans (map_zero _)))
    · rw [map_smul,hu',smul_zero]
  · exact fun t _ u _ he ↦ (h' t).symm.trans ((congrArg f he).trans (h' u))

variable [Fintype (Endo F)]

theorem killed_mean :
    (∑ U : Endo F, uniform (Endo F) U * (killed U).card) ≤ 1 := by
  let S := (univ.erase 0 : Finset (Planes F))
  have h0 : (0 : ℝ) < (Fintype.card F : ℝ)^32 := by positivity
  simp only [killed,← sum_boole, mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ S, 1 / (Fintype.card F : ℝ)^32 :=
      sum_congr rfl fun _ hx ↦ uniform_value (mem_erase.mp hx).1 0
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one h0]
      have hs := card_le_card (erase_subset (0 : Planes F) univ)
      rw [card_univ,plane_card] at hs
      exact_mod_cast hs

theorem singular_probability (hp : 5 ≤ Fintype.card F) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬ Function.Injective U) ≤ 1/4 := by
  refine uniform_markov (f := fun U : Endo F ↦ ((killed U).card : ℝ)) (x := 4)
    (fun _ ↦ Nat.cast_nonneg _) (by norm_num) ?_ (killed_mean.trans (by norm_num))
  intro U h
  exact_mod_cast (show 4 ≤ Fintype.card F - 1 by omega).trans (killed_lower h)

end Erdos66.Remote
end
end

/- RemoteVariance -/
section
/-! Weighted collisions and variance of the depth-four projection. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def fiber (f : X → Y) (a : Y) : Finset X := univ.filter fun x ↦ f x = a

omit [Fintype Y] in
theorem mem_fiber {x : X} {a : Y} {f : X → Y} : x ∈ fiber f a ↔ f x = a := by
  simp [fiber]

def mass (w : X → ℝ) (S : Finset X) := ∑ x ∈ S, w x

def variance (w : X → ℝ) (f : X → Y) :=
  ∑ a, (mass w (fiber f a) - (∑ x, w x) / Fintype.card Y)^2

def pairs (w : X → ℝ) (f : X → Y) :=
  ∑ x, ∑ y, if f y = f x then w x * w y else 0

omit [Fintype X] in
theorem mass_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Finset X) :
    0 ≤ mass w S := sum_nonneg fun x _ ↦ hw x

theorem mass_fibers (w : X → ℝ) (f : X → Y) :
    (∑ a, mass w (fiber f a)) = ∑ x, w x :=
  sum_fiberwise univ f w

omit [Fintype X] in
theorem mass_mono {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {S T : Finset X} (hs : S ⊆ T) :
    mass w S ≤ mass w T := sum_le_sum_of_subset_of_nonneg hs fun x _ _ ↦ hw x

omit [Fintype X] in
theorem mass_le_card {w : X → ℝ} {C : ℝ} (hw : ∀ x, w x ≤ C) (S : Finset X) :
    mass w S ≤ S.card * C := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ ↦ hw x

theorem pairs_eq (w : X → ℝ) (f : X → Y) :
    pairs w f = ∑ a, (mass w (fiber f a))^2 := by
  calc
    _ = ∑ x, w x * mass w (fiber f (f x)) := by
      simp only [pairs,mass,fiber,mul_sum,sum_filter,mul_ite,mul_zero]
    _ = _ := by
      rw [← sum_fiberwise univ f]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sq]
      conv_rhs => lhs; unfold mass
      rw [sum_mul]
      exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]

theorem variance_nonneg (w : X → ℝ) (f : X → Y) : 0 ≤ variance w f :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem variance_eq [Nonempty Y] (w : X → ℝ) (f : X → Y) :
    variance w f = pairs w f - (∑ x, w x)^2 / Fintype.card Y := by
  have hy : (0 : ℝ) < Fintype.card Y := by positivity
  simp only [variance, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul,mass_fibers, pairs_eq]
  field_simp
  ring

theorem mass_le_of_variance (w : X → ℝ) (f : X → Y) {B : ℝ}
    (hb : 0 ≤ B) (h : variance w f ≤ B^2) (a : Y) :
    mass w (fiber f a) ≤ (∑ x, w x) / Fintype.card Y + B := by
  have ha : (mass w (fiber f a) - (∑ x, w x) / Fintype.card Y)^2 ≤ B^2 :=
    (single_le_sum (f := fun a ↦ (mass w (fiber f a) - (∑ x, w x) / Fintype.card Y)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ a)).trans h
  have ht := le_of_sq_le_sq ha hb
  linarith only [ht]

end

variable {F : Type*} [Field F] [Fintype F] [Fintype (Endo F)] {l : ℕ}

def project (hl : l ≤ 16) (U : Endo F) (x : Planes F) : Row F l := trunc hl (U x)

theorem project_collision (hl : l ≤ 16) {x y : Planes F} (h : y ≠ x) :
    (∑ U : Endo F, if project hl U y = project hl U x then uniform (Endo F) U else 0) =
      1 / (Fintype.card (Row F l) : ℝ) := by
  rw [row_card,Nat.cast_pow,← uniform_row hl (sub_ne_zero.mpr h) 0]
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases he : trunc hl (U y) = trunc hl (U x) <;> simp [project,map_sub,sub_eq_zero,he]

theorem collision_mean (hl : l ≤ 16) (w : Planes F → ℝ) (x y : Planes F) :
    (∑ U : Endo F, uniform (Endo F) U *
      (if project hl U y = project hl U x then w x * w y else 0)) ≤
      (if y = x then w x ^ 2 else 0) + w x * w y / Fintype.card (Row F l) := by
  by_cases h : y = x
  · subst y
    simp only [↓reduceIte, ← sum_mul, uniform_sum, one_mul, ← sq]
    exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right h,zero_add]
    calc
      _ = (∑ U : Endo F, if project hl U y = project hl U x then uniform (Endo F) U else 0)
          * (w x * w y) := by simp only [sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      _ ≤ _ := by rw [project_collision hl h]; exact le_of_eq (by ring)

theorem pairs_mean (hl : l ≤ 16) (w : Planes F → ℝ) :
    (∑ U : Endo F, uniform (Endo F) U * pairs w (project hl U)) ≤
      (∑ x, w x ^ 2) + (∑ x, w x)^2 / Fintype.card (Row F l) := by
  simp only [pairs,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, ((if y = x then w x ^ 2 else 0) + w x * w y / Fintype.card (Row F l)) := by
      refine sum_le_sum fun x _ ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun y _ ↦ collision_mean hl w x y
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,← sum_div,← mul_sum,← sum_mul]
      rw [sq]

theorem variance_mean (hl : l ≤ 16) (w : Planes F → ℝ) :
    (∑ U : Endo F, uniform (Endo F) U * variance w (project hl U)) ≤ ∑ x, w x ^ 2 := by
  simp only [variance_eq, mul_sub, sum_sub_distrib, ← sum_mul, uniform_sum, one_mul]
  exact sub_le_iff_le_add.mpr (pairs_mean hl w)

end Erdos66.Remote
end
end

/- RemoteTriples -/
section
/-! Ordered noncollinear triples. The local expression keeps the
off-line mass visible for the final depth thirteen argument. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

theorem sum_le_big {X : Type*} {s t : Finset X} {f g : X → ℝ}
    (hst : s ⊆ t) (hg : ∀ x, 0 ≤ g x) (h : ∀ x ∈ s, f x ≤ g x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, g x :=
  (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg hst (fun x _ _ ↦ hg x))

variable {F Y : Type*} [Field F] [Fintype F] {w : Planes F → ℝ}

def line (x y : Planes F) : Finset (Planes F) :=
  univ.image fun t : F ↦ x + t • (y-x)

theorem outside_line {x y z : Planes F} (hz : z ∉ line x y) :
    ∀ t : F, z-x ≠ t • (y-x) := by
  intro t h
  exact hz (mem_image.mpr ⟨t,mem_univ _,by rw [← h,add_sub_cancel]⟩)

def localTriples (w : Planes F → ℝ) (S : Finset (Planes F)) :=
  ∑ x ∈ S, w x * ∑ y ∈ S.erase x, w y * mass w (S \ line x y)

variable [DecidableEq Y]

def triple (w : Planes F → ℝ) (f : Planes F → Y) (x y z : Planes F) : ℝ :=
  if y ≠ x ∧ z ∉ line x y ∧ f y = f x ∧ f z = f x then w x * (w y * w z) else 0

def triples (w : Planes F → ℝ) (f : Planes F → Y) :=
  ∑ x, ∑ y, ∑ z, triple w f x y z

theorem triple_nonneg (hw : ∀ x, 0 ≤ w x) (f : Planes F → Y) (x y z : Planes F) :
    0 ≤ triple w f x y z := by
  unfold triple
  split_ifs
  · exact mul_nonneg (hw x) (mul_nonneg (hw y) (hw z))
  · exact le_rfl

theorem triples_nonneg (hw : ∀ x, 0 ≤ w x) (f : Planes F → Y) :
    0 ≤ triples w f := sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
  sum_nonneg fun z _ ↦ triple_nonneg hw f x y z

theorem localTriples_le (hw : ∀ x, 0 ≤ w x) (f : Planes F → Y)
    (S : Finset (Planes F)) (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y) :
    localTriples w S ≤ triples w f := by
  unfold triples localTriples mass
  simp only [mul_sum]
  refine sum_le_big (subset_univ _) (fun x ↦ sum_nonneg fun y _ ↦
    sum_nonneg fun z _ ↦ triple_nonneg hw f x y z) fun x hx ↦ ?_
  refine sum_le_big (subset_univ _) (fun y ↦ sum_nonneg fun z _ ↦
    triple_nonneg hw f x y z) fun y hy ↦ ?_
  refine sum_le_big (subset_univ _) (triple_nonneg hw f x y) fun z hz ↦ ?_
  obtain ⟨hy',hy''⟩ := mem_erase.mp hy
  obtain ⟨hz',hz''⟩ := mem_sdiff.mp hz
  simp [triple,hy',hz'',h y hy'' x hx,h z hz' x hx]

variable [Fintype (Endo F)] {l : ℕ}

theorem triple_projection (hl : l ≤ 16) {x y z : Planes F}
    (hy : y ≠ x) (hz : z ∉ line x y) :
    (∑ U : Endo F, if project hl U y = project hl U x ∧ project hl U z = project hl U x
      then uniform (Endo F) U else 0) = 1 / (Fintype.card F : ℝ)^(4*l) := by
  rw [← uniform_two_rows hl (sub_ne_zero.mpr hy) (outside_line hz) 0 0]
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases h₁ : trunc hl (U y) = trunc hl (U x) <;>
    by_cases h₂ : trunc hl (U z) = trunc hl (U x) <;>
    simp [project,map_sub,sub_eq_zero,h₁,h₂]

theorem triple_mean (hl : l ≤ 16) (hw : ∀ x, 0 ≤ w x) (x y z : Planes F) :
    (∑ U : Endo F, uniform (Endo F) U * triple w (project hl U) x y z) ≤
      w x * (w y * w z) / (Fintype.card F : ℝ)^(4*l) := by
  have h0 := div_nonneg (mul_nonneg (hw x) (mul_nonneg (hw y) (hw z)))
    (show (0 : ℝ) ≤ (Fintype.card F : ℝ)^(4*l) by positivity)
  by_cases hy : y = x
  · subst y
    simp [triple,h0]
  by_cases hz : z ∈ line x y
  · simp [triple,hz,h0]
  apply le_of_eq
  calc
    _ = (∑ U : Endo F, if project hl U y = project hl U x ∧ project hl U z = project hl U x
          then uniform (Endo F) U else 0) * (w x * (w y * w z)) := by
        simp only [triple,ne_eq,hy,hz,not_false_eq_true,true_and, sum_mul,mul_ite,ite_mul,
          zero_mul,mul_zero]
    _ = _ := by rw [triple_projection hl hy hz]; ring

theorem triples_mean (hl : l ≤ 16) (hw : ∀ x, 0 ≤ w x) :
    (∑ U : Endo F, uniform (Endo F) U * triples w (project hl U)) ≤
      (∑ x, w x)^3 / (Fintype.card F : ℝ)^(4*l) := by
  simp only [triples,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, ∑ z, w x * (w y * w z) / (Fintype.card F : ℝ)^(4*l) := by
      refine sum_le_sum fun x _ ↦ ?_
      rw [sum_comm]
      refine sum_le_sum fun y _ ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun z _ ↦ triple_mean hl hw x y z
    _ = _ := by simp only [← sum_div,← mul_sum,← sum_mul]; ring

end Erdos66.Remote
end
end

/- RemoteIncidence -/
section
/-! Recover a mass bound from the number of noncollinear triples. At
depth thirteen the sharper case retains a single affine line. -/


open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F] {w : Planes F → ℝ}
    {S : Finset (Planes F)} {C b : ℝ}

theorem mass_split {X : Type*} [DecidableEq X] (w : X → ℝ) (S T : Finset X) :
    mass w (S ∩ T) + mass w (S \ T) = mass w S :=
  sum_inter_add_sum_sdiff S T w

theorem off_line (hc : 0 ≤ C) (hw : ∀ x, w x ≤ C) (S : Finset (Planes F)) (x y : Planes F) :
    mass w S - C*Fintype.card F ≤ mass w (S \ line x y) := by
  have hc' : (S ∩ line x y).card ≤ Fintype.card F :=
    (card_le_card inter_subset_right).trans (card_image_le.trans_eq card_univ)
  have h := (mass_le_card hw (S ∩ line x y)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') hc)
  linarith only [mass_split w S (line x y),h]

theorem localTriples_lower (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C) (hb : 0 ≤ b)
    (hoff : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → b ≤ mass w (S \ line x y)) :
    mass w S * (mass w S-C) * b ≤ localTriples w S := by
  rw [mul_assoc]
  calc
    _ = ∑ x ∈ S, w x * ((mass w S-C)*b) := sum_mul S w _
    _ ≤ _ := by
      refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (h0 x)
      have h : mass w S - C ≤ mass w (S.erase x) := by
        unfold mass
        linarith only [sum_erase_add S w hx, hw x]
      apply (mul_le_mul_of_nonneg_right h hb).trans
      rw [mass,sum_mul]
      exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
        (hoff x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1) (h0 y)

theorem localTriples_cubic (hc : 0 ≤ C) (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C)
    (h : 2*C*Fintype.card F ≤ mass w S) :
    (mass w S)^3 ≤ 4*localTriples w S := by
  have h1 : C ≤ C * Fintype.card F :=
    le_mul_of_one_le_right hc (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  have hm := mass_nonneg h0 S
  have h2 : mass w S / 2 ≤ mass w S - C := by linarith
  have h3 : mass w S / 2 ≤ mass w S - C * Fintype.card F := by linarith
  have ht := localTriples_lower h0 hw (div_nonneg hm (show (0 : ℝ) ≤ 2 by norm_num))
    (fun x _ y _ _ ↦ h3.trans (off_line hc hw S x y))
  have ht' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hm)
    (div_nonneg hm (by norm_num))).trans ht
  linarith only [ht']

theorem mass_of_localTriples (hc : 0 ≤ C) (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C)
    (hb : 2*C*Fintype.card F ≤ b) (ht : 4*localTriples w S ≤ b^3) : mass w S ≤ b := by
  by_contra! h
  have hb' : 0 ≤ b := (by positivity : (0 : ℝ) ≤ 2*C*Fintype.card F).trans hb
  exact not_lt_of_ge ((localTriples_cubic hc h0 hw (hb.trans h.le)).trans ht)
    (pow_lt_pow_left₀ h hb' (by decide))

/-- In the second case the two points are distinct and belong to the
same fiber. This ensures that the varying coordinate is a remaining one. -/
theorem line_case (hc : 0 ≤ C) (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C)
    (ht : localTriples w S ≤ 1) :
    mass w S ≤ 2*C+2 ∨ ∃ x ∈ S, ∃ y ∈ S, y ≠ x ∧ mass w (S \ line x y) ≤ 1 := by
  by_contra! h
  have ht' := (localTriples_lower h0 hw zero_le_one
    (fun x hx y hy hne ↦ (h.2 x hx y hy hne).le)).trans ht
  have h1 : 1 < mass w S := by linarith only [h.1,hc]
  have h2 : 1 < mass w S - C := by linarith only [h.1,hc]
  have h3 := mul_lt_mul_of_pos_right h1 (zero_lt_one.trans h2)
  linarith only [ht',h2,h3]

end Erdos66.Remote
end
end

/- RemoteDraw -/
section
/-! Simultaneous choice of a nonsingular map for every old weight.
For the uniform law on all linear maps a single and a double independent
difference have exact initial segment probabilities. Singularity costs at most 1/4. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

def height (p : ℝ) := 1 + log p

def multiplier (p : ℝ) := 16 * (height p)^6

def depths : Finset (Fin 17) := {7,8,9,11,13}

theorem depths_card : depths.card = 5 := by decide

theorem height_one {p : ℝ} (hp : 1 ≤ p) : 1 ≤ height p :=
  le_add_of_nonneg_right (log_nonneg hp)

theorem multiplier_pos {p : ℝ} (hp : 1 ≤ p) : 0 < multiplier p := by
  have h := zero_lt_one.trans_le (height_one hp)
  unfold multiplier
  positivity

variable {F J : Type*} [Field F] [Fintype F] {C : ℝ}

structure WeightBound (w : Planes F → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  point : ∀ x, w x ≤ C
  total : (∑ x, w x) ≤ C * (Fintype.card F : ℝ)^16

def varianceLimit (C p : ℝ) := multiplier p * (C^2 * p^16)

def tripleLimit (C p : ℝ) (l : ℕ) := multiplier p * ((C*p^16)^3 / p^(4*l))

def GoodMap (w : Planes F → ℝ) (C : ℝ) (U : Endo F) : Prop :=
  variance w (project (l := 4) (by decide) U) ≤ varianceLimit C (Fintype.card F) ∧
  ∀ i ∈ depths, triples w (project (Nat.le_of_lt_succ i.isLt) U) ≤
    tripleLimit C (Fintype.card F) i.val

variable {w : Planes F → ℝ}

omit [Field F] in
theorem WeightBound.squares (h : WeightBound w C) (hc : 0 ≤ C) :
    (∑ x, w x ^ 2) ≤ C^2 * (Fintype.card F : ℝ)^16 := by
  calc
    _ ≤ ∑ x, C * w x := sum_le_sum fun x _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h.point x) (h.nonneg x)
    _ ≤ _ := by
      rw [← mul_sum,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left h.total hc

section
variable [Fintype (Endo F)]

theorem bad_variance (h : WeightBound w C) (hc : 0 < C) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬ variance w (project (l := 4) (by decide) U) ≤
      varianceLimit C (Fintype.card F)) ≤ 1 / multiplier (Fintype.card F) := by
  have hm := multiplier_pos (p := (Fintype.card F : ℝ))
    (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  refine uniform_markov (f := fun U ↦ variance w (project (l := 4) (by decide) U))
    (x := varianceLimit C (Fintype.card F)) (fun U ↦ variance_nonneg _ _)
    (by unfold varianceLimit; positivity) (fun _ h ↦ (lt_of_not_ge h).le) ?_
  rw [varianceLimit,← mul_assoc,one_div,inv_mul_cancel₀ hm.ne',one_mul]
  exact (variance_mean _ w).trans (h.squares hc.le)

theorem bad_triples (h : WeightBound w C) (hc : 0 < C) (i : Fin 17) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬ triples w (project (Nat.le_of_lt_succ i.isLt) U) ≤
      tripleLimit C (Fintype.card F) i.val) ≤ 1 / multiplier (Fintype.card F) := by
  have hm := multiplier_pos (p := (Fintype.card F : ℝ))
    (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  refine uniform_markov (f := fun U ↦ triples w (project (Nat.le_of_lt_succ i.isLt) U))
    (x := tripleLimit C (Fintype.card F) i.val) (fun _ ↦ triples_nonneg h.nonneg _)
    (by unfold tripleLimit; positivity) (fun _ h ↦ (lt_of_not_ge h).le) ?_
  rw [tripleLimit,← mul_assoc,one_div,inv_mul_cancel₀ hm.ne',one_mul]
  exact (triples_mean _ h.nonneg).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun x _ ↦ h.nonneg x) h.total _) (by positivity))

theorem bad_map (h : WeightBound w C) (hc : 0 < C) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬GoodMap w C U) ≤
      6 / multiplier (Fintype.card F) := by
  let E := fun U : Endo F ↦ ¬ variance w (project (l := 4) (by decide) U) ≤
    varianceLimit C (Fintype.card F)
  let L := fun (i : Fin 17) (U : Endo F) ↦ ¬ triples w (project (Nat.le_of_lt_succ i.isLt) U) ≤
    tripleLimit C (Fintype.card F) i.val
  let W := uniform (Endo F)
  have hw : ∀ U ∈ univ, 0 ≤ W U := fun U _ ↦ uniform_nonneg U
  calc
    _ ≤ eventMass univ W (fun U ↦ E U ∨ ∃ i ∈ depths, L i U) := by
      refine eventMass_mono hw fun U _ hu ↦ ?_
      by_cases he : E U
      · exact Or.inl he
      · right
        by_contra! h'
        exact hu ⟨not_not.mp he, fun i hi ↦ not_not.mp (h' i hi)⟩
    _ ≤ eventMass univ W E + ∑ i ∈ depths, eventMass univ W (L i) :=
      (eventMass_or hw E _).trans (add_le_add le_rfl (eventMass_union_bound hw depths L))
    _ ≤ 1 / multiplier (Fintype.card F) + ∑ _i ∈ depths, 1 / multiplier (Fintype.card F) := add_le_add (bad_variance h hc) (sum_le_sum fun i _ ↦ bad_triples h hc i)
    _ = _ := by rw [sum_const,depths_card,nsmul_eq_mul,Nat.cast_ofNat]; ring

end

theorem map_union {S : Finset J} {p : ℝ} (hp : 1 ≤ p) (hs : (S.card : ℝ) ≤ (log p)^6) :
    1/4 + S.card * (6 / multiplier p) < 1 := by
  have ht : 0 < height p := zero_lt_one.trans_le (height_one hp)
  have hs' := hs.trans (pow_le_pow_left₀ (log_nonneg hp)
    (show log p ≤ height p by unfold height; linarith) 6)
  have h : (S.card : ℝ) * (6 / multiplier p) ≤ 6 / 16 := by
    unfold multiplier
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hs']
  linarith

theorem choose_linear (hp : 5 ≤ Fintype.card F) (hc : 1 ≤ C)
    {S : Finset J} {W : J → Planes F → ℝ} (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6)
    (hw : ∀ j ∈ S, WeightBound (W j) C) :
    ∃ U : Planes F ≃ₗ[F] Planes F, ∀ j ∈ S, GoodMap (W j) C U.toLinearMap := by
  let : Fintype (Endo F) := Fintype.ofInjective (fun U : Endo F ↦ (U : Planes F → Planes F))
    (fun _ _ h ↦ LinearMap.ext fun x ↦ congrFun h x)
  let E := fun U : Endo F ↦ ¬ Function.Injective U
  let L := fun j (U : Endo F) ↦ ¬GoodMap (W j) C U
  let u := uniform (Endo F)
  have hu : ∀ U ∈ univ, 0 ≤ u U := fun U _ ↦ uniform_nonneg U
  have hb : eventMass univ u (fun U ↦ E U ∨ ∃ j ∈ S, L j U) < 1 := by
    refine lt_of_le_of_lt (eventMass_or hu E _) ?_
    refine lt_of_le_of_lt (add_le_add (singular_probability hp)
      ((eventMass_union_bound hu S L).trans
        (sum_le_sum fun j hj ↦ bad_map (hw j hj) (zero_lt_one.trans_le hc)))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact map_union (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))) hs
  obtain ⟨U,hU⟩ := uniform_exists hb
  have h : Function.Injective U := not_not.mp fun h ↦ hU (Or.inl h)
  exact ⟨LinearEquiv.ofBijective U ⟨h,Finite.injective_iff_surjective.mp h⟩,
    fun j hj ↦ not_not.mp fun hj' ↦ hU (Or.inr ⟨j,hj,hj'⟩)⟩

end Erdos66.Remote
end
end

/- RemoteFibers -/
section
/-! Bounds for the masses of the rows in the projection table. They hold
for every translation and use the same selected linear map. -/


open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

theorem height_le {p : ℝ} (hp : 0 < p) : height p ≤ p := by
  unfold height
  linarith only [log_le_sub_one_of_pos hp]

theorem triple_scalar {p C : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ C) {l k : ℕ}
    (hk : 1 ≤ k) (he : 48 ≤ 4*l + 3*k) :
    2*C*p ≤ 4*C*height p^2*p^k ∧
    4*tripleLimit C p l ≤ (4*C*height p^2*p^k)^3 := by
  have hp' := zero_lt_one.trans_le hp
  have hh := height_one hp
  constructor
  · have h1 := pow_le_pow_right₀ hp hk
    rw [pow_one] at h1
    have h2 : 2*C ≤ 4*C*height p^2 :=
      (show 2*C ≤ 4*C by linarith only [hc]).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh))
    exact mul_le_mul h2 h1 hp'.le (by positivity)
  · unfold tripleLimit multiplier
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ = 64 * C^3 * height p^6 * p^48 := by ring
      _ ≤ 64 * C^3 * height p^6 * p^(4*l+3*k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp he) (by positivity)
      _ = _ := by rw [pow_add,pow_mul p 3 k,← pow_mul, Nat.mul_comm 3 k,pow_mul]; ring

theorem triple_final {p C : ℝ} (hp : 0 < p) (h : 16*C^3*(height p)^6 ≤ p^4) :
    tripleLimit C p 13 ≤ 1 := by
  unfold tripleLimit multiplier
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ = (16*C^3*(height p)^6)*p^48 := by ring
    _ ≤ p^4*p^48 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem eventually_triple_final {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ p : ℝ in atTop, tripleLimit C p 13 ≤ 1 := by
  have hc' := zero_lt_one.trans_le hc
  have hl := (isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) (s := (4 : ℕ))
    (by norm_num)).def (show (0 : ℝ) < 1/(1024*C^3) by positivity)
  filter_upwards [hl, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with p h h1 hp
  have h2 : height p ≤ 2*log p := by unfold height; linarith
  have h3 : 0 ≤ height p := by unfold height; linarith
  rw [Real.rpow_natCast,Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  apply triple_final hp
  calc
    _ ≤ 16*C^3*(2*log p)^6 := by gcongr
    _ = 1024*C^3*(log p)^6 := by ring
    _ ≤ 1024*C^3*(1/(1024*C^3)*p^4) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

variable {F : Type*} [Field F] [Fintype F] {w : Planes F → ℝ}
    {U : Endo F} {C : ℝ} {l : ℕ}

def cell (hl : l ≤ 16) (U : Endo F) (v : Planes F) (a : Row F l) : Finset (Planes F) :=
  fiber (fun x ↦ project hl U (v-x)) a

theorem cell_eq (hl : l ≤ 16) (U : Endo F) (v : Planes F) (a : Row F l) :
    cell hl U v a = fiber (project hl U) (project hl U v - a) := by
  ext x
  simp only [cell,mem_fiber,project,map_sub]
  constructor
  · intro he
    rw [← he,sub_sub_cancel]
  · intro he
    rw [he,sub_sub_cancel]

theorem mem_cell {hl : l ≤ 16} {v x : Planes F} {a : Row F l} :
    x ∈ cell hl U v a ↔ trunc hl (U (v-x)) = a := mem_fiber

theorem GoodMap.four (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    (v : Planes F) (a : Row F 4) :
    mass w (cell (by decide) U v a) ≤
      5*C*height (Fintype.card F)^3 * (Fintype.card F : ℝ)^8 := by
  let p := (Fintype.card F : ℝ)
  have hp : 1 ≤ p := by unfold p; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  have hp' := zero_lt_one.trans_le hp
  have hH := height_one hp
  have hB : varianceLimit C p = (4*C*height p^3*p^8)^2 := by
    unfold varianceLimit multiplier
    ring
  have h' := h.1
  rw [← show p = (Fintype.card F : ℝ) by rfl,hB] at h'
  rw [cell_eq]
  refine (mass_le_of_variance _ _ (by positivity) h' _).trans ?_
  rw [row_card,Nat.cast_pow]
  have hm : (∑ x, w x) / p^(2*4) ≤ C*p^8 := by
    rw [div_le_iff₀ (by positivity)]
    exact hw.total.trans_eq (by change C*p^16 = C*p^8*p^(2*4); ring)
  have hb := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (zero_le_one.trans hc) (one_le_pow₀ hH (n := 3))) (pow_nonneg hp'.le 8)
  change _ + 4*C*height p^3*p^8 ≤ 5*C*height p^3*p^8
  linarith only [hm,hb]

theorem GoodMap.local_le (h : GoodMap w C U) (hw : WeightBound w C)
    {i : Fin 17} (hi : i ∈ depths) (v : Planes F) (a : Row F i.val) :
    localTriples w (cell (Nat.le_of_lt_succ i.isLt) U v a) ≤
      tripleLimit C (Fintype.card F) i.val := by
  rw [cell_eq]
  refine le_trans (localTriples_le hw.nonneg _ _ ?_) (h.2 i hi)
  exact fun _ hx _ hy ↦ (mem_fiber.mp hx).trans (mem_fiber.mp hy).symm

theorem GoodMap.middle (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    {i : Fin 17} (hi : i ∈ depths) {k : ℕ} (hk : 1 ≤ k)
    (he : 48 ≤ 4*i.val+3*k) (v : Planes F) (a : Row F i.val) :
    mass w (cell (Nat.le_of_lt_succ i.isLt) U v a) ≤
      4*C*height (Fintype.card F)^2 * (Fintype.card F : ℝ)^k := by
  have hp : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  obtain ⟨h1,h2⟩ := triple_scalar hp (zero_le_one.trans hc) hk he
  exact mass_of_localTriples (zero_le_one.trans hc) hw.nonneg hw.point h1
    ((mul_le_mul_of_nonneg_left (h.local_le hw hi v a) (by norm_num)).trans h2)

end Erdos66.Remote
end
end

/- RemoteRows -/
section
/-! A stage of the projection table uses s independent new plane shifts
for each initial segment of length l. The same s shifts serve all its continuations. -/


open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

abbrev Tests (F : Type*) := Fin 16 → Finset (F × F)

variable {F : Type*} {l s : ℕ} {C : ℝ}

theorem box_card {X : Type*} (B : Fin l → Finset X) (hb : ∀ i, ((B i).card : ℝ) ≤ C) :
    ((Fintype.piFinset B).card : ℝ) ≤ C^l := by
  rw [Fintype.card_piFinset,Nat.cast_prod]
  calc
    _ ≤ ∏ _i : Fin l, C := prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hb i)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem start_le (h : l+s ≤ 16) : l ≤ 16 := by omega

def index (h : l+s ≤ 16) (j : Fin s) : Fin 16 := ⟨l+j.val,by omega⟩

variable [Field F]

def passes (D : Tests F) (f : Shifts F) (l : ℕ) (z : Planes F) : Prop :=
  ∀ i : Fin 16, i.val < l → z i - f i z ∈ D i

def window (h : l+s ≤ 16) (D : Tests F) (z : Planes F) (k : Row F s) : Prop :=
  ∀ j : Fin s, z (index h j) - k j ∈ D (index h j)

def patch (h : l+s ≤ 16) (f : Shifts F) (g : Row F l → Row F s) : Shifts F :=
  fun i z ↦ if hi : l ≤ i.val ∧ i.val < l+s then
    g (trunc (start_le h) z) ⟨i.val-l,by omega⟩ else f i z

theorem patch_prefix (h : l+s ≤ 16) {f : Shifts F} (hf : PrefixShift f)
    (g : Row F l → Row F s) : PrefixShift (patch h f g) := by
  intro i x y hxy
  unfold patch
  split_ifs with hi
  · have ht := (trunc_eq_iff (start_le h) x y).mpr
      (fun j hj ↦ hxy j (hj.trans_le hi.1))
    rw [ht]
  · exact hf i x y hxy

theorem patch_passes {h : l+s ≤ 16} {f : Shifts F} {g : Row F l → Row F s}
    {D : Tests F} {z : Planes F} (hp : passes D (patch h f g) (l+s) z) :
    passes D f l z ∧ window h D z (g (trunc (start_le h) z)) := by
  constructor
  · intro i hi
    have hx := hp i (by omega)
    simpa [patch,not_le.mpr hi] using hx
  · intro j
    have hx := hp (index h j) (show l+j.val < l+s from Nat.add_lt_add_left j.isLt l)
    simpa [patch,index,j.isLt] using hx

variable [Fintype F] {D : Tests F} {U : Endo F} {w : Planes F → ℝ}

def live (D : Tests F) (f : Shifts F) (l : ℕ) (U : Endo F) (v : Planes F) :=
  univ.filter fun x ↦ passes D f l (U (v-x))

def prefixKey (h : l+s ≤ 16) (U : Endo F) (v x : Planes F) :=
  trunc (start_le h) (U (v-x))

def rowPart (h : l+s ≤ 16) (D : Tests F) (U : Endo F) (v : Planes F)
    (S : Finset (Planes F)) (a : Row F l) (k : Row F s) :=
  (S.filter fun x ↦ prefixKey h U v x = a).filter fun x ↦ window h D (U (v-x)) k

theorem rowPart_cell (h : l+s ≤ 16) (D : Tests F) (U : Endo F) (v : Planes F)
    (S : Finset (Planes F)) (a : Row F l) (k : Row F s) :
    rowPart h D U v S a k ⊆ cell (start_le h) U v a :=
  fun _ hx ↦ mem_cell.mpr (mem_filter.mp (mem_filter.mp hx).1).2

theorem live_le_rows (h : l+s ≤ 16) (D : Tests F) (f : Shifts F)
    (g : Row F l → Row F s) (U : Endo F) (v : Planes F) (hw : ∀ x, 0 ≤ w x) :
    mass w (live D (patch h f g) (l+s) U v) ≤
      ∑ a, mass w (rowPart h D U v (live D f l U v) a (g a)) := by
  let S := (live D f l U v).filter fun x ↦ window h D (U (v-x)) (g (prefixKey h U v x))
  have hs : live D (patch h f g) (l+s) U v ⊆ S := by
    intro x hx
    obtain ⟨h1,h2⟩ := patch_passes (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩
  apply (mass_mono hw hs).trans
  unfold mass
  rw [← sum_fiberwise S (prefixKey h U v)]
  refine sum_le_sum fun a _ ↦ sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ hw x)
  intro x hx
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  obtain ⟨hx'',ht⟩ := mem_filter.mp hx'
  rw [he] at ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx'',he⟩,ht⟩

theorem window_card (h : l+s ≤ 16)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F) (z : Planes F) :
    ((univ.filter (window h D z)).card : ℝ) ≤ (C * Fintype.card F)^s := by
  let B := fun j : Fin s ↦ D (index h j)
  refine (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun k : Row F s ↦ fun j ↦ z (index h j) - k j) ?_ ?_)).trans (box_card B (fun _ ↦ hd _))
  · exact fun _ hk ↦ Fintype.mem_piFinset.mpr (mem_filter.mp hk).2
  · exact fun _ _ _ _ he ↦ funext fun j ↦ by simpa using congrFun he j

theorem window_sum (h : l+s ≤ 16) (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F)
    (hw : ∀ x, 0 ≤ w x) (U : Endo F) (v : Planes F) (S : Finset (Planes F)) :
    (∑ k, mass w (S.filter fun x ↦ window h D (U (v-x)) k)) ≤
      (C * Fintype.card F)^s * mass w S := by
  unfold mass
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (window_card h hd _) (hw x)

theorem row_mean (h : l+s ≤ 16) (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F)
    (hw : ∀ x, 0 ≤ w x) (U : Endo F) (v : Planes F) (S : Finset (Planes F)) :
    (∑ a, (∑ k, mass w (rowPart h D U v S a k)) / Fintype.card (Row F s)) ≤
      (C / Fintype.card F)^s * mass w S := by
  rw [← sum_div]
  calc
    _ ≤ (∑ a, (C * Fintype.card F)^s * mass w
        (S.filter fun x ↦ prefixKey h U v x = a)) / Fintype.card (Row F s) :=
      div_le_div_of_nonneg_right (sum_le_sum fun _ _ ↦ window_sum h hd hw U v _) (by positivity)
    _ = _ := by
      rw [← mul_sum]
      unfold mass
      rw [sum_fiberwise,row_card,Nat.cast_pow,Nat.mul_comm 2 s,pow_mul,div_pow,mul_pow]
      have hp : (0 : ℝ) < (Fintype.card F : ℝ)^s := by positivity
      field_simp

end Erdos66.Remote
end
end

