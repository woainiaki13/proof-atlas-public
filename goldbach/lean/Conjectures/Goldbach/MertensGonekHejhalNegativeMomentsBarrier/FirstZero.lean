import Mathlib
import Conjectures.NegMoments.ZetaHadamardVerticalDeriv

/-!
Single-zero certificate adapted from the zero-ball argument in
Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b and its finite-difference
and rounding primitives from Conjectures.Cuts.Refuteb33bcb38c2d7d72e87fc4394.
The two evaluations use 71 initial terms and a 32-step acceleration of the tail.
-/

open private zetaAbelContinuationDomain isOpen_zetaAbelContinuationDomain
  isPreconnected_zetaAbelContinuationDomain two_mem_zetaAbelContinuationDomain
  zetaAbelContinuationDomain_re_pos mem_zetaAbelContinuationDomain_of_re
  norm_riemannZeta_le from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

namespace MertensBarrier.FirstZero
section

open Complex Finset Set

namespace Accelerated

noncomputable def powerDiff (s : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun u => (u : ℂ) ^ (-s)
  | k + 1 => fun u => powerDiff s k u - powerDiff s k (u + 1)

theorem hasDerivAt_powerDiff (s : ℂ) (hs : 0 < s.re) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (powerDiff s k) (-s * powerDiff (s + 1) k u) u := by
  induction k generalizing u with
  | zero =>
    change HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-(s + 1))) u
    have hn : s ≠ 0 := fun h => by simp [h] at hs
    simpa only [neg_add_rev, add_comm, sub_eq_add_neg] using
      (hasDerivAt_ofReal_cpow_const hu.ne' (neg_ne_zero.mpr hn))
  | succ k hk =>
    have ha := hk hu
    have hb := (hk (u := u + 1) (by positivity)).scomp u ((hasDerivAt_id u).add_const 1)
    have h := ha.sub hb
    simpa only [powerDiff, id_eq, one_smul, Pi.sub_def, Function.comp_def, ← mul_sub] using h

theorem norm_powerDiff_le (s : ℂ) (hs : 0 < s.re) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hFactors : ∀ j : ℕ, j < k → ‖s + j‖ ≤ C) {u : ℝ} (hu : 0 < u) :
    ‖powerDiff s k u‖ ≤ C ^ k * u ^ (-s.re - (k : ℝ)) := by
  induction k generalizing s u with
  | zero => simp [powerDiff, norm_cpow_eq_rpow_re_of_pos hu]
  | succ k ih =>
    have hs' : 0 < (s + 1).re := by simp; linarith
    have hNext (j : ℕ) (hj : j < k) : ‖s + 1 + (j : ℂ)‖ ≤ C := by
      have hh := hFactors (j + 1) (by omega)
      convert hh using 2
      push_cast
      ring
    have hn : ‖s‖ ≤ C := by simpa using hFactors 0 (by omega)
    have hb (t : ℝ) (ht : t ∈ Icc u (u + 1)) :
        ‖-s * powerDiff (s + 1) k t‖ ≤ C ^ (k + 1) * u ^ (-s.re - ((k + 1 : ℕ) : ℝ)) := by
      rw [norm_mul, norm_neg]
      have htpos : 0 < t := hu.trans_le ht.1
      have htN := ih (s + 1) hs' hNext htpos
      have hx : t ^ (-(s + 1).re - (k : ℝ)) ≤
          u ^ (-s.re - ((k + 1 : ℕ) : ℝ)) := by
        rw [show -(s + 1).re - (k : ℝ) = -s.re - ((k + 1 : ℕ) : ℝ) by simp; ring]
        apply Real.rpow_le_rpow_of_nonpos hu ht.1
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        push_cast
        linarith
      calc
        _ ≤ C * (C ^ k * t ^ (-(s + 1).re - (k : ℝ))) :=
          mul_le_mul hn htN (norm_nonneg _) hC
        _ ≤ C * (C ^ k * u ^ (-s.re - ((k + 1 : ℕ) : ℝ))) := by
          gcongr
        _ = _ := by rw [pow_succ]; ring
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Icc u (u + 1)) =>
        (hasDerivAt_powerDiff s hs k (hu.trans_le ht.1)).hasDerivWithinAt)
      hb (convex_Icc u (u + 1))
      (left_mem_Icc.mpr (by linarith : u ≤ u + 1))
      (right_mem_Icc.mpr (by linarith : u ≤ u + 1))
    simpa only [powerDiff, norm_sub_rev (powerDiff s k u), add_sub_cancel_left,
      norm_one, mul_one] using hm

noncomputable def alternatingTail (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑' j : ℕ, (-1 : ℂ) ^ j * f (N + j)

def diff (f : ℕ → ℂ) (n : ℕ) : ℂ := f n - f (n + 1)

theorem summable_signed_shift (f : ℕ → ℂ) (hf : Summable f) (N : ℕ) :
    Summable (fun j : ℕ => (-1 : ℂ) ^ j * f (N + j)) := by
  apply Summable.of_norm
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Nat.add_comm N]
  exact ((summable_nat_add_iff N).mpr hf).norm

theorem summable_diff (f : ℕ → ℂ) (hf : Summable f) : Summable (diff f) :=
  hf.sub ((summable_nat_add_iff 1).mpr hf)

theorem summable_iterate_diff (f : ℕ → ℂ) (hf : Summable f) (k : ℕ) :
    Summable ((diff^[k]) f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact summable_diff _ ih

theorem alternatingTail_half (f : ℕ → ℂ) (hf : Summable f) (N : ℕ) :
    alternatingTail f N = f N / 2 + alternatingTail (diff f) N / 2 := by
  have hA := summable_signed_shift f hf N
  have hB := summable_signed_shift f hf (N + 1)
  have hshift := hA.sum_add_tsum_nat_add 1
  have hshift' : f N - alternatingTail f (N + 1) = alternatingTail f N := by
    rw [alternatingTail, alternatingTail]
    convert hshift using 1
    simp only [sum_range_one, pow_zero, Nat.add_zero, one_mul]
    have hx (j : ℕ) :
        (-1 : ℂ) ^ (j + 1) * f (N + (j + 1)) =
          -((-1 : ℂ) ^ j * f (N + 1 + j)) := by
      rw [pow_succ, show N + (j + 1) = N + 1 + j by omega]
      ring
    simp_rw [hx, tsum_neg]
    ring
  have hD : alternatingTail (diff f) N = alternatingTail f N - alternatingTail f (N + 1) := by
    unfold alternatingTail
    simp_rw [diff, mul_sub, show ∀ j : ℕ, N + j + 1 = N + 1 + j by omega]
    exact hA.tsum_sub hB
  rw [hD, ← hshift']
  ring

theorem alternatingTail_accel (f : ℕ → ℂ) (hf : Summable f) (N M : ℕ) :
    alternatingTail f N =
      (∑ k ∈ range M, (diff^[k]) f N / (2 : ℂ) ^ (k + 1)) +
        alternatingTail ((diff^[M]) f) N / (2 : ℂ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hs := summable_iterate_diff f hf M
    rw [ih, sum_range_succ, alternatingTail_half _ hs, Function.iterate_succ_apply']
    simp only [pow_succ]
    ring

noncomputable def natPower (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

theorem summable_natPower (s : ℂ) (hs : 1 < s.re) : Summable (natPower s) := by
  change Summable (fun n : ℕ => (n : ℂ) ^ (-s))
  simpa only [natPower, cpow_neg, one_div] using summable_one_div_nat_cpow.mpr hs

theorem powerDiff_nat (s : ℂ) (k n : ℕ) :
    (diff^[k]) (natPower s) n = powerDiff s k n := by
  induction k generalizing n with
  | zero => simp [powerDiff, natPower]
  | succ k ih =>
    rw [Function.iterate_succ_apply', diff, ih, ih, Nat.cast_add, Nat.cast_one]
    rfl

noncomputable def etaDenominator (s : ℂ) : ℂ := 1 - 2 * natPower s 2

theorem eta_eq (s : ℂ) (hs : 1 < s.re) :
    alternatingTail (natPower s) 1 = etaDenominator s * riemannZeta s := by
  let f : ℕ → ℂ := fun n => natPower s (n + 1)
  let g : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * f n
  have hf : Summable f := (summable_nat_add_iff 1).mpr (summable_natPower s hs)
  have hfg : (∑' n : ℕ, f n) = riemannZeta s := by
    unfold f
    simp_rw [natPower, cpow_neg, ← one_div, Nat.cast_add, Nat.cast_one]
    exact (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  have hfe : Summable (fun j : ℕ => f (2 * j)) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hfo : Summable (fun j : ℕ => f (2 * j + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hEg : ∀ j : ℕ, g (2 * j) = f (2 * j) := by
    intro j
    simp only [g, even_two, Even.mul_right, Even.neg_pow, one_pow, one_mul]
  have hOg : ∀ j : ℕ, g (2 * j + 1) = -f (2 * j + 1) := by
    intro j
    simp only [g, pow_add, even_two, Even.mul_right, Even.neg_pow, one_pow, pow_one, one_mul,
      neg_mul, one_mul]
  have hT : (∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)) = riemannZeta s := by
    exact (hfe.hasSum.even_add_odd hfo.hasSum).tsum_eq.symm.trans hfg
  have hg : (∑' j : ℕ, g j) =
      (∑' j : ℕ, f (2 * j)) - (∑' j : ℕ, f (2 * j + 1)) := by
    have he : HasSum (fun j : ℕ => g (2 * j)) (∑' j : ℕ, f (2 * j)) := by
      simpa only [hEg] using hfe.hasSum
    have ho : HasSum (fun j : ℕ => g (2 * j + 1)) (-(∑' j : ℕ, f (2 * j + 1))) := by
      simpa only [hOg] using hfo.hasSum.neg
    exact (he.even_add_odd ho).tsum_eq.trans (sub_eq_add_neg _ _).symm
  have hPair : (∑' j : ℕ, f (2 * j + 1)) = natPower s 2 * riemannZeta s := by
    have hh (j : ℕ) : f (2 * j + 1) = natPower s 2 * f j := by
      simp only [f, natPower]
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, Nat.cast_mul, natCast_mul_natCast_cpow]
    simp_rw [hh, tsum_mul_left, hfg]
  have hA : alternatingTail (natPower s) 1 = ∑' j : ℕ, g j := by
    unfold alternatingTail g f
    simp only [Nat.add_comm 1]
  rw [hA, hg, etaDenominator]
  rw [hPair] at hT ⊢
  linear_combination hT

private theorem diff_eq_smul (f : ℕ → ℂ) :
    diff f = (-1 : ℂ) • fwdDiff (1 : ℕ) f := by
  ext n
  simp only [diff, fwdDiff, Pi.smul_apply, smul_eq_mul]
  ring

private theorem diff_iter_eq_smul (f : ℕ → ℂ) (k : ℕ) :
    (diff^[k]) f = ((-1 : ℂ) ^ k) • ((fwdDiff (1 : ℕ))^[k]) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, diff_eq_smul, fwdDiff_iter_const_smul, smul_smul,
      pow_succ, ← Function.iterate_succ_apply]

theorem diff_iter_eq_sum (f : ℕ → ℂ) (k n : ℕ) :
    (diff^[k]) f n = ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (n + j) := by
  rw [diff_iter_eq_smul, Pi.smul_apply, fwdDiff_iter_eq_sum_shift, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hkj : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  rw [zsmul_eq_mul]
  push_cast
  simp only [nsmul_eq_mul, mul_one, Nat.cast_id]
  rw [show (-1 : ℂ) ^ k * (((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) * f (n + j)) =
      ((-1 : ℂ) ^ (k + (k - j))) * (k.choose j : ℂ) * f (n + j) by rw [pow_add]; ring]
  rw [show k + (k - j) = 2 * (k - j) + j by omega, pow_add, pow_mul]
  simp


end Accelerated

namespace Rounded

def scale : ℤ := 10 ^ 24

private theorem scale_pos : 0 < scale := by decide +kernel

private theorem scale_real_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos

structure Bounds where
  lo : ℤ
  hi : ℤ
  deriving Inhabited, DecidableEq

def Bounds.Has (b : Bounds) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * (scale : ℝ) ∧ x * (scale : ℝ) ≤ (b.hi : ℝ)

def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

def rat (num den : ℤ) : Bounds :=
  ⟨(num * scale) / den, ceilDiv (num * scale) den⟩

def exactInt (x : ℤ) : Bounds := ⟨x * scale, x * scale⟩

def plus (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩

def neg (a : Bounds) : Bounds := ⟨-a.hi, -a.lo⟩

def minus (a b : Bounds) : Bounds := plus a (neg b)

def widen (a : Bounds) (r : ℤ) : Bounds := ⟨a.lo - r, a.hi + r⟩

def fourMin (a b c d : ℤ) : ℤ := min (min a b) (min c d)

def fourMax (a b c d : ℤ) : ℤ := max (max a b) (max c d)

def times (a b : Bounds) : Bounds :=
  ⟨fourMin (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) / scale,
    ceilDiv (fourMax (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)) scale⟩

def inverse (a : Bounds) : Bounds :=
  ⟨scale * scale / a.hi, ceilDiv (scale * scale) a.lo⟩

def divideInt (a : Bounds) (d : ℤ) : Bounds :=
  ⟨a.lo / d, ceilDiv a.hi d⟩

def sqrt (a : Bounds) : Bounds :=
  ⟨Int.ofNat (Nat.sqrt (a.lo * scale).toNat),
    Int.ofNat (Nat.sqrt (a.hi * scale).toNat + 1)⟩

def sqrtNat (n : ℕ) : Bounds :=
  let r := (n * scale.toNat ^ (2 : ℕ)).sqrt
  ⟨r, Int.ofNat (r + 1)⟩

private theorem floor_le_real (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem real_le_ceil (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have h := floor_le_real (-a) b hb
  simpa only [ceilDiv, Int.cast_neg, neg_div, neg_neg] using neg_le_neg h

theorem rat_has (a b : ℤ) (hb : 0 < b) : (rat a b).Has ((a : ℝ) / b) := by
  have hp := floor_le_real (a * scale) b hb
  have hq := real_le_ceil (a * scale) b hb
  unfold Bounds.Has rat
  constructor
  · exact hp.trans_eq (by push_cast; ring)
  · exact (by push_cast at hq; exact (by ring : (a : ℝ) / b * scale = (a : ℝ) * scale / b) ▸ hq)

theorem exactInt_has (x : ℤ) : (exactInt x).Has (x : ℝ) := by
  unfold exactInt Bounds.Has
  push_cast
  exact ⟨le_rfl, le_rfl⟩

theorem plus_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (plus a b).Has (x + y) := by
  unfold Bounds.Has plus at *
  push_cast
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

theorem neg_has {a : Bounds} {x : ℝ} (ha : a.Has x) : (neg a).Has (-x) := by
  unfold Bounds.Has neg at *
  push_cast
  constructor <;> linarith only [ha.1, ha.2]

theorem minus_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (minus a b).Has (x - y) := by
  simpa only [minus, sub_eq_add_neg] using plus_has ha (neg_has hb)

theorem widen_has {a : Bounds} {x y : ℝ} {r : ℤ} (ha : a.Has x)
    (hxy : |y - x| ≤ (r : ℝ) / (scale : ℝ)) : (widen a r).Has y := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hxy
  have h₁' := mul_le_mul_of_nonneg_right h₁ scale_real_pos.le
  have h₂' := mul_le_mul_of_nonneg_right h₂ scale_real_pos.le
  have hh : (r : ℝ) / (scale : ℝ) * (scale : ℝ) = r := div_mul_cancel₀ _ scale_real_pos.ne'
  rw [neg_mul, hh] at h₁'
  rw [hh] at h₂'
  unfold Bounds.Has widen at *
  push_cast
  constructor <;> linarith only [ha.1, ha.2, h₁', h₂']

private theorem real_mul_rectangle {a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  let lo := min (min (a*c) (a*d)) (min (b*c) (b*d))
  let hi := max (max (a*c) (a*d)) (max (b*c) (b*d))
  have l₁ : lo ≤ a*c := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : lo ≤ a*d := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : lo ≤ b*c := (min_le_right _ _).trans (min_le_left _ _)
  have l₄ : lo ≤ b*d := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ : a*c ≤ hi := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : a*d ≤ hi := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : b*c ≤ hi := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : b*d ≤ hi := (le_max_right _ _).trans (le_max_right _ _)
  change lo ≤ x*y ∧ x*y ≤ hi
  by_cases hx : 0 ≤ x
  · constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hx)
      by_cases h : 0 ≤ c
      · exact l₁.trans (mul_le_mul_of_nonneg_right ha h)
      · exact l₃.trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge h))
    · refine (mul_le_mul_of_nonneg_left hd hx).trans ?_
      by_cases h : 0 ≤ d
      · exact (mul_le_mul_of_nonneg_right hb h).trans h₄
      · exact (mul_le_mul_of_nonpos_right ha (le_of_not_ge h)).trans h₂
  · have hx' := le_of_not_ge hx
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonpos_left hd hx')
      by_cases h : 0 ≤ d
      · exact l₂.trans (mul_le_mul_of_nonneg_right ha h)
      · exact l₄.trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge h))
    · refine (mul_le_mul_of_nonpos_left hc hx').trans ?_
      by_cases h : 0 ≤ c
      · exact (mul_le_mul_of_nonneg_right hb h).trans h₃
      · exact (mul_le_mul_of_nonpos_right ha (le_of_not_ge h)).trans h₁

theorem times_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (times a b).Has (x * y) := by
  have hm := real_mul_rectangle ha.1 ha.2 hb.1 hb.2
  unfold Bounds.Has times
  constructor
  · refine (floor_le_real _ _ scale_pos).trans ?_
    apply (div_le_iff₀ scale_real_pos).2
    unfold fourMin
    push_cast
    exact hm.1.trans_eq (by ring)
  · refine le_trans ?_ (real_le_ceil _ _ scale_pos)
    apply (le_div_iff₀ scale_real_pos).2
    unfold fourMax
    push_cast
    exact (by ring : x * y * (scale : ℝ) * scale = (x * scale) * (y * scale)) ▸ hm.2

theorem inverse_has {a : Bounds} {x : ℝ} (ha : a.Has x) (ha0 : 0 < a.lo) :
    (inverse a).Has x⁻¹ := by
  have hxS : (0 : ℝ) < x * scale := (show (0 : ℝ) < a.lo by exact_mod_cast ha0).trans_le ha.1
  have hx : 0 < x := pos_of_mul_pos_left hxS scale_real_pos.le
  have hl : (0 : ℝ) < a.lo := by exact_mod_cast ha0
  have hh := hxS.trans_le ha.2
  unfold Bounds.Has inverse
  constructor
  · refine (floor_le_real _ _ (by exact_mod_cast hh)).trans ?_
    push_cast
    apply (div_le_iff₀ hh).2
    have h := mul_le_mul_of_nonneg_left ha.2 (mul_nonneg (inv_nonneg.mpr hx.le) scale_real_pos.le)
    have he : x⁻¹ * (scale : ℝ) * (x * scale) = (scale : ℝ) * scale := by
      field_simp
    linarith only [he, h]
  · refine le_trans ?_ (real_le_ceil _ _ ha0)
    push_cast
    apply (le_div_iff₀ hl).2
    have h := mul_le_mul_of_nonneg_left ha.1 (mul_nonneg (inv_nonneg.mpr hx.le) scale_real_pos.le)
    have he : x⁻¹ * (scale : ℝ) * (x * scale) = (scale : ℝ) * scale := by
      field_simp
    linarith only [he, h]

theorem divideInt_has {a : Bounds} {x : ℝ} {d : ℤ} (ha : a.Has x) (hd : 0 < d) :
    (divideInt a d).Has (x / (d : ℝ)) := by
  unfold Bounds.Has divideInt
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_mul_eq_mul_div]
  exact ⟨(floor_le_real _ _ hd).trans (div_le_div_of_nonneg_right ha.1 hdR.le),
    (div_le_div_of_nonneg_right ha.2 hdR.le).trans (real_le_ceil _ _ hd)⟩

theorem sqrtNat_has (n : ℕ) : (sqrtNat n).Has (Real.sqrt (n : ℝ)) := by
  let N := n * scale.toNat ^ (2 : ℕ)
  let r := Nat.sqrt N
  have hS : (scale.toNat : ℝ) = (scale : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg scale_pos.le
  have hSquare : (Real.sqrt (n : ℝ) * (scale : ℝ)) ^ 2 = (n : ℝ) * (scale : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hlo : (r : ℝ) ^ 2 ≤ (n : ℝ) * (scale : ℝ) ^ 2 := by
    rw [← hS]
    exact_mod_cast Nat.sqrt_le' N
  have hhi : (n : ℝ) * (scale : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← hS]
    exact_mod_cast (Nat.lt_succ_sqrt' N).le
  rw [← hSquare] at hlo hhi
  have h0 := mul_nonneg (Real.sqrt_nonneg (n : ℝ)) scale_real_pos.le
  unfold sqrtNat Bounds.Has
  push_cast
  exact ⟨(pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h0 (by decide : (2 : ℕ) ≠ 0)).mp hlo,
    (pow_le_pow_iff_left₀ h0 (Nat.cast_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp hhi⟩

structure Rectangle where
  re : Bounds
  im : Bounds
  deriving Inhabited, DecidableEq

def Rectangle.Has (a : Rectangle) (z : ℂ) : Prop := a.re.Has z.re ∧ a.im.Has z.im

def rPlus (a b : Rectangle) : Rectangle := ⟨plus a.re b.re, plus a.im b.im⟩

def rScale (a : Rectangle) (b : Bounds) : Rectangle := ⟨times a.re b, times a.im b⟩

def rTimes (a b : Rectangle) : Rectangle :=
  ⟨minus (times a.re b.re) (times a.im b.im), plus (times a.re b.im) (times a.im b.re)⟩

theorem rPlus_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y) :
    (rPlus a b).Has (x + y) :=
  ⟨plus_has ha.1 hb.1, plus_has ha.2 hb.2⟩

theorem rTimes_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y) :
    (rTimes a b).Has (x * y) :=
  ⟨minus_has (times_has ha.1 hb.1) (times_has ha.2 hb.2),
    plus_has (times_has ha.1 hb.2) (times_has ha.2 hb.1)⟩

theorem rScale_has {a : Rectangle} {b : Bounds} {x : ℂ} {y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (rScale a b).Has (x * (y : ℂ)) := by
  unfold rScale Rectangle.Has
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add]
  exact ⟨times_has ha.1 hb, times_has ha.2 hb⟩

def rWiden (a : Rectangle) (r : ℤ) : Rectangle := ⟨widen a.re r, widen a.im r⟩

theorem rWiden_has {a : Rectangle} {x y : ℂ} {r : ℤ} (ha : a.Has x)
    (hxy : ‖y - x‖ ≤ (r : ℝ) / (scale : ℝ)) : (rWiden a r).Has y := by
  have hr := (Complex.abs_re_le_norm (y - x)).trans hxy
  have hi := (Complex.abs_im_le_norm (y - x)).trans hxy
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  exact ⟨widen_has ha.1 hr, widen_has ha.2 hi⟩

end Rounded

open Finset

namespace Rounded

def sumBounds (f : ℕ → Bounds) : ℕ → Bounds
  | 0 => exactInt 0
  | k + 1 => plus (sumBounds f k) (f k)

theorem sumBounds_has (f : ℕ → Bounds) (g : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, (f j).Has (g j)) : (sumBounds f k).Has (∑ j ∈ range k, g j) := by
  induction k with
  | zero => simpa [sumBounds] using exactInt_has 0
  | succ k hk =>
    rw [sumBounds, sum_range_succ]
    exact plus_has (hk (fun j hj => h j (by omega))) (h k (by omega))

def rZero : Rectangle := ⟨exactInt 0, exactInt 0⟩
def rOne : Rectangle := ⟨exactInt 1, exactInt 0⟩
theorem rZero_has : rZero.Has 0 := by
  exact ⟨exactInt_has 0, exactInt_has 0⟩

theorem rOne_has : rOne.Has 1 := by
  exact ⟨exactInt_has 1, exactInt_has 0⟩

def sumRects (f : ℕ → Rectangle) : ℕ → Rectangle
  | 0 => rZero
  | k + 1 => rPlus (sumRects f k) (f k)

theorem sumRects_has (f : ℕ → Rectangle) (g : ℕ → ℂ) (k : ℕ)
    (h : ∀ j < k, (f j).Has (g j)) : (sumRects f k).Has (∑ j ∈ range k, g j) := by
  induction k with
  | zero => simpa [sumRects] using rZero_has
  | succ k hk =>
    rw [sumRects, sum_range_succ]
    exact rPlus_has (hk (fun j hj => h j (by omega))) (h k (by omega))

def logTerm (u v i : ℕ) : Bounds :=
  let k := 2 * i + 1
  rat (2 * (u - v : ℕ) ^ k : ℤ) ((k * (u + v) ^ k : ℕ) : ℤ)

def logRatio (u v : ℕ) : Bounds := widen (sumBounds (logTerm u v) 26) 1

set_option maxRecDepth 3500 in
theorem logRatio_has (u v : ℕ) (hv : 0 < v) (hlo : v ≤ u) (hhi : u ≤ 2 * v) :
    (logRatio u v).Has (Real.log ((u : ℝ) / (v : ℝ))) := by
  let t : ℝ := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hloR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hlo
  have hhiR : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast hhi
  have hh : (0 : ℝ) < (u : ℝ) + (v : ℝ) := by positivity
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hloR) hh.le
  have hT : t ≤ 1 / 3 := by
    unfold t
    apply (div_le_iff₀ hh).2
    linarith only [hhiR]
  have ht1 : t < 1 := hT.trans_lt (by norm_num)
  have hRatio : (1 + t) / (1 - t) = (u : ℝ) / (v : ℝ) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr ht1.ne') hvR.ne').2
    unfold t
    field_simp [hh.ne']
    ring
  have hTerm (i : ℕ) : (logTerm u v i).Has (2 * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))) := by
    let k := 2 * i + 1
    have hk : 0 < k := by dsimp [k]; omega
    have hden : (0 : ℤ) < ((k * (u + v) ^ k : ℕ) : ℤ) := by
      exact_mod_cast (mul_pos hk (pow_pos (by omega : 0 < u + v) k))
    unfold logTerm
    convert rat_has (2 * (u - v : ℕ) ^ k) (k * (u + v) ^ k : ℕ) hden using 1
    change (2 * (t ^ k / (k : ℝ))) =
      ((2 * (u - v : ℕ) ^ k : ℤ) : ℝ) / ((k * (u + v) ^ k : ℕ) : ℝ)
    unfold t
    push_cast [Nat.cast_sub hlo]
    rw [div_pow]
    field_simp [pow_ne_zero _ hh.ne', (show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne')]
  have hSeries := sumBounds_has (logTerm u v)
    (fun i => 2 * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))) 26 (fun i _ => hTerm i)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hSeries
  rw [← mul_sum] at hSeries
  have hLow := Real.sum_range_le_log_div ht ht1 26
  have hHigh := Real.log_div_le_sum_range_add ht ht1 26
  rw [hRatio] at hLow hHigh
  have hSq : t ^ (2 : ℕ) ≤ (1 / 3 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ ht hT 2
  have hRest :
      2 * (t ^ (2 * 26 + 1 : ℕ) / (1 - t ^ (2 : ℕ))) ≤ 1 / (scale : ℝ) := by
    calc
      _ ≤ 2 * ((1 / 3 : ℝ) ^ (2 * 26 + 1 : ℕ) / (1 - (1 / 3 : ℝ) ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) (pow_le_pow_left₀ ht hT _)
            (by norm_num) (sub_le_sub_left hSq 1)) (by norm_num)
      _ ≤ _ := by norm_num [scale]
  apply widen_has hSeries
  rw [Int.cast_one]
  apply abs_le.mpr
  constructor
  · have hPos : 0 ≤ (1 : ℝ) / (scale : ℝ) := (one_div_pos.mpr scale_real_pos).le
    linarith only [hPos, hLow]
  · linarith only [hHigh, hRest]

def natLog (n : ℕ) : Bounds :=
  let k := Nat.log 2 n
  plus (times (exactInt k) (logRatio 2 1)) (logRatio n (2 ^ k))

theorem natLog_has {n : ℕ} (hn : 0 < n) : (natLog n).Has (Real.log (n : ℝ)) := by
  let k := Nat.log 2 n
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hhi : n ≤ 2 * 2 ^ k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    simpa only [k, pow_succ', Nat.succ_eq_add_one] using h.le
  have hp := logRatio_has n (2 ^ k) (by positivity) hlo hhi
  have hTwo := logRatio_has 2 1 (by decide) (by decide) (by decide)
  norm_num at hTwo
  have hs := plus_has (times_has (exactInt_has (k : ℤ)) hTwo) hp
  have hEq : (k : ℝ) * Real.log 2 + Real.log ((n : ℝ) / ((2 ^ k : ℕ) : ℝ)) =
      Real.log (n : ℝ) := by
    push_cast
    rw [Real.log_div (by exact_mod_cast hn.ne') (by positivity), Real.log_pow]
    ring
  rw [Int.cast_natCast, hEq] at hs
  exact hs

def intervalPow (a : Rectangle) : ℕ → ℕ → Rectangle
  | 0, _ => rOne
  | fuel + 1, k =>
    let half := intervalPow a fuel (k / 2)
    let sq := rTimes half half
    if Nat.mod k 2 = 0 then sq else rTimes sq a

theorem intervalPow_has {a : Rectangle} {x : ℂ} (ha : a.Has x) (fuel k : ℕ)
    (hk : k < 2 ^ fuel) : (intervalPow a fuel k).Has (x ^ k) := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hk
    simpa [intervalPow, hk0] using rOne_has
  | succ fuel ih =>
    have hHalf : k / 2 < 2 ^ fuel := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa only [pow_succ] using hk
    have h := ih (k / 2) hHalf
    have hsq := rTimes_has h h
    rw [← pow_add] at hsq
    have hD := Nat.mod_add_div k 2
    have hr := Nat.mod_lt k (by decide : 0 < 2)
    change Nat.mod k 2 + 2 * (k / 2) = k at hD
    change Nat.mod k 2 < 2 at hr
    unfold intervalPow
    split_ifs with hK
    · rw [hK, zero_add, two_mul] at hD
      rw [hD] at hsq
      exact hsq
    · have ht := rTimes_has hsq ha
      have h1 : Nat.mod k 2 = 1 := by omega
      rw [h1, two_mul, add_comm 1] at hD
      rw [← pow_succ, hD] at ht
      exact ht

def imagTaylorStep (a : Bounds) (term : Rectangle) (k : ℕ) : Rectangle :=
  ⟨divideInt (neg (times term.im a)) (k + 1 : ℕ),
    divideInt (times term.re a) (k + 1 : ℕ)⟩

theorem imagTaylorStep_has {a : Bounds} {term : Rectangle} {x : ℝ} {z : ℂ}
    (ha : a.Has x) (hz : term.Has z) (k : ℕ) :
    (imagTaylorStep a term k).Has (z * (Complex.I * (x : ℂ)) / ((k + 1 : ℕ) : ℂ)) := by
  have hk : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
  rw [← Complex.ofReal_natCast]
  constructor
  · simpa only [imagTaylorStep, Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, zero_sub, one_mul, zero_add, Int.cast_natCast] using
      divideInt_has (neg_has (times_has hz.2 ha)) hk
  · simpa only [imagTaylorStep, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, zero_sub, one_mul, zero_add, add_zero, Int.cast_natCast] using
      divideInt_has (times_has hz.1 ha) hk

def imagTaylor (a : Bounds) : ℕ → Rectangle × Rectangle
  | 0 => (rOne, rZero)
  | k + 1 =>
    let partialSum := imagTaylor a k
    (imagTaylorStep a partialSum.1 k, rPlus partialSum.2 partialSum.1)

theorem imagTaylor_has {a : Bounds} {x : ℝ} (ha : a.Has x) (k : ℕ) :
    (imagTaylor a k).1.Has ((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) ∧
      (imagTaylor a k).2.Has (∑ j ∈ range k, (Complex.I * (x : ℂ)) ^ j / (j.factorial : ℂ)) := by
  induction k with
  | zero =>
    simpa only [imagTaylor, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      sum_range_zero] using And.intro rOne_has rZero_has
  | succ k hk =>
    constructor
    · have h := imagTaylorStep_has ha hk.1 k
      rw [div_mul_eq_mul_div, div_div, ← pow_succ] at h
      change (imagTaylorStep a (imagTaylor a k).1 k).Has _
      simpa only [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k.factorial : ℕ) : ℂ)] using h
    · rw [sum_range_succ]
      exact rPlus_has hk.2 hk.1

def smallImagExp (a : Bounds) : Rectangle := rWiden (imagTaylor a 14).2 1

theorem smallImagExp_has {a : Bounds} {x : ℝ} (ha : a.Has x) (hx : |x| ≤ 3 / 256) :
    (smallImagExp a).Has (Complex.exp (Complex.I * (x : ℂ))) := by
  let w : ℂ := Complex.I * (x : ℂ)
  have hw : ‖w‖ ≤ 3 / 256 := by
    simpa only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using hx
  have hSum := (imagTaylor_has ha 14).2
  apply rWiden_has hSum
  have hE := Complex.norm_exp_sub_sum_le_norm_mul_exp w 14
  refine hE.trans ?_
  calc
    _ ≤ (3 / 256 : ℝ) ^ (14 : ℕ) * 2 := by
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 14) ?_ (Real.exp_pos _).le (by positivity)
      exact (Real.exp_le_exp.mpr (hw.trans (by norm_num : (3 : ℝ) / 256 ≤ 1 / 2))).trans
        ((Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans_eq (by norm_num))
    _ ≤ _ := by norm_num [scale]

def expImag (a : Bounds) : Rectangle := intervalPow (smallImagExp (divideInt a 8192)) 14 8192

theorem expImag_has {a : Bounds} {x : ℝ} (ha : a.Has x) (hx : |x| ≤ 96) :
    (expImag a).Has (Complex.exp (Complex.I * (x : ℂ))) := by
  have hA := divideInt_has ha (show (0 : ℤ) < 8192 by decide)
  have hx' : |x / (8192 : ℤ)| ≤ 96 / 8192 := by
    norm_cast
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8192)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  have hE := smallImagExp_has hA (by norm_num at hx' ⊢; exact hx')
  have hi := intervalPow_has hE 14 8192 (by decide)
  unfold expImag
  convert hi using 1
  rw [← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  push_cast
  ring

end Rounded

end

section

open Complex Finset Set Filter
open Accelerated
open scoped Topology

namespace EtaApproximation

noncomputable def etaApprox (s : ℂ) : ℂ :=
  (∑ j ∈ range 71, (-1 : ℂ) ^ j * natPower s (j + 1)) -
    ∑ k ∈ range 32, (diff^[k]) (natPower s) 72 / (2 : ℂ) ^ (k + 1)

noncomputable def etaContinuation (s : ℂ) : ℂ :=
  etaApprox s - alternatingTail ((diff^[32]) (natPower s)) 72 / (2 : ℂ) ^ 32

theorem differentiable_powerDiff (k : ℕ) {u : ℝ} (hu : 0 < u) :
    Differentiable ℂ (fun s => powerDiff s k u) := by
  induction k generalizing u with
  | zero =>
    change Differentiable ℂ (fun s : ℂ => (u : ℂ) ^ (-s))
    exact differentiable_id.neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  | succ k ih =>
    exact (ih hu).sub (ih (by positivity : 0 < u + 1))

theorem differentiable_natPower {n : ℕ} (hn : 0 < n) :
    Differentiable ℂ (fun s => natPower s n) := by
  simpa only [powerDiff, natPower, Complex.ofReal_natCast] using
    differentiable_powerDiff 0 (u := (n : ℝ)) (by exact_mod_cast hn)

theorem differentiable_etaApprox : Differentiable ℂ etaApprox := by
  have hA (J : Finset ℕ) : Differentiable ℂ
      (fun s => ∑ j ∈ J, (-1 : ℂ) ^ j * natPower s (j + 1)) :=
    Differentiable.fun_sum fun j _ =>
      (differentiable_natPower (by omega : 0 < j + 1)).const_mul ((-1 : ℂ) ^ j)
  have hB (J : Finset ℕ) : Differentiable ℂ
      (fun s => ∑ k ∈ J, (diff^[k]) (natPower s) 72 / (2 : ℂ) ^ (k + 1)) := by
    apply Differentiable.fun_sum
    intro k _
    simp only [powerDiff_nat]
    exact (differentiable_powerDiff k (u := 72) (by norm_num)).div_const ((2 : ℂ) ^ (k + 1))
  exact (hA (range 71)).sub (hB (range 32))

theorem differentiable_etaDenominator : Differentiable ℂ etaDenominator := by
  exact (differentiable_const (1 : ℂ)).sub
    ((differentiable_const (2 : ℂ)).mul (differentiable_natPower (by decide : 0 < 2)))

theorem summable_power_majorant :
    Summable (fun j : ℕ => ((72 + j : ℕ) : ℝ) ^ (-32 : ℝ)) := by
  have h : Summable (fun j : ℕ => (j : ℝ) ^ (-32 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa only [Nat.add_comm 72] using (summable_nat_add_iff 72).mpr h

theorem diff_norm_majorant (s : ℂ) (hs : 0 < s.re) (C : ℝ) (hC : 0 ≤ C)
    (hFactors : ∀ k : ℕ, k < 32 → ‖s + k‖ ≤ C) (j : ℕ) :
    ‖(-1 : ℂ) ^ j * (diff^[32]) (natPower s) (72 + j)‖ ≤
      C ^ 32 * ((72 + j : ℕ) : ℝ) ^ (-32 : ℝ) := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, powerDiff_nat]
  refine (norm_powerDiff_le s hs 32 C hC hFactors (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega)
  norm_num
  linarith

theorem differentiableAt_tail (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => alternatingTail ((diff^[32]) (natPower z)) 72) s := by
  let U : Set ℂ := {z | 0 < z.re} ∩ Metric.ball s 1
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U := ⟨hs, Metric.mem_ball_self (by norm_num)⟩
  have hD (j : ℕ) :
      DifferentiableOn ℂ (fun z => (-1 : ℂ) ^ j *
        (diff^[32]) (natPower z) (72 + j)) U := by
    simp only [powerDiff_nat]
    exact ((differentiable_powerDiff 32 (u := ((72 + j : ℕ) : ℝ))
      (by positivity)).const_mul ((-1 : ℂ) ^ j)).differentiableOn
  have hbound (j : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖(-1 : ℂ) ^ j * (diff^[32]) (natPower z) (72 + j)‖ ≤
        (‖s‖ + 33) ^ 32 * ((72 + j : ℕ) : ℝ) ^ (-32 : ℝ) := by
    refine diff_norm_majorant z hz.1 (‖s‖ + 33) (by positivity) ?_ j
    intro k hk
    have hkR : (k : ℝ) < 32 := by exact_mod_cast hk
    have hzN : ‖z‖ < ‖s‖ + 1 := norm_lt_of_mem_ball hz.2
    calc
      ‖z + k‖ ≤ ‖z‖ + ‖(k : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖s‖ + 33 := by simpa only [Complex.norm_natCast] using (by linarith : ‖z‖ + (k : ℝ) ≤ ‖s‖ + 33)
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (summable_power_majorant.mul_left ((‖s‖ + 33) ^ 32)) hD hU hbound).differentiableAt
      (hU.mem_nhds hsU)

theorem analyticOnNhd_etaContinuation :
    AnalyticOnNhd ℂ etaContinuation zetaAbelContinuationDomain := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_zetaAbelContinuationDomain
  intro s hs
  exact ((differentiable_etaApprox s).sub
    ((differentiableAt_tail s (zetaAbelContinuationDomain_re_pos hs)).div_const
      ((2 : ℂ) ^ 32))).differentiableWithinAt

theorem etaApprox_error_eq_of_one_lt (s : ℂ) (hs : 1 < s.re) :
    etaDenominator s * riemannZeta s - etaApprox s =
      -alternatingTail ((diff^[32]) (natPower s)) 72 / (2 : ℂ) ^ 32 := by
  rw [← eta_eq s hs]
  let f : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * natPower s (n + 1)
  have hf : Summable f :=
    ((summable_nat_add_iff 1).mpr (summable_natPower s hs)).alternating
  have hA : alternatingTail (natPower s) 1 = ∑' j : ℕ, f j := by
    unfold alternatingTail f
    simp only [Nat.add_comm 1]
  have hB : (∑' j : ℕ, f (j + 71)) = -alternatingTail (natPower s) 72 := by
    rw [alternatingTail, ← tsum_neg]
    apply tsum_congr
    intro j
    unfold f
    rw [pow_add, show (-1 : ℂ) ^ (71 : ℕ) = -1 by norm_num,
      show j + 71 + 1 = 72 + j by omega]
    ring
  rw [hA, ← hf.sum_add_tsum_nat_add 71, hB,
    alternatingTail_accel _ (summable_natPower s hs) 72 32, etaApprox]
  dsimp [f]
  ring

theorem etaContinuation_eq (s : ℂ) (hs : s ∈ zetaAbelContinuationDomain) :
    etaDenominator s * riemannZeta s = etaContinuation s := by
  have hZ : AnalyticOnNhd ℂ (fun z => etaDenominator z * riemannZeta z)
      zetaAbelContinuationDomain := by
    intro z hz
    exact (differentiable_etaDenominator.analyticAt z).mul (analyticOn_riemannZeta z hz.1)
  have hEq : (fun z => etaDenominator z * riemannZeta z) =ᶠ[𝓝 (2 : ℂ)] etaContinuation := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have h := etaApprox_error_eq_of_one_lt z hz
    unfold etaContinuation
    linear_combination h
  exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hZ analyticOnNhd_etaContinuation
    isPreconnected_zetaAbelContinuationDomain two_mem_zetaAbelContinuationDomain hEq) hs

theorem etaApprox_error_eq (s : ℂ) (hs : s ∈ zetaAbelContinuationDomain) :
    etaDenominator s * riemannZeta s - etaApprox s =
      -alternatingTail ((diff^[32]) (natPower s)) 72 / (2 : ℂ) ^ 32 := by
  rw [etaContinuation_eq s hs, etaContinuation]
  ring

theorem decreasing_power_tail :
    (∑' j : ℕ, ((72 + j : ℕ) : ℝ) ^ (-32 : ℝ)) ≤ (72 : ℝ) ^ (-31 : ℝ) := by
  let f : ℝ → ℝ := fun x => x ^ (-32 : ℝ)
  have hm : AntitoneOn f (Ici (72 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (show 0 < a from lt_of_lt_of_le (by norm_num) ha)
      hab (by norm_num)
  have hi : MeasureTheory.IntegrableOn f (Ioi (72 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hn (x : ℝ) (hx : x ∈ Ioi (72 : ℝ)) : 0 ≤ f x :=
    Real.rpow_nonneg (by have : (72 : ℝ) < x := hx; linarith) _
  have hRest := hm.tsum_comp_add_le_integral 72 hi hn
  have hS : Summable (fun j : ℕ => f ((72 + j : ℕ) : ℝ)) := summable_power_majorant
  have hSplit := hS.tsum_eq_zero_add
  change (∑' j : ℕ, f ((72 + j : ℕ) : ℝ)) ≤ _
  rw [hSplit]
  rw [show (fun j : ℕ => f ((72 + (j + 1) : ℕ) : ℝ)) =
      fun j : ℕ => f ((j + 72 + 1 : ℕ) : ℝ) by
    ext j; rw [← Nat.add_assoc, Nat.add_comm 72 j]]
  have he : (∫ x in Ioi (72 : ℝ), f x) = (72 : ℝ) ^ (-31 : ℝ) / 31 := by
    unfold f
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-32 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 72)]
    norm_num1
  change (∑' j : ℕ, f ((j + 72 + 1 : ℕ) : ℝ)) ≤ ∫ x in Ioi (72 : ℝ), f x at hRest
  rw [he] at hRest
  simp only [Nat.add_zero, Nat.cast_ofNat]
  refine add_le_add_right hRest _ |>.trans ?_
  unfold f
  rw [show (-32 : ℝ) = -31 - 1 by norm_num,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 72), Real.rpow_one]
  linarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 72) (-31 : ℝ)]

theorem remainder_bound (s : ℂ) (hs : 0 < s.re)
    (hFactors : ∀ k : ℕ, k < 32 → ‖s + k‖ ≤ (48 : ℝ)) :
    ‖alternatingTail ((diff^[32]) (natPower s)) 72 / (2 : ℂ) ^ 32‖ ≤
      (1 / 1000000000000 : ℝ) := by
  have hnorm := diff_norm_majorant s hs 48 (by norm_num) hFactors
  have hm := summable_power_majorant.mul_left ((48 : ℝ) ^ 32)
  have hn := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have hb : ‖alternatingTail ((diff^[32]) (natPower s)) 72‖ ≤
      (48 : ℝ) ^ 32 * (72 : ℝ) ^ (-31 : ℝ) := by
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    refine (hn.tsum_le_tsum hnorm hm).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left decreasing_power_tail (by positivity)
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
  rw [show (-31 : ℝ) = -(31 : ℕ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 72), Real.rpow_natCast]
  norm_num

theorem critical_factors (s : ℂ) (hs : s.re = 1 / 2) (ht : |s.im| ≤ 15) :
    ∀ k : ℕ, k < 32 → ‖s + k‖ ≤ (48 : ℝ) := by
  intro k hk
  have hkR : (k : ℝ) < 32 := by exact_mod_cast hk
  have hsN : ‖s‖ ≤ (1 / 2 : ℝ) + 15 := by
    calc
      ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ (1 / 2 : ℝ) + 15 := by rw [hs]; norm_num; linarith
  calc
    ‖s + k‖ ≤ ‖s‖ + ‖(k : ℂ)‖ := norm_add_le _ _
    _ ≤ 48 := by simp only [Complex.norm_natCast]; linarith

theorem etaApprox_error (s : ℂ) (hs : s.re = 1 / 2) (ht : |s.im| ≤ 15) :
    ‖etaDenominator s * riemannZeta s - etaApprox s‖ ≤ (1 / 1000000000000 : ℝ) := by
  have hD : s ∈ zetaAbelContinuationDomain := by
    refine ⟨?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      simp only [Complex.one_re, hs] at this
      norm_num at this
    · change (1 / 10 : ℝ) < s.re
      rw [hs]
      norm_num
  rw [etaApprox_error_eq s hD, neg_div, norm_neg]
  exact remainder_bound s (by rw [hs]; norm_num) (critical_factors s hs ht)

end EtaApproximation

end

section

open Complex Metric Set Filter
open scoped Topology

namespace ZeroBall

noncomputable def eta (s : ℂ) : ℂ :=
  (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s

noncomputable def center (t : ℝ) : ℂ := 1 / 2 + t * I

lemma closedBall_small_subset {c : ℂ} :
    closedBall c (1e-8 : ℝ) ⊆ closedBall c (1 / 4 : ℝ) :=
  closedBall_subset_closedBall (by norm_num)

lemma linear_error {f : ℂ → ℂ} {c z : ℂ}
    (ha : AnalyticOnNhd ℂ f (closedBall c (1 / 4 : ℝ)))
    (hb : ∀ w ∈ closedBall c (1 / 4 : ℝ), ‖f w‖ ≤ 30000)
    (hz : z ∈ closedBall c (1e-8 : ℝ)) :
    ‖f z - f c - (z - c) * deriv f c‖ ≤ (15e-11 : ℝ) := by
  have hsub {w : ℂ} (hw : w ∈ closedBall c (1e-8 : ℝ)) :
      closedBall w (1 / 5 : ℝ) ⊆ closedBall c (1 / 4 : ℝ) := by
    intro v hv
    have hdist := dist_triangle v w c
    rw [mem_closedBall] at hw hv ⊢
    linarith
  have hsecond (w : ℂ) (hw : w ∈ closedBall c (1e-8 : ℝ)) :
      ‖deriv (deriv f) w‖ ≤ (1500000 : ℝ) := by
    have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (f := f) 2 (by norm_num : (0 : ℝ) < 1 / 5)
      (ha.differentiableOn.diffContOnCl_ball (hsub hw))
      (fun v hv => hb v (hsub hw (sphere_subset_closedBall hv)))
    norm_num [iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial] at hh
    exact hh
  have hderiv (w : ℂ) (hw : w ∈ closedBall c (1e-8 : ℝ)) :
      ‖deriv f w - deriv f c‖ ≤ (1500000 : ℝ) * 1e-8 := by
    have hh := (convex_closedBall c (1e-8 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (ha.deriv v (closedBall_small_subset hv)).differentiableAt)
      hsecond (mem_closedBall_self (by norm_num)) hw
    exact hh.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw) (by norm_num))
  let g : ℂ → ℂ := fun w => f w - f c - (w - c) * deriv f c
  have hg (w : ℂ) (hw : w ∈ closedBall c (1e-8 : ℝ)) :
      HasDerivAt g (deriv f w - deriv f c) w := by
    have hf : HasDerivAt f (deriv f w) w :=
      (ha w (closedBall_small_subset hw)).differentiableAt.hasDerivAt
    have hl : HasDerivAt (fun y : ℂ => (y - c) * deriv f c) (deriv f c) w := by
      convert! (((hasDerivAt_id w).sub_const c).smul_const (deriv f c)) using 1
      all_goals simp [smul_eq_mul]
    exact (hf.sub_const (f c)).sub hl
  have hh := (convex_closedBall c (1e-8 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hg w hw).hasDerivWithinAt) hderiv
    (mem_closedBall_self (by norm_num)) hz
  have hdist := mem_closedBall_iff_norm.mp hz
  dsimp [g] at hh
  simp only [sub_self, zero_mul, sub_zero] at hh
  nlinarith

lemma zero_of_two_samples {f : ℂ → ℂ} {c : ℂ}
    (ha : AnalyticOnNhd ℂ f (closedBall c (1 / 4 : ℝ)))
    (hb : ∀ w ∈ closedBall c (1 / 4 : ℝ), ‖f w‖ ≤ 30000)
    (hsmall : ‖f c‖ ≤ (1e-11 : ℝ))
    (hlarge : (1e-9 : ℝ) ≤ ‖f (c + (1e-8 : ℂ) * I)‖) :
    ∃ z ∈ closedBall c (1e-8 : ℝ), f z = 0 := by
  have hs : c + (1e-8 : ℂ) * I ∈ closedBall c (1e-8 : ℝ) := by
    rw [mem_closedBall_iff_norm]
    norm_num
  have herr := linear_error ha hb hs
  have hnorm : ‖(c + (1e-8 : ℂ) * I - c) * deriv f c‖ =
      (1e-8 : ℝ) * ‖deriv f c‖ := by
    rw [norm_mul]
    norm_num
  have htri := norm_add_le (f c) ((c + (1e-8 : ℂ) * I - c) * deriv f c)
  have hlinear : (84e-11 : ℝ) ≤ (1e-8 : ℝ) * ‖deriv f c‖ := by
    have hh := norm_le_norm_add_norm_sub
      (f c + (c + (1e-8 : ℂ) * I - c) * deriv f c) (f (c + (1e-8 : ℂ) * I))
    have he : f (c + (1e-8 : ℂ) * I) -
        (f c + (c + (1e-8 : ℂ) * I - c) * deriv f c) =
        f (c + (1e-8 : ℂ) * I) - f c -
          (c + (1e-8 : ℂ) * I - c) * deriv f c := by ring
    rw [norm_sub_rev (f c + (c + (1e-8 : ℂ) * I - c) * deriv f c), he] at hh
    linarith
  have hfreq : ∃ᶠ z in 𝓝 c, f z ≠ f c := by
    by_contra h
    have he : f =ᶠ[𝓝 c] fun _ => f c := by
      filter_upwards [not_frequently.mp h] with z hz
      exact not_not.mp hz
    have hd := he.deriv_eq
    simp only [deriv_const] at hd
    rw [hd, norm_zero, mul_zero] at hlinear
    norm_num at hlinear
  have hboundary (z : ℂ) (hz : z ∈ sphere c (1e-8 : ℝ)) :
      (6e-10 : ℝ) ≤ ‖f z - f c‖ := by
    have he := linear_error ha hb (sphere_subset_closedBall hz)
    have hn : ‖(z - c) * deriv f c‖ = (1e-8 : ℝ) * ‖deriv f c‖ := by
      rw [norm_mul, mem_sphere_iff_norm.mp hz]
    have hh := norm_le_norm_add_norm_sub (f z - f c) ((z - c) * deriv f c)
    rw [hn] at hh
    linarith
  have hi := (ha.differentiableOn.diffContOnCl_ball closedBall_small_subset).ball_subset_image_closedBall
    (by norm_num : (0 : ℝ) < 1e-8) hboundary hfreq
  have hzero : (0 : ℂ) ∈ ball (f c) ((6e-10 : ℝ) / 2) := by
    rw [mem_ball_iff_norm]
    simpa only [zero_sub, norm_neg] using (show ‖f c‖ < (6e-10 : ℝ) / 2 by linarith)
  exact hi hzero

lemma center_re (t : ℝ) : (center t).re = 1 / 2 := by simp [center]
lemma center_im (t : ℝ) : (center t).im = t := by simp [center]

lemma rectangle {t : ℝ} {s : ℂ} (ht0 : 10 ≤ t) (ht1 : t ≤ 1600)
    (hs : s ∈ closedBall (center t) (1 / 4 : ℝ)) :
    1 / 4 ≤ s.re ∧ s.re ≤ 3 / 4 ∧ 9 ≤ s.im ∧ s.im ≤ 1601 := by
  have hn := mem_closedBall_iff_norm.mp hs
  have hr := (abs_re_le_norm (s - center t)).trans hn
  have hi := (abs_im_le_norm (s - center t)).trans hn
  rw [sub_re, center_re] at hr
  rw [sub_im, center_im] at hi
  rcases abs_le.mp hr with ⟨hr0, hr1⟩
  rcases abs_le.mp hi with ⟨hi0, hi1⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

lemma denominator_differentiable :
    Differentiable ℂ (fun s : ℂ => 1 - 2 * (2 : ℂ) ^ (-s)) := by
  exact (differentiable_const (1 : ℂ)).sub
    ((differentiable_const (2 : ℂ)).mul
      (differentiable_id.neg.const_cpow (Or.inl (by norm_num))))

lemma eta_analytic {t : ℝ} (ht0 : 10 ≤ t) (ht1 : t ≤ 1600) :
    AnalyticOnNhd ℂ eta (closedBall (center t) (1 / 4 : ℝ)) := by
  intro s hs
  have hr := rectangle ht0 ht1 hs
  have hs1 : s ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    linarith [hr.2.2.1]
  exact (denominator_differentiable.analyticAt s).mul (analyticOn_riemannZeta s hs1)

lemma eta_bound {t : ℝ} (ht0 : 10 ≤ t) (ht1 : t ≤ 1600) :
    ∀ s ∈ closedBall (center t) (1 / 4 : ℝ), ‖eta s‖ ≤ 30000 := by
  intro s hs
  have hr := rectangle ht0 ht1 hs
  have hs1 : s ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    linarith [hr.2.2.1]
  have hnorm : ‖s‖ ≤ (1602 : ℝ) := by
    have hh := norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith [hr.2.2.1])] at hh
    linarith [hr.2.1, hr.2.2.2]
  have hinv : ‖1 / (s - 1)‖ ≤ (1 : ℝ) := by
    have hh := abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at hh
    rw [abs_of_nonneg (by linarith [hr.2.2.1])] at hh
    have hh1 : 1 ≤ ‖s - 1‖ := by linarith [hr.2.2.1]
    simpa only [norm_div, norm_one, div_one] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hh1)
  have hz := norm_riemannZeta_le s (mem_zetaAbelContinuationDomain_of_re hs1
    (by change (1 / 10 : ℝ) < s.re; linarith [hr.1]))
  have hdiv : ‖s‖ / s.re ≤ (6408 : ℝ) := by
    apply (div_le_iff₀ (by linarith [hr.1])).2
    nlinarith [hr.1]
  have hzeta : ‖riemannZeta s‖ ≤ (10000 : ℝ) := by linarith
  have hp : ‖(2 : ℂ) ^ (-s)‖ ≤ (1 : ℝ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [hr.1])
  have hden : ‖1 - 2 * (2 : ℂ) ^ (-s)‖ ≤ (3 : ℝ) := by
    have hh := norm_sub_le (1 : ℂ) (2 * (2 : ℂ) ^ (-s))
    norm_num only [norm_one, norm_mul, Complex.norm_ofNat] at hh
    linarith
  rw [eta, norm_mul]
  exact (mul_le_mul hden hzeta (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

lemma denominator_ne_zero {s : ℂ} (hs : s.re < 1) :
    1 - 2 * (2 : ℂ) ^ (-s) ≠ 0 := by
  intro he
  have heq : 2 * (2 : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp he).symm
  have hn := congrArg norm heq
  simp only [norm_mul, Complex.norm_ofNat, norm_one] at hn
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), neg_re] at hn
  have hp : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hp
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hn
  rw [div_eq_mul_inv] at hp
  linarith

end ZeroBall

end

section

open Finset Complex
open Accelerated
open Rounded

namespace Samples

def coefficientDen : ℤ := 2 ^ 32

def coefficientNum (j : ℕ) : ℤ :=
  if j < 71 then (-1 : ℤ) ^ j * coefficientDen
  else (-1 : ℤ) ^ (j - 71 + 1) *
    ∑ k ∈ range 32, (k.choose (j - 71) : ℤ) * 2 ^ (31 - k)

noncomputable def coefficient (j : ℕ) : ℂ :=
  (coefficientNum j : ℂ) / (coefficientDen : ℂ)

noncomputable def explicitApprox (s : ℂ) : ℂ :=
  (∑ j ∈ range 71, (-1 : ℂ) ^ j * natPower s (j + 1)) -
    ∑ k ∈ range 32, (diff^[k]) (natPower s) 72 / (2 : ℂ) ^ (k + 1)

theorem tail_weighted_swap (f : ℕ → ℂ) :
    (∑ k ∈ range 32, (diff^[k]) f 72 / (2 : ℂ) ^ (k + 1)) =
      ∑ j ∈ range 32, (-1 : ℂ) ^ j *
        (∑ k ∈ range 32, (k.choose j : ℂ) * 2 ^ (31 - k)) /
          (2 : ℂ) ^ (32 : ℕ) * f (72 + j) := by
  classical
  have hExpand (k : ℕ) (hk : k < 32) :
      (diff^[k]) f 72 / (2 : ℂ) ^ (k + 1) =
        ∑ j ∈ range 32, (-1 : ℂ) ^ j * (k.choose j : ℂ) *
          f (72 + j) / (2 : ℂ) ^ (k + 1) := by
    rw [diff_iter_eq_sum, sum_div]
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hlt : k < j := by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp [Nat.choose_eq_zero_of_lt hlt]
  calc
    _ = ∑ k ∈ range 32, ∑ j ∈ range 32,
        (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (72 + j) /
          (2 : ℂ) ^ (k + 1) := by
      exact sum_congr rfl fun k hk => hExpand k (mem_range.mp hk)
    _ = ∑ j ∈ range 32, ∑ k ∈ range 32,
        (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (72 + j) /
          (2 : ℂ) ^ (k + 1) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, sum_div, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [show (32 : ℕ) = k + 1 + (31 - k) by omega, pow_add]
      have h0 : (2 : ℂ) ^ (31 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h0]
      ring

set_option maxRecDepth 5000 in
theorem explicitApprox_eq_sum (s : ℂ) :
    explicitApprox s = ∑ j ∈ range 103, coefficient j * natPower s (j + 1) := by
  unfold explicitApprox
  rw [tail_weighted_swap, show (103 : ℕ) = 71 + 32 by decide, sum_range_add]
  have hHead :
      (∑ j ∈ range 71, coefficient j * natPower s (j + 1)) =
        ∑ j ∈ range 71, (-1 : ℂ) ^ j * natPower s (j + 1) := by
    refine sum_congr rfl fun j hj => ?_
    unfold coefficient coefficientNum
    rw [ite_eq_left (mem_range.mp hj)]
    push_cast
    rw [mul_div_cancel_right₀]
    norm_num [coefficientDen]
  rw [hHead, sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg (fun t : ℂ =>
    (∑ j ∈ range 71, (-1 : ℂ) ^ j * natPower s (j + 1)) + t)
  refine sum_congr rfl fun j _ => ?_
  unfold coefficient coefficientNum coefficientDen
  rw [ite_eq_right (by omega), show 71 + j - 71 = j by omega,
    show 71 + j + 1 = 72 + j by omega, pow_succ]
  push_cast
  ring

structure SampleBasis where
  logarithm : Bounds
  weighted : Bounds
  deriving Inhabited, DecidableEq

def sampleBasis (j : ℕ) : SampleBasis :=
  ⟨natLog (j + 1), times (rat (coefficientNum j) coefficientDen)
    (inverse (sqrtNat (j + 1)))⟩

noncomputable def realCoefficient (j : ℕ) : ℝ :=
  (coefficientNum j : ℝ) / (coefficientDen : ℝ)

def SampleBasis.Sound (b : SampleBasis) (j : ℕ) : Prop :=
  b.logarithm.Has (Real.log (j + 1 : ℕ)) ∧
    b.weighted.Has (realCoefficient j * (Real.sqrt (j + 1 : ℕ))⁻¹)

theorem inverseSqrt_has {n : ℕ} (hn : 0 < n) :
    (inverse (sqrtNat n)).Has (Real.sqrt (n : ℝ))⁻¹ := by
  apply inverse_has (sqrtNat_has n)
  have hScale : 0 < scale.toNat := by decide +kernel
  have hs : 0 < Nat.sqrt (n * scale.toNat ^ (2 : ℕ)) :=
    Nat.sqrt_pos.mpr (Nat.mul_pos hn (pow_pos hScale _))
  change (0 : ℤ) < ((Nat.sqrt (n * scale.toNat ^ 2) : ℕ) : ℤ)
  exact_mod_cast hs

theorem sampleBasis_sound (j : ℕ) : (sampleBasis j).Sound j := by
  exact ⟨natLog_has (by omega),
    times_has (rat_has (coefficientNum j) coefficientDen (by decide +kernel))
      (inverseSqrt_has (by omega))⟩

noncomputable def samplePoint (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I

theorem natPower_sample {n : ℕ} (hn : 0 < n) (t : ℝ) :
    natPower (samplePoint t) n =
      Complex.exp (I * ((-t * Real.log n : ℝ) : ℂ)) *
        ((Real.sqrt (n : ℝ))⁻¹ : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnR.le).symm
  have hmag : Real.exp (-(Real.log (n : ℝ) / 2)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnR]
    congr 2
    ring
  rw [← hmag, Complex.ofReal_exp, ← Complex.exp_add]
  unfold natPower samplePoint
  rw [Complex.cpow_def_of_ne_zero hnC, hlog]
  congr 1
  push_cast
  ring

private def termBounds (height : ℤ) (j : ℕ) : Rectangle :=
  let basis := sampleBasis j
  let phase := times (rat (-height) 10000000000000000) basis.logarithm
  rScale (expImag phase) basis.weighted

private theorem termBounds_has (height : ℤ) (hh : |(height : ℝ) / 10000000000000000| ≤ 15)
    (j : ℕ) (hj : j < 103) :
    (termBounds height j).Has
      (coefficient j * natPower (samplePoint ((height : ℝ) / 10000000000000000)) (j + 1)) := by
  have h := sampleBasis_sound j
  have hl₀ := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j + 1 by omega) :
    (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))
  have hl₁ : Real.log ((j + 1 : ℕ) : ℝ) ≤ 5 := by
    have hle : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by
      norm_num
      exact_mod_cast (show j + 1 ≤ 128 by omega)
    have hlog := Real.log_le_log (by positivity : 0 < ((j + 1 : ℕ) : ℝ)) hle
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    linarith only [hlog, Real.log_two_lt_d9]
  have hp := times_has (rat_has (-height) 10000000000000000 (by decide)) h.1
  have habs : |(((-height : ℤ) : ℝ) / 10000000000000000) *
      Real.log ((j + 1 : ℕ) : ℝ)| ≤ 96 := by
    rw [Int.cast_neg, neg_div, abs_mul, abs_neg, abs_of_nonneg hl₀]
    exact (mul_le_mul hh hl₁ hl₀ (by norm_num)).trans (by norm_num)
  have hbox := rScale_has (expImag_has hp habs) h.2
  unfold termBounds
  convert hbox using 1
  rw [natPower_sample (by omega : 0 < j + 1)]
  unfold coefficient realCoefficient
  push_cast
  ring

private def sampleBounds (height : ℤ) : Rectangle :=
  sumRects (termBounds height) 103

private theorem sampleBounds_has (height : ℤ) (hh : |(height : ℝ) / 10000000000000000| ≤ 15) :
    (sampleBounds height).Has (explicitApprox (samplePoint ((height : ℝ) / 10000000000000000))) := by
  rw [explicitApprox_eq_sum]
  exact sumRects_has _ _ _ (termBounds_has height hh)

private def firstHeight : ℤ := 141347251417346937
private def secondHeight : ℤ := firstHeight + 100000000

private theorem firstHeight_bound : |(firstHeight : ℝ) / 10000000000000000| ≤ 15 := by
  norm_num [firstHeight]

private theorem secondHeight_bound : |(secondHeight : ℝ) / 10000000000000000| ≤ 15 := by
  norm_num [secondHeight, firstHeight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem first_sample_certificate :
    -1000000000000 ≤ (sampleBounds firstHeight).re.lo ∧
    (sampleBounds firstHeight).re.hi ≤ 1000000000000 ∧
    -1000000000000 ≤ (sampleBounds firstHeight).im.lo ∧
    (sampleBounds firstHeight).im.hi ≤ 1000000000000 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem second_sample_certificate :
    10000000000000000 ≤ (sampleBounds secondHeight).im.lo := by decide +kernel

private theorem eta_error (height : ℤ) (hh : |(height : ℝ) / 10000000000000000| ≤ 15) :
    let s := samplePoint ((height : ℝ) / 10000000000000000)
    ‖ZeroBall.eta s - explicitApprox s‖ ≤ (1 / 1000000000000 : ℝ) := by
  let s := samplePoint ((height : ℝ) / 10000000000000000)
  have him : |s.im| ≤ 15 := by simpa [s, samplePoint] using hh
  have hr : s.re = 1 / 2 := by simp [s, samplePoint]
  simpa [ZeroBall.eta, etaDenominator, natPower, explicitApprox, EtaApproximation.etaApprox]
    using EtaApproximation.etaApprox_error s hr him

theorem first_sample :
    ‖ZeroBall.eta (samplePoint ((firstHeight : ℝ) / 10000000000000000))‖ ≤ (1e-11 : ℝ) := by
  let s := samplePoint ((firstHeight : ℝ) / 10000000000000000)
  let a := explicitApprox s
  obtain ⟨hre, him⟩ := sampleBounds_has firstHeight firstHeight_bound
  obtain ⟨h₁, h₂, h₃, h₄⟩ := first_sample_certificate
  have h₁' : (-1000000000000 : ℝ) ≤ ((sampleBounds firstHeight).re.lo : ℝ) := by exact_mod_cast h₁
  have h₂' : ((sampleBounds firstHeight).re.hi : ℝ) ≤ 1000000000000 := by exact_mod_cast h₂
  have h₃' : (-1000000000000 : ℝ) ≤ ((sampleBounds firstHeight).im.lo : ℝ) := by exact_mod_cast h₃
  have h₄' : ((sampleBounds firstHeight).im.hi : ℝ) ≤ 1000000000000 := by exact_mod_cast h₄
  have hr : |a.re| ≤ 1e-12 := by
    rcases hre with ⟨hlo, hhi⟩
    change _ ≤ a.re * _ at hlo
    change a.re * _ ≤ _ at hhi
    norm_num [scale] at hlo hhi
    exact abs_le.mpr ⟨by linarith only [h₁', hlo], by linarith only [h₂', hhi]⟩
  have hi : |a.im| ≤ 1e-12 := by
    rcases him with ⟨hlo, hhi⟩
    change _ ≤ a.im * _ at hlo
    change a.im * _ ≤ _ at hhi
    norm_num [scale] at hlo hhi
    exact abs_le.mpr ⟨by linarith only [h₃', hlo], by linarith only [h₄', hhi]⟩
  have ha := Complex.norm_le_abs_re_add_abs_im a
  have he := eta_error firstHeight firstHeight_bound
  change ‖ZeroBall.eta s - a‖ ≤ _ at he
  have htriangle : ‖ZeroBall.eta s‖ ≤ ‖a‖ + ‖ZeroBall.eta s - a‖ := by
    simpa only [add_sub_cancel] using norm_add_le a (ZeroBall.eta s - a)
  change ‖ZeroBall.eta s‖ ≤ _
  linarith only [ha, hr, hi, he, htriangle]

theorem second_sample :
    (1e-9 : ℝ) ≤ ‖ZeroBall.eta (samplePoint ((secondHeight : ℝ) / 10000000000000000))‖ := by
  let s := samplePoint ((secondHeight : ℝ) / 10000000000000000)
  let a := explicitApprox s
  have hl := (sampleBounds_has secondHeight secondHeight_bound).2.1
  have hc : (10000000000000000 : ℝ) ≤ ((sampleBounds secondHeight).im.lo : ℝ) := by
    exact_mod_cast second_sample_certificate
  change _ ≤ a.im * _ at hl
  norm_num [scale] at hl
  have hi : (1e-8 : ℝ) ≤ a.im := by linarith only [hl, hc]
  have ha := (le_abs_self a.im).trans (Complex.abs_im_le_norm a)
  have he := eta_error secondHeight secondHeight_bound
  change ‖ZeroBall.eta s - a‖ ≤ _ at he
  rw [norm_sub_rev] at he
  have htriangle : ‖a‖ ≤ ‖ZeroBall.eta s‖ + ‖a - ZeroBall.eta s‖ := by
    simpa only [add_sub_cancel] using norm_add_le (ZeroBall.eta s) (a - ZeroBall.eta s)
  change _ ≤ ‖ZeroBall.eta s‖
  linarith only [hi, ha, he, htriangle]

end Samples

end

end MertensBarrier.FirstZero

open Complex Metric
open MertensBarrier.FirstZero

theorem MertensBarrier.first_zeta_zero :
    ∃ z : ℂ, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ 20 ∧ riemannZeta z = 0 := by
  let t : ℝ := (Samples.firstHeight : ℝ) / 10000000000000000
  have ht0 : 10 ≤ t := by norm_num [t, Samples.firstHeight]
  have ht1 : t ≤ 15 := by norm_num [t, Samples.firstHeight]
  have ht2 : t ≤ 1600 := by linarith
  have hshift : Samples.samplePoint ((Samples.secondHeight : ℝ) / 10000000000000000) =
      ZeroBall.center t + (1e-8 : ℂ) * I := by
    unfold Samples.samplePoint ZeroBall.center t Samples.secondHeight
    push_cast
    ring
  have hlarge := Samples.second_sample
  rw [hshift] at hlarge
  obtain ⟨z, hz, hz0⟩ := ZeroBall.zero_of_two_samples
    (ZeroBall.eta_analytic ht0 ht2) (ZeroBall.eta_bound ht0 ht2) Samples.first_sample hlarge
  have hr := ZeroBall.rectangle ht0 ht2 (ZeroBall.closedBall_small_subset hz)
  have him := (abs_im_le_norm (z - ZeroBall.center t)).trans (mem_closedBall_iff_norm.mp hz)
  rw [sub_im, ZeroBall.center_im] at him
  refine ⟨z, by linarith [hr.1], by linarith [hr.2.1],
    by linarith [(abs_le.mp him).1], by linarith [(abs_le.mp him).2], ?_⟩
  exact (mul_eq_zero.mp hz0).resolve_left (ZeroBall.denominator_ne_zero (by linarith [hr.2.1]))
