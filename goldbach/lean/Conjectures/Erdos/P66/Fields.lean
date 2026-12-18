import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp

/-
Adapted from Chengyi Fang's MathLab, Erdős problem 66, version 1.0.0.
https://github.com/F1Justin/MathLab/releases/tag/erdos-66-limit-v1.0.0
Original development by Chengyi Fang and OpenAI Codex agents.
Changes for this submission include grouping modules, adapting to 4.36.0,
and connecting the ordered representation count to the range formulation.
The following license covers the adapted MathLab modules.

MIT License

Copyright (c) 2026 Chengyi Fang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- AlgebraRadicals -/
section
/-!
Section 2. Integral quadratic steps. A rational square in a quadratic extension
comes either from the base or from the new square class. The proof by norm and
coordinates works in integral orders, without passing to fraction fields.
-/


namespace Erdos66.Radicals

open QuadraticAlgebra

def NoSquare (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ x y : R, y ≠ 0 → x ^ 2 ≠ (n : R) * y ^ 2

abbrev Adjoin (R : Type*) [CommRing R] (n : ℕ) := QuadraticAlgebra R (n : R) 0

variable {R : Type*} [CommRing R] {n m : ℕ}

theorem generator_sq (R : Type*) [CommRing R] (n : ℕ) :
    (QuadraticAlgebra.omega : Adjoin R n) ^ 2 = (n : Adjoin R n) := by
  rw [sq, omega_mul_omega_eq_algebraMap]
  simp

def qEval {F : Type*} [CommRing F] (φ : R →+* F) (r : F) (hr : r ^ 2 = (n : F)) :
    Adjoin R n →+* F where
  toFun x := φ x.re + r * φ x.im
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [re_add, im_add, map_add]; ring
  map_mul' x y := by
    simp only [re_mul, im_mul, map_mul, map_add, map_zero, map_natCast]
    rw [← hr]
    ring

variable [IsDomain R]

theorem norm_eq_zero (hn : NoSquare R n) (x : Adjoin R n) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro he
    simp only [norm_def, zero_mul, add_zero, sub_eq_zero, mul_assoc] at he
    have hi : x.im = 0 := by
      by_contra h
      exact hn x.re x.im h (by simpa only [sq] using he)
    rw [hi, zero_mul, mul_zero, mul_self_eq_zero] at he
    exact QuadraticAlgebra.ext he hi
  · rintro rfl
    exact norm_zero

theorem domain (hn : NoSquare R n) : IsDomain (Adjoin R n) := by
  let : NoZeroDivisors (Adjoin R n) := ⟨by
    intro x y h
    have hh := congrArg QuadraticAlgebra.norm h
    rwa [map_mul, norm_zero, mul_eq_zero, norm_eq_zero hn, norm_eq_zero hn] at hh⟩
  exact NoZeroDivisors.to_isDomain _

theorem descend [CharZero R] (hn : NoSquare R n) (hm : NoSquare R m)
    (hnm : NoSquare R (n * m)) : NoSquare (Adjoin R n) m := by
  intro x y hy he
  have ht : y.norm ≠ 0 := mt (norm_eq_zero hn y).mp hy
  let z := x * star y
  have hz : z ^ 2 = algebraMap R (Adjoin R n) ((m : R) * y.norm ^ 2) := by
    rw [map_mul, map_natCast, map_pow, algebraMap_norm_eq_mul_star,
      mul_pow, mul_pow, he, mul_assoc]
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp only [sq, re_mul, algebraMap_re, mul_assoc] at hr
  simp only [sq, im_mul, algebraMap_im, zero_mul, add_zero] at hi
  have h2 : (2 : R) * (z.re * z.im) = 0 := by
    rw [mul_comm z.im] at hi
    exact (two_mul _).trans hi
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero) with h | h
  · apply hnm ((n : R) * z.im) y.norm ht
    rw [h, zero_mul, zero_add] at hr
    rw [Nat.cast_mul, sq, sq]
    calc
      _ = (n : R) * ((n : R) * (z.im * z.im)) := by ring
      _ = _ := by rw [hr, mul_assoc]
  · apply hm z.re y.norm ht
    simpa only [h, mul_zero, add_zero, sq] using hr

end Erdos66.Radicals
end

/- AlgebraOrder -/
section
/-!
Section 2. Coordinate bounds for integral orders. The kernel lower bound follows
by iterating the quadratic norm. No choice of a geometry-of-numbers constant is needed.
-/


namespace Erdos66.Radicals

def Box {R J : Type*} [AddCommGroup R] (e : R ≃+ (J → ℤ)) (x : R) (B : ℕ) : Prop :=
  ∀ j, |e x j| ≤ (B : ℤ)

namespace Box

variable {R J : Type*} [CommRing R] {e : R ≃+ (J → ℤ)} {x y : R} {B D : ℕ}

theorem mono (h : Box e x B) (hle : B ≤ D) : Box e x D :=
  fun j ↦ (h j).trans (Int.ofNat_le.mpr hle)

theorem add (h : Box e x B) (g : Box e y D) : Box e (x + y) (B + D) := by
  intro j
  rw [map_add, Pi.add_apply, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h j) (g j))

theorem neg (h : Box e x B) : Box e (-x) B := by
  intro j
  rw [map_neg, Pi.neg_apply, abs_neg]
  exact h j

theorem sub (h : Box e x B) (g : Box e y D) : Box e (x - y) (B + D) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem scale (h : Box e x B) (n : ℕ) : Box e (n * x) (n * B) := by
  intro j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg n), Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h j) (Int.natCast_nonneg _)

end Box

structure Model where
  R : Type
  J : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [cz : CharZero R]
  [ft : Fintype J]
  [ne : Nonempty J]
  e : R ≃+ (J → ℤ)
  C : ℕ
  hC : 1 ≤ C
  mul : ∀ {x y : R} {B D : ℕ}, Box e x B → Box e y D → Box e (x * y) (C * B * D)
  small : ∀ {p : ℕ} (φ : R →+* ZMod p) {x : R} {B : ℕ},
    Box e x B → φ x = 0 → (C * B) ^ Fintype.card J < p → x = 0

instance (M : Model) : CommRing M.R := M.ring
instance (M : Model) : IsDomain M.R := M.dom
instance (M : Model) : CharZero M.R := M.cz
instance (M : Model) : Fintype M.J := M.ft
instance (M : Model) : Nonempty M.J := M.ne

namespace Model

def Splits (M : Model) (p : ℕ) : Prop :=
  ∃ ev : M.J → M.R →+* ZMod p,
    ∀ x : M.R, (∀ j, ev j x = 0) → ∀ b, (M.e x b : ZMod p) = 0

def integerCoords : ℤ ≃+ (Unit → ℤ) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem small_int {p : ℕ} {x : ℤ} (hx : |x| < (p : ℤ)) (hz : (x : ZMod p) = 0) :
    x = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hz)
  rw [abs_lt] at hx
  omega

def integers : Model where
  R := ℤ
  J := Unit
  e := integerCoords
  C := 1
  hC := le_rfl
  mul := by
    intro x y B D hx hy j
    change |x * y| ≤ ((1 * B * D : ℕ) : ℤ)
    rw [abs_mul, one_mul, Nat.cast_mul]
    exact mul_le_mul (hx j) (hy j) (abs_nonneg _) (Int.natCast_nonneg _)
  small := by
    intro p φ x B hx hz hp
    simp only [one_mul, Fintype.card_unit, pow_one] at hp
    apply small_int (p := p) ((hx ()).trans_lt (Int.ofNat_lt.mpr hp))
    exact (eq_intCast φ x).symm.trans hz

theorem integers_split (p : ℕ) : integers.Splits p := by
  exact ⟨fun _ ↦ Int.castRingHom (ZMod p), fun _ h _ ↦ h ()⟩

variable (M : Model) (n : ℕ)

def quadCoords : Adjoin M.R n ≃+ (Bool × M.J → ℤ) where
  toFun x j := if j.1 then M.e x.im j.2 else M.e x.re j.2
  invFun f := ⟨M.e.symm (fun j ↦ f (false, j)), M.e.symm (fun j ↦ f (true, j))⟩
  left_inv x := by ext <;> simp
  right_inv f := by
    funext ⟨a, j⟩
    cases a <;> simp
  map_add' x y := by
    funext ⟨a, j⟩
    cases a <;> simp

theorem quad_box {x : Adjoin M.R n} {B : ℕ} :
    Box (M.quadCoords n) x B ↔ Box M.e x.re B ∧ Box M.e x.im B := by
  constructor
  · intro h
    exact ⟨fun j ↦ h (false, j), fun j ↦ h (true, j)⟩
  · rintro ⟨h, g⟩ ⟨a, j⟩
    cases a
    · exact h j
    · exact g j

def quadC : ℕ := (n + 2) * M.C

theorem quadC_le : M.C ≤ M.quadC n :=
  Nat.le_mul_of_pos_left _ (by omega : 0 < n + 2)

theorem quad_mul {x y : Adjoin M.R n} {B D : ℕ}
    (hx : Box (M.quadCoords n) x B) (hy : Box (M.quadCoords n) y D) :
    Box (M.quadCoords n) (x * y) (M.quadC n * B * D) := by
  obtain ⟨xr, xi⟩ := (M.quad_box n).mp hx
  obtain ⟨yr, yi⟩ := (M.quad_box n).mp hy
  rw [quad_box, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, zero_mul, add_zero, mul_assoc (n : M.R)]
  constructor
  · apply ((M.mul xr yr).add ((M.mul xi yi).scale n)).mono
    unfold quadC
    ring_nf
    omega
  · apply ((M.mul xr yi).add (M.mul xi yr)).mono
    unfold quadC
    ring_nf
    omega

theorem quad_small (hn : NoSquare M.R n) {p : ℕ} (φ : Adjoin M.R n →+* ZMod p)
    {x : Adjoin M.R n} {B : ℕ} (hx : Box (M.quadCoords n) x B)
    (hz : φ x = 0) (hp : (M.quadC n * B) ^ Fintype.card (Bool × M.J) < p) : x = 0 := by
  obtain ⟨xr, xi⟩ := (M.quad_box n).mp hx
  have hnorm : Box M.e x.norm (M.quadC n * B * B) := by
    rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero, mul_assoc (n : M.R)]
    apply ((M.mul xr xr).sub ((M.mul xi xi).scale n)).mono
    unfold quadC
    ring_nf
    omega
  apply (norm_eq_zero hn x).mp
  apply M.small (φ.comp (algebraMap M.R _)) hnorm
  · rw [RingHom.comp_apply, QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, hz, zero_mul]
  · rw [Fintype.card_prod, Fintype.card_bool, pow_mul] at hp
    refine lt_of_le_of_lt (Nat.pow_le_pow_left ?_ _) hp
    calc
      _ ≤ M.quadC n * (M.quadC n * B * B) := Nat.mul_le_mul_right _ (M.quadC_le n)
      _ = _ := by ring

def extend (hn : NoSquare M.R n) : Model where
  R := Adjoin M.R n
  J := Bool × M.J
  dom := domain hn
  e := M.quadCoords n
  C := M.quadC n
  hC := M.hC.trans (M.quadC_le n)
  mul := M.quad_mul n
  small := M.quad_small n hn

end Model

end Erdos66.Radicals
end

/- AlgebraLattice -/
section
/-!
Section 2. A short box injects into the prime field by the kernel bound.
Cauchy–Davenport applied to its iterated sums gives bounded lifts of every residue.
-/


namespace Erdos66.Radicals.Model

open Finset
open scoped Pointwise

abbrev D (M : Model) := Fintype.card M.J

theorem dim_pos (M : Model) : 0 < M.D := Fintype.card_pos

def coverC (M : Model) : ℕ := 2 * (2 * M.C) ^ M.D

theorem coverC_pos (M : Model) : 0 < M.coverC :=
  Nat.mul_pos (by decide) (pow_pos (Nat.mul_pos (by decide) M.hC) _)

variable {M : Model} {p N : ℕ}

theorem short_box (φ : M.R →+* ZMod p) (hp : (M.C * N) ^ M.D < p) :
    ∃ s : Finset (ZMod p), s.card = N ^ M.D ∧
      ∀ x ∈ s, ∃ y : M.R, φ y = x ∧ Box M.e y N := by
  classical
  let lift : (M.J → Fin N) → M.R := fun a ↦ M.e.symm (fun j ↦ (a j).val)
  have coord (a : M.J → Fin N) (j : M.J) : M.e (lift a) j = (a j).val := by
    simp [lift]
  have hinj : Function.Injective (φ ∘ lift) := by
    intro a b hab
    have hbox : Box M.e (lift a - lift b) N := by
      intro j
      rw [map_sub, Pi.sub_apply, coord, coord, abs_le]
      have ha := (a j).isLt
      have hb := (b j).isLt
      omega
    have hh := M.small φ hbox (by rw [map_sub]; exact sub_eq_zero.mpr hab) hp
    have he := sub_eq_zero.mp hh
    funext j
    apply Fin.ext
    exact Int.ofNat_inj.mp (by rw [← coord, ← coord, he])
  refine ⟨univ.image (φ ∘ lift), ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin]
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    refine ⟨lift a, rfl, ?_⟩
    intro j
    rw [coord, abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr (a j).isLt.le

theorem sum_boxes [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : (M.C * N) ^ M.D < p) (hN : 2 ≤ N) (i : ℕ) :
    ∃ s : Finset (ZMod p), s.Nonempty ∧ min p (i * (N ^ M.D - 1) + 1) ≤ s.card ∧
      ∀ x ∈ s, ∃ y : M.R, φ y = x ∧ Box M.e y (i * N) := by
  classical
  obtain ⟨t, hcard, hbox⟩ := short_box φ hp
  have hpow := hN.trans (Nat.le_self_pow M.dim_pos.ne' N)
  have ht : t.Nonempty := card_pos.mp (by omega)
  induction i with
  | zero =>
    refine ⟨{0}, singleton_nonempty _, by simp, ?_⟩
    intro x hx
    have he : x = 0 := mem_singleton.mp hx
    exact ⟨0, by simp [he], by intro j; simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hc, hl⟩ := ih
    refine ⟨s + t, add_nonempty.mpr ⟨hs, ht⟩, ?_, ?_⟩
    · refine le_trans ?_ (ZMod.cauchy_davenport Fact.out hs ht)
      rw [hcard, Nat.succ_mul]
      omega
    · intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
      obtain ⟨a, ha, hba⟩ := hl u hu
      obtain ⟨b, hb, hbb⟩ := hbox v hv
      rw [Nat.succ_mul]
      exact ⟨a + b, by rw [map_add, ha, hb], hba.add hbb⟩

theorem cover [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : (M.C * N) ^ M.D < p) (hp' : p ≤ (2 * M.C * N) ^ M.D)
    (hN : 2 ≤ N) (x : ZMod p) :
    ∃ y : M.R, φ y = x ∧ Box M.e y (M.coverC * N) := by
  obtain ⟨s, _, hc, hl⟩ := sum_boxes φ hp hN M.coverC
  have hpow := hN.trans (Nat.le_self_pow M.dim_pos.ne' N)
  have hu : p ≤ M.coverC * (N ^ M.D - 1) + 1 := by
    refine hp'.trans ?_
    rw [mul_pow, coverC, mul_comm 2 ((2 * M.C) ^ M.D), mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (show N ^ M.D ≤ 2 * (N ^ M.D - 1) by omega))
      (Nat.le_succ _)
  rw [min_eq_left hu] at hc
  have he : s = univ := by
    apply s.eq_univ_of_card
    exact le_antisymm (card_le_univ _) (by rwa [ZMod.card])
  exact hl x (by rw [he]; exact mem_univ _)

theorem width (M : Model) (B : ℕ) (hB : 2 ≤ B) (hp : (M.C * B) ^ M.D < p) :
    ∃ N : ℕ, B ≤ N ∧ (M.C * N) ^ M.D < p ∧ p ≤ (2 * M.C * N) ^ M.D := by
  have h : ∃ i : ℕ, (M.C * (B + i + 1)) ^ M.D ≥ p := by
    refine ⟨p, ?_⟩
    exact le_trans (by omega : p ≤ B + p + 1)
      ((Nat.le_mul_of_pos_left _ M.hC).trans (Nat.le_self_pow M.dim_pos.ne' _))
  let i := Nat.find h
  have hmin : p ≤ (M.C * (B + i + 1)) ^ M.D := Nat.find_spec h
  refine ⟨B + i, Nat.le_add_right _ _, ?_, hmin.trans (Nat.pow_le_pow_left ?_ _)⟩
  · by_cases hi : i = 0
    · simpa [hi] using hp
    · have he : i - 1 < Nat.find h := by change i - 1 < i; omega
      have hn := lt_of_not_ge (Nat.find_min h he)
      rwa [show B + (i - 1) + 1 = B + i by omega] at hn
  · rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

end Erdos66.Radicals.Model
end

/- AlgebraMidpoint -/
section
/-!
Section 2. Choose a minimum-energy lift, resolving ties by the same
translation-invariant order in every coset. An integral midpoint is then
the chosen lift of its own residue.
-/


namespace Erdos66.Radicals.Model

open Finset

def energy (M : Model) (x : M.R) : ℤ := ∑ j, M.e x j ^ 2

noncomputable def key (M : Model) (x : M.R) : Lex (Fin M.D → ℤ) :=
  toLex (M.e x ∘ (Fintype.equivFin M.J).symm)

theorem key_add (M : Model) (x y : M.R) : M.key (x + y) = M.key x + M.key y := by
  unfold key
  rw [map_add]
  rfl

theorem key_inj (M : Model) : Function.Injective M.key := by
  intro x y he
  apply M.e.injective
  funext j
  have h := congrFun (congrArg ofLex he) (Fintype.equivFin M.J j)
  simpa [key] using h

variable {M : Model} {p N B : ℕ}

theorem energy_bound {x : M.R} (hx : Box M.e x B) :
    M.energy x ≤ (M.D : ℤ) * B ^ 2 := by
  have hh (j : M.J) (_ : j ∈ (univ : Finset M.J)) : M.e x j ^ 2 ≤ (B : ℤ) ^ 2 :=
    sq_le_sq.mpr ((hx j).trans (le_abs_self _))
  simpa only [energy, D, nsmul_eq_mul, card_univ] using univ.sum_le_card_nsmul _ _ hh

theorem energy_box {x : M.R} (hx : M.energy x ≤ (M.D : ℤ) * B ^ 2) :
    Box M.e x (M.D * B) := by
  intro j
  have h : M.e x j ^ 2 ≤ M.energy x :=
    single_le_sum (f := fun j ↦ M.e x j ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)
  apply abs_le_of_sq_le_sq _ (Int.natCast_nonneg _)
  rw [Nat.cast_mul, mul_pow]
  have hd : (1 : ℤ) ≤ M.D := Int.ofNat_le.mpr M.dim_pos
  exact (h.trans hx).trans (mul_le_mul_of_nonneg_right
    (by nlinarith : (M.D : ℤ) ≤ M.D ^ 2) (sq_nonneg _))

theorem min_lift (φ : M.R →+* ZMod p) (a : ZMod p)
    (hc : ∃ x : M.R, φ x = a ∧ Box M.e x B) :
    ∃ y : M.R, φ y = a ∧ Box M.e y (M.D * B) ∧
      ∀ x : M.R, φ x = a → M.energy y ≤ M.energy x ∧
        (M.energy y = M.energy x → M.key y ≤ M.key x) := by
  classical
  let S := (Fintype.piFinset (fun _ : M.J ↦
    Finset.Icc (-((M.D * B : ℕ) : ℤ)) ((M.D * B : ℕ) : ℤ))).image M.e.symm
  let T := S.filter (fun x ↦ φ x = a)
  have memT {x : M.R} (ha : φ x = a) (hb : M.energy x ≤ (M.D : ℤ) * B ^ 2) :
      x ∈ T := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨M.e x, ?_, M.e.symm_apply_apply _⟩, ha⟩
    exact Fintype.mem_piFinset.mpr (fun j ↦ mem_Icc.mpr (abs_le.mp (energy_box hb j)))
  obtain ⟨w, hw, hbw⟩ := hc
  have hh := energy_bound hbw
  have hw' := memT hw hh
  obtain ⟨z, hz, hmin⟩ := T.exists_min_image M.energy ⟨w, hw'⟩
  let U := T.filter (fun x ↦ M.energy x = M.energy z)
  have hn : U.Nonempty := ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩
  obtain ⟨y, hy, htie⟩ := U.exists_min_image M.key hn
  obtain ⟨hyT, hyz⟩ := mem_filter.mp hy
  have hyb := hyz.le.trans ((hmin _ hw').trans hh)
  refine ⟨y, (mem_filter.mp hyT).2, energy_box hyb, ?_⟩
  intro x hx
  by_cases he : M.energy x ≤ M.energy y
  · have hxT := memT hx (he.trans hyb)
    exact ⟨hyz.le.trans (hmin _ hxT), fun heq ↦
      htie x (mem_filter.mpr ⟨hxT, heq.symm.trans hyz⟩)⟩
  · exact ⟨le_of_not_ge he, fun heq ↦ (he heq.ge).elim⟩

theorem energy_midpoint {x y m z : M.R} (h : x + y = m + m) :
    M.energy (x + (z - m)) + M.energy (y + (z - m)) =
      M.energy x + M.energy y + 2 * (M.energy z - M.energy m) := by
  unfold energy
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have he := congrFun (congrArg M.e h) j
  simp only [map_add, Pi.add_apply] at he
  have hy : M.e y j = M.e m j + M.e m j - M.e x j := by omega
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, hy]
  ring

theorem coherent_lifts (φ : M.R →+* ZMod p)
    (hc : ∀ a, ∃ x : M.R, φ x = a ∧ Box M.e x B) :
    ∃ v : ZMod p → M.R, (∀ a, φ (v a) = a ∧ Box M.e (v a) (M.D * B)) ∧
      ∀ a b m, v a + v b = m + m → v (φ m) = m := by
  choose v hv hb hmin using fun a ↦ min_lift φ a (hc a)
  refine ⟨v, fun a ↦ ⟨hv a, hb a⟩, ?_⟩
  intro a b m hm
  let z := v (φ m)
  have hz : φ z = φ m := hv _
  have htr (u : ZMod p) : φ (v u + (z - m)) = u := by
    rw [map_add, map_sub, hv, hz, sub_self, add_zero]
  obtain ⟨ha, hta⟩ := hmin a _ (htr a)
  have hb' := (hmin b _ (htr b)).1
  obtain ⟨hzm, htz⟩ := hmin (φ m) m rfl
  change M.energy z ≤ M.energy m at hzm
  have he := energy_midpoint (z := z) hm
  have hae : M.energy (v a) = M.energy (v a + (z - m)) := by omega
  have hze : M.energy z = M.energy m := by omega
  have hka := hta hae
  have hkz : M.key z ≤ M.key m := htz hze
  rw [key_add] at hka
  have hd : 0 ≤ M.key (z - m) := le_of_add_le_add_left (by simpa using hka :
    M.key (v a) + 0 ≤ M.key (v a) + M.key (z - m))
  have hmk : M.key m ≤ M.key z := by
    simpa only [add_zero, ← key_add, add_sub_cancel] using add_le_add_right hd (M.key m)
  exact M.key_inj (le_antisymm hkz hmk)

def radius (M : Model) : ℕ := M.D * M.coverC

theorem radius_pos (M : Model) : 0 < M.radius := Nat.mul_pos M.dim_pos M.coverC_pos

theorem lifting [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : (M.C * N) ^ M.D < p) (hp' : p ≤ (2 * M.C * N) ^ M.D) (hN : 2 ≤ N) :
    ∃ v : ZMod p → M.R, (∀ a, φ (v a) = a ∧ Box M.e (v a) (M.radius * N)) ∧
      ∀ a b m, v a + v b = m + m → v (φ m) = m := by
  simpa only [radius, mul_assoc] using coherent_lifts φ (cover φ hp hp' hN)

end Erdos66.Radicals.Model
end

/- AlgebraDigits -/
section
/-!
Section 2. Integer base expansions and the strict signed-digit uniqueness
needed to transfer a relation from a whole lift to each digit.
-/


namespace Erdos66.Radicals

open Finset

def assemble {R : Type*} [CommRing R] {d : ℕ} (l : ℕ) (v : Fin d → R) : R :=
  ∑ i, ((l ^ i.val : ℕ) : R) * v i

variable {d l : ℕ}

theorem assemble_add {R : Type*} [CommRing R] (l : ℕ) (x y : Fin d → R) :
    assemble l (x + y) = assemble l x + assemble l y := by
  simp only [assemble, Pi.add_apply, mul_add, sum_add_distrib]

theorem assemble_sub {R : Type*} [CommRing R] (l : ℕ) (x y : Fin d → R) :
    assemble l (x - y) = assemble l x - assemble l y := by
  simp only [assemble, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem assemble_mul {R : Type*} [CommRing R] (l : ℕ) (x : R) (v : Fin d → R) :
    assemble l (fun i ↦ x * v i) = x * assemble l v := by
  simp only [assemble, mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem expand_int {x : ℤ} (h0 : 0 ≤ x) (hx : x < ((l ^ d : ℕ) : ℤ)) :
    ∃ v : Fin d → ℤ, assemble l v = x ∧ ∀ i, 0 ≤ v i ∧ v i < (l : ℤ) := by
  let t : Fin (l ^ d) := ⟨x.toNat, by omega⟩
  obtain ⟨v, hv⟩ := finFunctionFinEquiv.surjective t
  refine ⟨fun i ↦ (v i).val, ?_, fun i ↦ ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (v i).isLt⟩⟩
  have he : ∑ i, (v i).val * l ^ i.val = x.toNat := congrArg Fin.val hv
  have h := congrArg (Nat.cast : ℕ → ℤ) he
  rw [Nat.cast_sum, Int.toNat_of_nonneg h0] at h
  rw [← h]
  exact sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul, mul_comm]

theorem signed_zero_int (hl : 0 < l) {v : Fin d → ℤ}
    (hb : ∀ i, |v i| < (l : ℤ)) (he : assemble l v = 0) : ∀ i, v i = 0 := by
  induction d with
  | zero => exact fun i ↦ i.elim0
  | succ d ih =>
    let w := fun i : Fin d ↦ v i.succ
    have h : v 0 + (l : ℤ) * assemble l w = 0 := by
      simpa only [assemble, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero,
        Nat.cast_one, one_mul, pow_succ', Nat.cast_mul, mul_assoc, mul_sum, w] using he
    have hdiv : (l : ℤ) ∣ v 0 := ⟨-assemble l w, by rw [mul_neg]; omega⟩
    have hz : v 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      have hh := abs_lt.mp (hb 0)
      omega
    rw [hz, zero_add] at h
    have he' := (mul_eq_zero.mp h).resolve_left (Int.ofNat_ne_zero.mpr hl.ne')
    exact Fin.forall_fin_succ.mpr ⟨hz, ih (v := w) (fun i ↦ hb i.succ) he'⟩

namespace Model

def Digits (M : Model) (l : ℕ) (v : Fin d → M.R) : Prop :=
  ∀ i j, 0 ≤ M.e (v i) j ∧ M.e (v i) j < (l : ℤ)

variable {M : Model}

theorem assemble_coord (M : Model) (l : ℕ) (v : Fin d → M.R) (j : M.J) :
    M.e (assemble l v) j = assemble l (fun i ↦ M.e (v i) j) := by
  unfold assemble
  rw [map_sum, Finset.sum_apply]
  exact sum_congr rfl fun i _ ↦ by
    rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]

theorem expand {x : M.R} (hx : ∀ j, 0 ≤ M.e x j ∧ M.e x j < ((l ^ d : ℕ) : ℤ)) :
    ∃ v : Fin d → M.R, assemble l v = x ∧ M.Digits l v := by
  choose a ha hb using fun j ↦ expand_int (hx j).1 (hx j).2
  let v := fun i ↦ M.e.symm (fun j ↦ a j i)
  have hv (i : Fin d) (j : M.J) : M.e (v i) j = a j i := by simp [v]
  refine ⟨v, M.e.injective ?_, ?_⟩
  · funext j
    rw [assemble_coord]
    simpa only [hv] using ha j
  · intro i j
    rw [hv]
    exact hb j i

theorem signed_zero (hl : 0 < l) {v : Fin d → M.R}
    (hb : ∀ i j, |M.e (v i) j| < (l : ℤ)) (he : assemble l v = 0) : ∀ i, v i = 0 := by
  intro i
  apply M.e.injective
  funext j
  rw [map_zero, Pi.zero_apply]
  refine signed_zero_int hl (v := fun i ↦ M.e (v i) j) (fun i ↦ hb i j) ?_ i
  rw [← assemble_coord, he, map_zero, Pi.zero_apply]

theorem unique_digits (hl : 0 < l) {v w : Fin d → M.R}
    (hv : M.Digits l v) (hw : M.Digits l w) (he : assemble l v = assemble l w) : v = w := by
  have hb : ∀ i j, |M.e ((v - w) i) j| < (l : ℤ) := by
    intro i j
    rw [Pi.sub_apply, map_sub, Pi.sub_apply, abs_lt]
    have h := hv i j
    have h' := hw i j
    omega
  have hz := signed_zero hl hb (by rw [assemble_sub, he, sub_self])
  exact sub_eq_zero.mp (funext hz)

def shift (M : Model) (B : ℕ) := M.e.symm (fun _ ↦ (B : ℤ))

theorem shifted_expand {x : M.R} {B : ℕ} (hx : Box M.e x B) (hB : 2 * B < l ^ d) :
    ∃ v : Fin d → M.R, assemble l v = x + M.shift B ∧ M.Digits l v := by
  apply expand
  intro j
  simp only [shift, map_add, Pi.add_apply, AddEquiv.apply_symm_apply]
  have hj := abs_le.mp (hx j)
  omega

end Model

end Erdos66.Radicals
end

/- AlgebraPrecolor -/
section
/-!
Section 2. The parity of each digit forces the integral midpoint, and the
interval containing that digit bounds the scaled difference strictly.
-/


namespace Erdos66.Radicals.Model

variable {M : Model} {p d l N W : ℕ}

structure Expansion (M : Model) (d l p : ℕ) where
  φ : M.R →+* ZMod p
  g : ZMod p → Fin d → M.R
  digits : ∀ a, M.Digits l (g a)
  diff : ∀ a b, φ (assemble l (g a - g b)) = a - b
  center : ∀ a b t u, a + b = t + t → M.Digits l u → g a + g b = u + u → g t = u

theorem two_ne (p : ℕ) (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
    (Nat.not_dvd_of_pos_of_lt (by decide) hp)

theorem expansion [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : 2 < p) (hps : (M.C * N) ^ M.D < p) (hpl : p ≤ (2 * M.C * N) ^ M.D)
    (hN : 2 ≤ N) (hl : 0 < l) (hl' : 2 * (M.radius * N) < l ^ d) :
    ∃ E : Expansion M d l p, E.φ = φ := by
  obtain ⟨v, hv, hmid⟩ := lifting φ hps hpl hN
  choose g hg hd using fun a ↦ shifted_expand (hv a).2 hl'
  let T := M.shift (M.radius * N)
  have hg' (a : ZMod p) : assemble l (g a) = v a + T := hg a
  refine ⟨⟨φ, g, hd, ?_, ?_⟩, rfl⟩
  · intro a b
    rw [assemble_sub, hg', hg', add_sub_add_right_eq_sub, map_sub, (hv a).1, (hv b).1]
  · intro a b t u hsum hu hgu
    let m := assemble l u - T
    have he : v a + v b = m + m := by
      have hh := congrArg (assemble l) hgu
      rw [assemble_add, assemble_add, hg', hg'] at hh
      calc
        _ = (v a + T + (v b + T)) - T - T := by ring
        _ = _ := by rw [hh]; unfold m; ring
    have hm : φ m = t := by
      have hh := congrArg φ he
      rw [map_add, map_add, (hv a).1, (hv b).1, hsum, ← two_mul, ← two_mul] at hh
      exact (mul_left_cancel₀ (two_ne p hp) hh).symm
    apply unique_digits hl (hd _) hu
    rw [hg', ← hm, hmid a b m he]
    exact sub_add_cancel _ _

def tag (l : ℕ) (hW : 0 < W) (x : ℤ) : Fin 2 × Fin W :=
  (⟨x.toNat % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨(W * x.toNat / l) % W, Nat.mod_lt _ hW⟩)

theorem tag_eq (hl : 0 < l) (hW : 0 < W) {x y : ℤ}
    (hx : 0 ≤ x ∧ x < (l : ℤ)) (hy : 0 ≤ y ∧ y < (l : ℤ))
    (h : tag l hW x = tag l hW y) :
    |(W : ℤ) * (x - y)| < (l : ℤ) ∧
      ∃ z : ℤ, x + y = z + z ∧ 0 ≤ z ∧ z < (l : ℤ) := by
  have he : x.toNat % 2 = y.toNat % 2 := congrArg (fun t ↦ t.1.val) h
  have hf : (W * x.toNat / l) % W = (W * y.toNat / l) % W :=
    congrArg (fun t ↦ t.2.val) h
  have bnd {z : ℤ} (hz : z < (l : ℤ)) : W * z.toNat / l < W :=
    (Nat.div_lt_iff_lt_mul hl).mpr (Nat.mul_lt_mul_of_pos_left (by omega) hW)
  rw [Nat.mod_eq_of_lt (bnd hx.2), Nat.mod_eq_of_lt (bnd hy.2)] at hf
  constructor
  · have ha := Nat.mod_add_div (W * x.toNat) l
    have hb := Nat.mod_add_div (W * y.toNat) l
    rw [hf] at ha
    have ha' := Nat.mod_lt (W * x.toNat) hl
    have hb' := Nat.mod_lt (W * y.toNat) hl
    have hc : |((W * x.toNat : ℕ) : ℤ) - ((W * y.toNat : ℕ) : ℤ)| < (l : ℤ) := by
      rw [abs_lt]
      omega
    rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hy.1,
      ← mul_sub] at hc
    exact hc
  · exact ⟨(x + y) / 2, by omega, by omega, by omega⟩

namespace Expansion

def pre (E : Expansion M d l p) (hW : 0 < W) (a : ZMod p) :
    Fin d → M.J → Fin 2 × Fin W :=
  fun i j ↦ tag l hW (M.e (E.g a i) j)

theorem pre_eq (E : Expansion M d l p) (hl : 0 < l) (hW : 0 < W)
    {a b t : ZMod p} (hs : a + b = t + t) (h : E.pre hW a = E.pre hW b) :
    (∀ i j, |(W : ℤ) * M.e ((E.g a - E.g b) i) j| < (l : ℤ)) ∧
      E.g a + E.g b = E.g t + E.g t := by
  have hh (i : Fin d) (j : M.J) := tag_eq hl hW (E.digits a i j) (E.digits b i j)
    (congrFun (congrFun h i) j)
  constructor
  · intro i j
    rw [Pi.sub_apply, map_sub, Pi.sub_apply]
    exact (hh i j).1
  · choose z hz h0 hb using fun i j ↦ (hh i j).2
    let u := fun i ↦ M.e.symm (z i)
    have hu (i : Fin d) : M.e (u i) = z i := M.e.apply_symm_apply _
    have hd : M.Digits l u := by
      intro i j
      rw [hu]
      exact ⟨h0 i j, hb i j⟩
    have he : E.g a + E.g b = u + u := by
      funext i
      apply M.e.injective
      funext j
      simp only [Pi.add_apply, map_add, hu]
      exact hz i j
    rw [E.center a b t u hs hd he]
    exact he

end Expansion

end Erdos66.Radicals.Model
end

/- AlgebraTransfer -/
section
/-!
Section 2. A congruence involving a fixed pair of multipliers becomes
a relation in the order, and then a relation in each digit separately.
-/


namespace Erdos66.Radicals.Model

open Finset

variable {M : Model} {p d l N K H W : ℕ}

theorem sum_box {v : Fin d → M.R} (hv : ∀ i, Box M.e (v i) H) :
    Box M.e (∑ i, v i) (d * H) := by
  intro j
  rw [map_sum, Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_mul] using
    univ.sum_le_card_nsmul (fun i ↦ |M.e (v i) j|) (H : ℤ) (fun i _ ↦ hv i j)

theorem assemble_box (hl : 0 < l) {v : Fin d → M.R}
    (hv : ∀ i, Box M.e (v i) (H * l)) :
    Box M.e (assemble l v) (d * (H * l ^ d)) := by
  apply sum_box
  intro i
  apply ((hv i).scale (l ^ i.val)).mono
  calc
    _ = H * l ^ (i.val + 1) := by rw [pow_succ]; ring
    _ ≤ H * l ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl i.isLt)

theorem scale_box {x : M.R} (h : ∀ j, |(W : ℤ) * M.e x j| < (l : ℤ)) :
    Box M.e ((W : M.R) * x) l := by
  intro j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  exact (h j).le

theorem unscale_box {x : M.R} (hW : 0 < W) (h : Box M.e ((W : M.R) * x) (W * N)) :
    Box M.e x N := by
  intro j
  have hb := h j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg W), Nat.cast_mul] at hb
  exact le_of_mul_le_mul_left hb (Int.ofNat_lt.mpr hW)

theorem strict_unscale {x : M.R} (hW : H < W) (hl : 0 < l)
    (h : Box M.e ((W : M.R) * x) (H * l)) (j : M.J) :
    |M.e x j| < (l : ℤ) := by
  have hb := h j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg W), Nat.cast_mul] at hb
  have hW' : 0 < (W : ℤ) := by omega
  exact (mul_lt_mul_iff_right₀ hW').mp
    (hb.trans_lt (mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hW) (Int.ofNat_lt.mpr hl)))

def bins (M : Model) (d H K : ℕ) : ℕ :=
  2 * M.C * H * (d * K + 1) + 1

theorem bins_pos (M : Model) (d H K : ℕ) : 0 < M.bins d H K := Nat.succ_pos _

theorem transfer (φ : M.R →+* ZMod p) (hps : (M.C * N) ^ M.D < p)
    (hl : 0 < l) (hlK : l ^ d ≤ K * N) {A B : M.R}
    (hA : Box M.e A H) (hB : Box M.e B H) {x y : Fin d → M.R}
    (hx : ∀ i j, |(M.bins d H K : ℤ) * M.e (x i) j| < (l : ℤ))
    (hy : ∀ i j, |(M.bins d H K : ℤ) * M.e (y i) j| < (l : ℤ))
    (he : φ B * φ (assemble l x) = φ A * φ (assemble l y)) :
    ∀ i, B * x i = A * y i := by
  let W := M.bins d H K
  let L := 2 * M.C * H
  let r := (fun i ↦ B * x i) - (fun i ↦ A * y i)
  have hW : L < W := by
    unfold W bins L
    rw [mul_add, mul_one]
    omega
  have hW' : d * L * K ≤ W := by
    unfold W bins L
    rw [mul_add, mul_one]
    have : d * (2 * M.C * H) * K = 2 * M.C * H * (d * K) := by ring
    omega
  have hb (i : Fin d) : Box M.e ((W : M.R) * r i) (L * l) := by
    change Box M.e ((W : M.R) * (B * x i - A * y i)) (L * l)
    rw [mul_sub, mul_left_comm _ B, mul_left_comm _ A]
    apply ((M.mul hB (scale_box (hx i))).sub (M.mul hA (scale_box (hy i)))).mono
    unfold L
    exact le_of_eq (by ring)
  have hsum := assemble_box hl (v := fun i ↦ (W : M.R) * r i) hb
  rw [assemble_mul] at hsum
  have hsize : d * (L * l ^ d) ≤ W * N := by
    calc
      _ ≤ d * (L * (K * N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlK)
      _ = d * L * K * N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hW'
  have hz : φ (assemble l r) = 0 := by
    unfold r
    rw [assemble_sub, assemble_mul, assemble_mul, map_sub, map_mul, map_mul, he, sub_self]
  have hzero := M.small φ (unscale_box (M.bins_pos d H K) (hsum.mono hsize)) hz hps
  have hj := signed_zero hl (fun i ↦ strict_unscale hW hl (hb i)) hzero
  exact fun i ↦ sub_eq_zero.mp (hj i)

end Erdos66.Radicals.Model
end

/- AlgebraNorm -/
section
/-!
Section 2. The finite-field norm along a line and the odd layers.
The line polynomial is constructed from the characteristic polynomial of
multiplication by minus the base point divided by the direction.
-/


open Polynomial Finset

namespace Erdos66

section NormLine

variable (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]

theorem norm_line_polynomial (u v : E) (hv : v ≠ 0) :
    ∃ P : K[X], (∀ t : K, P.eval t = Algebra.norm K (u + t • v)) ∧
      P.natDegree ≤ Module.finrank K E ∧ P.coeff (Module.finrank K E) = Algebra.norm K v := by
  let f := Algebra.lmul K E (-(u / v))
  refine ⟨C (Algebra.norm K v) * f.charpoly, ?_, ?_, ?_⟩
  · intro t
    have hm : algebraMap K (Module.End K E) t = Algebra.lmul K E (algebraMap K E t) :=
      ((Algebra.lmul K E).commutes t).symm
    have hfactor : v * (algebraMap K E t - -(u / v)) = u + t • v := by
      rw [sub_neg_eq_add, mul_add, mul_div_cancel₀ _ hv, Algebra.smul_def, mul_comm v, add_comm]
    rw [eval_mul, eval_C, LinearMap.eval_charpoly, hm]
    unfold f
    rw [← map_sub, ← Algebra.norm_apply, ← map_mul, hfactor]
  · exact (natDegree_C_mul_le _ _).trans f.charpoly_natDegree.le
  · rw [coeff_C_mul, ← f.charpoly_natDegree, f.charpoly_monic.coeff_natDegree, mul_one]

theorem odd_norm_difference_polynomial (u v : E) (hodd : Odd (Module.finrank K E)) :
    ∃ P : K[X],
      (∀ t : K, P.eval t = Algebra.norm K (u + t • v) - Algebra.norm K (u - t • v)) ∧
      P.natDegree ≤ Module.finrank K E ∧
      P.coeff (Module.finrank K E) = 2 * Algebra.norm K v ∧ (v = 0 → P = 0) := by
  by_cases hv : v = 0
  · subst v
    exact ⟨0, by simp⟩
  obtain ⟨P, hp, dp, cp⟩ := norm_line_polynomial K u v hv
  obtain ⟨Q, hq, dq, cq⟩ := norm_line_polynomial K u (-v) (neg_ne_zero.mpr hv)
  have hn : Algebra.norm K (-v) = -Algebra.norm K v := by
    calc
      _ = Algebra.norm K (algebraMap K E (-1) * v) := by simp
      _ = _ := by rw [map_mul, Algebra.norm_algebraMap, hodd.neg_one_pow, neg_one_mul]
  refine ⟨P - Q, ?_, (natDegree_sub_le _ _).trans (max_le dp dq), ?_, fun h ↦ (hv h).elim⟩
  · intro t
    rw [eval_sub, hp, hq, smul_neg, sub_eq_add_neg u]
  · rw [coeff_sub, cp, cq, hn, sub_neg_eq_add, two_mul]

end NormLine

section Layers

variable {K : Type*} [Field K] {k : ℕ}
    {E : Fin k → Type*} [∀ i, Field (E i)] [∀ i, Algebra K (E i)]
    [∀ i, FiniteDimensional K (E i)]

noncomputable def layeredNorm (K : Type*) [Field K] {k : ℕ} {E : Fin k → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra K (E i)] (v : ∀ i, E i) : K :=
  ∑ i, Algebra.norm K (v i)

/-- If the direction is nonzero, the largest moving layer has an uncancelled odd term. -/
theorem layered_norm_difference (h2 : (2 : K) ≠ 0)
    (dims : ∀ i, Module.finrank K (E i) = 2 * i.val + 1)
    (y h : ∀ i, E i) (hh : h ≠ 0) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree < 2 * k ∧
      ∀ t : K, P.eval t = layeredNorm K (y + t • h) - layeredNorm K (y - t • h) := by
  classical
  have block (i : Fin k) :
      ∃ P : K[X],
        (∀ t : K, P.eval t = Algebra.norm K (y i + t • h i) -
          Algebra.norm K (y i - t • h i)) ∧
        P.natDegree ≤ 2 * i.val + 1 ∧
        P.coeff (2 * i.val + 1) = 2 * Algebra.norm K (h i) ∧ (h i = 0 → P = 0) := by
    simpa only [dims i] using
      odd_norm_difference_polynomial K (y i) (h i) ⟨i.val, dims i⟩
  choose P he hd hc hz using block
  let J := univ.filter fun i ↦ h i ≠ 0
  have hJ : J.Nonempty := by
    by_contra hempty
    apply hh
    funext i
    by_contra hi
    exact hempty ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := J.exists_max_image Fin.val hJ
  have hi' : h i ≠ 0 := (mem_filter.mp hi).2
  have hcoeff : (∑ j, P j).coeff (2 * i.val + 1) = 2 * Algebra.norm K (h i) := by
    rw [finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _), hc]
    intro j _ hji
    by_cases hj : h j = 0
    · rw [hz j hj, coeff_zero]
    have hle := hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    have hlt : j.val < i.val := lt_of_le_of_ne hle (fun e ↦ hji (Fin.ext e))
    exact coeff_eq_zero_of_natDegree_lt ((hd j).trans_lt (by omega))
  refine ⟨∑ i, P i, ?_, ?_, ?_⟩
  · intro heq
    rw [heq, coeff_zero] at hcoeff
    exact (mul_ne_zero h2 (Algebra.norm_ne_zero_iff.mpr hi')) hcoeff.symm
  · have hd' : (∑ j, P j).natDegree ≤ 2 * k - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (hd j).trans (by omega)
    exact hd'.trans_lt (Nat.sub_lt (by have := i.isLt; omega) (by decide))
  · intro t
    simp only [eval_finsetSum, he, layeredNorm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      sum_sub_distrib]

end Layers

section Collision

variable {K : Type*} [Field K] {k : ℕ} {ι : Type*}

/-- A nonzero polynomial of degree below twice the threshold cannot vanish at
both signs of the radii of that many pairs with distinct nonzero squares. -/
theorem signed_roots_lt (h2 : (2 : K) ≠ 0) (P : K[X]) (hp : P ≠ 0)
    (hd : P.natDegree < 2 * k) (s : Finset ι) (r : ι → K)
    (hr : ∀ i ∈ s, r i ≠ 0)
    (hinj : Set.InjOn (fun i ↦ (r i)^2) (s : Set ι))
    (hroot : ∀ i ∈ s, P.eval (r i) = 0 ∧ P.eval (-r i) = 0) :
    s.card < k := by
  classical
  have hi : Set.InjOn r (s : Set ι) :=
    fun _ ha _ hb e ↦ hinj ha hb (congrArg (fun x : K ↦ x ^ 2) e)
  have hj : Set.InjOn (fun i ↦ -r i) (s : Set ι) :=
    fun _ ha _ hb e ↦ hi ha hb (neg_injective e)
  have dis : Disjoint (s.image r) (s.image fun i ↦ -r i) := by
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨i, hsi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hsj, e⟩ := mem_image.mp hb
    have ej : i = j := hinj hsi hsj (by change r i ^ 2 = r j ^ 2; rw [← e, neg_sq])
    subst j
    exact (mul_ne_zero h2 (hr i hsi)) (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact e.symm)
  have hcard : (s.image r ∪ s.image fun i ↦ -r i).card ≤ P.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    apply (mem_roots hp).mpr
    rcases mem_union.mp hx with ha | hb
    · obtain ⟨i, hsi, rfl⟩ := mem_image.mp ha
      exact (hroot i hsi).1
    · obtain ⟨i, hsi, rfl⟩ := mem_image.mp hb
      exact (hroot i hsi).2
  rw [card_union_of_disjoint dis, card_image_of_injOn hi, card_image_of_injOn hj] at hcard
  omega

end Collision

private theorem odd_block_dimensions (k : ℕ) : (∑ i : Fin k, (2 * i.val + 1)) = k ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 * i + 1)]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

/-- The scalar coloring on exactly k² coordinates, for every odd prime.
The bound applies to every finite selection of symmetric pairs. -/
theorem exists_layered_coloring (p : ℕ) [Fact p.Prime] (hp : 2 < p) (k : ℕ) :
    ∃ C : (Fin (k ^ 2) → ZMod p) → ZMod p,
      ∀ (y h : Fin (k ^ 2) → ZMod p), h ≠ 0 →
      ∀ (s : Finset (ZMod p)), (∀ x ∈ s, x ≠ 0) →
        Set.InjOn (fun x ↦ x ^ 2) (s : Set (ZMod p)) →
        (∀ x ∈ s, C (y + x • h) = C (y - x • h)) → s.card < k := by
  let E := fun i : Fin k ↦ GaloisField p (2 * i.val + 1)
  have dims (i : Fin k) : Module.finrank (ZMod p) (E i) = 2 * i.val + 1 :=
    GaloisField.finrank p (by omega)
  have hdim : Module.finrank (ZMod p) (Fin (k ^ 2) → ZMod p) =
      Module.finrank (ZMod p) (∀ i, E i) := by
    rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype]
    simp only [dims, odd_block_dimensions]
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  refine ⟨fun x ↦ layeredNorm (ZMod p) (e x), ?_⟩
  intro y h hh s hs hinj heq
  obtain ⟨P, hP, hd, he⟩ :=
    layered_norm_difference h2 dims (e y) (e h) (fun h0 ↦ hh (e.map_eq_zero_iff.mp h0))
  refine signed_roots_lt h2 P hP hd s id hs hinj ?_
  intro t ht
  have eq := heq t ht
  simp only [map_add, map_sub, map_smul] at eq
  rw [id, he, he, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
  exact ⟨sub_eq_zero.mpr eq, sub_eq_zero.mpr eq.symm⟩

end Erdos66
end

/- AlgebraColor -/
section
/-!
Section 2. A color includes the preliminary digit data and a layered norm
for every split homomorphism. The norm input uses doubled digits, so the
direction of a symmetric pair is exactly the full digit difference.
-/


namespace Erdos66.Radicals.Model

open Finset

variable {M : Model} {p l d k W N H K : ℕ}

abbrev Packet (M : Model) (d W l : ℕ) :=
  (Fin d → M.J → Fin 2 × Fin W) × (M.J → ZMod l)

def count (M : Model) (d W l : ℕ) : ℕ :=
  ((2 * W) ^ M.D) ^ d * l ^ M.D

namespace Expansion

def vector (E : Expansion M d l p) (ψ : M.R →+* ZMod l) (a : ZMod p) :
    Fin d → ZMod l := fun i ↦ ψ (E.g a i + E.g a i)

def delta (E : Expansion M d l p) (t r : ZMod p) : Fin d → M.R :=
  E.g (t + r) - E.g (t - r)

def direction (E : Expansion M d l p) (ψ : M.R →+* ZMod l) (t r : ZMod p) :
    Fin d → ZMod l := fun i ↦ ψ (E.delta t r i)

def packet (E : Expansion M d l p) (hW : 0 < W) (ev : M.J → M.R →+* ZMod l)
    (C : (Fin d → ZMod l) → ZMod l) (a : ZMod p) : Packet M d W l :=
  (E.pre hW a, fun j ↦ C (E.vector (ev j) a))

theorem delta_eval (E : Expansion M d l p) (t r : ZMod p) :
    E.φ (assemble l (E.delta t r)) = 2 * r := by
  unfold delta
  rw [E.diff]
  ring

theorem direction_ne [Fact p.Prime] (E : Expansion M d l p) (hp : 2 < p)
    (ev : M.J → M.R →+* ZMod l)
    (he : ∀ x, (∀ j, ev j x = 0) → ∀ b, (M.e x b : ZMod l) = 0)
    (t z : ZMod p) (hz : z ≠ 0) :
    ∃ j : M.J, E.direction (ev j) t z ≠ 0 := by
  by_contra h
  push Not at h
  have hh (i : Fin d) : E.delta t z i = 0 := by
    apply M.e.injective
    funext b
    rw [map_zero, Pi.zero_apply]
    apply small_int (p := l) _ (he _ (fun j ↦ congrFun (h j) i) b)
    rw [delta, Pi.sub_apply, map_sub, Pi.sub_apply, abs_lt]
    have ha := E.digits (t + z) i b
    have hb := E.digits (t - z) i b
    omega
  have hz' := E.delta_eval t z
  simp only [assemble, hh, mul_zero, sum_const_zero, map_zero] at hz'
  exact mul_ne_zero (two_ne p hp) hz hz'.symm

theorem vectors [Fact l.Prime] (E : Expansion M d l p) (ψ : M.R →+* ZMod l)
    (t r z : ZMod p) (A B : M.R) (hB : ψ B ≠ 0)
    (hm : E.g (t + r) + E.g (t - r) = E.g t + E.g t)
    (hv : ∀ i, B * E.delta t r i = A * E.delta t z i) :
    E.vector ψ (t + r) = E.vector ψ t + (ψ A / ψ B) • E.direction ψ t z ∧
    E.vector ψ (t - r) = E.vector ψ t - (ψ A / ψ B) • E.direction ψ t z := by
  have he (i : Fin d) : ψ A / ψ B * ψ (E.delta t z i) = ψ (E.delta t r i) := by
    rw [div_mul_eq_mul_div, div_eq_iff hB, mul_comm (ψ (E.delta t r i)),
      ← map_mul, ← map_mul, hv]
  constructor
  · funext i
    simp only [vector, direction, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    rw [← map_add, ← show E.g (t + r) i + E.g (t - r) i = E.g t i + E.g t i from congrFun hm i]
    congr 1
    rw [delta, Pi.sub_apply]
    ring
  · funext i
    simp only [vector, direction, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he]
    rw [← map_sub, ← show E.g (t + r) i + E.g (t - r) i = E.g t i + E.g t i from congrFun hm i]
    congr 1
    rw [delta, Pi.sub_apply]
    ring

theorem norm_collision [Fact p.Prime] [Fact l.Prime]
    (E : Expansion M d l p) (hps : (M.C * N) ^ M.D < p)
    (hl : 0 < l) (hlK : l ^ d ≤ K * N) (ev : M.J → M.R →+* ZMod l)
    (C : (Fin d → ZMod l) → ZMod l) (t z r : ZMod p) {A B : M.R}
    (hA : Box M.e A H) (hB : Box M.e B H)
    (hcZ : E.packet (M.bins_pos d H K) ev C (t + z) =
      E.packet (M.bins_pos d H K) ev C (t - z))
    (hcR : E.packet (M.bins_pos d H K) ev C (t + r) =
      E.packet (M.bins_pos d H K) ev C (t - r))
    (hr : (E.φ B * r) ^ 2 = (E.φ A * z) ^ 2)
    (j : M.J) (hj : ev j B ≠ 0) :
    C (E.vector (ev j) t + (ev j A / ev j B) • E.direction (ev j) t z) =
      C (E.vector (ev j) t - (ev j A / ev j B) • E.direction (ev j) t z) := by
  obtain ⟨hz, _⟩ := E.pre_eq hl (M.bins_pos d H K) (t := t)
    (a := t + z) (b := t - z) (by ring) (congrArg Prod.fst hcZ)
  obtain ⟨s, hs, hc⟩ : ∃ s : ZMod p, E.φ B * s = E.φ A * z ∧
      E.packet (M.bins_pos d H K) ev C (t + s) =
        E.packet (M.bins_pos d H K) ev C (t - s) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h | h
    · exact ⟨r, h, hcR⟩
    · exact ⟨-r, by rw [mul_neg, h, neg_neg],
        by rw [← sub_eq_add_neg, sub_neg_eq_add]; exact hcR.symm⟩
  obtain ⟨hx, hm⟩ := E.pre_eq hl (M.bins_pos d H K) (t := t)
    (a := t + s) (b := t - s) (by ring) (congrArg Prod.fst hc)
  have hφ : E.φ B * E.φ (assemble l (E.delta t s)) =
      E.φ A * E.φ (assemble l (E.delta t z)) := by
    rw [delta_eval, delta_eval, mul_left_comm _ (2 : ZMod p), hs, mul_left_comm]
  have hv := transfer E.φ hps hl hlK hA hB (x := E.delta t s) (y := E.delta t z) hx hz hφ
  obtain ⟨h1, h2⟩ := E.vectors (ev j) t s z A B hj hm hv
  rw [← h1, ← h2]
  exact congrFun (congrArg Prod.snd hc) j

end Expansion

end Erdos66.Radicals.Model
end

/- AlgebraControl -/
section
/-!
Section 2. Collision estimate for a whole family of multipliers.
The color set has size bounded by a constant times the d-th root of p.
-/


namespace Erdos66.Radicals.Model

open Finset

variable {M : Model} {p l k N H K : ℕ}

/-- The reference pair has radius z. The tested radii can be either sign of a
prescribed multiple of z. Distinct squares are tested in the auxiliary field. -/
def Controls {ι : Type} (φ : M.R →+* ZMod p) (l H k : ℕ) [Fact l.Prime]
    (C : ZMod p → ι) : Prop :=
  ∀ {I : Type} (T : Finset I) (t z : ZMod p) (r : I → ZMod p) (A B : I → M.R),
    z ≠ 0 → C (t + z) = C (t - z) →
    (∀ i ∈ T, C (t + r i) = C (t - r i)) →
    (∀ i ∈ T, Box M.e (A i) H ∧ Box M.e (B i) H) →
    (∀ i ∈ T, (φ (B i) * r i) ^ 2 = (φ (A i) * z) ^ 2) →
    (∀ ψ : M.R →+* ZMod l,
      (∀ i ∈ T, ψ (A i) ≠ 0 ∧ ψ (B i) ≠ 0) ∧
      Set.InjOn (fun i ↦ (ψ (A i) / ψ (B i)) ^ 2) (T : Set I)) →
    T.card < k

theorem controlled_packets [Fact p.Prime] [Fact l.Prime] (E : Expansion M (k ^ 2) l p)
    (hp : 2 < p) (hps : (M.C * N) ^ M.D < p) (hl : 2 < l)
    (hlK : l ^ (k ^ 2) ≤ K * N) (hs : M.Splits l) (H : ℕ) :
    ∃ C : ZMod p → Packet M (k ^ 2) (M.bins (k ^ 2) H K) l, Controls E.φ l H k C := by
  classical
  obtain ⟨ev, he⟩ := hs
  obtain ⟨C, hc⟩ := Erdos66.exists_layered_coloring l hl k
  refine ⟨E.packet (M.bins_pos _ H K) ev C, ?_⟩
  intro I T t z r A B hz hcZ hcR hbox heq hψ
  obtain ⟨j, hj⟩ := E.direction_ne hp ev he t z hz
  obtain ⟨hne, hi⟩ := hψ (ev j)
  let f := fun i ↦ ev j (A i) / ev j (B i)
  have hinj : Set.InjOn f (T : Set I) := by
    intro i h i' h' hf
    exact hi h h' (congrArg (fun x ↦ x ^ 2) hf)
  rw [← card_image_iff.mpr hinj]
  apply hc (E.vector (ev j) t) _ hj
  · intro x hx
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    exact div_ne_zero (hne i h).1 (hne i h).2
  · intro x hx y hy hxy
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    obtain ⟨i', h', rfl⟩ := mem_image.mp hy
    exact congrArg f (hi h h' hxy)
  · intro x hx
    obtain ⟨i, h, rfl⟩ := mem_image.mp hx
    exact E.norm_collision hps (by omega) hlK ev C t z (r i)
      (hbox i h).1 (hbox i h).2 hcZ (hcR i h) (heq i h) j (hne i h).2

theorem controlled_coloring [Fact p.Prime] [Fact l.Prime] (φ : M.R →+* ZMod p)
    (hp : 2 < p) (hps : (M.C * N) ^ M.D < p) (hpl : p ≤ (2 * M.C * N) ^ M.D)
    (hN : 2 ≤ N) (hl : 2 < l) (hls : 2 * (M.radius * N) < l ^ (k ^ 2))
    (hlK : l ^ (k ^ 2) ≤ K * N) (hs : M.Splits l) (H : ℕ) :
    ∃ C : ZMod p → Fin (M.count (k ^ 2) (M.bins (k ^ 2) H K) l),
      Controls φ l H k C := by
  classical
  let d := k ^ 2
  let W := M.bins d H K
  obtain ⟨E, hE⟩ := expansion φ hp hps hpl hN (by omega) hls
  obtain ⟨C, hc⟩ := controlled_packets E hp hps hl hlK hs H
  have hcard : Fintype.card (Packet M d W l) = M.count d W l := by
    simp only [Packet, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, count, D]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun a ↦ e (C a), ?_⟩
  intro I T t z r A B hz hZ hR hb he hψ
  apply hc T t z r A B hz (e.injective hZ) (fun i h ↦ e.injective (hR i h)) hb _ hψ
  rwa [hE]

def factor (M : Model) (d H K : ℕ) : ℕ :=
  (((2 * M.bins d H K) ^ M.D) ^ d) ^ d * K ^ M.D

theorem count_le {d : ℕ} (hps : (M.C * N) ^ M.D < p)
    (hlK : l ^ d ≤ K * N) (H : ℕ) :
    M.count d (M.bins d H K) l ^ d ≤ M.factor d H K * p := by
  unfold count factor
  rw [mul_pow, mul_assoc, ← pow_mul l, mul_comm M.D d, pow_mul l]
  apply Nat.mul_le_mul_left
  have hN := Nat.le_mul_of_pos_left N M.hC
  have hn : N ^ M.D ≤ p := (Nat.pow_le_pow_left hN _).trans hps.le
  exact (Nat.pow_le_pow_left hlK M.D).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hn)

end Erdos66.Radicals.Model
end

/- AlgebraFamilies -/
section
/-!
Section 2. A finite family of radicals can be dependent. We adjoin only a
maximal independent subfamily, and clear integer denominators for the rest.
-/


namespace Erdos66.Radicals

open Finset

def SquareMod (p n : ℕ) : Prop :=
  ∃ r : ZMod p, r ≠ 0 ∧ r ^ 2 = (n : ZMod p)

theorem Model.extend_split {M : Model} {p n : ℕ} [Fact p.Prime]
    (hn : NoSquare M.R n) (hp : 2 < p) (hs : M.Splits p) (hr : SquareMod p n) :
    (M.extend n hn).Splits p := by
  obtain ⟨r, hr0, hr2⟩ := hr
  obtain ⟨ev, he⟩ := hs
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  let ev' : Bool × M.J → Adjoin M.R n →+* ZMod p :=
    fun j ↦ if j.1 then qEval (ev j.2) r hr2
      else qEval (ev j.2) (-r) (by rw [neg_sq, hr2])
  refine ⟨ev', ?_⟩
  change ∀ x : Adjoin M.R n, (∀ j, ev' j x = 0) →
    ∀ b, (M.quadCoords n x b : ZMod p) = 0
  intro x hx
  have hh (j : M.J) : ev j x.re = 0 ∧ ev j x.im = 0 := by
    have ha : ev j x.re + r * ev j x.im = 0 := hx (true, j)
    have hb : ev j x.re + -r * ev j x.im = 0 := hx (false, j)
    rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hb
    rw [hb, ← two_mul] at ha
    have hi := (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h2)).resolve_left hr0
    exact ⟨by rw [hb, hi, mul_zero], hi⟩
  rintro ⟨a, b⟩
  cases a
  · exact he x.re (fun j ↦ (hh j).1) b
  · exact he x.im (fun j ↦ (hh j).2) b

variable {I : Type} (n : I → ℕ)

def Indep (s : Finset I) : Prop :=
  ∀ t ⊆ s, t.Nonempty → NoSquare ℤ (∏ i ∈ t, n i)

theorem family_tower {S : Finset I} (hS : Indep n S) (s : Finset I) (hs : s ⊆ S) :
    ∃ M : Model, ∃ v : I → M.R,
      (∀ i ∈ s, (v i) ^ 2 = (n i : M.R)) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime], 2 < p → (∀ i ∈ s, SquareMod p (n i)) → M.Splits p) ∧
      ∀ t ⊆ S, Disjoint t s → t.Nonempty → NoSquare M.R (∏ i ∈ t, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Model.integers, fun _ ↦ 0, by simp, fun p _ _ _ ↦ Model.integers_split p,
      fun t ht _ hne ↦ hS t ht hne⟩
  | @insert i s hi ih =>
    obtain ⟨hiS, hsS⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨M, v, hv, hsplit, hns⟩ := ih hsS
    have hni : NoSquare M.R (n i) := by
      simpa using hns {i} (singleton_subset_iff.mpr hiS)
        (disjoint_singleton_left.mpr hi) (singleton_nonempty _)
    let v' : I → Adjoin M.R (n i) := fun j ↦
      if j = i then QuadraticAlgebra.omega else algebraMap M.R _ (v j)
    have hve : ∀ j ∈ insert i s, v' j ^ 2 = (n j : Adjoin M.R (n i)) := by
      intro j hj'
      rcases mem_insert.mp hj' with rfl | hj
      · simp [v', generator_sq]
      · have hji : j ≠ i := by rintro rfl; exact hi hj
        rw [show v' j = algebraMap M.R _ (v j) by simp [v', hji], ← map_pow, hv _ hj,
          map_natCast]
    refine ⟨M.extend (n i) hni, v', hve, ?_, ?_⟩
    · intro p h hp hr
      exact Model.extend_split hni hp (hsplit p hp (fun j hj ↦ hr j (mem_insert_of_mem hj)))
        (hr i (mem_insert_self _ _))
    · intro t ht hd hne
      obtain ⟨hi', hd'⟩ := disjoint_insert_right.mp hd
      have hn := hns (insert i t) (insert_subset hiS ht)
        (disjoint_insert_left.mpr ⟨hi, hd'⟩) (insert_nonempty _ _)
      rw [prod_insert hi'] at hn
      exact descend hni (hns t ht hd' hne) hn

theorem maximal_indep [Fintype I] [DecidableEq I] :
    ∃ S : Finset I, Indep n S ∧ ∀ i ∉ S, ¬Indep n (insert i S) := by
  classical
  let U := (univ : Finset I).powerset.filter (Indep n)
  have memU (s : Finset I) : s ∈ U ↔ Indep n s := by simp [U]
  have hU : U.Nonempty := by
    refine ⟨∅, (memU _).mpr ?_⟩
    intro t ht hne
    exact (hne.ne_empty (Finset.subset_empty.mp ht)).elim
  obtain ⟨S, hS, hmax⟩ := U.exists_max_image Finset.card hU
  refine ⟨S, (memU _).mp hS, ?_⟩
  intro i hi hs
  have hh := hmax _ ((memU _).mpr hs)
  rw [card_insert_of_notMem hi] at hh
  omega

theorem related [DecidableEq I] {S : Finset I} (hS : Indep n S) {i : I}
    (h : ¬Indep n (insert i S)) :
    ∃ t ⊆ S, ∃ x y : ℤ, y ≠ 0 ∧ x ^ 2 = ((n i * ∏ j ∈ t, n j : ℕ) : ℤ) * y ^ 2 := by
  unfold Indep NoSquare at h
  push Not at h
  obtain ⟨t, ht, hne, x, y, hy, he⟩ := h
  have hi : i ∈ t := by
    by_contra hh
    apply hS t (fun j hj ↦ (mem_insert.mp (ht hj)).resolve_left
      (by rintro rfl; exact hh hj)) hne x y hy he
  refine ⟨t.erase i, ?_, x, y, hy, ?_⟩
  · intro j hj
    exact (mem_insert.mp (ht (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  · rwa [mul_prod_erase t n hi]

theorem family [Fintype I] (hpos : ∀ i, 0 < n i) :
    ∃ M : Model, ∃ β : I → M.R, ∃ b : I → ℤ,
      (∀ i, b i ≠ 0 ∧ β i ^ 2 = (n i : M.R) * (b i : M.R) ^ 2) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime], 2 < p → (∀ i, SquareMod p (n i)) → M.Splits p) := by
  classical
  obtain ⟨S, hS, hmax⟩ := maximal_indep n
  obtain ⟨M, v, hv, hsplit, _⟩ := family_tower n hS S (Subset.refl _)
  have hs (i : I) :
      ∃ β : M.R, ∃ b : ℤ, b ≠ 0 ∧ β ^ 2 = (n i : M.R) * (b : M.R) ^ 2 := by
    by_cases hi : i ∈ S
    · exact ⟨v i, 1, one_ne_zero, by simpa using hv i hi⟩
    obtain ⟨t, ht, x, y, hy, he⟩ := related n hS (hmax i hi)
    let N := ∏ j ∈ t, n j
    have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ (hpos j).ne')
    have hprod : (∏ j ∈ t, v j) ^ 2 = (N : M.R) := by
      unfold N
      rw [← prod_pow, Nat.cast_prod]
      exact prod_congr rfl fun j hj ↦ hv j (ht hj)
    have hx : (x : M.R) ^ 2 = (n i : M.R) * (N : M.R) * (y : M.R) ^ 2 := by
      change x ^ 2 = ((n i * N : ℕ) : ℤ) * y ^ 2 at he
      simpa only [Int.cast_pow, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        using congrArg (Int.cast : ℤ → M.R) he
    refine ⟨(x : M.R) * ∏ j ∈ t, v j, y * (N : ℤ),
      mul_ne_zero hy (Int.ofNat_ne_zero.mpr hn), ?_⟩
    rw [mul_pow, hx, hprod, Int.cast_mul, Int.cast_natCast]
    ring
  choose β b hb using hs
  exact ⟨M, β, b, hb, fun p _ hp h ↦ hsplit p hp (fun i _ ↦ h i)⟩

end Erdos66.Radicals
end

/- AlgebraRatios -/
section
/-!
Section 2. Clear denominators for a family of positive rational squared
multipliers. All size thresholds in this file depend only on that family.
-/


namespace Erdos66.Radicals

open Filter

variable {I : Type} {a b : I → ℕ} {M : Model} {p l k H : ℕ} {ι : Type}

def RatioBound (a b : I → ℕ) (k : ℕ) (C : ZMod p → ι) : Prop :=
  ∀ {J : Type} (T : Finset J) (f : J → I) (t z : ZMod p) (r : J → ZMod p),
    z ≠ 0 → C (t + z) = C (t - z) →
    (∀ i ∈ T, C (t + r i) = C (t - r i)) →
    (∀ i ∈ T, (b (f i) : ZMod p) * (r i) ^ 2 = (a (f i) : ZMod p) * z ^ 2) →
    (∀ i ∈ T, ∀ j ∈ T, a (f i) * b (f j) = a (f j) * b (f i) → i = j) →
    T.card < k

structure Coefficients (M : Model) (a b : I → ℕ) where
  A : I → M.R
  c : I → ℤ
  nc : ∀ i, c i ≠ 0
  sq : ∀ i, (A i) ^ 2 = ((a i * b i : ℕ) : M.R) * (c i : M.R) ^ 2

namespace Coefficients

def B (u : Coefficients M a b) (i : I) : M.R := (b i : M.R) * (u.c i : M.R)

def Regular (u : Coefficients M a b) (l : ℕ) : Prop :=
  (∀ i, (a i : ZMod l) ≠ 0) ∧ (∀ i, (b i : ZMod l) ≠ 0) ∧
    (∀ i, (u.c i : ZMod l) ≠ 0) ∧ ∀ i j, a i * b j < l

theorem regular [Fintype I] (u : Coefficients M a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : ∀ᶠ l : ℕ in atTop, u.Regular l := by
  have hn (n : ℕ) (h : 0 < n) : ∀ᶠ l : ℕ in atTop, (n : ZMod l) ≠ 0 := by
    filter_upwards [eventually_gt_atTop n] with l hl
    exact mt (ZMod.natCast_eq_zero_iff n l).mp (Nat.not_dvd_of_pos_of_lt h hl)
  have hc (i : I) : ∀ᶠ l : ℕ in atTop, (u.c i : ZMod l) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (u.c i).natAbs] with l hl
    exact mt (Model.small_int (by rw [abs_lt]; omega : |u.c i| < (l : ℤ))) (u.nc i)
  exact (eventually_all.mpr (fun i ↦ hn _ (ha i))).and
    ((eventually_all.mpr (fun i ↦ hn _ (hb i))).and
      ((eventually_all.mpr hc).and
        (eventually_all.mpr (fun i ↦ eventually_all.mpr (fun j ↦
          eventually_gt_atTop (a i * b j))))))

theorem bounded [Fintype I] (u : Coefficients M a b) :
    ∃ H : ℕ, ∀ i, Box M.e (u.A i) H ∧ Box M.e (u.B i) H := by
  have h (x : M.R) : ∀ᶠ H : ℕ in atTop, Box M.e x H := by
    unfold Box
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_ge_atTop (M.e x j).natAbs] with H hH
    rw [abs_le]
    omega
  exact (eventually_all.mpr (fun i ↦ (h (u.A i)).and (h (u.B i)))).exists

variable (u : Coefficients M a b)

theorem map_A_sq (φ : M.R →+* ZMod p) (i : I) :
    (φ (u.A i)) ^ 2 = (a i : ZMod p) * b i * (u.c i : ZMod p) ^ 2 := by
  rw [← map_pow, u.sq, map_mul, map_natCast, Nat.cast_mul, map_pow, map_intCast]

theorem map_B (φ : M.R →+* ZMod p) (i : I) :
    φ (u.B i) = (b i : ZMod p) * (u.c i : ZMod p) := by
  rw [B, map_mul, map_natCast, map_intCast]

theorem scale_eq (φ : M.R →+* ZMod p) (i : I) {r z : ZMod p}
    (he : (b i : ZMod p) * r ^ 2 = a i * z ^ 2) :
    (φ (u.B i) * r) ^ 2 = (φ (u.A i) * z) ^ 2 := by
  rw [mul_pow, mul_pow (φ (u.A i)), u.map_A_sq, u.map_B]
  calc
    _ = (b i : ZMod p) * (u.c i : ZMod p) ^ 2 * (b i * r ^ 2) := by ring
    _ = _ := by rw [he]; ring

theorem units [Fact l.Prime] (hr : u.Regular l) (ψ : M.R →+* ZMod l) (i : I) :
    ψ (u.A i) ≠ 0 ∧ ψ (u.B i) ≠ 0 := by
  obtain ⟨ha, hb, hc, _⟩ := hr
  constructor
  · intro h
    have h0 := u.map_A_sq ψ i
    rw [h, zero_pow (by decide : 2 ≠ 0)] at h0
    exact mul_ne_zero (mul_ne_zero (ha i) (hb i)) (pow_ne_zero 2 (hc i)) h0.symm
  · rw [u.map_B]
    exact mul_ne_zero (hb i) (hc i)

theorem map_ratio [Fact l.Prime] (hr : u.Regular l) (ψ : M.R →+* ZMod l) (i : I) :
    (ψ (u.A i) / ψ (u.B i)) ^ 2 = (a i : ZMod l) / b i := by
  rw [div_pow, u.map_A_sq, u.map_B]
  have hb := hr.2.1 i
  have hc := hr.2.2.1 i
  field_simp

theorem cross [Fact l.Prime] (hr : u.Regular l) (ψ : M.R →+* ZMod l) (i j : I)
    (he : (ψ (u.A i) / ψ (u.B i)) ^ 2 = (ψ (u.A j) / ψ (u.B j)) ^ 2) :
    a i * b j = a j * b i := by
  rw [u.map_ratio hr, u.map_ratio hr,
    div_eq_div_iff (hr.2.1 i) (hr.2.1 j), ← Nat.cast_mul, ← Nat.cast_mul] at he
  have hh := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (hr.2.2.2 i j), ZMod.val_natCast_of_lt (hr.2.2.2 j i)] at hh

theorem ratio_bound [Fact l.Prime] (hH : ∀ i, Box M.e (u.A i) H ∧ Box M.e (u.B i) H)
    (hr : u.Regular l) {φ : M.R →+* ZMod p} {C : ZMod p → ι}
    (hc : Model.Controls φ l H k C) : RatioBound a b k C := by
  intro J T f t z r hz hZ hR he hi
  apply hc T t z r (u.A ∘ f) (u.B ∘ f) hz hZ hR
  · exact fun i _ ↦ hH _
  · exact fun i h ↦ u.scale_eq φ _ (he i h)
  · intro ψ
    refine ⟨fun i _ ↦ u.units hr ψ _, ?_⟩
    intro i h j hj heq
    exact hi i h j hj (u.cross hr ψ _ _ heq)

end Coefficients

end Erdos66.Radicals
end

