import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

namespace OrderOnePell

def solution (y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n+1 =>
    let w := solution y n
    (w.1+2*(y-1)*(w.1+w.2), w.2+2*(y*w.1+(y-1)*w.2))

def F (y n : ℕ) := (solution y n).1
def G (y n : ℕ) := (solution y n).2

theorem f_succ (y n : ℕ) :
    F y (n+1) = F y n + 2*(y-1)*(F y n + G y n) := rfl

theorem g_succ (y n : ℕ) :
    G y (n+1) = G y n + 2*(y*F y n + (y-1)*G y n) := rfl

private theorem f_growth {y : ℕ} (hy : 3 ≤ y) (n : ℕ) :
    4*n+1 ≤ F y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [f_succ]
    have hh : 1 ≤ F y n + G y n := by omega
    have hm : 4 ≤ 2*(y-1) * (F y n + G y n) :=
      Nat.le_trans (show 4 ≤ 2*(y-1) by omega) (Nat.le_mul_of_pos_right _ hh)
    omega

private theorem shift {y : ℕ} (hy : 1 ≤ y) (h i : ℕ) :
    F y (2*h+1+i) =
     (y*(F y h)^2+(y-1)*(G y h)^2)*F y i + 2*(y-1)*F y h*G y h*G y i ∧
    G y (2*h+1+i) =
     (y*(F y h)^2+(y-1)*(G y h)^2)*G y i + 2*y*F y h*G y h*F y i := by
  induction h with
  | zero =>
    rw [show 2*0+1+i = i+1 by omega, f_succ y i, g_succ y i,
      show F y 0 = 1 by rfl, show G y 0 = 1 by rfl]
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hy
    rw [Nat.add_sub_cancel_left]
    constructor <;> ring
  | succ h ih =>
    rw [show 2*(h+1)+1+i = (2*h+1+i)+1+1 by omega,
      f_succ y (2*h+1+i+1), g_succ y (2*h+1+i+1),
      f_succ y (2*h+1+i), g_succ y (2*h+1+i), ih.1, ih.2, f_succ y h, g_succ y h]
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hy
    rw [Nat.add_sub_cancel_left]
    constructor <;> ring

private theorem f_dvd {y : ℕ} (hy : 1 ≤ y) (h k : ℕ) :
    F y h ∣ F y (h + (2*h+1)*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show h + (2*h+1)*(k+1) = 2*h+1+(h+(2*h+1)*k) by ring,
      (shift hy h (h+(2*h+1)*k)).1]
    exact dvd_add (dvd_mul_of_dvd_right ih _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)

private theorem congruence {y p : ℕ} (hy : 1 ≤ y) (hpy : p ∣ y) (n : ℕ) :
    3 * (-1 : ZMod (p^2))^n * F y n =
      (2*(n : ZMod (p^2))+1)*(3-2*n*(n+1)*y) ∧
    3 * (-1 : ZMod (p^2))^n * G y n = 3-6*n*(n+1)*y := by
  have hz : (y : ZMod (p^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd hpy _
  induction n with
  | zero =>
    rw [show F y 0 = 1 by rfl, show G y 0 = 1 by rfl]
    simp
  | succ n ih =>
    obtain ⟨hf, hg⟩ := ih
    let c := 3 * (-1 : ZMod (p^2))^n
    have ef : 3 * (-1 : ZMod (p^2))^(n+1) * F y (n+1) =
        -(c * F y n + 2*(y-1 : ZMod (p^2))*(c * F y n+c * G y n)) := by
      rw [f_succ, pow_succ (-1 : ZMod (p^2)) n]
      simp only [c, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hy, Nat.cast_one]
      ring
    have eg : 3 * (-1 : ZMod (p^2))^(n+1) * G y (n+1) =
        -(c * G y n + 2*((y : ZMod (p^2))*(c*F y n) + (y-1 : ZMod (p^2))*(c*G y n))) := by
      rw [g_succ, pow_succ (-1 : ZMod (p^2)) n]
      simp only [c, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hy, Nat.cast_one]
      ring
    simp only [c] at ef eg
    rw [ef, eg, hf, hg, Nat.cast_succ]
    constructor <;> apply sub_eq_zero.mp <;> ring_nf <;> simp [hz]

private theorem prime_restrict {y p n : ℕ} (hy : 1 ≤ y) (hpy : p ∣ y)
    (hp : p.Prime) (h5 : 5 ≤ p) (hd : p ∣ F y n) :
    p ∣ 2*n+1 ∧ (p^2 ∣ F y n → p^2 ∣ 2*n+1) := by
  have h3 : ¬ p ∣ 3 := by
    intro hh
    have := Nat.le_of_dvd (by decide : 0 < 3) hh
    omega
  have h0 {t : ℕ} (ht : p ∣ t) : (p : ZMod (p^2)) * t = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq]
    exact Nat.mul_dvd_mul_left p ht
  have hcon := (congruence hy hpy n).1
  have h1 : p ∣ 2*n+1 := by
    have hh : (p : ZMod (p^2)) * (3 * (2*n+1)) = 0 := by
      calc
        _ = (p : ZMod (p^2)) * ((2*n+1)*(3-2*n*(n+1)*y))
             + (2*n+1)*(2*n*(n+1))*((p : ZMod (p^2))*y) := by ring
        _ = 3 * (-1 : ZMod (p^2))^n * ((p : ZMod (p^2))*F y n) := by
          rw [← hcon, h0 hpy]
          ring
        _ = 0 := by rw [h0 hd, mul_zero]
    have h2 : p^2 ∣ p*(3*(2*n+1)) := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hh
    rw [sq] at h2
    exact (hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos h2)).resolve_left h3
  refine ⟨h1, fun hf => ?_⟩
  have hz : ((2 : ZMod (p^2))*n+1)*y = 0 := by
    have hh : p^2 ∣ (2*n+1)*y := by rw [sq]; exact Nat.mul_dvd_mul h1 hpy
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hh
  have he : (3 : ZMod (p^2)) * (2*n+1) = 0 := by
    calc
      _ = ((2 : ZMod (p^2))*n+1)*(3-2*n*(n+1)*y)
           + 2*n*(n+1)*(((2 : ZMod (p^2))*n+1)*y) := by ring
      _ = 0 := by rw [← hcon, (ZMod.natCast_eq_zero_iff _ _).mpr hf, hz]; ring
  have hh : p^2 ∣ 3*(2*n+1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using he
  exact (hp.coprime_iff_not_dvd.mpr h3).pow_left 2 |>.dvd_of_dvd_mul_left hh

theorem no_power {y p n k : ℕ} (hy : 3 ≤ y) (hpy : p ∣ y)
    (hp : p.Prime) (h5 : 5 ≤ p) (he : F y n = p^k) : n = 0 := by
  by_contra hn
  have hk : k ≠ 0 := by
    intro hh
    rw [hh, pow_zero] at he
    have := f_growth hy n
    omega
  have hy1 : 1 ≤ y := by omega
  have hd : p ∣ F y n := by rw [he]; exact dvd_pow_self p hk
  have hdiv := (prime_restrict hy1 hpy hp h5 hd).1
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hdiv
  have haodd : Odd a := by
    rcases Nat.even_or_odd a with hh'|hh'
    · obtain ⟨v,hv⟩ := hh'
      rw [hv, mul_add] at ha
      omega
    · exact hh'
  obtain ⟨b, hb⟩ := haodd
  have hn' : n = h+(2*h+1)*b := by
    rw [hh, hb] at ha
    nlinarith only [ha]
  have hd' : F y h ∣ p^k := by
    rw [← he, hn']
    exact f_dvd hy1 h b
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow hp).mp hd'
  have hbig : p < F y h := by
    have := f_growth hy h
    omega
  have hl2 : 2 ≤ l := by
    by_contra! hh'
    have hle := Nat.pow_le_pow_right hp.pos (show l ≤ 1 by omega)
    rw [pow_one] at hle
    omega
  have hsq : p^2 ∣ F y h := by rw [hl]; exact pow_dvd_pow p hl2
  have hd1 : p ∣ F y h := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
  have hmm := (prime_restrict hy1 hpy hp h5 hd1).2 hsq
  rw [← hh, sq] at hmm
  have := Nat.le_of_dvd hp.pos hmm
  nlinarith

theorem descent {y t z : ℕ} (hy : 3 ≤ y)
    (hpell : y*t^2 = (y-1)*z^2 + 1) :
    ∃ n, t = F y n ∧ z = G y n := by
  induction t using Nat.strong_induction_on generalizing z with
  | ind t ih =>
    have hy1 : y = (y-1)+1 := by omega
    have hw : 2 ≤ y-1 := by omega
    have ht0 : 0 < t := by
      by_contra! hh
      have he : t = 0 := by omega
      rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at hpell
      omega
    have ht : t ≤ z := by
      by_contra! hh
      have hh2 := Nat.pow_le_pow_left (show z+1 ≤ t by omega) 2
      have hhh := Nat.mul_le_mul_left (y-1) hh2
      have heq : y*t^2 = (y-1)*t^2 + t^2 := by
        calc
          _ = ((y-1)+1)*t^2 := congrArg (fun a => a*t^2) hy1
          _ = _ := by ring
      nlinarith
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    have heq : y*t^2 = (y-1)*t^2 + t^2 := by
      calc
        _ = ((y-1)+1)*t^2 := congrArg (fun a => a*t^2) hy1
        _ = _ := by ring
    rw [heq] at hpell
    by_cases hk : k = 0
    · subst k
      rw [add_zero, Nat.add_right_inj] at hpell
      have hh : t = 1 := by nlinarith
      exact ⟨0, hh, by rw [add_zero]; exact hh⟩
    have hkpos : 0 < k := by omega
    have hlt : 2*(y-1)*k < t := by
      by_contra! hle
      have ha := Nat.mul_le_mul_right t hle
      nlinarith only [hpell, ha, Nat.zero_le ((y-1)*k^2)]
    let a := t - 2*(y-1)*k
    have ha : 0 < a := by dsimp [a]; omega
    have hd : t = a + 2*(y-1)*k := by dsimp [a]; omega
    have had : a < t := by
      have hpos : 0 < 2*(y-1)*k := by positivity
      omega
    have ham : a*t = (y-1)*k^2+1 := by
      nlinarith only [hpell, congrArg (fun b => b*t) hd]
    have hak : a < k := by
      by_contra! hle
      have he := Nat.mul_le_mul_right t hle
      have hh := Nat.mul_le_mul_right k hlt.le
      have hh2 : 2 ≤ (y-1)*k^2 := Nat.le_trans hw (Nat.le_mul_of_pos_right _ (by positivity))
      nlinarith only [ham, he, hh, hh2]
    obtain ⟨b, hkb⟩ := Nat.exists_eq_add_of_le hak.le
    have hpell' : y*a^2 = (y-1)*b^2+1 := by
      have hh : y*a^2 = (y-1)*a^2+a^2 := by
        calc
          _ = ((y-1)+1)*a^2 := congrArg (fun j => j*a^2) hy1
          _ = _ := by ring
      rw [hd,hkb] at ham
      nlinarith only [ham, hh]
    obtain ⟨n, hn, hn'⟩ := ih a had hpell'
    refine ⟨n+1, ?_, ?_⟩
    · rw [f_succ, ← hn, ← hn', ← hkb]
      exact hd
    · rw [g_succ, ← hn, ← hn', hd, hkb]
      have hh : y*a = (y-1)*a+a := by
        calc
          _ = ((y-1)+1)*a := congrArg (fun j => j*a) hy1
          _ = _ := by ring
      nlinarith only [hh]

private theorem mod_prime {y p : ℕ} (hy : 1 ≤ y) (hpy : p ∣ y) (n : ℕ) :
    (-1 : ZMod p)^n * F y n = 2*n+1 ∧
    (-1 : ZMod p)^n * G y n = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hpy
  induction n with
  | zero =>
    rw [show F y 0 = 1 by rfl, show G y 0 = 1 by rfl]
    simp
  | succ n ih =>
    obtain ⟨hf, hg⟩ := ih
    rw [f_succ, g_succ, pow_succ]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hy, hz,
      Nat.cast_succ]
    constructor
    · calc
        _ = (-1 : ZMod p)^n * F y n + 2*((-1 : ZMod p)^n * G y n) := by ring
        _ = _ := by rw [hf, hg]; ring
    · convert hg using 1
      ring

private theorem third {n : ℕ} :
    F 3 (1+3*n) = 9 * F 243 n ∧ G 3 (1+3*n) = 11 * G 243 n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have ⟨hf,hg⟩ := shift (y := 3) (by decide) 1 (1+3*n)
    rw [show 1+3*(n+1) = 2*1+1+(1+3*n) by omega]
    rw [ih.1, ih.2, show F 3 1 = 9 by rfl, show G 3 1 = 11 by rfl] at hf hg
    rw [f_succ 243, g_succ 243]
    omega


private theorem index_three {y n e : ℕ} (hy : 3 ≤ y) (hpy : 3 ∣ y)
    (hn : n ≠ 0) (he : F y n = 3^e) : ∃ b, n = 1+3*b := by
  have he0 : e ≠ 0 := by
    intro he0
    rw [he0, pow_zero] at he
    have := f_growth hy n
    omega
  have hd : 3 ∣ F y n := by rw [he]; exact dvd_pow_self _ he0
  have hc := (mod_prime (by omega : 1 ≤ y) hpy n).1
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero] at hc
  have hd' : 3 ∣ 2*n+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hc.symm
  exact ⟨n / 3, by omega⟩

private theorem no_three_power {y n e : ℕ} (hy : 3 ≤ y) (h9 : 9 ∣ y)
    (he : F y n = 3^e) : n = 0 := by
  by_contra hn
  obtain ⟨b, hb⟩ := index_three hy (dvd_trans (by decide : 3 ∣ 9) h9) hn he
  have hd : F y 1 ∣ 3^e := by
    rw [← he, hb]
    exact f_dvd (by omega : 1 ≤ y) 1 b
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
  have h1 : F y 1 = 4*y-3 := by
    rw [f_succ y 0, show F y 0 = 1 by rfl, show G y 0 = 1 by rfl]
    omega
  have hl2 : 2 ≤ l := by
    by_contra! hh
    have hle := Nat.pow_le_pow_right (by decide : 0 < 3) (show l ≤ 1 by omega)
    rw [pow_one] at hle
    omega
  have hsq : 9 ∣ F y 1 := by rw [hl]; exact pow_dvd_pow 3 hl2
  omega

private theorem three_power {n e : ℕ} (he : F 3 n = 3^e) :
    n = 0 ∨ n = 1 := by
  by_cases hn : n = 0
  · exact Or.inl hn
  obtain ⟨b, hb⟩ := index_three (by decide : 3 ≤ 3) (by decide) hn he
  rw [hb, (third (n := b)).1] at he
  have hd : F 243 b ∣ 3^e := by rw [← he]; exact dvd_mul_left _ _
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
  have := no_three_power (by decide : 3 ≤ 243) (by decide) hl
  right
  omega

theorem square_forces_exception {p L k : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hL : 0 < L) (hk : 0 < k) :
    IsSquare (∑ i ∈ Finset.range (2*k+1), (p^L)^i) → p = 3 ∧ L = 1 ∧ k = 2 := by
  rintro ⟨z,hz⟩
  let y := p^L
  have hy : 3 ≤ y := le_trans (show 3 ≤ p by omega) (Nat.le_self_pow hL.ne' _)
  have hpy : p ∣ y := dvd_pow_self p hL.ne'
  have hsum : (y-1)*(∑ i ∈ Finset.range (2*k+1), y^i)+1 = y^(2*k+1) := by
    have he : y - 1 + 1 = y := Nat.sub_add_cancel (by omega)
    rw [mul_comm]
    simpa only [he] using geom_sum_mul_add (y-1) (2*k+1)
  change (∑ i ∈ Finset.range (2*k+1), y^i) = z*z at hz
  rw [hz, ← sq, pow_succ' y (2*k), mul_comm 2 k, pow_mul] at hsum
  obtain ⟨n, ht, _⟩ := descent hy hsum.symm
  have hpow : F y n = p^(L*k) := by rw [← ht, pow_mul]
  have hn : n ≠ 0 := by
    intro he
    rw [he, show F y 0 = 1 by rfl] at ht
    have := Nat.le_self_pow hk.ne' y
    omega
  have hp3 : p = 3 := by
    by_contra hh
    have h5 : 5 ≤ p := by
      have hne : p ≠ 4 := by intro he; rw [he] at hp; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    exact hn (no_power hy hpy hp h5 hpow)
  subst p
  have hL1 : L = 1 := by
    by_contra hh
    have h9 : 9 ∣ y := pow_dvd_pow 3 (by omega : 2 ≤ L)
    exact hn (no_three_power hy h9 hpow)
  subst L
  have hn1 := (three_power hpow).resolve_left hn
  rw [hn1, show F y 1 = 3^2 by rfl] at ht
  exact ⟨rfl, rfl, Nat.pow_right_injective (a := 3) (by decide) ht⟩

end OrderOnePell

namespace OrderOneLayers

open Finset

def block (x m : ℕ) := ∑ i ∈ Finset.range m, x^i

private theorem block_pos {x m : ℕ} (hm : 0 < m) : 0 < block x m := by
  apply lt_of_lt_of_le (show 0 < x^0 by simp)
  exact Finset.single_le_sum (f := fun i : ℕ => x^i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr hm)

private theorem block_eq {x : ℕ} (hx : 1 ≤ x) (m : ℕ) :
    block x m * (x-1) + 1 = x^m := by
  simpa only [block, Nat.sub_add_cancel hx] using geom_sum_mul_add (x-1) m

private theorem split {x : ℕ} (hx : 1 < x) (m n : ℕ) :
    block x (m*n) = block x m * block (x^m) n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x-1 by omega)
  have hm := block_eq hx.le m
  have he : block x m * (x-1) = x^m-1 := by omega
  have hmn := block_eq hx.le (m*n)
  have hpow := block_eq (show 1 ≤ x^m from pow_pos (by omega : 0 < x) m) n
  rw [pow_mul] at hmn
  rw [mul_right_comm, he, mul_comm (x^m-1)]
  omega

private theorem twice_geom {R : Type*} [CommRing R] (d : R) (hd : d ^ 2 = 0) (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, (1 + d) ^ i) =
      2 * (m : R) + (m : R) * ((m : R) - 1) * d := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [geom_sum_succ, mul_add, mul_left_comm, ih, Nat.cast_succ]
    apply sub_eq_zero.mp
    calc
      _ = (k : R) * ((k : R) - 1) * d ^ 2 := by ring
      _ = 0 := by rw [hd, mul_zero]

private theorem geom_not_sq {y q : ℕ} (hq : q.Prime) (hodd : Odd q) (hy : 1 ≤ y)
    (hone : (y : ZMod q) = 1) :
    ¬ q ^ 2 ∣ ∑ i ∈ Finset.range q, y ^ i := by
  intro h
  have hdiv : q ∣ y - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hy, Nat.cast_one, hone, sub_self]
  obtain ⟨k, hk⟩ := hdiv
  have he : y = 1 + q * k := by omega
  have hz : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have heq := twice_geom ((q : ZMod (q ^ 2)) * k) (by rw [mul_pow, hz, zero_mul]) q
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [he, Nat.cast_sum] at hzero
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hzero
  rw [hzero, mul_zero] at heq
  have htail : (q : ZMod (q ^ 2)) * (q - 1) * (q * k) = 0 := by
    rw [mul_mul_mul_comm, ← sq, hz, zero_mul]
  rw [htail, add_zero] at heq
  have hd : q ^ 2 ∣ q * 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    exact heq.symm
  rw [sq] at hd
  have ht := (Nat.dvd_of_mul_dvd_mul_left hq.pos hd)
  have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
  exact (by decide : ¬ Odd 2) (h2 ▸ hodd)

private theorem factor_one {x q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hx : 1 ≤ x) (h : (x : ZMod q) = 1) :
    (block x q).factorization q = 1 := by
  have hd : q ∣ block x q := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [block, h]
  have hs : ¬ q^2 ∣ block x q := geom_not_sq hq hodd hx h
  have hne : block x q ≠ 0 := (block_pos hq.pos).ne'
  have hlt := hq.factorization_pos_of_dvd hne hd
  have hle : ¬ 2 ≤ (block x q).factorization q :=
    fun hh => hs ((hq.pow_dvd_iff_le_factorization hne).mpr hh)
  omega

private theorem factor_two {x q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hx : 1 < x) (h : (x : ZMod q) = 1) :
    (block x (q*q)).factorization q = 2 := by
  rw [split hx, Nat.factorization_mul (block_pos hq.pos).ne' (block_pos hq.pos).ne',
    Finsupp.add_apply, factor_one hq hodd hx.le h,
    factor_one hq hodd (pow_pos (by omega : 0 < x) q) (by rw [Nat.cast_pow,h,one_pow])]

private theorem cast_block {x m r : ℕ} (hd : r ∣ block x m) :
    (∑ i ∈ Finset.range m, (x : ZMod r)^i) = 0 := by
  simpa [block] using (ZMod.natCast_eq_zero_iff (block x m) r).mpr hd

private theorem head_dvd {x m r : ℕ} (hd : r ∣ block x m) :
    (x : ZMod r)^m = 1 := by
  rw [← sub_eq_zero, ← geom_sum_mul, cast_block hd, zero_mul]

private theorem high_head {y q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hne : r ≠ q) (hd : r ∣ block y (q*q)) :
    (y : ZMod r) ≠ 1 ∧ q ∣ orderOf (y : ZMod r) ∧ q ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hy := head_dvd hd
  have h1 : (y : ZMod r) ≠ 1 := by
    intro he
    have hmul : r ∣ q*q := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [he] using cast_block hd
    have hq' : r ∣ q := (hr.dvd_mul.mp hmul).elim id id
    exact hne ((Nat.prime_dvd_prime_iff_eq hr hq).mp hq')
  have h0 : (y : ZMod r) ≠ 0 := by
    intro he
    rw [he, zero_pow (Nat.mul_ne_zero hq.ne_zero hq.ne_zero)] at hy
    exact zero_ne_one hy
  have hd1 := orderOf_dvd_iff_pow_eq_one.mpr hy
  have hd2 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h0)
  suffices h : q ∣ orderOf (y : ZMod r) from ⟨h1,h,h.trans hd2⟩
  rw [← sq] at hd1
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow hq).mp hd1
  have hl0 : l ≠ 0 := by
    intro he
    rw [he,pow_zero] at hl
    exact h1 (orderOf_eq_one_iff.mp hl)
  rw [hl]
  exact dvd_pow_self q hl0

private theorem odd_block {x q L : ℕ} (hx : x.Prime) (hx3 : 3 ≤ x) (hq : q.Prime)
    (hq3 : 3 ≤ q) (hodd : Odd q) (ho : (x : ZMod q) = 1) (hl : 0 < L) :
    ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ (r = q ∨ q ∣ r-1) ∧
       Odd ((block x (L*q)).factorization r) := by
  by_cases hqq : q ∣ L
  · obtain ⟨K, hK⟩ := hqq
    have hk : 0 < K := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hK; omega)
    have hmul : L*q = K*(q*q) := by rw [hK]; ring
    have he : ¬ IsSquare (block (x^K) (q*q)) := by
      obtain ⟨k, hk'⟩ := hodd.mul hodd
      have h9 : 9 ≤ q*q := Nat.mul_le_mul hq3 hq3
      rw [hk']
      intro hs
      have h2 := (OrderOnePell.square_forces_exception hx hx3 hk
        (show 0 < k by omega) hs).2.2
      omega
    rw [Nat.isSquare_iff_even_factorization] at he
    push Not at he
    obtain ⟨r, hr, hrf⟩ := he
    have hrne : r ≠ q := by
      intro hh
      subst r
      apply Nat.not_even_iff_odd.mpr hrf
      rw [factor_two hq hodd (one_lt_pow₀ hx.one_lt hk.ne') (by rw [Nat.cast_pow,ho,one_pow])]
      exact even_two
    have hd : r ∣ block (x^K) (q*q) := by
      by_contra hn
      exact (Nat.not_even_iff_odd.mpr hrf) (by rw [Nat.factorization_eq_zero_of_not_dvd hn]; exact ⟨0,rfl⟩)
    obtain ⟨h1, _, hq1⟩ := high_head hq hr hrne hd
    have hr2 := hr.two_le
    have hr3 : 3 ≤ r := by
      have := Nat.le_of_dvd (by omega : 0 < r-1) hq1
      omega
    have hn : ¬ r ∣ block x K := by
      intro hh
      exact h1 (by rw [Nat.cast_pow]; exact head_dvd hh)
    refine ⟨r, hr, hr3, Or.inr hq1, ?_⟩
    rw [hmul, split hx.one_lt, Nat.factorization_mul (block_pos hk).ne'
      (block_pos (Nat.mul_pos hq.pos hq.pos)).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, zero_add]
    exact hrf
  · have hn : ¬ q ∣ block x L := by
      intro hh
      apply hqq
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [ho] using cast_block hh
    refine ⟨q,hq,hq3,Or.inl rfl,?_⟩
    rw [split hx.one_lt, Nat.factorization_mul (block_pos hl).ne'
       (block_pos hq.pos).ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn,
       zero_add, factor_one hq hodd (pow_pos hx.pos L) (by rw [Nat.cast_pow,ho,one_pow])]
    exact odd_one


private theorem sigma_pow {p a : ℕ} (hp : p.Prime) :
    (p ^ a).divisors.sum id = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  simpa [ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := a) hp)

theorem sigma_dvd_iff_index {p q a : ℕ} (hp : p.Prime)
    (h : (p : ZMod q) = 1) :
    q ∣ (p ^ a).divisors.sum id ↔ q ∣ a + 1 := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  rw [sigma_pow hp, Nat.cast_sum]
  simp [h]

theorem order_one_edge_iff {p q a : ℕ} (hp : p.Prime) :
    (q ∣ (p ^ a).divisors.sum id ∧ orderOf (p : ZMod q) = 1) ↔
      ((p : ZMod q) = 1 ∧ q ∣ a + 1) := by
  rw [orderOf_eq_one_iff]
  exact ⟨fun ⟨d, h⟩ => ⟨h, (sigma_dvd_iff_index hp h).1 d⟩,
    fun ⟨h, d⟩ => ⟨(sigma_dvd_iff_index hp h).2 d, h⟩⟩


/-- The witness need not have its target in the retained support. -/
def witnessed (n q : ℕ) : Prop :=
  ∃ x ∈ n.primeFactors, q ∣ x - 1 ∧ q ∣ n.factorization x + 1

noncomputable def labels (n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter (witnessed n)

theorem mem_labels {n q : ℕ} :
    q ∈ labels n ↔ q ∈ n.primeFactors ∧ witnessed n q := by
  classical
  simp [labels]

private theorem smaller {x q : ℕ} (hx : x.Prime) (h : q ∣ x - 1) : q < x := by
  have hx2 := hx.two_le
  have := Nat.le_of_dvd (show 0 < x - 1 by omega) h
  omega

private theorem cast_one {x q : ℕ} (hx : x.Prime) :
    (x : ZMod q) = 1 ↔ q ∣ x - 1 := by
  have h := hx.one_lt
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one,
    sub_eq_zero]

theorem official_labels (n : ℕ) :
    (by
      classical
      exact
        let sigma := fun m : ℕ => m.divisors.sum id
        let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
          p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
        let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
        let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
          n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
            0 < degree p q ∧ degree p q ≤ D ∧ choose p q
        targets 1 n (fun _ _ => True) : Finset ℕ) = labels n := by
  classical
  ext q
  simp only [Finset.mem_filter, mem_labels, witnessed]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x, ⟨hx, _, hdiv⟩, hpos, hle, _⟩
    have hp := Nat.prime_of_mem_primeFactors hx
    obtain ⟨hone, hm⟩ := (order_one_edge_iff hp).mp ⟨hdiv, by omega⟩
    exact ⟨x, hx, (cast_one hp).mp hone, hm⟩
  · rintro ⟨x, hx, hd, hm⟩
    have hp := Nat.prime_of_mem_primeFactors hx
    obtain ⟨hs, ho⟩ := (order_one_edge_iff (a := n.factorization x) hp).mpr
      ⟨(cast_one hp).mpr hd, hm⟩
    exact ⟨x, ⟨hx, (smaller hp hd).ne', hs⟩, by omega, by omega, trivial⟩




def row (n x : ℕ) : ℕ := (x ^ n.factorization x).divisors.sum id

def repeated (n r : ℕ) : Prop :=
  ∃ i ∈ n.primeFactors, ∃ j ∈ n.primeFactors, i ≠ j ∧ r ∣ row n i ∧ r ∣ row n j

noncomputable def exceptional (n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter fun r => Odd (n.factorization r) ∨ repeated n r

private theorem odd_column {n r x : ℕ} (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hr : r.Prime) (hr3 : 3 ≤ r)
    (ho : Odd ((row n x).factorization r)) : r ∈ exceptional n := by
  classical
  have hn0 := hn.2.ne'
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have ht : ∏ i ∈ n.primeFactors, row n i = 2*n := by
    rw [← hs, Nat.sum_divisors hn0]
    exact Finset.prod_congr rfl fun _ hi => sigma_pow (Nat.prime_of_mem_primeFactors hi)
  have hf : ∀ i ∈ n.primeFactors, row n i ≠ 0 := by
    intro i hi
    unfold row
    rw [sigma_pow (Nat.prime_of_mem_primeFactors hi)]
    exact (block_pos (Nat.succ_pos _)).ne'
  have h2 : r ≠ 2 := by omega
  have heq : ∑ i ∈ n.primeFactors, (row n i).factorization r = n.factorization r := by
    rw [← Nat.factorization_prod_apply hf, ht, Nat.factorization_mul (by decide) hn0,
      Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_of_ne h2, zero_add]
  have hd : r ∣ row n x := by
    by_contra hh
    rw [Nat.factorization_eq_zero_of_not_dvd hh] at ho
    exact (by decide : ¬ Odd 0) ho
  have hrn : 1 ≤ n.factorization r := by
    rw [← heq]
    exact (hr.factorization_pos_of_dvd (hf x hx) hd).trans_le
      (Finset.single_le_sum (f := fun i => (row n i).factorization r)
        (fun _ _ => Nat.zero_le _) hx)
  have hmem := hr.mem_primeFactors ((hr.dvd_iff_one_le_factorization hn0).mpr hrn) hn0
  apply Finset.mem_filter.mpr
  refine ⟨hmem, ?_⟩
  by_cases hm : repeated n r
  · exact Or.inr hm
  left
  have hsingle : ∑ i ∈ n.primeFactors, (row n i).factorization r =
      (row n x).factorization r := by
    apply Finset.sum_eq_single_of_mem x hx
    intro i hi hne
    exact Nat.factorization_eq_zero_of_not_dvd (fun hi' => hm ⟨i,hi,x,hx,hne,hi',hd⟩)
  rw [← heq, hsingle]
  exact ho

theorem assigned {n q : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hq : q ∈ labels n) :
    ∃ r ∈ exceptional n, r = q ∨ q ∣ r-1 := by
  obtain ⟨hq', x, hx, hxq, hqm⟩ := mem_labels.mp hq
  have px := Nat.prime_of_mem_primeFactors hx
  have pq := Nat.prime_of_mem_primeFactors hq'
  have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq')
  have hq3 : 3 ≤ q := by
    have h2 := pq.two_le
    have hne : q ≠ 2 := by intro he; subst q; exact (by decide : ¬ Odd 2) hodd
    omega
  have hlt := smaller px hxq
  obtain ⟨L,hL⟩ := hqm
  have hl : 0 < L := by
    by_contra! hh
    rw [show L = 0 by omega, mul_zero] at hL
    omega
  obtain ⟨r,hr,hr3,ha,hval⟩ := odd_block px (by omega) pq hq3 hodd
    ((cast_one px).mpr hxq) hl
  have heq : row n x = block x (L*q) := by
    unfold row
    rw [sigma_pow px, hL, mul_comm q]
    rfl
  rw [← heq] at hval
  exact ⟨r, odd_column hn hx hr hr3 hval, ha⟩

theorem label_bound {n : ℕ} (ho : Odd n) (hn : n.Perfect) :
    (labels n).card ≤ ∑ r ∈ exceptional n, ((r-1).primeFactors.card + 1) := by
  classical
  let sets : ℕ → Finset ℕ := fun r => insert r (r-1).primeFactors
  have hsub : labels n ⊆ (exceptional n).biUnion sets := by
    intro q hq
    obtain ⟨r,hr,h⟩ := assigned ho hn hq
    apply Finset.mem_biUnion.mpr
    refine ⟨r, hr, Finset.mem_insert.mpr ?_⟩
    rcases h with hh|hh
    · exact Or.inl hh.symm
    · have hh2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).two_le
      exact Or.inr ((Nat.prime_of_mem_primeFactors (mem_labels.mp hq).1).mem_primeFactors hh
        (by omega))
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum fun r _ => Finset.card_insert_le _ _

theorem target_bound {n : ℕ} (ho : Odd n) (hn : n.Perfect) :
    (by
      classical
      exact
        let sigma := fun m : ℕ => m.divisors.sum id
        let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
          p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
        let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
        let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
          n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
            0 < degree p q ∧ degree p q ≤ D ∧ choose p q
        targets 1 n (fun _ _ => True) : Finset ℕ).card ≤ ∑ r ∈ exceptional n, ((r-1).primeFactors.card + 1) := by
  rw [official_labels]
  exact label_bound ho hn


private theorem lift_order {r q K j : ℕ} {y : ZMod r} (hq : q.Prime)
    (hd : q^j ∣ K) (h : q ∣ orderOf (y^K)) :
    q^(j+1) ∣ orderOf y := by
  induction j generalizing K y with
  | zero =>
    rw [pow_one]
    exact h.trans (orderOf_pow_dvd K)
  | succ j ih =>
    rw [pow_succ'] at hd
    obtain ⟨L,hL⟩ := hd
    rw [hL, mul_assoc, pow_mul] at h
    have hv := ih (dvd_mul_right _ _) h
    have hm : q ∣ orderOf y :=
      (dvd_pow_self q (Nat.succ_ne_zero j)).trans (hv.trans (orderOf_pow_dvd q))
    rw [orderOf_pow_of_dvd hq.ne_zero hm] at hv
    rw [pow_succ']
    exact (mul_dvd_mul_left q hv).trans (by rw [Nat.mul_div_cancel' hm])

private theorem outer {x q K j : ℕ} (hx : x.Prime) (hx3 : 3 ≤ x) (hq : q.Prime)
    (hq3 : 3 ≤ q) (hodd : Odd q) (ho : (x : ZMod q) = 1) (hk : 0 < K)
    (hpow : q^j ∣ K) :
    ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ r ≠ q ∧ q^(j+1) ∣ r-1 ∧ ¬ r ∣ block x K ∧
      Odd ((block x (K*(q*q))).factorization r) := by
  have he : ¬ IsSquare (block (x^K) (q*q)) := by
    obtain ⟨k, hk'⟩ := hodd.mul hodd
    have h9 : 9 ≤ q*q := Nat.mul_le_mul hq3 hq3
    rw [hk']
    intro hs
    have h2 := (OrderOnePell.square_forces_exception hx hx3 hk
      (show 0 < k by omega) hs).2.2
    omega
  rw [Nat.isSquare_iff_even_factorization] at he
  push Not at he
  obtain ⟨r, hr, hrf⟩ := he
  have hrne : r ≠ q := by
    intro hh
    subst r
    apply Nat.not_even_iff_odd.mpr hrf
    rw [factor_two hq hodd (one_lt_pow₀ hx.one_lt hk.ne') (by rw [Nat.cast_pow,ho,one_pow])]
    exact even_two
  have hd : r ∣ block (x^K) (q*q) := by
    by_contra hn
    exact (Nat.not_even_iff_odd.mpr hrf) (by rw [Nat.factorization_eq_zero_of_not_dvd hn]; exact ⟨0,rfl⟩)
  obtain ⟨h1, horder, hq1⟩ := high_head hq hr hrne hd
  have hr2 := hr.two_le
  have hr3 : 3 ≤ r := by
    have := Nat.le_of_dvd (by omega : 0 < r-1) hq1
    omega
  have hn : ¬ r ∣ block x K := by
    intro hh
    exact h1 (by rw [Nat.cast_pow]; exact head_dvd hh)
  have hp : q^(j+1) ∣ r-1 := by
    let : Fact r.Prime := ⟨hr⟩
    rw [Nat.cast_pow] at horder
    have h0 : (x : ZMod r) ≠ 0 := by
      intro hh
      have ht := head_dvd hd
      rw [Nat.cast_pow, hh, zero_pow hk.ne', zero_pow (Nat.mul_ne_zero hq.ne_zero hq.ne_zero)]
        at ht
      exact zero_ne_one ht
    exact (lift_order hq hpow horder).trans
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0))
  refine ⟨r, hr, hr3, hrne, hp, hn, ?_⟩
  rw [split hx.one_lt, Nat.factorization_mul (block_pos hk).ne'
    (block_pos (Nat.mul_pos hq.pos hq.pos)).ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, zero_add]
  exact hrf

private theorem persists {x K q r : ℕ} (hx : x.Prime) (hk : 0 < K) (hq : q.Prime)
    (hr : r.Prime) (hne : r ≠ q) (hv : Odd ((block x K).factorization r)) :
    Odd ((block x (K*(q*q))).factorization r) := by
  have hd : r ∣ block x K := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hv
    exact (by decide : ¬ Odd 0) hv
  have hn : ¬ r ∣ block (x^K) (q*q) := by
    intro h
    have hm := (high_head hq hr hne h).1
    apply hm
    rw [Nat.cast_pow]
    exact head_dvd hd
  rw [split hx.one_lt, Nat.factorization_mul (block_pos hk).ne'
    (block_pos (Nat.mul_pos hq.pos hq.pos)).ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  exact hv

theorem many_heads {x q M k b : ℕ} (hx : x.Prime) (hx3 : 3 ≤ x) (hq : q.Prime)
    (hq3 : 3 ≤ q) (hodd : Odd q) (ho : (x : ZMod q) = 1) (hm : 0 < M)
    (hd : q^(2*k+b) ∣ M) :
    ∃ s : Finset ℕ, s.card = k ∧ q^(k*(k+b)) ∣ ∏ r ∈ s, (r-1) ∧
      ∀ r ∈ s, r.Prime ∧ 3 ≤ r ∧ r ≠ q ∧ q ∣ r-1 ∧ Odd ((block x M).factorization r) := by
  induction k generalizing M with
  | zero =>
    exact ⟨∅, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := hd
    let K := q^(2*k+b)*a
    have hM : M = K*(q*q) := by
      rw [ha, show 2*(k+1)+b = 2*k+b+2 by omega, pow_add, sq]
      unfold K
      ring
    have hk : 0 < K := Nat.pos_of_ne_zero (by
      intro h; rw [h, zero_mul] at hM; omega)
    have hK : q^(2*k+b) ∣ K := dvd_mul_right _ _
    obtain ⟨s,hs,hprod,hgood⟩ := ih hk hK
    obtain ⟨r,hr,hr3,hne,hdiv,hn,hv⟩ := outer hx hx3 hq hq3 hodd ho hk hK
    have hrn : r ∉ s := by
      intro h
      have hval := (hgood r h).2.2.2.2
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at hval
      exact (by decide : ¬ Odd 0) hval
    rw [hM]
    refine ⟨insert r s, by rw [Finset.card_insert_of_notMem hrn,hs], ?_, ?_⟩
    · rw [Finset.prod_insert hrn, show (k+1)*(k+1+b) = (2*k+b+1)+k*(k+b) by ring, pow_add]
      exact mul_dvd_mul hdiv hprod
    · intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i
        exact ⟨hr, hr3, hne, (dvd_pow_self q (Nat.succ_ne_zero _)).trans hdiv, hv⟩
      · obtain ⟨hp,hi3,hne',hi1,hval⟩ := hgood i h
        exact ⟨hp,hi3,hne',hi1,persists hx hk hq hp hne' hval⟩

theorem witness_bound {n x q k b : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hq : q ∈ n.primeFactors) (hx : x ∈ n.primeFactors) (hxq : q ∣ x-1)
    (hd : q^(2*k+b) ∣ n.factorization x + 1) :
    ∃ s : Finset ℕ, s ⊆ exceptional n ∧ s.card = k ∧
      q^(k*(k+b)) ∣ ∏ r ∈ s, (r-1) ∧ ∀ r ∈ s, q ∣ r-1 := by
  have px := Nat.prime_of_mem_primeFactors hx
  have pq := Nat.prime_of_mem_primeFactors hq
  have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hq3 : 3 ≤ q := by
    have h2 := pq.two_le
    have hne : q ≠ 2 := by intro he; subst q; exact (by decide : ¬ Odd 2) hodd
    omega
  have hlt := smaller px hxq
  obtain ⟨s,hs,hprod,hgood⟩ := many_heads px (by omega) pq hq3 hodd
    ((cast_one px).mpr hxq) (Nat.succ_pos _) hd
  refine ⟨s, ?_, hs, hprod, fun r hr => (hgood r hr).2.2.2.1⟩
  intro r hr
  obtain ⟨pr, hr3, _, _, hv⟩ := hgood r hr
  apply odd_column hn hx pr hr3
  unfold row
  rw [sigma_pow px]
  exact hv

theorem exponent_eq {x q M : ℕ} (hx : x.Prime) (hq : q.Prime)
    (hodd : Odd q) (ho : (x : ZMod q) = 1) (hm : 0 < M) :
    (block x M).factorization q = M.factorization q := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases h : q ∣ M
    · obtain ⟨K,hK⟩ := h
      have hk : 0 < K := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hK; omega)
      have hlt : K < M := by
        rw [hK]
        exact lt_mul_of_one_lt_left hk hq.one_lt
      rw [hK, mul_comm q, split hx.one_lt,
        Nat.factorization_mul (block_pos hk).ne' (block_pos hq.pos).ne',
        Nat.factorization_mul hk.ne' hq.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
        ih K hlt hk, factor_one hq hodd (pow_pos hx.pos K) (by rw [Nat.cast_pow,ho,one_pow]),
        hq.factorization, Finsupp.single_eq_same]
    · have hn : ¬ q ∣ block x M := by
        intro hh
        apply h
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ho] using cast_block hh
      rw [Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_eq_zero_of_not_dvd h]

private theorem single_value {n r x : ℕ} (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hr3 : 3 ≤ r)
    (hd : r ∣ row n x) (hm : ¬ repeated n r) :
    n.factorization r = (row n x).factorization r := by
  classical
  have hn0 := hn.2.ne'
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have ht : ∏ i ∈ n.primeFactors, row n i = 2*n := by
    rw [← hs, Nat.sum_divisors hn0]
    exact Finset.prod_congr rfl fun _ hi => sigma_pow (Nat.prime_of_mem_primeFactors hi)
  have hf : ∀ i ∈ n.primeFactors, row n i ≠ 0 := by
    intro i hi
    unfold row
    rw [sigma_pow (Nat.prime_of_mem_primeFactors hi)]
    exact (block_pos (Nat.succ_pos _)).ne'
  have h2 : r ≠ 2 := by omega
  have heq : ∑ i ∈ n.primeFactors, (row n i).factorization r = n.factorization r := by
    rw [← Nat.factorization_prod_apply hf, ht, Nat.factorization_mul (by decide) hn0,
      Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_of_ne h2, zero_add]
  rw [← heq]
  apply Finset.sum_eq_single_of_mem x hx
  intro i hi hne
  exact Nat.factorization_eq_zero_of_not_dvd (fun hi' => hm ⟨i,hi,x,hx,hne,hi',hd⟩)

theorem single_bound {n q : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hq : q ∈ labels n) (hnot : q ∉ exceptional n) :
    ∃ s : Finset ℕ, s ⊆ exceptional n ∧ s.card = n.factorization q / 2 ∧
      q^((n.factorization q / 2)^2) ∣ ∏ r ∈ s, (r-1) ∧ ∀ r ∈ s, q ∣ r-1 := by
  classical
  obtain ⟨hq', x, hx, hxq, hqm⟩ := mem_labels.mp hq
  have px := Nat.prime_of_mem_primeFactors hx
  have pq := Nat.prime_of_mem_primeFactors hq'
  have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq')
  have hq3 : 3 ≤ q := by
    have h2 := pq.two_le
    have hne : q ≠ 2 := by intro he; subst q; exact (by decide : ¬ Odd 2) hodd
    omega
  have hnrep : ¬ repeated n q := fun h =>
    hnot (Finset.mem_filter.mpr ⟨hq',Or.inr h⟩)
  have hrow : q ∣ row n x := (sigma_dvd_iff_index px ((cast_one px).mpr hxq)).mpr hqm
  have he := single_value hn hx hq3 hrow hnrep
  unfold row at he
  rw [sigma_pow px] at he
  change n.factorization q = (block x (n.factorization x+1)).factorization q at he
  rw [exponent_eq px pq hodd ((cast_one px).mpr hxq) (Nat.succ_pos _)] at he
  have hd : q^(2*(n.factorization q/2)+0) ∣ (n.factorization x+1) := by
    apply (pq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr
    omega
  simpa only [sq, add_zero] using witness_bound ho hn hq' hx hxq hd

private theorem combine {s : Finset ℕ} {f : ℕ → ℕ} {P : ℕ}
    (hp : ∀ q ∈ s, Nat.Prime q) (hd : ∀ q ∈ s, q^(f q) ∣ P) :
    (∏ q ∈ s, q^(f q)) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmem : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have haa := Finset.mem_insert_self a s
    have hc : Nat.Coprime (a^(f a)) (∏ i ∈ s, i^(f i)) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi =>
        Nat.coprime_pow_primes _ _ (hp a haa) (hp i (hmem i hi)) ?_
      exact fun he => ha (he.symm ▸ hi)
    rw [Finset.prod_insert ha]
    exact hc.mul_dvd_of_dvd_of_dvd (hd a haa)
      (ih (fun i hi => hp i (hmem i hi)) (fun i hi => hd i (hmem i hi)))

theorem aggregate {n : ℕ} (ho : Odd n) (hn : n.Perfect) :
    (∏ q ∈ labels n \ exceptional n, q^((n.factorization q / 2)^2)) ∣
      ∏ r ∈ exceptional n, (r-1) := by
  apply combine
  · intro q hq
    exact Nat.prime_of_mem_primeFactors (mem_labels.mp (Finset.mem_sdiff.mp hq).1).1
  · intro q hq
    obtain ⟨hq',hnot⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨s,hs,_,hd,_⟩ := single_bound ho hn hq' hnot
    exact hd.trans (Finset.prod_dvd_prod_of_subset s (exceptional n) (fun r => r-1) hs)

#print axioms aggregate
#print axioms single_bound

#print axioms witness_bound
end OrderOneLayers

