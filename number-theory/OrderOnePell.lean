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

#print axioms square_forces_exception
end OrderOnePell
