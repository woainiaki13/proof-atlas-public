import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OrderOneTwin

private theorem row_eq {p a : ℕ} (hp : p.Prime) :
    (p-1) * (p^a).divisors.sum id + 1 = p^(a+1) := by
  have h : (p^a).divisors.sum id = ∑ i ∈ Finset.range (a+1), p^i := by
    simpa [ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := a) hp)
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [h, mul_comm]
  simpa only [he] using geom_sum_mul_add (p-1) (a+1)

theorem return_divides {r C B f d : ℕ}
    (h : B ∣ C * r^f + 1)
    (hr : (r : ZMod B)^(f+d+1) = 1) :
    B ∣ C + r^(d+1) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow]
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at he
  have hm := congrArg (fun y : ZMod B => y * (r : ZMod B)^(d+1)) he
  change ((C : ZMod B) * (r : ZMod B)^f + 1) * (r : ZMod B)^(d+1) =
    0 * (r : ZMod B)^(d+1) at hm
  rwa [add_mul, mul_assoc, ← pow_add, ← Nat.add_assoc, hr, mul_one,
    one_mul, zero_mul] at hm


private theorem mod_one {x y b k : ℕ} (py : y.Prime)
    (hd : x^b ∣ (y^k).divisors.sum id) :
    (y : ZMod (x^b))^(k+1) = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he := congrArg (fun n : ℕ => (n : ZMod (x^b))) (row_eq (a := k) py)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow,
    hz, mul_zero, zero_add] at he
  exact he.symm

theorem reciprocal {x y a b f d : ℕ} (px : x.Prime) (py : y.Prime)
    (hb : b ≤ a) (hx : y^f ∣ (x^a).divisors.sum id)
    (hy : x^b ∣ (y^(f+d)).divisors.sum id) :
    x^b * y^f ≤ x^(a+1) + y^(f+d+1) := by
  obtain ⟨J,hJ⟩ := hx
  let C := (x-1)*J
  have he : C * y^f + 1 = x^(a+1) := by
    rw [← row_eq px,hJ]
    dsimp [C]
    ring
  have ht : x^b ∣ C * y^f + 1 := he.symm ▸ pow_dvd_pow x (by omega : b ≤ a+1)
  have hd := return_divides ht (mod_one py hy)
  have hle := Nat.le_of_dvd (Nat.add_pos_right C (pow_pos py.pos (d+1))) hd
  calc
    _ ≤ (C + y^(d+1))*y^f := Nat.mul_le_mul_right _ hle
    _ = C*y^f + y^(f+d+1) := by rw [add_mul,← pow_add, show d+1+f=f+d+1 by omega]
    _ ≤ _ := by omega

theorem one_exception {x y R : ℕ} (px : x.Prime) (py : y.Prime)
    (hne : x ≠ y) (hr : Odd R)
    (hxo : Odd x) (hyo : Odd y) :
    (x^((R+1).factorization x))^2 ≤ R ∨
    (y^((R+1).factorization y))^2 ≤ R := by
  let A := x^((R+1).factorization x)
  let B := y^((R+1).factorization y)
  have hcop : Nat.Coprime A B := Nat.coprime_pow_primes _ _ px py hne
  have hd : A*B ∣ R+1 := hcop.mul_dvd_of_dvd_of_dvd
    (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)
  have hl : A*B ≤ R := by
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
    have hne' : A*B ≠ R+1 := by
      intro he
      have hodd : Odd (A*B) := (hxo.pow).mul (hyo.pow)
      rw [he] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (hr.add_odd (by decide : Odd 1))
    omega
  change A^2 ≤ R ∨ B^2 ≤ R
  rcases le_total A B with h|h
  · left; rw [sq]; exact (Nat.mul_le_mul_left A h).trans hl
  · right; rw [sq]; exact (Nat.mul_le_mul_right B h).trans hl

private theorem gap {P C Y K : ℕ} (hd : P ∣ K+C)
    (hc : P ∣ K+Y) (hne : C ≠ Y) : P ≤ C ∨ P ≤ Y := by
  obtain h|h := lt_or_gt_of_ne hne
  · right
    have ht := Nat.dvd_sub hc hd
    rw [Nat.add_sub_add_left] at ht
    exact (Nat.le_of_dvd (by omega : 0 < Y-C) ht).trans (Nat.sub_le _ _)
  · left
    have ht := Nat.dvd_sub hd hc
    rw [Nat.add_sub_add_left] at ht
    exact (Nat.le_of_dvd (by omega : 0 < C-Y) ht).trans (Nat.sub_le _ _)


theorem twin {x y R a b h f d : ℕ} (px : x.Prime) (py : y.Prime) (pR : R.Prime)
    (hxo : Odd x) (hyo : Odd y) (hne : R ≠ y)
    (hb : b ≤ a) (hx : y^f ∣ (x^a).divisors.sum id)
    (hR : R ∣ (x^a).divisors.sum id) (hy : x^b ∣ (y^(f+d)).divisors.sum id)
    (hh : x^h ∣ R+1) :
    x^(min b h)*R*y^f < x^(a+1) ∨ x^(min b h)*y^f ≤ y^(f+d+1) := by
  have hp : Nat.Coprime R (y^f) := (Nat.coprime_primes pR py).mpr hne |>.pow_right f
  obtain ⟨J,hJ⟩ := hp.mul_dvd_of_dvd_of_dvd hR hx
  let C := (x-1)*J
  have he : R*C*y^f + 1 = x^(a+1) := by
    rw [← row_eq px,hJ]
    dsimp [C]
    ring
  let s := min b h
  have hsb : s ≤ b := min_le_left _ _
  have hsh : s ≤ h := min_le_right _ _
  have ht : x^s ∣ R*C*y^f+1 := by
    rw [he]
    exact pow_dvd_pow x (by omega)
  have hv := mod_one py ((pow_dvd_pow x hsb).trans hy)
  have hd := return_divides ht hv
  have hc : x^s ∣ R*C+C := by
    rw [← add_one_mul]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow x hsh).trans hh) _
  have hne' : C ≠ y^(d+1) := by
    intro h
    have hev : Even C := (Nat.Odd.sub_odd hxo (by decide : Odd 1)).mul_right _
    rw [h] at hev
    exact (Nat.not_even_iff_odd.mpr (hyo.pow)) hev
  rcases gap hc hd hne' with h|h
  · left
    calc
      _ ≤ C*R*y^f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right R h)
      _ < _ := by rw [mul_comm C R]; omega
  · right
    calc
      _ ≤ y^(d+1)*y^f := Nat.mul_le_mul_right _ h
      _ = _ := by rw [← pow_add, show d+1+f=f+d+1 by omega]

theorem second_large {x y R a b h f d Z : ℕ} (px : x.Prime) (py : y.Prime) (pR : R.Prime)
    (hxo : Odd x) (hyo : Odd y) (hne : R ≠ y)
    (hb : b ≤ a) (hx : y^f ∣ (x^a).divisors.sum id)
    (hR : R ∣ (x^a).divisors.sum id) (hy : x^b ∣ (y^(f+d)).divisors.sum id)
    (hh : x^h ∣ R+1)
    (h1 : Z ≤ R) (h2 : Z ≤ y^f) (h3 : Z ≤ x^b) (h4 : Z ≤ x^h)
    (h5 : x^(a+1) ≤ Z^3) :
    Z^2 ≤ y^(f+d+1) := by
  have hz : Z ≤ x^(min b h) := by
    rcases le_total b h with h'|h'
    · rwa [min_eq_left h']
    · rwa [min_eq_right h']
  rcases twin px py pR hxo hyo hne hb hx hR hy hh with ha|ha
  · have ht := Nat.mul_le_mul (Nat.mul_le_mul hz h1) h2
    rw [← sq,← pow_succ] at ht
    exact False.elim (ha.not_ge (h5.trans ht))
  · rw [sq]
    exact (Nat.mul_le_mul hz h2).trans ha

#print axioms second_large
#print axioms reciprocal
#print axioms one_exception
end OrderOneTwin
