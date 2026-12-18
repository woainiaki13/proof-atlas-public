import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OrderOnePair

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

private theorem small_factor {C P A : ℕ}
    (h : C * P + 1 = A) (hP : A < P^2) : C^2 ≤ A := by
  by_cases hle : C ≤ P
  · rw [sq]
    exact (Nat.mul_le_mul_left C hle).trans (by omega)
  · have hpc := Nat.mul_le_mul_right P (Nat.le_of_not_ge hle)
    rw [sq] at hP
    omega

private theorem sum_square {C r A D : ℕ} (hc : C^2 ≤ A)
    (hr : r^2 ≤ A) (hd : 1 ≤ D) :
    (C + r*D)^2 ≤ 4 * A * D^2 := by
  have h1 : C^2 ≤ A * D^2 := hc.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h2 : (r*D)^2 ≤ A * D^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hr
  rcases le_total C (r*D) with hh|hh
  · have h3 := Nat.pow_le_pow_left (show C + r*D ≤ r*D + r*D by omega) 2
    nlinarith only [h3, h2]
  · have h3 := Nat.pow_le_pow_left (show C + r*D ≤ C + C by omega) 2
    nlinarith only [h3, h1]

theorem pair_bound {x r a b f d : ℕ} (hx : x.Prime) (hx3 : 3 ≤ x)
    (hr : r.Prime) (hb : b ≤ a) (hf : 1 ≤ f)
    (hxr : r^f ∣ (x^a).divisors.sum id)
    (hrx : x^b ∣ (r^(f+d)).divisors.sum id) :
    min (r^f) (x^b) ^ 2 ≤ 4 * x^(a+1) * (r^d)^2 := by
  have hx0 := hx.pos
  have hr0 := hr.pos
  obtain ⟨J, hJ⟩ := hxr
  have eq := row_eq (a := a) hx
  rw [hJ] at eq
  let C := (x-1) * J
  have hC : C * r^f + 1 = x^(a+1) := by
    rw [← eq]
    dsimp [C]
    ring
  have hJpos : 0 < J := by
    by_contra! hn
    have hj0 : J = 0 := by omega
    rw [hj0, mul_zero, mul_zero, zero_add] at eq
    have hxpow : x ≤ x^(a+1) := Nat.le_self_pow (by omega) _
    omega
  have hc2 : 2 ≤ C := by
    exact le_trans (by omega : 2 ≤ x-1) (Nat.le_mul_of_pos_right _ hJpos)
  have ht : x^b ∣ C * r^f + 1 := hC.symm ▸ pow_dvd_pow x (by omega : b ≤ a+1)
  have hrD : 1 ≤ r^d := pow_pos hr0 d
  by_cases hF : (r^f)^2 ≤ x^(a+1)
  · have h1 := (Nat.pow_le_pow_left (min_le_left (r^f) (x^b)) 2).trans hF
    exact h1.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have hc := small_factor hC (lt_of_not_ge hF)
  have hmin := Nat.pow_le_pow_left (min_le_right (r^f) (x^b)) 2
  by_cases hf2 : 2 ≤ f
  · have hrr : (r : ZMod (x^b))^(f+d+1) = 1 := by
      have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hrx
      have hrow := congrArg (fun n : ℕ => (n : ZMod (x^b))) (row_eq (a := f+d) hr)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow,
        hzero, mul_zero, zero_add] at hrow
      exact hrow.symm
    have hdv := return_divides ht hrr
    rw [pow_succ] at hdv
    have hbnd := Nat.le_of_dvd (by omega : 0 < C + r^d*r) hdv
    rw [mul_comm (r^d)] at hbnd
    have hrsmall : r^2 ≤ x^(a+1) := by
      have hk : r^f ≤ C * r^f := Nat.le_mul_of_pos_left _ (by omega)
      exact (Nat.pow_le_pow_right hr0 hf2).trans (by omega)
    exact hmin.trans ((Nat.pow_le_pow_left hbnd 2).trans (sum_square hc hrsmall hrD))
  have hf1 : f = 1 := by omega
  subst f
  by_cases hd : 1 ≤ d
  · have hrd := Nat.pow_le_pow_right hr0 hd
    exact (Nat.pow_le_pow_left ((min_le_left (r^1) (x^b)).trans hrd) 2).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hd0 : d = 0 := by omega
  subst d
  have hplus : x^b ∣ r + 1 := by
    have hs : (r^(1+0)).divisors.sum id = ∑ i ∈ Finset.range (1+0+1), r^i := by
      simpa [ArithmeticFunction.sigma_apply] using
        (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1+0) hr)
    rw [hs] at hrx
    simpa [Finset.sum_range_succ, add_comm] using hrx
  rw [pow_one] at ht
  have hm := dvd_mul_of_dvd_right hplus C
  have heq : C * (r+1) = C*r+1 + (C-1) := by rw [mul_add, mul_one]; omega
  rw [heq] at hm
  have hdiff := Nat.dvd_sub hm ht
  rw [Nat.add_sub_cancel_left] at hdiff
  have hbnd := Nat.le_of_dvd (by omega : 0 < C-1) hdiff
  have hle : x^b ≤ C := by omega
  simp only [pow_zero, one_pow, mul_one]
  exact hmin.trans ((Nat.pow_le_pow_left hle 2).trans
    (hc.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))))

#print axioms return_divides
#print axioms pair_bound

end OrderOnePair

