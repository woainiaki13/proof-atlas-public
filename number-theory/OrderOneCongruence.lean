import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace OrderOneCongruence

private theorem geom_order_three {R : Type*} [CommRing R] (d : R) (hd : d ^ 3 = 0) (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, (1+d) ^ i) =
      6 * (n : R) + 3 * n * ((n : R) - 1) * d +
        n * ((n : R) - 1) * ((n : R) - 2) * d ^ 2 := by
  induction n with
  | zero => simp
  | succ l ih =>
    rw [geom_sum_succ, mul_add, mul_left_comm, ih, Nat.cast_succ]
    apply sub_eq_zero.mp
    calc
      _ = (l : R) * ((l : R) - 1) * ((l : R) - 2) * d ^ 3 := by ring
      _ = 0 := by rw [hd, mul_zero]

private theorem prod_order_two {R : Type*} [CommRing R] (p : R) (hp : p ^ 3 = 0)
    (cs : List ℕ) :
    p * (cs.map (fun c : ℕ => 1 + p * (c : R))).prod = p + p ^ 2 * (cs.sum : R) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, mul_left_comm, ih, List.sum_cons, Nat.cast_add]
    apply sub_eq_zero.mp
    calc
      _ = p ^ 3 * (c : R) * cs.sum := by ring
      _ = 0 := by rw [hp, zero_mul, zero_mul]

private theorem congruence_aux {R : Type*} [CommRing R] (p k v : R)
    (hp : p ^ 3 = 0)
    (he : 6 * (p + p ^ 2 * v) =
      6 * p + 3 * p * (p - 1) * (p*k) + p * (p - 1) * (p - 2) * (p*k)^2) :
    p ^ 2 * (3 * (2 * v + k)) = 0 := by
  calc
    _ = (6 * (p + p ^ 2 * v) -
         (6 * p + 3 * p * (p - 1) * (p*k) + p * (p - 1) * (p - 2) * (p*k)^2)) +
        p ^ 3 * (3 * k + (p - 1) * (p - 2) * k ^ 2) := by ring
    _ = 0 := by rw [he, sub_self, hp, zero_mul, zero_add]

theorem sum_coefficients {q k : ℕ} (hq : q.Prime) (hl : 3 < q) (cs : List ℕ)
    (he : (∑ i ∈ Finset.range q, (1 + q * k) ^ i) =
      q * (cs.map (fun c => 1 + q * c)).prod) :
    q ∣ 2 * cs.sum + k := by
  have hp : (q : ZMod (q ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have hd := geom_order_three ((q : ZMod (q ^ 3)) * k) (by rw [mul_pow, hp, zero_mul]) q
  have hu := congrArg (Nat.cast : ℕ → ZMod (q ^ 3)) he
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_list_prod, List.map_map, Function.comp_def] at hu
  rw [hu, prod_order_two _ hp] at hd
  have hz := congruence_aux _ _ _ hp hd
  have hdiv : q ^ 3 ∣ q ^ 2 * (3 * (2 * cs.sum + k)) := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] using hz
  rw [show q ^ 3 = q ^ 2 * q from pow_succ q 2] at hdiv
  have ht := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos 2) hdiv
  exact (hq.dvd_mul.mp ht).resolve_left
    (fun h => hl.not_ge (Nat.le_of_dvd (by decide : 0 < 3) h))

theorem sum_coefficients_even {q h : ℕ} (hq : q.Prime) (hl : 3 < q) (cs : List ℕ)
    (he : (∑ i ∈ Finset.range q, (1 + q * (2*h)) ^ i) =
      q * (cs.map (fun c => 1 + q * c)).prod) :
    q ∣ cs.sum + h := by
  have hd := sum_coefficients hq hl cs he
  rw [← mul_add] at hd
  exact (hq.dvd_mul.mp hd).resolve_left
    (fun h => (show 2 < q by omega).not_ge (Nat.le_of_dvd (by decide : 0 < 2) h))

end OrderOneCongruence

#print axioms OrderOneCongruence.sum_coefficients_even



