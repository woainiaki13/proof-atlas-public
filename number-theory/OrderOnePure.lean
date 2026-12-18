import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith

namespace OrderOnePure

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


private theorem fourth {R : Type*} [CommRing R] (d : R) (hd : d^4 = 0) (n : ℕ) :
    24 * (∑ i ∈ Finset.range n, (1+d)^i) =
      24 * (n : R) + 12 * n * (n-1) * d + 4 * n * (n-1) * (n-2) * d^2 +
        n * (n-1) * (n-2) * (n-3) * d^3 := by
  induction n with
  | zero => simp
  | succ l ih =>
    rw [geom_sum_succ, mul_add, mul_left_comm, ih, Nat.cast_succ]
    apply sub_eq_zero.mp
    calc
      _ = (l : R) * (l-1) * (l-2) * (l-3) * d^4 := by ring
      _ = 0 := by rw [hd, mul_zero]

private theorem rhs {R : Type*} [CommRing R] (p b : R) (hp : p^4 = 0) (f : ℕ) :
    24*p*(1+p*(2*b))^f =
      24*p + 24*p^2*(2*b*f) + 12*p^3*((2*b*f)^2-2*b*(2*b*f)) := by
  induction f with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← mul_assoc, ih, Nat.cast_succ]
    apply sub_eq_zero.mp
    calc
      _ = 24*b*((2*b*l)^2-2*b*(2*b*l))*p^4 := by ring
      _ = 0 := by rw [hp, mul_zero]

private theorem eq_four {R : Type*} [CommRing R] (p h b t : R) (hp : p^4 = 0)
    (he : 24*p + 24*p^2*(p*t-h) + 12*p^3*((p*t-h)^2-2*b*(p*t-h)) =
      24*p + 12*p*(p-1)*(p*(2*h)) + 4*p*(p-1)*(p-2)*(p*(2*h))^2 +
        p*(p-1)*(p-2)*(p-3)*(p*(2*h))^3) :
    4*p^3*(6*t+6*b*h) = 4*p^3*(6*h+5*h^2) := by
  apply sub_eq_zero.mp
  calc
    _ = (24*p + 24*p^2*(p*t-h) + 12*p^3*((p*t-h)^2-2*b*(p*t-h)) -
      (24*p + 12*p*(p-1)*(p*(2*h)) + 4*p*(p-1)*(p-2)*(p*(2*h))^2 +
        p*(p-1)*(p-2)*(p-3)*(p*(2*h))^3)) -
      p^4 * (12*p*t^2-24*t*h-24*b*t+48*h^2-16*p*h^2-
        8*h^3*(p-1)*(p-2)*(p-3)) := by ring
    _ = 0 := by rw [he,sub_self,hp,zero_mul,sub_zero]

private theorem lift_lt {q i j : ℕ} (hq : q.Prime) (hl : 4 < q)
    (h : (4:ZMod (q^4))*q^3*i = 4*q^3*j) (hle : i < j) :
    q ≤ j := by
  have hd : q^4 ∣ q^3*(4*(j-i)) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_sub hle.le]
    calc
      _ = 4*(q:ZMod (q^4))^3*j - 4*q^3*i := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  rw [show q^4=q^3*q from pow_succ q 3] at hd
  have hh := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos 3) hd
  have hji : q ∣ j-i :=
    (hq.dvd_mul.mp hh).resolve_left (fun hv => hl.not_ge (Nat.le_of_dvd (by decide) hv))
  exact (Nat.le_of_dvd (by omega : 0 < j-i) hji).trans (Nat.sub_le _ _)

theorem second {q h b f : ℕ} (hq : q.Prime) (hl : 4 < q)
    (he : (∑ i ∈ Finset.range q, (1 + q * (2*h)) ^ i) = q * (1+q*(2*b))^f) :
    ∃ t : ℕ, h+2*b*f=q*t ∧
      (6*t+6*b*h=6*h+5*h^2 ∨ q ≤ max (6*t+6*b*h) (6*h+5*h^2)) := by
  have hd := sum_coefficients_even (h:=h) hq (by omega) (List.replicate f (2*b))
    (by simpa using he)
  have hd' : q ∣ h+2*b*f := by
    simpa [List.sum_replicate,smul_eq_mul,mul_comm f,add_comm] using hd
  obtain ⟨t,ht⟩ := hd'
  refine ⟨t,ht,?_⟩
  have hp : (q : ZMod (q^4))^4 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have hd4 := fourth ((q : ZMod (q^4))*(2*h)) (by rw [mul_pow,hp,zero_mul]) q
  have hu := congrArg (Nat.cast : ℕ → ZMod (q^4)) he
  simp only [Nat.cast_sum,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at hu
  have hm := congrArg (Nat.cast : ℕ → ZMod (q^4)) ht
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hm
  have ht' : 2*(b : ZMod (q^4))*f=q*t-h := by
    rw [eq_sub_iff_add_eq,add_comm]; exact hm
  rw [hu, ← mul_assoc, rhs _ _ hp, ht'] at hd4
  have hh : 4*(q:ZMod (q^4))^3*((6*t+6*b*h : ℕ):ZMod (q^4)) =
      4*q^3*((6*h+5*h^2 : ℕ):ZMod (q^4)) := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow]
    exact eq_four _ _ _ _ hp hd4
  rcases lt_trichotomy (6*t+6*b*h) (6*h+5*h^2) with hlt|heq|hgt
  · exact Or.inr ((lift_lt hq hl hh hlt).trans (le_max_right _ _))
  · exact Or.inl heq
  · exact Or.inr ((lift_lt hq hl hh.symm hgt).trans (le_max_left _ _))


private theorem increments (u d n : ℕ) :
    (u+d)^n * (u+d) ≤ u^n * (u+d) + n*d*(u+d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = u*((u+d)^n * (u+d)) + d*(u+d)^(n+1) := by ring
      _ ≤ u*(u^n * (u+d) + n*d*(u+d)^n)+d*(u+d)^(n+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ u^(n+1)*(u+d)+(n+1)*d*(u+d)^(n+1) := by
        have := Nat.zero_le (n*d*d*(u+d)^n)
        rw [pow_succ,pow_succ]
        nlinarith only [this]

private theorem advance {u d b : ℕ} (hp : 0 < u) (hb : b*d < u+d) :
    (u+d)^b ≤ (1+d*b)*u^b := by
  have h := increments u d b
  have h' := Nat.mul_le_mul_left ((u+d)^b) (show b*d+1 ≤ u+d by omega)
  have hlow : (u+d)^b ≤ u^b*(u+d) := by nlinarith only [h,h']
  have h2 := Nat.mul_le_mul_left (b*d) hlow
  exact Nat.le_of_mul_le_mul_right (by nlinarith only [h,h2]) (by omega : 0 < u+d)

private theorem comparison {b h : ℕ} (d : ℕ) (hl : b ≤ h) :
    (1+d*h)^b ≤ (1+d*b)^h := by
  induction h, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ h hh ih =>
    have ha : b*d < 1+d*h+d := by
      have := Nat.mul_le_mul_right d hh
      nlinarith
    rw [show 1+d*(h+1)=1+d*h+d by ring, pow_succ']
    exact (advance (by omega) ha).trans (Nat.mul_le_mul_left _ ih)

private theorem range_pow {x q r f : ℕ} (hq : 4 < q) (hx : q < x)
    (he : (∑ i ∈ Finset.range q, x^i) = q*r^f) :
    x^(q-2) < r^f ∧ r^f < x^(q-1) := by
  have hq0 : 0 < q := by omega
  have hx0 : 0 < x := by omega
  constructor
  · suffices q*x^(q-2)<q*r^f from Nat.lt_of_mul_lt_mul_left this
    rw [← he]
    calc
      _ < x*x^(q-2) := Nat.mul_lt_mul_of_pos_right hx (pow_pos hx0 _)
      _ = x^(q-1) := by rw [← pow_succ',show q-2+1=q-1 by omega]
      _ ≤ _ := Finset.single_le_sum (f := fun i : ℕ => x^i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  · suffices q*r^f<q*x^(q-1) from Nat.lt_of_mul_lt_mul_left this
    rw [← he]
    have hs : (∑ _ ∈ Finset.range q, x^(q-1)) = q*x^(q-1) := by simp
    rw [← hs]
    apply Finset.sum_lt_sum
    · intro i hi
      exact Nat.pow_le_pow_right hx0 (by have := Finset.mem_range.mp hi; omega)
    · refine ⟨0, Finset.mem_range.mpr hq0, ?_⟩
      exact Nat.pow_lt_pow_right (by omega) (by omega)

private theorem t_upper {q h b f t : ℕ} (hl : 4 < q) (hh : 0 < h) (hb : 0 < b)
    (ht : h+2*b*f=q*t)
    (hi : (1+q*(2*b))^f < (1+q*(2*h))^(q-1)) : t < 2*max h b := by
  let r := 1+q*(2*b)
  let x := 1+q*(2*h)
  have hr : 1 < r := by unfold r; nlinarith
  have hx : 1 < x := by unfold x; nlinarith
  change r^f < x^(q-1) at hi
  rcases le_total b h with hbh|hbh
  · have hc : x^b ≤ r^h := by
      unfold x r
      rw [← mul_assoc, ← mul_assoc q 2 b]
      exact comparison (q*2) hbh
    have hp : r^(b*f) < r^(h*(q-1)) := by
      rw [mul_comm b, pow_mul, pow_mul r h]
      refine lt_of_lt_of_le (Nat.pow_lt_pow_left hi hb.ne') ?_
      rw [← pow_mul, mul_comm (q-1), pow_mul]
      exact Nat.pow_le_pow_left hc _
    have hu : b*f < h*(q-1) := by
      by_contra! hn
      exact hp.not_ge (Nat.pow_le_pow_right (by omega) hn)
    rw [max_eq_left hbh]
    have he : h*(q-1)+h=h*q := by rw [← Nat.mul_succ,show (q-1).succ = q by omega]
    suffices q*t<q*(2*h) from Nat.lt_of_mul_lt_mul_left this
    nlinarith
  · have hxr : x ≤ r := by unfold r x; nlinarith
    have hf : f < q-1 := by
      by_contra! hn
      exact hi.not_ge (le_trans (Nat.pow_le_pow_left hxr _) (Nat.pow_le_pow_right (by omega) hn))
    rw [max_eq_right hbh]
    have hf' : f+1 ≤ q := by omega
    suffices q*t<q*(2*b) from Nat.lt_of_mul_lt_mul_left this
    nlinarith

private theorem no_equal {q h b f t : ℕ} (hl : 4 < q) (hh : 0 < h) (hb : 0 < b)
    (ht : h+2*b*f=q*t) (hu : t < 2*max h b)
    (hlo : (1+q*(2*h))^(q-2) < (1+q*(2*b))^f) :
    6*t+6*b*h ≠ 6*h+5*h^2 := by
  intro he
  have ht0 : 0 < t := by
    by_contra! hn
    rw [show t=0 by omega, mul_zero] at ht
    omega
  have h2 : 2 ∣ h := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ h^2 by
    rw [show 6*b*h=6*(b*h) by ring] at he; omega)
  have h3 : 3 ∣ h := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ h^2 by
    rw [show 6*b*h=6*(b*h) by ring] at he; omega)
  obtain ⟨a,ha⟩ := (show 6 ∣ h by omega)
  have hmul : h^2=6*a*h := by rw [ha]; ring
  have hpos : b ≤ 5*a := by
    by_contra! hn
    have hh' := Nat.mul_le_mul_right h (show 5*a+1 ≤ b by omega)
    nlinarith
  rw [max_eq_left (show b ≤ h by omega)] at hu
  have hm : b = 5*a := by
    by_contra hn
    have hh' := Nat.mul_le_mul_right h (show b+1 ≤ 5*a by omega)
    nlinarith
  have hf : q-2 < f := by
    by_contra! hf'
    have hp : 1+q*(2*b) ≤ 1+q*(2*h) := by nlinarith
    exact hlo.not_ge (le_trans (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_right (by omega) hf'))
  have het : t=h := by rw [hm] at he; nlinarith
  rw [het] at ht
  rw [ha] at ht
  rw [hm] at ht
  have hg := Nat.mul_le_mul_left b (show q ≤ f+1 by omega)
  have hg' : b*q > b := by nlinarith
  rw [hm] at hg hg'
  nlinarith

theorem bound {q h b f : ℕ} (hq : q.Prime) (hl : 4 < q) (hh : 0 < h) (hb : 0 < b)
    (he : (∑ i ∈ Finset.range q, (1 + q * (2*h)) ^ i) = q * (1+q*(2*b))^f) :
    q ≤ (6*h+12)*max h b := by
  obtain ⟨t,ht,ha⟩ := second hq hl he
  obtain ⟨hlo,hhi⟩ := range_pow hl (by nlinarith) he
  have hu := t_upper hl hh hb ht hhi
  have hv := ha.resolve_left (no_equal hl hh hb ht hu hlo)
  refine hv.trans (max_le ?_ ?_)
  · have := Nat.mul_le_mul_left h (le_max_right h b)
    nlinarith
  · have := Nat.mul_le_mul_left h (le_max_left h b)
    nlinarith [le_max_left h b]


theorem cubic {q h b f : ℕ} (hq : q.Prime) (hl : 4 < q) (hh : 0 < h) (hb : 0 < b)
    (he : (∑ i ∈ Finset.range q, (1 + q * (2*h)) ^ i) = q * (1+q*(2*b))^f) :
    2*q^3 ≤ 9*(q*(2*h))*max (q*(2*h)) (q*(2*b)) := by
  have hu := bound hq hl hh hb he
  have hj : q ≤ 18*h*max h b :=
    hu.trans (Nat.mul_le_mul_right (max h b) (by omega))
  rw [← mul_max_of_nonneg _ _ (Nat.zero_le q), ← mul_max_of_nonneg _ _ (Nat.zero_le 2)]
  calc
    _ = 2*q^2*q := by ring
    _ ≤ 2*q^2*(18*h*max h b) := Nat.mul_le_mul_left _ hj
    _ = _ := by ring

#print axioms cubic
#print axioms bound

#print axioms second
end OrderOnePure

