import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Base

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace Interpolation

structure Setup (a b q α β i T L m n : ℕ) : Prop where
  pq : q.Prime
  pa : a.Prime
  hqa : q < a
  hab : a < b
  hA : q^α ∣ row a
  hB : q^β ∣ row b
  he : q^i+L=a^m*b^n*T
  oa : Odd a
  ob : Odd b
  ol : Odd L
  et : Even T
  ht3 : 3 ∣ T
  ha3 : ¬ 3 ∣ a
  hb3 : ¬ 3 ∣ b
  hl3 : ¬ 3 ∣ L

variable {a b q α β i T L m n : ℕ}

lemma Setup.term (d : Setup a b q α β i T L m n)
    (p r j s t h k : ℕ) (h1 : p+r ≤ s+t) (h2 : r ≤ t) (h3 : j ≤ h)
    (h4 : h ≤ k) (h5 : L ≤ T ∨ j=h) :
    a^p*b^r*T^j*L^(k-j) ≤ a^s*b^t*T^h*L^(k-h) := by
  have h6 : a^p*b^r ≤ a^s*b^t := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos d.pa.pos r)
    calc
      _ = a^(p+r)*b^r := by rw [pow_add];ring
      _ ≤ a^(s+t)*b^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right d.pa.pos h1)
      _ = a^s*a^r*a^(t-r)*b^r := by
        rw [← pow_add,← pow_add,show s+r+(t-r)=s+t by omega]
      _ ≤ a^s*a^r*b^(t-r)*b^r := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d.hab.le _))
      _ = a^s*b^t*a^r := by
        rw [mul_assoc _ (b^(t-r)),← pow_add b,Nat.sub_add_cancel h2]
        ring
  have h7 : T^j*L^(k-j) ≤ T^h*L^(k-h) := by
    rcases h5 with h5|rfl
    · calc
        _ = T^j*L^(h-j)*L^(k-h) := by
          rw [mul_assoc,← pow_add,show h-j+(k-h)=k-j by omega]
        _ ≤ T^j*T^(h-j)*L^(k-h) := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _))
        _ = T^h*L^(k-h) := by rw [← pow_add,Nat.add_sub_of_le h3]
    · exact le_rfl
  simpa only [mul_assoc] using Nat.mul_le_mul h6 h7

lemma Setup.pow_min (d : Setup a b q α β i T L m n) (x y : ℕ) :
    q^(min x y)=min (q^x) (q^y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (Nat.pow_le_pow_right d.pq.pos h)]
  · rw [min_eq_right h,min_eq_right (Nat.pow_le_pow_right d.pq.pos h)]

lemma combine {x y : ℤ} (hx : (q:ℤ)^α ∣ x) (hy : (q:ℤ)^β ∣ y)
    (u w h : ℕ) (i e : ℕ) (r : ℤ) (he : e ≤ α*u+β*w+i*h) :
    (q:ℤ)^e ∣ x^u*y^w*((q:ℤ)^i)^h*r := by
  apply dvd_mul_of_dvd_left
  apply (pow_dvd_pow (q:ℤ) he).trans
  rw [pow_add,pow_add,pow_mul,pow_mul,pow_mul]
  exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hx u)
    (pow_dvd_pow_of_dvd hy w)) (dvd_refl _)

lemma extra {a z : ℤ} (h : a ∣ z) (n p : ℕ) (u : ℤ) :
    a^n ∣ a^p*z^(n-p)*u := by
  apply dvd_mul_of_dvd_left
  apply (pow_dvd_pow a (show n ≤ p+(n-p) by omega)).trans
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd h _)

lemma Setup.finish (d : Setup a b q α β i T L m n)
    {P Q e z M : ℕ} (hp : (q:ℤ)^e ∣ (P:ℤ)-Q)
    (ha : (a:ℤ)^z ∣ (P:ℤ)-Q) (hn : P ≠ Q)
    (hs : P+Q ≤ M) : a^z*q^e ≤ M := by
  have h1 := ((Nat.coprime_primes d.pa d.pq).mpr d.hqa.ne').pow_left z
  have h2 := h1.pow_right e
  have hd : a^z*q^e ∣ ((P:ℤ)-Q).natAbs := by
    apply h2.mul_dvd_of_dvd_of_dvd
    · rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,Nat.cast_pow]
      exact ha
    · rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,Nat.cast_pow]
      exact hp
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega : (P:ℤ)-Q ≠ 0)) hd
  omega

lemma Setup.mod_two (d : Setup a b q α β i T L m n) :
    (a:ZMod 2)=1 ∧ (b:ZMod 2)=1 ∧ (T:ZMod 2)=0 ∧ (L:ZMod 2)=1 := by
  have odd (x : ℕ) (hx : Odd x) : (x:ZMod 2)=1 := by
    obtain ⟨k,hk⟩ := hx
    rw [hk]
    push_cast
    rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  exact ⟨odd _ d.oa,odd _ d.ob,(ZMod.natCast_eq_zero_iff _ 2).mpr
    (even_iff_two_dvd.mp d.et),odd _ d.ol⟩

lemma Setup.mod_three (d : Setup a b q α β i T L m n) :
    (a:ZMod 3) ≠ 0 ∧ (b:ZMod 3) ≠ 0 ∧ (T:ZMod 3)=0 ∧ (L:ZMod 3) ≠ 0 :=
  ⟨fun h => d.ha3 ((ZMod.natCast_eq_zero_iff _ 3).mp h),
    fun h => d.hb3 ((ZMod.natCast_eq_zero_iff _ 3).mp h),
    (ZMod.natCast_eq_zero_iff _ 3).mpr d.ht3,
    fun h => d.hl3 ((ZMod.natCast_eq_zero_iff _ 3).mp h)⟩

lemma mod_one {a : ℕ} (h : a % 3 = 1) : (a : ZMod 3)=1 := by
  have hv := (ZMod.natCast_eq_zero_iff _ 3).mpr (show 3 ∣ a+2 by omega)
  push_cast at hv
  exact (show ∀ u : ZMod 3, u+2=0 → u=1 by decide) _ hv

end Interpolation

end RedBOneOutsideHighValuationAux
