import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid2
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid3
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Return

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace SmallRows

set_option maxHeartbeats 2000000 in
private lemma square_digit {p a q i t k g D T A : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a)
    (hr : row p = q^i*g) (hD : ¬q ∣ D)
    (hT : (row p)^k ∣ T^2+3*D^2)
    (hlt : D*(2*a+1) < T) (hu : 2*T ≤ A) :
    q^t ≤ A ∨ (q^i)^k ≤ A := by
  let j := min t (i*k)
  have h1 : q^j ∣ T^2+3*D^2 := by
    apply (pow_dvd_pow q (show j ≤ i*k from min_le_right _ _)).trans
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd (show q^i ∣ row p by rw [hr]; exact dvd_mul_right _ _) k).trans hT
  let B := D*(2*a+1)
  change B < T at hlt
  have h2 : q^j ∣ B^2+3*D^2 := by
    rw [show B^2+3*D^2 = 4*D^2*row a by unfold B row; ring]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow q (show j ≤ t from min_le_left _ _)).trans hA) _
  have hh : q^j ≤ A := by
    by_cases hj : j = 0
    · rw [hj,pow_zero]
      omega
    have hqj : q ∣ q^j := dvd_pow_self q hj
    have hd : q^j ∣ (T-B)*(T+B) := by
      rw [show (T-B)*(T+B)=T^2+3*D^2-(B^2+3*D^2) by
        have h : T^2+3*D^2 = B^2+3*D^2+(T-B)*(T+B) := by
          linarith only [congrArg (fun x => x*(T+B)) (Nat.sub_add_cancel hlt.le)]
        omega]
      exact Nat.dvd_sub h1 h2
    by_cases h : q ∣ T-B
    · have hs : ¬q ∣ T+B := by
        intro h'
        have hb : q ∣ 2*B := by
          rw [show 2*B=T+B-(T-B) by omega]
          exact Nat.dvd_sub h' h
        have hb' := (pq.dvd_mul.mp hb).resolve_left (by
          intro htwo
          have := Nat.le_of_dvd (by decide : 0 < 2) htwo
          omega)
        have hb2 := hb'.trans (dvd_pow_self B (by decide : 2 ≠ 0))
        have h3 := (Nat.dvd_add_right hb2).mp (hqj.trans h2)
        rcases pq.dvd_mul.mp h3 with h4|h4
        · have := Nat.le_of_dvd (show 0 < 3 by decide) h4
          omega
        exact hD (pq.dvd_of_dvd_pow h4)
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
        (((pq.coprime_iff_not_dvd.mpr hs).pow_left j).dvd_of_dvd_mul_right hd)
      omega
    have := Nat.le_of_dvd (show 0 < T+B by omega)
      (((pq.coprime_iff_not_dvd.mpr h).pow_left j).dvd_of_dvd_mul_left hd)
    omega
  rcases le_total t (i*k) with he|he
  · rw [show j = t from min_eq_left he] at hh
    exact Or.inl hh
  rw [show j = i*k from min_eq_right he,pow_mul] at hh
  exact Or.inr hh

lemma square_step {p a q i t k g D C u : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a) (ha : 0 < a) (hp : 0 < p)
    (hr : row p = q^i*g) (hD : ¬q ∣ D)
    (hC : (row p)^k ∣ ((2*p+1)*C)^2+3*D^2)
    (hlo : 3*D*p^(2*k-1) ≤ 4*((2*p+1)*C))
    (hhi : 2*((2*p+1)*C) ≤ 2^u*p^(2*k-1))
    (hk : 0 < k) :
    p^(2*k-1) ≤ 4*a ∨ q^t ≤ 2^u*p^(2*k-1) ∨ p ≤ 2^u*g^k := by
  by_cases h : p^(2*k-1) ≤ 4*a
  · exact Or.inl h
  have hD0 : D ≠ 0 := fun h => hD (by rw [h]; exact dvd_zero _)
  have hlt : D*(2*a+1) < (2*p+1)*C := by
    linarith only [hlo,Nat.mul_lt_mul_of_pos_left (lt_of_not_ge h) (Nat.pos_of_ne_zero hD0),
      Nat.mul_le_mul_left D (show 1 ≤ a from ha)]
  right
  rcases square_digit pq hq hA hr hD hC hlt hhi with hx|hx
  · exact Or.inl hx
  right
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp (2*k-1))
  calc
    _ = (p^2)^k := by rw [← pow_mul,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
    _ ≤ (q^i*g)^k := Nat.pow_le_pow_left (by rw [← hr]; unfold row; omega) _
    _ = (q^i)^k*g^k := mul_pow _ _ _
    _ ≤ 2^u*p^(2*k-1)*g^k := Nat.mul_le_mul_right _ hx
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
lemma square_step_3 {p a q i t g : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a)
    (ha : 0 < a) (hp : 3 ≤ p) (hr : row p = q^i*g) :
    p^5 ≤ 4*a ∨ q^t ≤ 2^9*p^5 ∨ p ≤ 2^9*g^3 := by
  let L := row p
  let C (z : ℕ) := 9+6*z+6*z^2
  have hL : 0 < L := by unfold L row; omega
  have hL2 : p^2 ≤ L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  apply square_step (k := 3) (u := 9) (C := C L) pq hq hA ha (by omega) hr hD
  · let B (z : ℕ) := 360+180*z+144*z^2
    have hpol (z : ℕ) : z^3*B z + 3*(C z)^2 = 4*z*(C z)^2+3*(3^2)^2 := by
      unfold C B
      ring
    refine ⟨B L, ?_⟩
    have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2 + 3*(3^2)^2 = L^3*B L
    linarith only [hpol L,congrArg (fun r => r*(C L)^2) hl]
  · have hcl : 6*L^2 ≤ C L := by
      unfold C
      omega
    have hcl' := le_trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hL2 2)) hcl
    change 3*(3^2)*p^5 ≤ 4*((2*p+1)*C L)
    linarith only [Nat.mul_le_mul_left (2*p+1) hcl',
      Nat.zero_le (p^5),Nat.zero_le (p^4)]
  · have hcu : C L ≤ 21*L^2 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 2),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 2)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 2))
    change 2*((2*p+1)*C L) ≤ 2^9*p^5
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^5)]
  · decide

set_option maxHeartbeats 2500000 in
lemma square_step_4 {p a q i t g : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a)
    (ha : 0 < a) (hp : 3 ≤ p) (hr : row p = q^i*g) :
    p^7 ≤ 4*a ∨ q^t ≤ 2^12*p^7 ∨ p ≤ 2^12*g^4 := by
  let L := row p
  let C (z : ℕ) := 27+18*z+18*z^2+20*z^3
  have hL : 0 < L := by unfold L row; omega
  have hL2 : p^2 ≤ L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^3 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  apply square_step (k := 4) (u := 12) (C := C L) pq hq hA ha (by omega) hr hD
  · let B (z : ℕ) := 3780+2016*z+1680*z^2+1600*z^3
    have hpol (z : ℕ) : z^4*B z + 3*(C z)^2 = 4*z*(C z)^2+3*(3^3)^2 := by
      unfold C B
      ring
    refine ⟨B L, ?_⟩
    have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2 + 3*(3^3)^2 = L^4*B L
    linarith only [hpol L,congrArg (fun r => r*(C L)^2) hl]
  · have hcl : 20*L^3 ≤ C L := by
      unfold C
      omega
    have hcl' := le_trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hL2 3)) hcl
    change 3*(3^3)*p^7 ≤ 4*((2*p+1)*C L)
    linarith only [Nat.mul_le_mul_left (2*p+1) hcl',
      Nat.zero_le (p^7),Nat.zero_le (p^6)]
  · have hcu : C L ≤ 83*L^3 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 3),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 3),
        Nat.pow_le_pow_right hL (by decide : 2 ≤ 3)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 3))
    change 2*((2*p+1)*C L) ≤ 2^12*p^7
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^7)]
  · decide

set_option maxHeartbeats 2500000 in
lemma square_step_5 {p a q i t g : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a)
    (ha : 0 < a) (hp : 3 ≤ p) (hr : row p = q^i*g) :
    p^9 ≤ 4*a ∨ q^t ≤ 2^15*p^9 ∨ p ≤ 2^15*g^5 := by
  let L := row p
  let C (z : ℕ) := 81+54*z+54*z^2+60*z^3+70*z^4
  have hL : 0 < L := by unfold L row; omega
  have hL2 : p^2 ≤ L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^4 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  apply square_step (k := 5) (u := 15) (C := C L) pq hq hA ha (by omega) hr hD
  · let B (z : ℕ) := 40824+22680*z+19440*z^2+18900*z^3+19600*z^4
    have hpol (z : ℕ) : z^5*B z + 3*(C z)^2 = 4*z*(C z)^2+3*(3^4)^2 := by
      unfold C B
      ring
    refine ⟨B L, ?_⟩
    have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2 + 3*(3^4)^2 = L^5*B L
    linarith only [hpol L,congrArg (fun r => r*(C L)^2) hl]
  · have hcl : 70*L^4 ≤ C L := by
      unfold C
      omega
    have hcl' := le_trans (Nat.mul_le_mul_left 70 (Nat.pow_le_pow_left hL2 4)) hcl
    change 3*(3^4)*p^9 ≤ 4*((2*p+1)*C L)
    linarith only [Nat.mul_le_mul_left (2*p+1) hcl',
      Nat.zero_le (p^9),Nat.zero_le (p^8)]
  · have hcu : C L ≤ 319*L^4 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 4),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 4),
        Nat.pow_le_pow_right hL (by decide : 2 ≤ 4),
        Nat.pow_le_pow_right hL (by decide : 3 ≤ 4)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 4))
    change 2*((2*p+1)*C L) ≤ 2^15*p^9
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^9)]
  · decide

set_option maxHeartbeats 2500000 in
lemma square_step_6 {p a q i t g : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a)
    (ha : 0 < a) (hp : 3 ≤ p) (hr : row p = q^i*g) :
    p^11 ≤ 4*a ∨ q^t ≤ 2^18*p^11 ∨ p ≤ 2^18*g^6 := by
  let L := row p
  let C (z : ℕ) := 243+162*z+162*z^2+180*z^3+210*z^4+252*z^5
  have hL : 0 < L := by unfold L row; omega
  have hL2 : p^2 ≤ L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^5 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  apply square_step (k := 6) (u := 18) (C := C L) pq hq hA ha (by omega) hr hD
  · let B (z : ℕ) := 449064+256608*z+224532*z^2+221760*z^3+232848*z^4+254016*z^5
    have hpol (z : ℕ) : z^6*B z + 3*(C z)^2 = 4*z*(C z)^2+3*(3^5)^2 := by
      unfold C B
      ring
    refine ⟨B L, ?_⟩
    have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2 + 3*(3^5)^2 = L^6*B L
    linarith only [hpol L,congrArg (fun r => r*(C L)^2) hl]
  · have hcl : 252*L^5 ≤ C L := by
      unfold C
      omega
    have hcl' := le_trans (Nat.mul_le_mul_left 252 (Nat.pow_le_pow_left hL2 5)) hcl
    change 3*(3^5)*p^11 ≤ 4*((2*p+1)*C L)
    linarith only [Nat.mul_le_mul_left (2*p+1) hcl',
      Nat.zero_le (p^11),Nat.zero_le (p^10)]
  · have hcu : C L ≤ 1209*L^5 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 5),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 5),
        Nat.pow_le_pow_right hL (by decide : 2 ≤ 5),
        Nat.pow_le_pow_right hL (by decide : 3 ≤ 5),
        Nat.pow_le_pow_right hL (by decide : 4 ≤ 5)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 5))
    change 2*((2*p+1)*C L) ≤ 2^18*p^11
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^11)]
  · decide

set_option maxHeartbeats 2500000 in
lemma square_step_7 {p a q i t g : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a)
    (ha : 0 < a) (hp : 3 ≤ p) (hr : row p = q^i*g) :
    p^13 ≤ 4*a ∨ q^t ≤ 2^21*p^13 ∨ p ≤ 2^21*g^7 := by
  let L := row p
  let C (z : ℕ) := 729+486*z+486*z^2+540*z^3+630*z^4+756*z^5+924*z^6
  have hL : 0 < L := by unfold L row; omega
  have hL2 : p^2 ≤ L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^6 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  apply square_step (k := 7) (u := 21) (C := C L) pq hq hA ha (by omega) hr hD
  · let B (z : ℕ) := 5003856+2918916*z+2594592*z^2+2594592*z^3+2751840*z^4+3027024*z^5+3415104*z^6
    have hpol (z : ℕ) : z^7*B z + 3*(C z)^2 = 4*z*(C z)^2+3*(3^6)^2 := by
      unfold C B
      ring
    refine ⟨B L, ?_⟩
    have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2 + 3*(3^6)^2 = L^7*B L
    linarith only [hpol L,congrArg (fun r => r*(C L)^2) hl]
  · have hcl : 924*L^6 ≤ C L := by
      unfold C
      omega
    have hcl' := le_trans (Nat.mul_le_mul_left 924 (Nat.pow_le_pow_left hL2 6)) hcl
    change 3*(3^6)*p^13 ≤ 4*((2*p+1)*C L)
    linarith only [Nat.mul_le_mul_left (2*p+1) hcl',
      Nat.zero_le (p^13),Nat.zero_le (p^12)]
  · have hcu : C L ≤ 4551*L^6 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 6),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 6),
        Nat.pow_le_pow_right hL (by decide : 2 ≤ 6),
        Nat.pow_le_pow_right hL (by decide : 3 ≤ 6),
        Nat.pow_le_pow_right hL (by decide : 4 ≤ 6),
        Nat.pow_le_pow_right hL (by decide : 5 ≤ 6)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 6))
    change 2*((2*p+1)*C L) ≤ 2^21*p^13
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^13)]
  · decide

set_option maxHeartbeats 2500000 in
lemma square_step_8 {p a q i t g : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a)
    (ha : 0 < a) (hp : 3 ≤ p) (hr : row p = q^i*g) :
    p^15 ≤ 4*a ∨ q^t ≤ 2^24*p^15 ∨ p ≤ 2^24*g^8 := by
  let L := row p
  let C (z : ℕ) := 2187+1458*z+1458*z^2+1620*z^3+1890*z^4+2268*z^5+2772*z^6+3432*z^7
  have hL : 0 < L := by unfold L row; omega
  have hL2 : p^2 ≤ L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^7 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  apply square_step (k := 8) (u := 24) (C := C L) pq hq hA ha (by omega) hr hD
  · let B (z : ℕ) := 56293380+33359040*z+30023136*z^2+30326400*z^3+32432400*z^4+35925120*z^5+40772160*z^6+47114496*z^7
    have hpol (z : ℕ) : z^8*B z + 3*(C z)^2 = 4*z*(C z)^2+3*(3^7)^2 := by
      unfold C B
      ring
    refine ⟨B L, ?_⟩
    have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2 + 3*(3^7)^2 = L^8*B L
    linarith only [hpol L,congrArg (fun r => r*(C L)^2) hl]
  · have hcl : 3432*L^7 ≤ C L := by
      unfold C
      omega
    have hcl' := le_trans (Nat.mul_le_mul_left 3432 (Nat.pow_le_pow_left hL2 7)) hcl
    change 3*(3^7)*p^15 ≤ 4*((2*p+1)*C L)
    linarith only [Nat.mul_le_mul_left (2*p+1) hcl',
      Nat.zero_le (p^15),Nat.zero_le (p^14)]
  · have hcu : C L ≤ 17085*L^7 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 7),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 7),
        Nat.pow_le_pow_right hL (by decide : 2 ≤ 7),
        Nat.pow_le_pow_right hL (by decide : 3 ≤ 7),
        Nat.pow_le_pow_right hL (by decide : 4 ≤ 7),
        Nat.pow_le_pow_right hL (by decide : 5 ≤ 7),
        Nat.pow_le_pow_right hL (by decide : 6 ≤ 7)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 7))
    change 2*((2*p+1)*C L) ≤ 2^24*p^15
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^15)]
  · decide

set_option maxHeartbeats 2500000 in
lemma square_step_10 {p a q i t g : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a)
    (ha : 0 < a) (hp : 3 ≤ p) (hr : row p = q^i*g) :
    p^19 ≤ 4*a ∨ q^t ≤ 2^30*p^19 ∨ p ≤ 2^30*g^10 := by
  let L := row p
  let C (z : ℕ) := 19683+13122*z+13122*z^2+14580*z^3+17010*z^4+20412*z^5+24948*z^6+30888*z^7+38610*z^8+48620*z^9
  have hL : 0 < L := by unfold L row; omega
  have hL2 : p^2 ≤ L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^9 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  apply square_step (k := 10) (u := 30) (C := C L) pq hq hA ha (by omega) hr hD
  · let B (z : ℕ) := 7273104696+4407942240*z+4040613720*z^2+4144219200*z^3+4489570800*z^4+5028319296*z^5+5761615860*z^6+6713815680*z^7+7926032400*z^8+9455617600*z^9
    have hpol (z : ℕ) : z^10*B z + 3*(C z)^2 = 4*z*(C z)^2+3*(3^9)^2 := by
      unfold C B
      ring
    refine ⟨B L, ?_⟩
    have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2 + 3*(3^9)^2 = L^10*B L
    linarith only [hpol L,congrArg (fun r => r*(C L)^2) hl]
  · have hcl : 48620*L^9 ≤ C L := by
      unfold C
      omega
    have hcl' := le_trans (Nat.mul_le_mul_left 48620 (Nat.pow_le_pow_left hL2 9)) hcl
    change 3*(3^9)*p^19 ≤ 4*((2*p+1)*C L)
    linarith only [Nat.mul_le_mul_left (2*p+1) hcl',
      Nat.zero_le (p^19),Nat.zero_le (p^18)]
  · have hcu : C L ≤ 240995*L^9 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 9),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 9),
        Nat.pow_le_pow_right hL (by decide : 2 ≤ 9),
        Nat.pow_le_pow_right hL (by decide : 3 ≤ 9),
        Nat.pow_le_pow_right hL (by decide : 4 ≤ 9),
        Nat.pow_le_pow_right hL (by decide : 5 ≤ 9),
        Nat.pow_le_pow_right hL (by decide : 6 ≤ 9),
        Nat.pow_le_pow_right hL (by decide : 7 ≤ 9),
        Nat.pow_le_pow_right hL (by decide : 8 ≤ 9)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 9))
    change 2*((2*p+1)*C L) ≤ 2^30*p^19
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^19)]
  · decide

set_option maxHeartbeats 2200000 in
lemma square_norm {p a q i t g : ℕ} (hp : p.Prime) (op : Odd p)
    (ha : a.Prime) (oa : Odd a) (hpa : p < a) (pq : q.Prime) (hq : 7 ≤ q)
    (hr : row p=q^i*g) (h' : q^t ∣ row a) (hg : 0 < g) :
    ((q^t)^3 ≤ 576*a^4 ∨ q^t ≤ 4*a*g^2) ∨ (q^i)^2 ≤ 8*a ∨ q^i ≤ 2^12*g^3 := by
  have hi : q^i ∣ row p := ⟨_,hr⟩
  have hx : 0 < q^i := pow_pos pq.pos _
  rcases le_total i t with hit|hit
  case inr =>
    left
    right
    have hl := common_row_sum hpa pq hq ((pow_dvd_pow q hit).trans hi) h'
    exact le_trans (by omega : q^t ≤ 4*a) (Nat.le_mul_of_pos_right _ (pow_pos hg _))
  rcases le_total (i*2) t with hi2|hi2
  · right
    have hs : (q^i)^2 ≤ 8*a ∨ (q^i)^2 ≤ 32*p^3 := by
      have hh := cubic_small op oa hp.two_le hpa pq hq hi ((pow_dvd_pow q hi2).trans h')
        (show i ≤ i*2 by omega)
      rw [pow_mul] at hh
      exact hh.elim id id
    rcases hs with hs|hs
    · exact Or.inl hs
    right
    have hp2 : p^2 ≤ q^i*g := by rw [← hr]; unfold row; omega
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hx 3)
    linarith only [Nat.pow_le_pow_left hs 2,Nat.pow_le_pow_left hp2 3,Nat.zero_le ((q^i)^3*g^3)]
  left
  have haa := (pow_dvd_pow q hit).trans h'
  have hq2 : q^i ≤ 2*a := by
    have := common_row_sum hpa pq hq hi haa
    omega
  obtain ⟨y,z,hy,hz,he⟩ : ∃ y z : ℕ, q^i*y ≤ 2*a ∧
      (q^i*y)^2+(z^2+3)=2*row a+2*row p ∧ row a = row p+q^i*y*z := by
    have hh : (a-p)^2+((p+a+1)^2+3)=2*row a+2*row p ∧
        row a = row p+(a-p)*(p+a+1) := by
      have hpa' : a-p+p=a := Nat.sub_add_cancel hpa.le
      unfold row
      constructor
      · linarith only [congrArg (fun x => x*(a-p)) hpa',
          congrArg (fun x => x*a) hpa',congrArg (fun x => x*p) hpa']
      · linarith only [congrArg (fun x => x*(p+a+1)) hpa']
    rcases pair_cross_roots pq hq hpa hi haa with h|h
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,p+a+1,by omega,by rw [← hy]; exact hh.1,by rw [← hy]; exact hh.2⟩
    obtain ⟨y,hy⟩ := h
    refine ⟨y,a-p,by omega,?_,?_⟩
    · rw [← hy]
      linarith only [hh.1]
    · rw [← hy,mul_comm (p+a+1)]
      exact hh.2
  let N := q^(t-i)
  have hN : N ∣ q^i := pow_dvd_pow q (by omega)
  have hprod : q^t = q^i*N := by unfold N; rw [← pow_add,Nat.add_sub_of_le hit]
  have hd : N ∣ g+y*z := by
    have he' : row a = q^i*(g+y*z) := by rw [he,hr]; ring
    rw [hprod,he'] at h'
    exact Nat.dvd_of_mul_dvd_mul_left hx h'
  have hz' : N ∣ z^2+3 := by
    apply hN.trans
    have hh : q^i ∣ (q^i*y)^2 := (dvd_mul_right _ _).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    apply (Nat.dvd_add_right hh).mp
    · rw [hz]
      exact dvd_add (dvd_mul_of_dvd_right haa _) (dvd_mul_of_dvd_right hi _)
  have hbound : N ≤ g^2+3*y^2 := by
    apply Nat.le_of_dvd (by positivity)
    have h1 := (ZMod.natCast_eq_zero_iff _ N).mpr hd
    have h2 := (ZMod.natCast_eq_zero_iff _ N).mpr hz'
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at h1 h2 ⊢
    linear_combination ((g:ZMod N)-y*z)*h1 + (y:ZMod N)^2*h2
  rcases le_total (3*y^2) (g^2) with h|h
  · right
    rw [hprod]
    calc
      _ ≤ 2*a*(2*g^2) := Nat.mul_le_mul hq2 (by omega)
      _ = _ := by ring
  have hxy : q^t*q^i ≤ 24*a^2 := by
    calc
      _ = q^i*N*q^i := by rw [← hprod]
      _ ≤ q^i*(6*y^2)*q^i :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 6*(q^i*y)^2 := by ring
      _ ≤ 6*(2*a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _)
      _ = _ := by ring
  have hcx : (q^t)^3 ≤ 576*a^4 := by
    calc
      _ = (q^t)^2*q^t := by ring
      _ ≤ (q^t)^2*(q^i)^2 := Nat.mul_le_mul_left _ (by
        rw [← pow_mul]; exact Nat.pow_le_pow_right pq.pos hi2)
      _ = (q^t*q^i)^2 := by ring
      _ ≤ (24*a^2)^2 := Nat.pow_le_pow_left hxy _
      _ = _ := by ring
  exact Or.inl hcx

set_option maxHeartbeats 3000000 in
lemma outer_square {p a q i t g : ℕ} (hp : p.Prime) (op : Odd p) (ha : a.Prime)
    (oa : Odd a) (hpa : p < a) (pq : q.Prime) (hq : 7 ≤ q)
    (h : sig (p^2)=q^i*g) (h' : q^t ∣ row a) :
    (q^t)^5 ≤ 2^74*a^7*g^10 ∨ (q^i)^19 ≤ 2^408*a^2*g^114 := by
  by_cases hx : (q^t)^5 ≤ 2^74*a^7*g^10
  · exact Or.inl hx
  replace hx := lt_of_not_ge hx
  right
  have hr : row p = q^i*g := by
    rw [sig_pp hp] at h
    rw [← h]
    simp [Finset.sum_range_succ,row]
    ring
  have hg : 0 < g := by
    by_contra! hg
    rw [show g = 0 by omega,mul_zero] at hr
    unfold row at hr
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨z,hz⟩ := op
    omega
  have hbound : q^i ≤ 2*p^2 := by
    have hg1 := Nat.le_mul_of_pos_right (q^i) hg
    rw [← hr] at hg1
    unfold row at hg1
    linarith only [hg1,hp3,Nat.mul_le_mul_left p hp3]
  have capacity : 2^19*p^38 ≤ 2^408*a^2*g^133 → (q^i)^19 ≤ 2^408*a^2*g^114 := by
    intro hB
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hg 19)
    calc
      _ = (row p)^19 := by rw [hr,mul_pow]
      _ ≤ (2*p^2)^19 := Nat.pow_le_pow_left (by
        unfold row
        linarith only [hp3,Nat.mul_le_mul_left p hp3]) _
      _ = 2^19*p^38 := by ring
      _ ≤ 2^408*a^2*g^133 := hB
      _ = _ := by ring
  by_contra hbad
  have hlarge : 2^10 ≤ p := by
    by_contra! hs
    apply hbad
    apply capacity
    calc
      _ ≤ 2^19*(2^10)^38 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs.le _)
      _ ≤ 2^408 := by decide
      _ ≤ 2^408*a^2*g^133 :=
        (Nat.le_mul_of_pos_right _ (pow_pos ha.pos 2)).trans
          (Nat.le_mul_of_pos_right _ (pow_pos hg _))
  have h4 : (q^i)^2 ≤ 8*a := by
    rcases square_norm hp op ha oa hpa pq hq hr h' hg with h0|h0|h0
    · exfalso
      apply (not_le_of_gt hx)
      rcases h0 with hcx|hx0
      · refine le_of_not_gt (fun hc => (Nat.pow_lt_pow_left hc (by decide : 3 ≠ 0)).not_ge ?_)
        calc
          _ = ((q^t)^3)^5 := by ring
          _ ≤ (576*a^4)^5 := Nat.pow_le_pow_left hcx _
          _ = 576^5*a^20 := by ring
          _ ≤ 2^222*a^21*g^30 := (Nat.mul_le_mul (by decide : (576:ℕ)^5 ≤ 2^222)
            (Nat.pow_le_pow_right ha.pos (by decide : 20 ≤ 21))).trans
            (Nat.le_mul_of_pos_right _ (pow_pos hg _))
          _ = _ := by ring
      calc
        _ ≤ (4*a*g^2)^5 := Nat.pow_le_pow_left hx0 _
        _ = 2^10*a^5*g^10 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
          (Nat.pow_le_pow_right ha.pos (by decide)))
    · exact h0
    apply False.elim
    apply hbad
    calc
      _ ≤ (2^12*g^3)^19 := Nat.pow_le_pow_left h0 _
      _ = 2^228*g^57 := by ring
      _ ≤ 2^408*a^2*g^114 := Nat.mul_le_mul
          ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 228 ≤ 408)).trans
          (Nat.le_mul_of_pos_right _ (pow_pos ha.pos 2))) (Nat.pow_le_pow_right hg (by decide))
  have h5 : p^5 ≤ 4*a := by
    rcases square_step_3 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      by_cases hga : a ≤ 16*g^4
      · apply hbad
        have h2 : (q^i)^2 ≤ 8*(16*g^4) := h4.trans (Nat.mul_le_mul_left _ hga)
        calc
          _ ≤ ((q^i)^2)^10 := by rw [← pow_mul (q^i)]; exact Nat.pow_le_pow_right (pow_pos pq.pos _) (by decide)
          _ ≤ (8*(16*g^4))^10 := Nat.pow_le_pow_left h2 _
          _ = 2^70*g^40 := by ring
          _ ≤ 2^408*a^2*g^114 := Nat.mul_le_mul
            ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 70 ≤ 408)).trans
            (Nat.le_mul_of_pos_right _ (pow_pos ha.pos 2))) (Nat.pow_le_pow_right hg (by decide))
      have hp4 : p^4 ≤ 8*a*g^2 := by
        calc
          _ ≤ (row p)^2 := by
            rw [show p^4 = (p^2)^2 by ring]
            exact Nat.pow_le_pow_left (by unfold row; omega) _
          _ = (q^i)^2*g^2 := by rw [hr,mul_pow]
          _ ≤ _ := Nat.mul_le_mul_right _ h4
      have hb : p*g^2 ≤ a := by
        refine le_of_not_gt (fun hc => (Nat.pow_lt_pow_left hc (by decide : 4 ≠ 0)).not_ge ?_)
        have hpow : g^10 ≤ (g^4)^3 := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right hg (by decide)
        calc
          _ = p^4*g^8 := by ring
          _ ≤ 8*a*g^2*g^8 := Nat.mul_le_mul_right _ hp4
          _ = 8*a*g^10 := by ring
          _ ≤ 8*a*(g^4)^3 := Nat.mul_le_mul_left _ hpow
          _ ≤ a*(16*g^4)^3 := by linarith only [Nat.zero_le (a*g^12)]
          _ ≤ a*a^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_ge hga) _)
          _ = _ := by ring
      apply (not_le_of_gt hx)
      calc
        _ ≤ (2^9*p^5)^5 := Nat.pow_le_pow_left h1 _
        _ = 2^45*(p^4)^6*p := by ring
        _ ≤ 2^45*(8*a*g^2)^6*p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp4 _))
        _ = 2^63*a^6*g^10*(p*g^2) := by ring
        _ ≤ 2^63*a^6*g^10*a := Nat.mul_le_mul_left _ hb
        _ = 2^63*a^7*g^10 := by ring
        _ ≤ 2^74*a^7*g^10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    · exfalso
      apply hbad
      calc
        _ = ((q^i)^2)^2*(q^i)^15 := by ring
        _ ≤ (8*a)^2*(2*(2^9*g^3)^2)^15 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h4 2)
            (Nat.pow_le_pow_left (hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2))) 15)
        _ = 2^291*a^2*g^90 := by rw [show (2:ℕ)^291 = 2^240 * 2^51 by rfl]; ring
        _ ≤ 2^408*a^2*g^114 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h7 : p^7 ≤ 4*a := by
    rcases square_step_4 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply (not_le_of_gt hx)
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 0)
      calc
        _ ≤ (2^12*p^7)^5*p^0 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 5)
        _ = 2^60*(p^5)^7 := by ring
        _ ≤ 2^60*(4*a)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 7)
        _ = 2^74*a^7 := by ring
        _ ≤ (2^74*(2^10)^0)*a^7 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^74*p^0)*a^7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^74*a^7*p^0 := by ring
        _ ≤ 2^74*a^7*g^10*p^0 := by
          rw [mul_right_comm (2^74*a^7) (g^10)]
          exact Nat.le_mul_of_pos_right _ (pow_pos hg _)
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^5)^2*p^28 := by ring
        _ ≤ 2^19*(4*a)^2*(2^12*g^4)^28 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^359*a^2*g^112 := by rw [show (2:ℕ)^359 = 2^240 * 2^119 by rfl]; ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h9 : p^9 ≤ 4*a := by
    rcases square_step_5 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply (not_le_of_gt hx)
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 4)
      calc
        _ ≤ (2^15*p^9)^5*p^4 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 5)
        _ = 2^75*(p^7)^7 := by ring
        _ ≤ 2^75*(4*a)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h7 7)
        _ = 2^89*a^7 := by ring
        _ ≤ (2^74*(2^10)^4)*a^7 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^74*p^4)*a^7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^74*a^7*p^4 := by ring
        _ ≤ 2^74*a^7*g^10*p^4 := by
          rw [mul_right_comm (2^74*a^7) (g^10)]
          exact Nat.le_mul_of_pos_right _ (pow_pos hg _)
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^7)^2*p^24 := by ring
        _ ≤ 2^19*(4*a)^2*(2^15*g^5)^24 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h7 2))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^383*a^2*g^120 := by rw [show (2:ℕ)^383 = 2^240 * 2^143 by rfl]; ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h11 : p^11 ≤ 4*a := by
    rcases square_step_6 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply (not_le_of_gt hx)
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 8)
      calc
        _ ≤ (2^18*p^11)^5*p^8 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 5)
        _ = 2^90*(p^9)^7 := by ring
        _ ≤ 2^90*(4*a)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 7)
        _ = 2^104*a^7 := by ring
        _ ≤ (2^74*(2^10)^8)*a^7 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^74*p^8)*a^7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^74*a^7*p^8 := by ring
        _ ≤ 2^74*a^7*g^10*p^8 := by
          rw [mul_right_comm (2^74*a^7) (g^10)]
          exact Nat.le_mul_of_pos_right _ (pow_pos hg _)
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^9)^2*p^20 := by ring
        _ ≤ 2^19*(4*a)^2*(2^18*g^6)^20 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 2))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^383*a^2*g^120 := by rw [show (2:ℕ)^383 = 2^240 * 2^143 by rfl]; ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h13 : p^13 ≤ 4*a := by
    rcases square_step_7 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply (not_le_of_gt hx)
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 12)
      calc
        _ ≤ (2^21*p^13)^5*p^12 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 5)
        _ = 2^105*(p^11)^7 := by ring
        _ ≤ 2^105*(4*a)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h11 7)
        _ = 2^119*a^7 := by ring
        _ ≤ (2^74*(2^10)^12)*a^7 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^74*p^12)*a^7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^74*a^7*p^12 := by ring
        _ ≤ 2^74*a^7*g^10*p^12 := by
          rw [mul_right_comm (2^74*a^7) (g^10)]
          exact Nat.le_mul_of_pos_right _ (pow_pos hg _)
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^11)^2*p^16 := by ring
        _ ≤ 2^19*(4*a)^2*(2^21*g^7)^16 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h11 2))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^359*a^2*g^112 := by rw [show (2:ℕ)^359 = 2^240 * 2^119 by rfl]; ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h15 : p^15 ≤ 4*a := by
    rcases square_step_8 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply (not_le_of_gt hx)
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 16)
      calc
        _ ≤ (2^24*p^15)^5*p^16 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 5)
        _ = 2^120*(p^13)^7 := by ring
        _ ≤ 2^120*(4*a)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h13 7)
        _ = 2^134*a^7 := by ring
        _ ≤ (2^74*(2^10)^16)*a^7 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^74*p^16)*a^7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^74*a^7*p^16 := by ring
        _ ≤ 2^74*a^7*g^10*p^16 := by
          rw [mul_right_comm (2^74*a^7) (g^10)]
          exact Nat.le_mul_of_pos_right _ (pow_pos hg _)
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^13)^2*p^12 := by ring
        _ ≤ 2^19*(4*a)^2*(2^24*g^8)^12 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h13 2))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^311*a^2*g^96 := by rw [show (2:ℕ)^311 = 2^240 * 2^71 by rfl]; ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h19 : p^19 ≤ 4*a := by
    rcases square_step_10 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply (not_le_of_gt hx)
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 10)
      calc
        _ ≤ (2^30*p^19)^5*p^10 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 5)
        _ = 2^150*(p^15)^7 := by ring
        _ ≤ 2^150*(4*a)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15 7)
        _ = 2^164*a^7 := by ring
        _ ≤ (2^74*(2^10)^10)*a^7 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^74*p^10)*a^7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^74*a^7*p^10 := by ring
        _ ≤ 2^74*a^7*g^10*p^10 := by
          rw [mul_right_comm (2^74*a^7) (g^10)]
          exact Nat.le_mul_of_pos_right _ (pow_pos hg _)
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^15)^2*p^8 := by ring
        _ ≤ 2^19*(4*a)^2*(2^30*g^10)^8 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15 2))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^263*a^2*g^80 := by rw [show (2:ℕ)^263 = 2^240 * 2^23 by rfl]; ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  apply hbad
  apply capacity
  calc
    _ = 2^19*(p^19)^2 := by ring
    _ ≤ 2^19*(4*a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h19 2)
    _ = 2^23*a^2 := by ring
    _ ≤ 2^408*a^2*g^133 := (Nat.mul_le_mul_right _ (by decide : 2^23 ≤ (2:ℕ)^408)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hg _))

end SmallRows

namespace SmallRows

set_option maxHeartbeats 1200000 in
private lemma fifth_eq_int {x y : ℤ} {q n : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (e : (x : ZMod q) = y) (hy : (y : ZMod q) ≠ 0)
    (hd : (q:ℤ)^n ∣ x^5-y^5) : (q:ℤ)^n ∣ x-y := by
  let _ : Fact q.Prime := ⟨pq⟩
  let D := x^4+x^3*y+x^2*y^2+x*y^3+y^4
  have h5 : (5 : ZMod q) ≠ 0 := by
    intro h
    have hd5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by push_cast; exact h)
    have := Nat.le_of_dvd (by decide : 0 < 5) hd5
    omega
  have hD : ¬q ∣ D.natAbs := by
    intro h
    rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs] at h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd D q).mpr h
    unfold D at hz
    push_cast at hz
    rw [e] at hz
    exact mul_ne_zero h5 (pow_ne_zero 4 hy) (by linear_combination hz)
  have hprod : q^n ∣ (x-y).natAbs * D.natAbs := by
    rw [← Int.natAbs_mul,← Int.natCast_dvd_natCast,Int.dvd_natAbs,Nat.cast_pow]
    rw [show (x-y)*D=x^5-y^5 by unfold D; ring]
    exact hd
  have hd1 := ((pq.coprime_iff_not_dvd.mpr hD).pow_left n).dvd_of_dvd_mul_right hprod
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, Nat.cast_pow] at hd1
  exact hd1

set_option maxHeartbeats 1500000 in
private lemma fifth_approx {p r q i t j : ℕ} {B X : ℤ}
    (hp : p.Prime) (hr : r.Prime) (pq : q.Prime) (hq : 7 ≤ q)
    (hi : i ≠ 0) (hit : i ≤ t)
    (h : q^i ∣ sig (p^4)) (h' : q^t ∣ sig (r^4))
    (he : p^j ≡ r [MOD q^i])
    (hb : (p:ℤ)^5-1 ∣ B-125)
    (hb5 : ((p:ℤ)^5-1)^4 ∣ ((p:ℤ)^5)^j*B^5-125^5)
    (hX : ((p:ℤ)^4+p^3+p^2+p+1)^4 ∣ (p:ℤ)^j*B-X)
    (hne : X ≠ 125*r) :
    q^t ≤ (X-125*r).natAbs ∨ (q^i)^4 ≤ (X-125*r).natAbs := by
  let _ : Fact q.Prime := ⟨pq⟩
  let n := min t (i*4)
  have hq1 := dvd_pow_self q hi
  have hz : (q:ℤ)^i ∣ (p:ℤ)^5-1 := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hz' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (five_mod hp h)
    push_cast at hz' ⊢
    exact sub_eq_zero.mpr hz'
  have hr5 : (q:ℤ)^t ∣ (r:ℤ)^5-1 := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hz' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (five_mod hr h')
    push_cast at hz' ⊢
    exact sub_eq_zero.mpr hz'
  have h125 : (125 : ZMod q) ≠ 0 := by
    have h5 : (5 : ZMod q) ≠ 0 := by
      intro he'
      have hd5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by push_cast; exact he')
      have := Nat.le_of_dvd (by decide : 0 < 5) hd5
      omega
    rw [show (125:ZMod q)=5^3 by norm_num]
    exact pow_ne_zero 3 h5
  have hr0 : (r : ZMod q) ≠ 0 := by
    intro hr0
    have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((five_mod hr h').of_dvd (hq1.trans (pow_dvd_pow q hit)))
    push_cast at ht
    rw [hr0,zero_pow (by decide : 5 ≠ 0)] at ht
    exact zero_ne_one ht
  have hx : (((p:ℤ)^j * B : ℤ) : ZMod q) = ((125*(r:ℤ) : ℤ) : ZMod q) := by
    have hB := (ZMod.intCast_zmod_eq_zero_iff_dvd (B-125) q).mpr
      ((dvd_pow_self (q:ℤ) hi).trans (hz.trans hb))
    have hpr := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd hq1)
    push_cast at hB hpr ⊢
    rw [sub_eq_zero.mp hB,hpr,mul_comm]
  have hd : (q:ℤ)^n ∣ ((p:ℤ)^j * B)^5 - (125*r)^5 := by
    have hv : (q:ℤ)^n ∣ ((p:ℤ)^j * B)^5 - 125^5 := by
      rw [mul_pow,← pow_mul,mul_comm j, pow_mul]
      apply (pow_dvd_pow (q:ℤ) (show n ≤ i*4 from min_le_right _ _)).trans
      rw [pow_mul]
      exact (pow_dvd_pow_of_dvd hz 4).trans hb5
    have hv' := dvd_mul_of_dvd_right
      ((pow_dvd_pow (q:ℤ) (show n ≤ t from min_le_left _ _)).trans hr5) (125^5)
    convert dvd_sub hv hv' using 1
    ring
  have hd1 := fifth_eq_int pq hq hx (by push_cast; exact mul_ne_zero h125 hr0) hd
  have h2 : (q:ℤ)^n ∣ (p:ℤ)^j*B-X := by
    have hu : (q:ℤ)^i ∣ (p:ℤ)^4+p^3+p^2+p+1 := by
      have hv : q^i ∣ p^4+p^3+p^2+p+1 := by
        convert h using 1
        rw [sig_pp hp]
        simp [Finset.sum_range_succ]
        ring
      exact_mod_cast hv
    apply (pow_dvd_pow (q:ℤ) (show n ≤ i*4 from min_le_right _ _)).trans
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hu 4).trans hX
  have h3 : q^n ∣ (X-125*r).natAbs := by
    rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,Nat.cast_pow]
    convert dvd_sub hd1 h2 using 1
    ring
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) h3
  rcases le_total t (i*4) with he|he
  · rw [show n=t from min_eq_left he] at hh
    exact Or.inl hh
  rw [show n=i*4 from min_eq_right he,pow_mul] at hh
  exact Or.inr hh

set_option maxHeartbeats 2000000 in
private lemma fifth_1 {p r q i t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (pq : q.Prime) (hq : 7 ≤ q)
    (hi : i ≠ 0) (hit : i ≤ t)
    (h : q^i ∣ sig (p^4)) (h' : q^t ∣ sig (r^4))
    (he : p^1 ≡ r [MOD q^i]) (hs : 4*r < p^15) :
    q^t ≤ 2^17*p^15 ∨ (q^i)^4 ≤ 2^17*p^15 := by
  let B (y : ℤ) : ℤ := -11*y^3 + 15*y^2 - 25*y + 125
  let T (p : ℤ) : ℤ := 44*p^15 + 110*p^14 + 220*p^13 + 385*p^12 + 620*p^11 + 748*p^10 + 880*p^9 + 935*p^8 + 880*p^7 + 660*p^6 + 572*p^5 + 385*p^4 + 220*p^3 + 110*p^2 + 220*p + 11
  let X : ℤ := T p
  have h1 (y : ℤ) : y ∣ B y-125 := by
    refine ⟨-11*y^2 + 15*y - 25, ?_⟩
    unfold B
    ring
  have h2 (y : ℤ) : y^4 ∣ (y+1)^1*(B y)^5-125^5 := by
    refine ⟨-161051*y^12 + 937024*y^11 - 3726800*y^10 + 18392000*y^9 - 58217500*y^8 + 157200000*y^7 - 474100000*y^6 + 990000000*y^5 - 1916406250*y^4 + 4125000000*y^3 - 5156250000*y^2 + 6875000000*y - 10742187500, ?_⟩
    unfold B
    ring
  have h3 (p : ℤ) : (p^4+p^3+p^2+p+1)^4 ∣ p^1*B (p^5-1)-(T p) := by
    refine ⟨-11, ?_⟩
    unfold B T
    ring
  have hu : T p ≤ 7000*(p:ℤ)^15 := by
    have hp1 : (1:ℤ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp.pos)
    unfold T
    linarith only [
      pow_le_pow_right₀ hp1 (by decide : 0 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 1 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 2 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 3 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 4 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 5 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 6 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 7 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 8 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 9 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 10 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 11 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 12 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 13 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 14 ≤ 15)]
  have hl : 44*(p:ℤ)^15 ≤ T p := by
    have hp0 : 0 ≤ (p:ℤ) := by positivity
    unfold T
    linarith only [
      pow_nonneg hp0 1,
      pow_nonneg hp0 2,
      pow_nonneg hp0 3,
      pow_nonneg hp0 4,
      pow_nonneg hp0 5,
      pow_nonneg hp0 6,
      pow_nonneg hp0 7,
      pow_nonneg hp0 8,
      pow_nonneg hp0 9,
      pow_nonneg hp0 10,
      pow_nonneg hp0 11,
      pow_nonneg hp0 12,
      pow_nonneg hp0 13,
      pow_nonneg hp0 14,
      pow_nonneg hp0 15]
  have hs' : 4*(r:ℤ) < (p:ℤ)^15 := by exact_mod_cast hs
  have hr' : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hne : X ≠ 125*r := by unfold X; linarith only [hl,hs',hr']
  have hval : (X-125*r).natAbs ≤ 2^17*p^15 := by
    have hbu : (X-125*r).natAbs ≤ (131072*(p:ℤ)^15).toNat := by
      have h0 : 0 ≤ (p:ℤ)^15 := by positivity
      unfold X
      omega
    rw [show 131072*(p:ℤ)^15 = ((2^17*p^15:ℕ):ℤ) by push_cast; ring,Int.toNat_natCast] at hbu
    exact hbu
  have h22 := h2 ((p:ℤ)^5-1)
  rw [sub_add_cancel] at h22
  exact (fifth_approx hp hr pq hq hi hit h h' he (h1 _) h22 (h3 p) hne).imp
    (fun hv => hv.trans hval) (fun hv => hv.trans hval)

set_option maxHeartbeats 2000000 in
private lemma fifth_2 {p r q i t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (pq : q.Prime) (hq : 7 ≤ q)
    (hi : i ≠ 0) (hit : i ≤ t)
    (h : q^i ∣ sig (p^4)) (h' : q^t ∣ sig (r^4))
    (he : p^2 ≡ r [MOD q^i]) (hs : 4*r < p^15) :
    q^t ≤ 2^17*p^15 ∨ (q^i)^4 ≤ 2^17*p^15 := by
  let B (y : ℤ) : ℤ := -28*y^3 + 35*y^2 - 50*y + 125
  let T (p : ℤ) : ℤ := 168*p^15 + 560*p^14 + 1260*p^13 + 2345*p^12 + 3920*p^11 + 5376*p^10 + 6580*p^9 + 7280*p^8 + 7260*p^7 + 6160*p^6 + 4844*p^5 + 3360*p^4 + 1960*p^3 + 770*p^2 + 420*p + 112
  let X : ℤ := -(T p)
  have h1 (y : ℤ) : y ∣ B y-125 := by
    refine ⟨-28*y^2 + 35*y - 50, ?_⟩
    unfold B
    ring
  have h2 (y : ℤ) : y^4 ∣ (y+1)^2*(B y)^5-125^5 := by
    refine ⟨-17210368*y^13 + 73144064*y^12 - 224656768*y^11 + 751032800*y^10 - 1565623500*y^9 + 2904566875*y^8 - 5456150000*y^7 + 5893475000*y^6 - 6173125000*y^5 + 5624609375*y^4 + 6906250000*y^3 - 9296875000*y^2 + 13945312500*y - 29052734375, ?_⟩
    unfold B
    ring
  have h3 (p : ℤ) : (p^4+p^3+p^2+p+1)^4 ∣ p^2*B (p^5-1)-(-(T p)) := by
    refine ⟨112 - 28*p, ?_⟩
    unfold B T
    ring
  have hu : T p ≤ 52375*(p:ℤ)^15 := by
    have hp1 : (1:ℤ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp.pos)
    unfold T
    linarith only [
      pow_le_pow_right₀ hp1 (by decide : 0 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 1 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 2 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 3 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 4 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 5 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 6 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 7 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 8 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 9 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 10 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 11 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 12 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 13 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 14 ≤ 15)]
  have hl : 44*(p:ℤ)^15 ≤ T p := by
    have hp0 : 0 ≤ (p:ℤ) := by positivity
    unfold T
    linarith only [
      pow_nonneg hp0 1,
      pow_nonneg hp0 2,
      pow_nonneg hp0 3,
      pow_nonneg hp0 4,
      pow_nonneg hp0 5,
      pow_nonneg hp0 6,
      pow_nonneg hp0 7,
      pow_nonneg hp0 8,
      pow_nonneg hp0 9,
      pow_nonneg hp0 10,
      pow_nonneg hp0 11,
      pow_nonneg hp0 12,
      pow_nonneg hp0 13,
      pow_nonneg hp0 14,
      pow_nonneg hp0 15]
  have hs' : 4*(r:ℤ) < (p:ℤ)^15 := by exact_mod_cast hs
  have hr' : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hne : X ≠ 125*r := by unfold X; linarith only [hl,hs',hr']
  have hval : (X-125*r).natAbs ≤ 2^17*p^15 := by
    have hbu : (X-125*r).natAbs ≤ (131072*(p:ℤ)^15).toNat := by
      have h0 : 0 ≤ (p:ℤ)^15 := by positivity
      unfold X
      omega
    rw [show 131072*(p:ℤ)^15 = ((2^17*p^15:ℕ):ℤ) by push_cast; ring,Int.toNat_natCast] at hbu
    exact hbu
  have h22 := h2 ((p:ℤ)^5-1)
  rw [sub_add_cancel] at h22
  exact (fifth_approx hp hr pq hq hi hit h h' he (h1 _) h22 (h3 p) hne).imp
    (fun hv => hv.trans hval) (fun hv => hv.trans hval)

set_option maxHeartbeats 2000000 in
private lemma fifth_3 {p r q i t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (pq : q.Prime) (hq : 7 ≤ q)
    (hi : i ≠ 0) (hit : i ≤ t)
    (h : q^i ∣ sig (p^4)) (h' : q^t ∣ sig (r^4))
    (he : p^3 ≡ r [MOD q^i]) (hs : 4*r < p^15) :
    q^t ≤ 2^17*p^15 ∨ (q^i)^4 ≤ 2^17*p^15 := by
  let B (y : ℤ) : ℤ := -52*y^3 + 60*y^2 - 75*y + 125
  let T (p : ℤ) : ℤ := 208*p^15 + 780*p^14 + 1880*p^13 + 3640*p^12 + 6240*p^11 + 8996*p^10 + 11440*p^9 + 13065*p^8 + 13520*p^7 + 12220*p^6 + 9984*p^5 + 7280*p^4 + 4680*p^3 + 2340*p^2 + 1040*p + 312
  let X : ℤ := T p
  have h1 (y : ℤ) : y ∣ B y-125 := by
    refine ⟨-52*y^2 + 60*y - 75, ?_⟩
    unfold B
    ring
  have h2 (y : ℤ) : y^4 ∣ (y+1)^3*(B y)^5-125^5 := by
    refine ⟨-380204032*y^14 + 1052872704*y^13 - 2363901696*y^12 + 5854138368*y^11 - 6294787200*y^10 + 6446016000*y^9 - 5304780000*y^8 - 13197600000*y^7 + 16905037500*y^6 - 23123750000*y^5 + 37339453125*y^4 + 7312500000*y^3 - 10664062500*y^2 + 18281250000*y - 57128906250, ?_⟩
    unfold B
    ring
  have h3 (p : ℤ) : (p^4+p^3+p^2+p+1)^4 ∣ p^3*B (p^5-1)-(T p) := by
    refine ⟨-52*p^2 + 208*p - 312, ?_⟩
    unfold B T
    ring
  have hu : T p ≤ 97625*(p:ℤ)^15 := by
    have hp1 : (1:ℤ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp.pos)
    unfold T
    linarith only [
      pow_le_pow_right₀ hp1 (by decide : 0 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 1 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 2 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 3 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 4 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 5 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 6 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 7 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 8 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 9 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 10 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 11 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 12 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 13 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 14 ≤ 15)]
  have hl : 44*(p:ℤ)^15 ≤ T p := by
    have hp0 : 0 ≤ (p:ℤ) := by positivity
    unfold T
    linarith only [
      pow_nonneg hp0 1,
      pow_nonneg hp0 2,
      pow_nonneg hp0 3,
      pow_nonneg hp0 4,
      pow_nonneg hp0 5,
      pow_nonneg hp0 6,
      pow_nonneg hp0 7,
      pow_nonneg hp0 8,
      pow_nonneg hp0 9,
      pow_nonneg hp0 10,
      pow_nonneg hp0 11,
      pow_nonneg hp0 12,
      pow_nonneg hp0 13,
      pow_nonneg hp0 14,
      pow_nonneg hp0 15]
  have hs' : 4*(r:ℤ) < (p:ℤ)^15 := by exact_mod_cast hs
  have hr' : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hne : X ≠ 125*r := by unfold X; linarith only [hl,hs',hr']
  have hval : (X-125*r).natAbs ≤ 2^17*p^15 := by
    have hbu : (X-125*r).natAbs ≤ (131072*(p:ℤ)^15).toNat := by
      have h0 : 0 ≤ (p:ℤ)^15 := by positivity
      unfold X
      omega
    rw [show 131072*(p:ℤ)^15 = ((2^17*p^15:ℕ):ℤ) by push_cast; ring,Int.toNat_natCast] at hbu
    exact hbu
  have h22 := h2 ((p:ℤ)^5-1)
  rw [sub_add_cancel] at h22
  exact (fifth_approx hp hr pq hq hi hit h h' he (h1 _) h22 (h3 p) hne).imp
    (fun hv => hv.trans hval) (fun hv => hv.trans hval)

set_option maxHeartbeats 2000000 in
private lemma fifth_4 {p r q i t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (pq : q.Prime) (hq : 7 ≤ q)
    (hi : i ≠ 0) (hit : i ≤ t)
    (h : q^i ∣ sig (p^4)) (h' : q^t ∣ sig (r^4))
    (he : p^4 ≡ r [MOD q^i]) (hs : 4*r < p^15) :
    q^t ≤ 2^17*p^15 ∨ (q^i)^4 ≤ 2^17*p^15 := by
  let B (y : ℤ) : ℤ := -84*y^3 + 90*y^2 - 100*y + 125
  let T (p : ℤ) : ℤ := 84*p^15 + 330*p^14 + 840*p^13 + 1680*p^12 + 2940*p^11 + 4368*p^10 + 5740*p^9 + 6720*p^8 + 7140*p^7 + 6720*p^6 + 5712*p^5 + 4305*p^4 + 2940*p^3 + 1680*p^2 + 840*p + 336
  let X : ℤ := -(T p)
  have h1 (y : ℤ) : y ∣ B y-125 := by
    refine ⟨-84*y^2 + 90*y - 100, ?_⟩
    unfold B
    ring
  have h2 (y : ℤ) : y^4 ∣ (y+1)^4*(B y)^5-125^5 := by
    refine ⟨-4182119424*y^15 + 5675733504*y^14 - 8378463744*y^13 + 15328341504*y^12 + 13341053376*y^11 - 18946936800*y^10 + 30288888000*y^9 - 69174630000*y^8 - 14084700000*y^7 + 21087150000*y^6 - 37240000000*y^5 + 120946875000*y^4 + 4898437500*y^3 - 7792968750*y^2 + 15585937500*y - 97412109375, ?_⟩
    unfold B
    ring
  have h3 (p : ℤ) : (p^4+p^3+p^2+p+1)^4 ∣ p^4*B (p^5-1)-(-(T p)) := by
    refine ⟨-84*p^3 + 336*p^2 - 504*p + 336, ?_⟩
    unfold B T
    ring
  have hu : T p ≤ 52375*(p:ℤ)^15 := by
    have hp1 : (1:ℤ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp.pos)
    unfold T
    linarith only [
      pow_le_pow_right₀ hp1 (by decide : 0 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 1 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 2 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 3 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 4 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 5 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 6 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 7 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 8 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 9 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 10 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 11 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 12 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 13 ≤ 15),
      pow_le_pow_right₀ hp1 (by decide : 14 ≤ 15)]
  have hl : 44*(p:ℤ)^15 ≤ T p := by
    have hp0 : 0 ≤ (p:ℤ) := by positivity
    unfold T
    linarith only [
      pow_nonneg hp0 1,
      pow_nonneg hp0 2,
      pow_nonneg hp0 3,
      pow_nonneg hp0 4,
      pow_nonneg hp0 5,
      pow_nonneg hp0 6,
      pow_nonneg hp0 7,
      pow_nonneg hp0 8,
      pow_nonneg hp0 9,
      pow_nonneg hp0 10,
      pow_nonneg hp0 11,
      pow_nonneg hp0 12,
      pow_nonneg hp0 13,
      pow_nonneg hp0 14,
      pow_nonneg hp0 15]
  have hs' : 4*(r:ℤ) < (p:ℤ)^15 := by exact_mod_cast hs
  have hr' : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hne : X ≠ 125*r := by unfold X; linarith only [hl,hs',hr']
  have hval : (X-125*r).natAbs ≤ 2^17*p^15 := by
    have hbu : (X-125*r).natAbs ≤ (131072*(p:ℤ)^15).toNat := by
      have h0 : 0 ≤ (p:ℤ)^15 := by positivity
      unfold X
      omega
    rw [show 131072*(p:ℤ)^15 = ((2^17*p^15:ℕ):ℤ) by push_cast; ring,Int.toNat_natCast] at hbu
    exact hbu
  have h22 := h2 ((p:ℤ)^5-1)
  rw [sub_add_cancel] at h22
  exact (fifth_approx hp hr pq hq hi hit h h' he (h1 _) h22 (h3 p) hne).imp
    (fun hv => hv.trans hval) (fun hv => hv.trans hval)

set_option maxHeartbeats 3000000 in
lemma outer_fourth_plus {p r q i t g h : ℕ} (hp : p.Prime) (op : Odd p)
    (hr : r.Prime) (orr : Odd r) (hne : p≠r) (pq : q.Prime) (hq : 7≤q)
    (h3 : 3∣q-1) (hit : i≤t) (h1 : sig (p^4)=q^i*g) (h2 : sig (r^4)=q^t*h) :
    (q^i)^15 ≤ 2^492*q^t*(g^105*h^7) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨w,hw⟩ := op
    omega
  have hq0 := pq.pos
  have hq1 := pow_pos hq0 t
  have hp4 : p^4 ≤ q^i*g := by
    rw [← h1,sig_pp hp]
    exact Finset.single_le_sum (f:=fun j => p^j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by decide))
  have hr4 : r^4 ≤ q^t*h := by
    rw [← h2,sig_pp hr]
    exact Finset.single_le_sum (f:=fun j => r^j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by decide))
  have hg : 0 < g := Nat.pos_of_ne_zero (by
    intro hg
    rw [hg,mul_zero] at hp4
    exact (pow_pos hp.pos 4).not_ge hp4)
  have hh : 0 < h := Nat.pos_of_ne_zero (by
    intro hh
    rw [hh,mul_zero] at hr4
    exact (pow_pos hr.pos 4).not_ge hr4)
  by_cases hi : i = 0
  · rw [hi,pow_zero,one_pow]
    exact Nat.succ_le_of_lt (by positivity)
  rcases k2_four_plus hp op hr orr hne pq hq h3 hit h1 h2 with hbound|hbound
  case inr => exact hbound
  have hhalf : (q^i)^8 ≤ 2^16*(q^t*h) := by
    calc
      _ = ((q^i)^2)^4 := by ring
      _ ≤ (16*r)^4 := Nat.pow_le_pow_left hbound _
      _ = 2^16*r^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hr4
  by_cases hs : p^15 ≤ 4*r
  · have hu : q^i ≤ 2*p^4 := by
      have hu := Nat.le_mul_of_pos_right (q^i) hg
      rw [← h1,sig_pp hp] at hu
      simp [Finset.sum_range_succ] at hu
      linarith only [hu,hp3,Nat.mul_le_mul_left p hp3,Nat.mul_le_mul_left (p^2) hp3,
        Nat.mul_le_mul_left (p^3) hp3]
    calc
      _ ≤ (2*p^4)^15 := Nat.pow_le_pow_left hu _
      _ = 2^15*(p^15)^4 := by ring
      _ ≤ 2^15*(4*r)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ = 2^23*r^4 := by ring
      _ ≤ 2^23*(q^t*h) := Nat.mul_le_mul_left _ hr4
      _ = 2^23*q^t*h := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : (2:ℕ)^23 ≤ 2^492))
        ((Nat.le_self_pow (by decide : 7 ≠ 0) h).trans
          (Nat.le_mul_of_pos_left _ (pow_pos hg 105)))
  have hpq : q^i ∣ sig (p^4) := by rw [h1]; exact dvd_mul_right _ _
  have hrq : q^t ∣ sig (r^4) := by rw [h2]; exact dvd_mul_right _ _
  obtain ⟨j,hj,hj',he⟩ := fifth_relation hp hr pq hq hi hpq ((pow_dvd_pow q hit).trans hrq)
  have he' : q^t ≤ 2^17*p^15 ∨ (q^i)^4 ≤ 2^17*p^15 := by
    interval_cases j
    · exact fifth_1 hp hr pq hq hi hit hpq hrq he (lt_of_not_ge hs)
    · exact fifth_2 hp hr pq hq hi hit hpq hrq he (lt_of_not_ge hs)
    · exact fifth_3 hp hr pq hq hi hit hpq hrq he (lt_of_not_ge hs)
    · exact fifth_4 hp hr pq hq hi hit hpq hrq he (lt_of_not_ge hs)
  rcases he' with ht|hi'
  · have hv : (q^i)^8 ≤ 2^33*p^15*h := by
      calc
        _ ≤ 2^16*(q^t*h) := hhalf
        _ ≤ 2^16*(2^17*p^15*h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
        _ = _ := by ring
    have h17 : (q^i)^17 ≤ 2^132*g^15*h^4 := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos hq0 i) 15)
      calc
        _ = ((q^i)^8)^4 := by ring
        _ ≤ (2^33*p^15*h)^4 := Nat.pow_le_pow_left hv _
        _ = 2^132*(p^4)^15*h^4 := by ring
        _ ≤ 2^132*(q^i*g)^15*h^4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp4 _))
        _ = _ := by ring
    calc
      _ ≤ (q^i)^17 := Nat.pow_le_pow_right (pow_pos hq0 _) (by decide)
      _ ≤ 2^132*g^15*h^4 := h17
      _ = 2^132*(g^15*h^4) := by ring
      _ ≤ 2^492*q^t*(g^105*h^7) := Nat.mul_le_mul
        ((by decide : (2:ℕ)^132 ≤ 2^492).trans (Nat.le_mul_of_pos_right _ hq1))
        (by
          exact Nat.mul_le_mul (Nat.pow_le_pow_right hg (by decide)) (Nat.pow_le_pow_right hh (by decide)))
  have hu : q^i ≤ 2^68*g^15 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos hq0 i) 15)
    calc
      _ = ((q^i)^4)^4 := by ring
      _ ≤ (2^17*p^15)^4 := Nat.pow_le_pow_left hi' _
      _ = 2^68*(p^4)^15 := by ring
      _ ≤ 2^68*(q^i*g)^15 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp4 _)
      _ = _ := by ring
  calc
    _ = (q^i)^8*(q^i)^7 := by ring
    _ ≤ 2^16*(q^t*h)*(2^68*g^15)^7 := Nat.mul_le_mul hhalf (Nat.pow_le_pow_left hu _)
    _ = 2^492*q^t*(g^105*h^1) := by rw [show (2:ℕ)^492 = 2^240 * 2^252 by rfl]; ring
    _ ≤ 2^492*q^t*(g^105*h^7) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide)))

lemma outer_fourth {p r q i t g h : ℕ} (hp : p.Prime) (op : Odd p)
    (hr : r.Prime) (orr : Odd r) (hne : p≠r) (pq : q.Prime) (hq : 7≤q)
    (h3 : 3∣q-1) (hit : i≤t) (h1 : sig (p^4)=q^i*g) (h2 : sig (r^4)=q^t*h) :
    (q^i)^15 ≤ 2^492*q^t*(g*h)^105 := by
  have hh : 0<h := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at h2
    exact (sig_pos (pow_pos hr.pos 4)).ne' h2)
  apply (outer_fourth_plus hp op hr orr hne pq hq h3 hit h1 h2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide)))

end SmallRows

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

set_option maxHeartbeats 2000000 in
private lemma outer_pack {X Y F g h z G W q a u : ℕ}
    (hg : 0 < g)
    (hG : g*h*z ≤ G) (hw : W ≤ q*F*X^2*Y^2*G^2)
    (hx : X^19 ≤ u^408*a^2*g^114)
    (hy : Y^15 ≤ u^492*F*(z*h)^105) :
    W^285 ≤ u^30936*q^285*a^60*F^323*G^4560 := by
  have hbudget : g^3420*(z*h)^3990*G^570 ≤ G^4560 := by
    calc
      _ ≤ g^3990*(z*h)^3990*G^570 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg (by decide)))
      _ = (g*h*z)^3990*G^570 := by ring
      _ ≤ G^3990*G^570 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hG _)
      _ = G^4560 := by ring
  calc
    _ ≤ (q*F*X^2*Y^2*G^2)^285 := Nat.pow_le_pow_left hw _
    _ = (X^19)^30*(Y^15)^38*(q*F*G^2)^285 := by ring
    _ ≤ (u^408*a^2*g^114)^30*(u^492*F*(z*h)^105)^38*(q*F*G^2)^285 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _))
    _ = u^30936*q^285*a^60*F^323*(g^3420*(z*h)^3990*G^570) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hbudget

set_option maxHeartbeats 1500000 in
lemma Data.outer_rows {a b c q e s t j G : ℕ}
    (d : Data a b c q e s) (hq : 7 ≤ q) (h3 : 3 ∣ q-1)
    (hj : 5 ≤ j) (hjq : ¬q ∣ j) (hG : sig s = tailQ q s*G)
    (hd : s ∣ G*(weight q s+j)) (ht : q^t ∣ row a) :
    (q^t)^5 ≤ 2^74*a^7*G^10 ∨
    ∃ F : ℕ, 0 < F ∧ (weight q s)^285 ≤ 2^30936*q^285*a^60*F^323*G^4560 ∧
      (F^2 ≤ weight q s ∨ F^3 ≤ 8*j^4*G ∨ F ≤ 2*G^4) ∧
      (F^2 ≤ weight q s ∨ F ≤ 2*G^4 ∨ ∃ p r h : ℕ, p.Prime ∧ Odd p ∧ p<a ∧ 0<h ∧ h≤G ∧
        F=q^r ∧ sig (p^4)=F*h ∧ p^4 ∣ weight q s+j) := by
  obtain ⟨X,F,Y,g,h,z,_,hF,_,hg,hh,hz,hghz,hw,hX,hY,_,hsize,hrow⟩ :=
    d.cofactor_split hq h3 hj hjq hG hd
  rcases le_or_gt ((q^t)^5) (2^74*a^7*G^10) with hsmall|hbig
  · exact Or.inl hsmall
  right
  have hgt : g ≤ G := (Nat.le_mul_of_pos_right _ hh).trans
    ((Nat.le_mul_of_pos_right _ hz).trans hghz)
  have hht : h ≤ G := (Nat.le_mul_of_pos_left _ hg).trans
    ((Nat.le_mul_of_pos_right _ hz).trans hghz)
  have hx : X^19 ≤ 2^408*a^2*g^114 := by
    rcases hX with rfl|⟨p,i,hp,op,hpa,rfl,hr⟩
    · rw [one_pow]
      have := d.pa.pos
      exact Nat.succ_le_of_lt (by positivity)
    rcases SmallRows.outer_square hp op d.pa d.oa hpa d.pq hq hr ht with h0|h0
    · exact False.elim (hbig.not_ge (h0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgt _))))
    exact h0
  have hy : Y^15 ≤ 2^492*F*(z*h)^105 := by
    rcases hY with rfl|⟨p,r,i,t',hp,op,hr,orr,hne,hit,rfl,rfl,hp',hr'⟩
    · rw [one_pow]
      exact Nat.succ_le_of_lt (by positivity)
    exact SmallRows.outer_fourth hp op hr orr hne d.pq hq h3 hit hp' hr'
  refine ⟨F,hF,outer_pack hg hghz hw hx hy,?_,?_⟩
  · rcases hsize with h0|h0|h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl (h0.trans (Nat.mul_le_mul_left _ hht)))
    exact Or.inr (Or.inr h0)
  rcases hrow with h0|h0|⟨p,r,hp,op,hpa,hf,hr,hdv⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  exact Or.inr (Or.inr ⟨p,r,h,hp,op,hpa,hh,hht,hf,hr,hdv⟩)

private lemma no_fifth_small {q : ℕ} (ho : Odd q) (hq : 7 ≤ q)
    (h3 : 3 ∣ q-1) (h31 : q < 31) (h : q = 4+1 ∨ 4+1 ∣ q-1) : False := by
  rcases h with h|h
  · omega
  have h2 : 2 ∣ q-1 := by
    obtain ⟨u,hu⟩ := ho
    exact ⟨u, by omega⟩
  have h6 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have h30 := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6 h
  have hle : 30 ≤ q-1 := Nat.le_of_dvd (by omega) h30
  omega

set_option maxHeartbeats 1200000 in
lemma Data.outer_small_rows {a b c q e s t j G : ℕ}
    (d : Data a b c q e s) (hq : 7 ≤ q) (h3 : 3 ∣ q-1) (h31 : q < 31)
    (hj : 5 ≤ j) (hjq : ¬q ∣ j) (hG : sig s = tailQ q s*G)
    (hd : s ∣ G*(weight q s+j)) (ht : q^t ∣ row a) :
    (q^t)^3 ≤ 2^10*a^4 ∨ q^t ≤ 4*a*G^2 ∨
    weight q s ≤ 8*q*a*G^2 ∨ weight q s ≤ 2^24*q*G^8 := by
  obtain ⟨X,F,Y,g,h,z,_,_,_,hg,hh,hz,hghz,hw,hX,hY,hF,_,_⟩ :=
    d.cofactor_split hq h3 hj hjq hG hd
  have h1 {p i L : ℕ} (hp : p.Prime) (hr : sig (p^4)=q^i*L) : q^i=1 := by
    by_cases hi : i = 0
    · rw [hi,pow_zero]
    have hd' := (dvd_pow_self q hi).trans (show q^i ∣ sig (p^4) from ⟨_,hr⟩)
    have h := prime_index hp d.pq (by decide : Nat.Prime (4+1)) hd'
    exact (no_fifth_small d.oq hq h3 h31 h).elim
  have hf : F=1 := by
    rcases hF with h|⟨r,i,hp,h0,hr⟩
    · exact h
    rw [h0] at hr ⊢
    exact h1 hp hr
  have hy : Y=1 := by
    rcases hY with h|⟨p,r,i,t',hp,_,_,_,_,_,h0,_,hr,_⟩
    · exact h
    rw [h0] at hr ⊢
    exact h1 hp hr
  rw [hf,hy,one_pow,mul_one,mul_one] at hw
  have hgt : g ≤ G := (Nat.le_mul_of_pos_right _ hh).trans
    ((Nat.le_mul_of_pos_right _ hz).trans hghz)
  have hxx : X^2 ≤ 8*a → weight q s ≤ 8*q*a*G^2 := by
    intro h
    exact hw.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans_eq (by ring))
  rcases hX with rfl|⟨p,i,hp,op,hpa,rfl,hr⟩
  · have := d.pa.pos
    exact .inr (.inr (.inl (hxx (by rw [one_pow];omega))))
  have hrow : row p = q^i*g := by
    rw [sig_pp hp] at hr
    rw [← hr]
    simp [Finset.sum_range_succ,row]
    ring
  rcases SmallRows.square_norm hp op d.pa d.oa hpa d.pq hq hrow ht hg with (h|h)|h|h
  · exact .inl (h.trans (Nat.mul_le_mul_right _ (by decide)))
  · exact .inr (.inl (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgt 2))))
  · exact .inr (.inr (.inl (hxx h)))
  refine .inr (.inr (.inr (hw.trans ?_)))
  calc
    _ ≤ q*(2^12*G^3)^2*G^2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgt 3))) _))
    _ = _ := by ring

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.SmallReturn
open PairBudget

lemma split_min {a b c d : ℕ} : a*min b c ≤ d ↔ a*b ≤ d ∨ a*c ≤ d := by
  rcases le_total b c with h|h
  · rw [min_eq_left h]
    have := Nat.mul_le_mul_left a h
    omega
  · rw [min_eq_right h]
    have := Nat.mul_le_mul_left a h
    omega

lemma split_max {a b c d : ℕ} : a ≤ b*max c d ↔ a ≤ b*c ∨ a ≤ b*d := by
  rcases le_total c d with h|h
  · rw [max_eq_right h]
    have := Nat.mul_le_mul_left b h
    omega
  · rw [max_eq_left h]
    have := Nat.mul_le_mul_left b h
    omega

set_option maxHeartbeats 7000000 in
lemma four_00 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime) :
    b^3*(min ((q^i)) (min ((q^α)^3*(q^β)) ((q^α)^5))) ≤ 2^12*(max (a*b^4*T) (a^2*b^4*L)) := by
  let e := min (i) (min (α*3+β) (α*5))
  have hqe : q^e = min ((q^i)) (min ((q^α)^3*(q^β)) ((q^α)^5)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=13*L+117*b^2*L+39*a*L+265*a*b^2*L+78*a^2*L+346*a^2*b^2*L+91*a^3*L+229*a^3*b^2*L+78*a^4*L+81*a^4*b^2*L+39*a^5*L+13*a^6*L)
    (Q:=34*b*L+6*b*T+12*b^2*T+250*b^3*L+31*b^3*T+12*b^4*L+34*b^4*T+118*a*b*L+12*a*b*T+24*a*b^2*T+254*a*b^3*L+31*a*b^3*T+12*a*b^4*L+142*a*b^4*T+202*a^2*b*L+18*a^2*b*T+24*a^2*b^2*T+146*a^2*b^3*L+31*a^2*b^3*T+12*a^2*b^4*L+218*a^3*b*L+12*a^3*b*T+12*a^3*b^2*T+38*a^3*b^3*L+134*a^4*b*L+6*a^4*b*T+50*a^5*b*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (142+108*(b:ℤ)-173*S+12*S*(b:ℤ)+12*S^2+6*S^2*(b:ℤ)+6*S^3+13*W+68*W*(b:ℤ)-38*W*S-26*W*S*(b:ℤ)-14*W*S^2-14*W*S^2*(b:ℤ)-45*W^2+34*W^2*(b:ℤ)+22*W^2*S-17*W^2*S*(b:ℤ)-55*W^2*S^2-54*W^3-11*W^3*(b:ℤ)-37*W^3*S-46*W^3*S*(b:ℤ)-52*W^4-35*W^4*(b:ℤ)-26*W^4*S-39*W^5-28*W^5*(b:ℤ)-13*W^6) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 4 0 i e
        (-6*(T:ℤ)*(b:ℤ)+2*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 3 0 i e
        (-2*(T:ℤ)-14*(T:ℤ)*(b:ℤ)-44*W*(T:ℤ)+77*W*(T:ℤ)*(b:ℤ)+170*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 2 0 i e
        (44*(T:ℤ)-38*(T:ℤ)*(b:ℤ)-248*W*(T:ℤ)-131*W*(T:ℤ)*(b:ℤ)+8*W^2*(T:ℤ)+173*W^2*(T:ℤ)*(b:ℤ)+126*W^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 3 1 0 i e
        (78*(T:ℤ)+66*(T:ℤ)*(b:ℤ)-8*W*(T:ℤ)-109*W*(T:ℤ)*(b:ℤ)-120*W^2*(T:ℤ)-8*W^2*(T:ℤ)*(b:ℤ)+44*W^3*(T:ℤ)+95*W^3*(T:ℤ)*(b:ℤ)+54*W^4*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 5 0 0 i e
        (-6*(T:ℤ)-33*(T:ℤ)*(b:ℤ)-44*W*(T:ℤ)-61*W*(T:ℤ)*(b:ℤ)-54*W^2*(T:ℤ)-15*W^2*(T:ℤ)*(b:ℤ)+13*W^3*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 3 0 (13*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 1 (-34*(L:ℤ)-6*(T:ℤ)-50*(a:ℤ)*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 2 (117*(L:ℤ)-12*(T:ℤ)+148*(a:ℤ)*(L:ℤ)-12*(a:ℤ)*(T:ℤ)+81*(a:ℤ)^2*(L:ℤ))) (dvd_mul_right ((b:ℤ)^3) (-250*(L:ℤ)-31*(T:ℤ)-254*(a:ℤ)*(L:ℤ)-31*(a:ℤ)*(T:ℤ)-146*(a:ℤ)^2*(L:ℤ)-31*(a:ℤ)^2*(T:ℤ)-38*(a:ℤ)^3*(L:ℤ)-12*(b:ℤ)*(L:ℤ)-34*(b:ℤ)*(T:ℤ)-12*(b:ℤ)*(a:ℤ)*(L:ℤ)-142*(b:ℤ)*(a:ℤ)*(T:ℤ)-12*(b:ℤ)*(a:ℤ)^2*(L:ℤ))))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      13*L+117*b^2*L+39*a*L+265*a*b^2*L+78*a^2*L+346*a^2*b^2*L+91*a^3*L+229*a^3*b^2*L+78*a^4*L+81*a^4*b^2*L+39*a^5*L+13*a^6*L ≠
      34*b*L+6*b*T+12*b^2*T+250*b^3*L+31*b^3*T+12*b^4*L+34*b^4*T+118*a*b*L+12*a*b*T+24*a*b^2*T+254*a*b^3*L+31*a*b^3*T+12*a*b^4*L+142*a*b^4*T+202*a^2*b*L+18*a^2*b*T+24*a^2*b^2*T+146*a^2*b^3*L+31*a^2*b^3*T+12*a^2*b^4*L+218*a^3*b*L+12*a^3*b*T+12*a^3*b^2*T+38*a^3*b^3*L+134*a^4*b*L+6*a^4*b*T+50*a^5*b*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (a*b^4*T) (a^2*b^4*L)
    change (13*L+117*b^2*L+39*a*L+265*a*b^2*L+78*a^2*L+346*a^2*b^2*L+91*a^3*L+229*a^3*b^2*L+78*a^4*L+81*a^4*b^2*L+39*a^5*L+13*a^6*L)+(34*b*L+6*b*T+12*b^2*T+250*b^3*L+31*b^3*T+12*b^4*L+34*b^4*T+118*a*b*L+12*a*b*T+24*a*b^2*T+254*a*b^3*L+31*a*b^3*T+12*a*b^4*L+142*a*b^4*T+202*a^2*b*L+18*a^2*b*T+24*a^2*b^2*T+146*a^2*b^3*L+31*a^2*b^3*T+12*a^2*b^4*L+218*a^3*b*L+12*a^3*b*T+12*a^3*b^2*T+38*a^3*b^3*L+134*a^4*b*L+6*a^4*b*T+50*a^5*b*L) ≤ _*M
    have r0 : a*b^4*T ≤ M := (le_max_left _ _)
    have r1 : a^2*b^4*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 4 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 4 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 3 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 4 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a^2*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r23 : a^2*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a^2*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 3 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r25 : a^2*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 3 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r26 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r27 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r28 : a^3*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r29 : a^3*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r30 : a^3*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 2 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r31 : a^3*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 3 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r32 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r33 : a^4*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r34 : a^4*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 1 1 1 4 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r35 : a^4*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 2 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r36 : a^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r37 : a^5*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 1 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r38 : a^6*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 6 0 0 2 4 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,Nat.zero_le M]

set_option maxHeartbeats 7000000 in
lemma four_01 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime) :
    b^3*(min ((q^i)) (min ((q^α)^2*(q^β)^2) ((q^α)^5))) ≤ 2^11*(max (b^5*T) (b^6*L)) := by
  let e := min (i) (min (α*2+β*2) (α*5))
  have hqe : q^e = min ((q^i)) (min ((q^α)^2*(q^β)^2) ((q^α)^5)) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=19*b*L+48*b^2*L+3*b^4*L+9*b^5*T+9*b^6*L+34*a*b*L+53*a*b^2*L+6*a*b^2*T+49*a^2*b*L+101*a^2*b^2*L+6*a^2*b^2*T+57*a^2*b^4*L+26*a^3*b*L+53*a^3*b^2*L+12*a^3*b^2*T+11*a^4*b*L+48*a^4*b^2*L)
    (Q:=7*L+3*b*T+6*b^2*T+101*b^3*L+20*b^3*T+17*b^4*T+21*a*L+6*a*b*T+118*a*b^3*L+29*a*b^3*T+6*a*b^4*L+86*a*b^4*T+36*a*b^5*L+42*a^2*L+9*a^2*b*T+49*a^2*b^3*L+29*a^2*b^3*T+49*a^3*L+6*a^3*b*T+70*a^3*b^3*L+42*a^4*L+3*a^4*b*T+21*a^5*L+4*a^5*b*L+7*a^6*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (86+60*(b:ℤ)-88*S+6*S*(b:ℤ)+6*S^2+3*S^2*(b:ℤ)+3*S^3+29*W+58*W*(b:ℤ)-10*W*S-4*W*S*(b:ℤ)+2*W*S^2+2*W*S^2*(b:ℤ)+3*W^2+35*W^2*(b:ℤ)+29*W^2*S+14*W^2*S*(b:ℤ)+10*W^2*S^2-6*W^3+29*W^3*(b:ℤ)+55*W^3*S+58*W^3*S*(b:ℤ)-35*W^4+17*W^4*(b:ℤ)+77*W^4*S+21*W^5+46*W^5*(b:ℤ)+7*W^6) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 4 0 i e
        (-3*(T:ℤ)*(b:ℤ)-8*W*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 1 3 0 i e
        (8*(T:ℤ)+2*(T:ℤ)*(b:ℤ)-7*W*(T:ℤ)-17*W*(T:ℤ)*(b:ℤ)-80*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 2 0 i e
        (7*(T:ℤ)+8*(T:ℤ)*(b:ℤ)+80*W*(T:ℤ)+53*W*(T:ℤ)*(b:ℤ)+52*W^2*(T:ℤ)-203*W^2*(T:ℤ)*(b:ℤ)-258*W^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 4 1 0 i e
        (-52*(T:ℤ)+106*(T:ℤ)*(b:ℤ)+354*W*(T:ℤ)+194*W*(T:ℤ)*(b:ℤ)+40*W^2*(T:ℤ)-176*W^2*(T:ℤ)*(b:ℤ)-60*W^3*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 5 0 0 i e
        (-96*(T:ℤ)-81*(T:ℤ)*(b:ℤ)-40*W*(T:ℤ)+94*W*(T:ℤ)*(b:ℤ)+60*W^2*(T:ℤ)+39*W^2*(T:ℤ)*(b:ℤ)-7*W^3*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 3 0 (-7*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 1 (19*(L:ℤ)-3*(T:ℤ)-4*(a:ℤ)*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 2 (48*(L:ℤ)-6*(T:ℤ)+5*(a:ℤ)*(L:ℤ)+12*(a:ℤ)*(T:ℤ)+48*(a:ℤ)^2*(L:ℤ))) (dvd_mul_right ((b:ℤ)^3) (-101*(L:ℤ)-20*(T:ℤ)-118*(a:ℤ)*(L:ℤ)-29*(a:ℤ)*(T:ℤ)-49*(a:ℤ)^2*(L:ℤ)-29*(a:ℤ)^2*(T:ℤ)-70*(a:ℤ)^3*(L:ℤ)+3*(b:ℤ)*(L:ℤ)-17*(b:ℤ)*(T:ℤ)-6*(b:ℤ)*(a:ℤ)*(L:ℤ)-86*(b:ℤ)*(a:ℤ)*(T:ℤ)+57*(b:ℤ)*(a:ℤ)^2*(L:ℤ)+9*(b:ℤ)^2*(T:ℤ)-36*(b:ℤ)^2*(a:ℤ)*(L:ℤ)+9*(b:ℤ)^3*(L:ℤ))))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_three
    exact (show ∀ a b T L : ZMod 3, a ≠ 0 → b ≠ 0 → T=0 → L ≠ 0 →
      19*b*L+48*b^2*L+3*b^4*L+9*b^5*T+9*b^6*L+34*a*b*L+53*a*b^2*L+6*a*b^2*T+49*a^2*b*L+101*a^2*b^2*L+6*a^2*b^2*T+57*a^2*b^4*L+26*a^3*b*L+53*a^3*b^2*L+12*a^3*b^2*T+11*a^4*b*L+48*a^4*b^2*L ≠
      7*L+3*b*T+6*b^2*T+101*b^3*L+20*b^3*T+17*b^4*T+21*a*L+6*a*b*T+118*a*b^3*L+29*a*b^3*T+6*a*b^4*L+86*a*b^4*T+36*a*b^5*L+42*a^2*L+9*a^2*b*T+49*a^2*b^3*L+29*a^2*b^3*T+49*a^3*L+6*a^3*b*T+70*a^3*b^3*L+42*a^4*L+3*a^4*b*T+21*a^5*L+4*a^5*b*L+7*a^6*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^5*T) (b^6*L)
    change (19*b*L+48*b^2*L+3*b^4*L+9*b^5*T+9*b^6*L+34*a*b*L+53*a*b^2*L+6*a*b^2*T+49*a^2*b*L+101*a^2*b^2*L+6*a^2*b^2*T+57*a^2*b^4*L+26*a^3*b*L+53*a^3*b^2*L+12*a^3*b^2*T+11*a^4*b*L+48*a^4*b^2*L)+(7*L+3*b*T+6*b^2*T+101*b^3*L+20*b^3*T+17*b^4*T+21*a*L+6*a*b*T+118*a*b^3*L+29*a*b^3*T+6*a*b^4*L+86*a*b^4*T+36*a*b^5*L+42*a^2*L+9*a^2*b*T+49*a^2*b^3*L+29*a^2*b^3*T+49*a^3*L+6*a^3*b*T+70*a^3*b^3*L+42*a^4*L+3*a^4*b*T+21*a^5*L+4*a^5*b*L+7*a^6*L) ≤ _*M
    have r0 : b^5*T ≤ M := (le_max_left _ _)
    have r1 : b^6*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 4 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 4 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a*b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a*b^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 5 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r23 : a^2*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r25 : a^2*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r26 : a^2*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 3 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r27 : a^2*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r28 : a^2*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 4 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r29 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r30 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r31 : a^3*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r32 : a^3*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 2 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r33 : a^3*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r34 : a^3*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 3 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r35 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r36 : a^4*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 1 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r37 : a^4*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r38 : a^4*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 2 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r39 : a^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 0 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r40 : a^5*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 1 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r41 : a^6*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 6 0 0 0 6 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,Nat.zero_le M]

set_option maxHeartbeats 7000000 in
lemma four_02 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime) :
    b^3*(min ((q^i)) (min ((q^β)^4) (min ((q^α)^3*(q^β)^2) ((q^α)^6)))) ≤ 2^22*(max (b^5*T) (b^7*L)) := by
  let e := min (i) (min (β*4) (min (α*3+β*2) (α*6)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^4) (min ((q^α)^3*(q^β)^2) ((q^α)^6))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=5486*L+55174*b^2*L+33768*b^5*L+2821*b^5*T+4914*b^6*L+19395*b^7*L+16023*a*L+97748*a*b^2*L+14112*a*b^5*L+31611*a^2*L+121514*a^2*b^2*L+86536*a^2*b^3*L+159534*a^2*b^5*L+35792*a^3*L+107862*a^3*b^3*L+29871*a^4*L+158012*a^4*b^3*L+13848*a^5*L+1266*a^5*b*L+4181*a^6*L+14175*a^6*b*L)
    (Q:=14213*b*L+1894*b*T+5136*b^2*T+106824*b^3*L+9376*b^3*T+12445*b^4*L+10407*b^4*T+55510*a*b*L+3788*a*b*T+14760*a*b^2*T+98120*a*b^3*L+16639*a*b^3*T+126700*a*b^4*L+65842*a*b^4*T+79929*a*b^6*L+82632*a^2*b*L+5682*a^2*b*T+14760*a^2*b^2*T+14290*a^2*b^3*T+94395*a^2*b^4*L+81328*a^3*b*L+3788*a^3*b*T+2652*a^3*b^2*L+9624*a^3*b^2*T+203108*a^3*b^4*L+25856*a^4*b*L+1894*a^4*b*T+45226*a^4*b^2*L+68992*a^5*b^2*L+435*a^7*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (67935+50265*(b:ℤ)-81799*S+5136*S*(b:ℤ)+5136*S^2+3242*S^2*(b:ℤ)+3242*S^3+1348*S^3*(b:ℤ)+3941*W+27336*W*(b:ℤ)-15664*W*S-9180*W*S*(b:ℤ)-5392*W*S^2-2696*W*S^2*(b:ℤ)+1092*W*S^3-24927*W^2+10654*W^2*(b:ℤ)+2822*W^2*S-7356*W^2*S*(b:ℤ)-9506*W^2*S^2-11852*W^2*S^2*(b:ℤ)-26626*W^3-13047*W^3*(b:ℤ)-1871*W^3*S-8648*W^3*S*(b:ℤ)-7295*W^3*S^2-16504*W^4-19565*W^4*(b:ℤ)-13367*W^4*S-10452*W^4*S*(b:ℤ)-6925*W^5-19429*W^5*(b:ℤ)-6923*W^5*S-4181*W^6-11130*W^6*(b:ℤ)+435*W^7) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 4 0 i e
        (1348*(T:ℤ)-546*(T:ℤ)*(b:ℤ)-1348*S*(T:ℤ)-3788*W*(T:ℤ)*(b:ℤ)+8320*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 3 0 i e
        (-8320*(T:ℤ)-8516*(T:ℤ)*(b:ℤ)-643*W*(T:ℤ)+29907*W*(T:ℤ)*(b:ℤ)+36894*W^2*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 3 2 0 i e
        (643*(T:ℤ)-17029*(T:ℤ)*(b:ℤ)-36894*W*(T:ℤ)-7177*W*(T:ℤ)*(b:ℤ)+26984*W^2*(T:ℤ)+35122*W^2*(T:ℤ)*(b:ℤ)+35428*W^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 5 1 0 i e
        (-26984*(T:ℤ)-26314*(T:ℤ)*(b:ℤ)-45052*W*(T:ℤ)+9848*W*(T:ℤ)*(b:ℤ)+5966*W^2*(T:ℤ)+28748*W^2*(T:ℤ)*(b:ℤ)+10260*W^3*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 6 0 0 i e
        (9624*(T:ℤ)-5781*(T:ℤ)*(b:ℤ)-5966*W*(T:ℤ)-20866*W*(T:ℤ)*(b:ℤ)-10260*W^2*(T:ℤ)-6079*W^2*(T:ℤ)*(b:ℤ)-435*W^3*(T:ℤ)*(b:ℤ)) (by unfold e;omega)))))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 3 0 (5486*(L:ℤ)-435*(a:ℤ)*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 1 (-14213*(L:ℤ)-1894*(T:ℤ)-27084*(a:ℤ)*(L:ℤ)+14175*(a:ℤ)^2*(L:ℤ))) (dvd_add (Interpolation.extra hB 3 2 (55174*(L:ℤ)-5136*(T:ℤ)+42574*(a:ℤ)*(L:ℤ)-9624*(a:ℤ)*(T:ℤ)+23766*(a:ℤ)^2*(L:ℤ)-68992*(a:ℤ)^3*(L:ℤ))) (dvd_mul_right ((b:ℤ)^3) (-106824*(L:ℤ)-9376*(T:ℤ)-98120*(a:ℤ)*(L:ℤ)-16639*(a:ℤ)*(T:ℤ)+86536*(a:ℤ)^2*(L:ℤ)-14290*(a:ℤ)^2*(T:ℤ)+107862*(a:ℤ)^3*(L:ℤ)+158012*(a:ℤ)^4*(L:ℤ)-12445*(b:ℤ)*(L:ℤ)-10407*(b:ℤ)*(T:ℤ)-126700*(b:ℤ)*(a:ℤ)*(L:ℤ)-65842*(b:ℤ)*(a:ℤ)*(T:ℤ)-94395*(b:ℤ)*(a:ℤ)^2*(L:ℤ)-203108*(b:ℤ)*(a:ℤ)^3*(L:ℤ)+33768*(b:ℤ)^2*(L:ℤ)+2821*(b:ℤ)^2*(T:ℤ)+14112*(b:ℤ)^2*(a:ℤ)*(L:ℤ)+159534*(b:ℤ)^2*(a:ℤ)^2*(L:ℤ)+4914*(b:ℤ)^3*(L:ℤ)-79929*(b:ℤ)^3*(a:ℤ)*(L:ℤ)+19395*(b:ℤ)^4*(L:ℤ))))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      5486*L+55174*b^2*L+33768*b^5*L+2821*b^5*T+4914*b^6*L+19395*b^7*L+16023*a*L+97748*a*b^2*L+14112*a*b^5*L+31611*a^2*L+121514*a^2*b^2*L+86536*a^2*b^3*L+159534*a^2*b^5*L+35792*a^3*L+107862*a^3*b^3*L+29871*a^4*L+158012*a^4*b^3*L+13848*a^5*L+1266*a^5*b*L+4181*a^6*L+14175*a^6*b*L ≠
      14213*b*L+1894*b*T+5136*b^2*T+106824*b^3*L+9376*b^3*T+12445*b^4*L+10407*b^4*T+55510*a*b*L+3788*a*b*T+14760*a*b^2*T+98120*a*b^3*L+16639*a*b^3*T+126700*a*b^4*L+65842*a*b^4*T+79929*a*b^6*L+82632*a^2*b*L+5682*a^2*b*T+14760*a^2*b^2*T+14290*a^2*b^3*T+94395*a^2*b^4*L+81328*a^3*b*L+3788*a^3*b*T+2652*a^3*b^2*L+9624*a^3*b^2*T+203108*a^3*b^4*L+25856*a^4*b*L+1894*a^4*b*T+45226*a^4*b^2*L+68992*a^5*b^2*L+435*a^7*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^5*T) (b^7*L)
    change (5486*L+55174*b^2*L+33768*b^5*L+2821*b^5*T+4914*b^6*L+19395*b^7*L+16023*a*L+97748*a*b^2*L+14112*a*b^5*L+31611*a^2*L+121514*a^2*b^2*L+86536*a^2*b^3*L+159534*a^2*b^5*L+35792*a^3*L+107862*a^3*b^3*L+29871*a^4*L+158012*a^4*b^3*L+13848*a^5*L+1266*a^5*b*L+4181*a^6*L+14175*a^6*b*L)+(14213*b*L+1894*b*T+5136*b^2*T+106824*b^3*L+9376*b^3*T+12445*b^4*L+10407*b^4*T+55510*a*b*L+3788*a*b*T+14760*a*b^2*T+98120*a*b^3*L+16639*a*b^3*T+126700*a*b^4*L+65842*a*b^4*T+79929*a*b^6*L+82632*a^2*b*L+5682*a^2*b*T+14760*a^2*b^2*T+14290*a^2*b^3*T+94395*a^2*b^4*L+81328*a^3*b*L+3788*a^3*b*T+2652*a^3*b^2*L+9624*a^3*b^2*T+203108*a^3*b^4*L+25856*a^4*b*L+1894*a^4*b*T+45226*a^4*b^2*L+68992*a^5*b^2*L+435*a^7*L) ≤ _*M
    have r0 : b^5*T ≤ M := (le_max_left _ _)
    have r1 : b^7*L ≤ M := (le_max_right _ _)
    have r2 : L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r3 : b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 4 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : b^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 5 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : b^6*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 6 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 4 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a*b^4*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 4 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a*b^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 5 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r23 : a*b^6*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 6 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r25 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r26 : a^2*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r27 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r28 : a^2*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r29 : a^2*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r30 : a^2*b^3*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 3 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r31 : a^2*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 4 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r32 : a^2*b^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 5 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r33 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r34 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r35 : a^3*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r36 : a^3*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r37 : a^3*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 3 2 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r38 : a^3*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r39 : a^3*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 4 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r40 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r41 : a^4*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r42 : a^4*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 4 1 1 0 5 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r43 : a^4*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r44 : a^4*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 3 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r45 : a^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r46 : a^5*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r47 : a^5*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 2 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r48 : a^6*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 6 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r49 : a^6*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 6 1 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r50 : a^7*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 7 0 0 0 7 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,Nat.zero_le M]

set_option maxHeartbeats 7000000 in
lemma four_03 {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime) :
    b^2*(min ((q^i)) (min ((q^β)^3) (min ((q^α)^3*(q^β)) ((q^α)^5)))) ≤ 2^18*(max (b^3*T) (max (b^5*L) (a^5*b*L))) := by
  let e := min (i) (min (β*3) (min (α*3+β) (α*5)))
  have hqe : q^e = min ((q^i)) (min ((q^β)^3) (min ((q^α)^3*(q^β)) ((q^α)^5))) := by simp only [e,d.pow_min,pow_add,pow_mul]
  rw [← hqe]
  refine finish_b d.pq pb (d.hqa.trans d.hab) (P:=698*L+5847*b*L+493*b^2*L+540*b^2*T+6030*b^3*L+2040*b^4*L+2535*b^5*L+10003*a*b*L+2040*a*b^2*T+18269*a^2*b*L+9135*a^2*b^3*L+13941*a^3*b*L+9785*a^4*b*L+1519*a^5*b*L)
    (Q:=45*b*T+448*b^3*T+507*a*L+45*a*b*T+10178*a*b^2*L+90*a*b^3*L+6105*a*b^4*L+2606*a^2*L+45*a^2*b*T+4506*a^2*b^2*L+6101*a^3*L+9154*a^3*b^2*L+5790*a^4*L+3691*a^5*L+894*a^6*L) ?_ ?_ ?_ ?_
  · let W := (a:ℤ)-b
    let S := (b:ℤ)^2+b+1
    have hw : (q:ℤ)^α ∣ W := by
      rw [min_eq_left hc] at hr
      unfold W
      rw [← neg_sub]
      apply dvd_neg.mpr
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^β ∣ S := by
      have h := d.hB
      unfold row at h
      unfold S
      exact_mod_cast h
    have he : (L:ℤ)=(a:ℤ)^2*(b:ℤ)^1*T-(q:ℤ)^i := by
      have h : (q:ℤ)^i+L=(a:ℤ)^2*(b:ℤ)^1*T := by exact_mod_cast d.he
      omega
    push_cast
    rw [he]
    convert dvd_add (Interpolation.combine hw hs 0 0 1 i e
        (1052-540*(b:ℤ)-540*S-585*S*(b:ℤ)-585*S^2-630*S^2*(b:ℤ)-625*S^3+1234*W+109*W*(b:ℤ)+199*W*S-1016*W*S*(b:ℤ)-926*W*S^2-2231*W*S^2*(b:ℤ)+1710*W^2+831*W^2*(b:ℤ)+2676*W^2*S+87*W^2*S*(b:ℤ)-1780*W^2*S^2+1867*W^3+2295*W^3*(b:ℤ)+4234*W^3*S+2690*W^3*S*(b:ℤ)-25*W^4+2855*W^4*(b:ℤ)+5815*W^4*S+3691*W^5+3845*W^5*(b:ℤ)+894*W^6) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 0 3 0 i e
        (-5*(T:ℤ)-675*(T:ℤ)*(b:ℤ)+5*S*(T:ℤ)+625*S*(T:ℤ)*(b:ℤ)-3481*W*(T:ℤ)-3526*W*(T:ℤ)*(b:ℤ)+3481*W*S*(T:ℤ)-3847*W^2*(T:ℤ)+6867*W^2*(T:ℤ)*(b:ℤ)+3101*W^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 2 2 0 i e
        (3847*(T:ℤ)-2367*(T:ℤ)*(b:ℤ)-5324*W*(T:ℤ)-3893*W*(T:ℤ)*(b:ℤ)-215*W^2*(T:ℤ)-9415*W^2*(T:ℤ)*(b:ℤ)-18165*W^3*(T:ℤ)) (by unfold e;omega)) (dvd_add (Interpolation.combine hw hs 3 1 0 i e
        (2223*(T:ℤ)+2508*(T:ℤ)*(b:ℤ)+215*W*(T:ℤ)+7024*W*(T:ℤ)*(b:ℤ)+25321*W^2*(T:ℤ)+8375*W^2*(T:ℤ)*(b:ℤ)-1653*W^3*(T:ℤ)-14399*W^3*(T:ℤ)*(b:ℤ)-5633*W^4*(T:ℤ)) (by unfold e;omega)) (Interpolation.combine hw hs 5 0 0 i e
        (-7156*(T:ℤ)-3467*(T:ℤ)*(b:ℤ)+1653*W*(T:ℤ)+10262*W*(T:ℤ)*(b:ℤ)+5633*W^2*(T:ℤ)+1942*W^2*(T:ℤ)*(b:ℤ)-894*W^3*(T:ℤ)*(b:ℤ)) (by unfold e;omega))))) using 1
    unfold S W
    ring
  · have hB : (b:ℤ) ∣ (a:ℤ)^2+a+1 := by
      unfold row at hb
      exact_mod_cast hb
    push_cast
    convert dvd_add (Interpolation.extra hB 2 0 (698*(L:ℤ)-1903*(a:ℤ)*(L:ℤ)-894*(a:ℤ)^2*(L:ℤ))) (dvd_add (Interpolation.extra hB 2 1 (5847*(L:ℤ)-45*(T:ℤ)+4156*(a:ℤ)*(L:ℤ)+8266*(a:ℤ)^2*(L:ℤ)+1519*(a:ℤ)^3*(L:ℤ))) (dvd_mul_right ((b:ℤ)^2) (493*(L:ℤ)+540*(T:ℤ)-10178*(a:ℤ)*(L:ℤ)+2040*(a:ℤ)*(T:ℤ)-4506*(a:ℤ)^2*(L:ℤ)-9154*(a:ℤ)^3*(L:ℤ)+6030*(b:ℤ)*(L:ℤ)-448*(b:ℤ)*(T:ℤ)-90*(b:ℤ)*(a:ℤ)*(L:ℤ)+9135*(b:ℤ)*(a:ℤ)^2*(L:ℤ)+2040*(b:ℤ)^2*(L:ℤ)-6105*(b:ℤ)^2*(a:ℤ)*(L:ℤ)+2535*(b:ℤ)^3*(L:ℤ)))) using 1
    ring
  · intro h
    have hn := congrArg (fun x : ℕ => (x : ZMod 2)) h
    push_cast at hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.mod_two
    exact (show ∀ a b T L : ZMod 2, a=1 → b=1 → T=0 → L=1 →
      698*L+5847*b*L+493*b^2*L+540*b^2*T+6030*b^3*L+2040*b^4*L+2535*b^5*L+10003*a*b*L+2040*a*b^2*T+18269*a^2*b*L+9135*a^2*b^3*L+13941*a^3*b*L+9785*a^4*b*L+1519*a^5*b*L ≠
      45*b*T+448*b^3*T+507*a*L+45*a*b*T+10178*a*b^2*L+90*a*b^3*L+6105*a*b^4*L+2606*a^2*L+45*a^2*b*T+4506*a^2*b^2*L+6101*a^3*L+9154*a^3*b^2*L+5790*a^4*L+3691*a^5*L+894*a^6*L by decide) _ _ _ _ h₁ h₂ h₃ h₄ hn
  · let M := max (b^3*T) (max (b^5*L) (a^5*b*L))
    change (698*L+5847*b*L+493*b^2*L+540*b^2*T+6030*b^3*L+2040*b^4*L+2535*b^5*L+10003*a*b*L+2040*a*b^2*T+18269*a^2*b*L+9135*a^2*b^3*L+13941*a^3*b*L+9785*a^4*b*L+1519*a^5*b*L)+(45*b*T+448*b^3*T+507*a*L+45*a*b*T+10178*a*b^2*L+90*a*b^3*L+6105*a*b^4*L+2606*a^2*L+45*a^2*b*T+4506*a^2*b^2*L+6101*a^3*L+9154*a^3*b^2*L+5790*a^4*L+3691*a^5*L+894*a^6*L) ≤ _*M
    have r0 : b^3*T ≤ M := (le_max_left _ _)
    have r1 : b^5*L ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _))
    have r2 : a^5*b*L ≤ M := (le_trans (le_max_right _ _) (le_max_right _ _))
    have r3 : L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r4 : b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r5 : b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 1 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r6 : b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 2 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r7 : b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 0 2 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r8 : b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 3 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r9 : b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 0 4 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r10 : a*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r11 : a*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r12 : a*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 1 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r13 : a*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 2 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r14 : a*b^2*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 1 2 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r15 : a*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 3 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r16 : a*b^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 1 4 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r17 : a^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r18 : a^2*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r19 : a^2*b*T ≤ M := by
      apply le_trans _ r0
      simpa [mul_assoc] using d.term 2 1 1 0 3 1 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r20 : a^2*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 2 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r21 : a^2*b^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 2 3 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r22 : a^3*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r23 : a^3*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r24 : a^3*b^2*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 3 2 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r25 : a^4*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r26 : a^4*b*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 4 1 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r27 : a^5*L ≤ M := by
      apply le_trans _ r1
      simpa [mul_assoc] using d.term 5 0 0 0 5 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    have r28 : a^6*L ≤ M := by
      apply le_trans _ r2
      simpa [mul_assoc] using d.term 6 0 0 5 1 0 1 (by decide) (by decide) (by decide)
        (by decide) (.inr rfl)
    linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,Nat.zero_le M]

set_option maxHeartbeats 13000000 in
private lemma four_same_coeff {v : Exp} (hu : ∀ r, 0 < val v r)
    (v0 : cmp v ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp v ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,0⟩)
    (v2 : cmp v ⟨0,1,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v3 : cmp v ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩)
    (v4 : cmp v ⟨0,0,0,4,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v5 : cmp v ⟨2,1,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩)
    (c0 : cmp v ⟨0,0,3,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩ ∨
      cmp v ⟨0,0,1,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,5⟩)
    (c1 : cmp v ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩ ∨
      cmp v ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,0,1,0,0⟩)
    (c2 : cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨1,4,0,0,0,0,1,12⟩ ∨
      cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨2,4,0,0,0,1,0,12⟩ ∨
      cmp v ⟨0,3,3,1,0,0,0,0⟩ ⟨1,4,0,0,0,0,1,12⟩ ∨
      cmp v ⟨0,3,3,1,0,0,0,0⟩ ⟨2,4,0,0,0,1,0,12⟩ ∨
      cmp v ⟨0,3,5,0,0,0,0,0⟩ ⟨1,4,0,0,0,0,1,12⟩ ∨
      cmp v ⟨0,3,5,0,0,0,0,0⟩ ⟨2,4,0,0,0,1,0,12⟩)
    (c3 : cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨0,5,0,0,0,0,1,11⟩ ∨
      cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨0,6,0,0,0,1,0,11⟩ ∨
      cmp v ⟨0,3,2,2,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,11⟩ ∨
      cmp v ⟨0,3,2,2,0,0,0,0⟩ ⟨0,6,0,0,0,1,0,11⟩ ∨
      cmp v ⟨0,3,5,0,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,11⟩ ∨
      cmp v ⟨0,3,5,0,0,0,0,0⟩ ⟨0,6,0,0,0,1,0,11⟩)
    (c4 : cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨0,5,0,0,0,0,1,22⟩ ∨
      cmp v ⟨0,3,0,0,1,0,0,0⟩ ⟨0,7,0,0,0,1,0,22⟩ ∨
      cmp v ⟨0,3,0,4,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,22⟩ ∨
      cmp v ⟨0,3,0,4,0,0,0,0⟩ ⟨0,7,0,0,0,1,0,22⟩ ∨
      cmp v ⟨0,3,3,2,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,22⟩ ∨
      cmp v ⟨0,3,3,2,0,0,0,0⟩ ⟨0,7,0,0,0,1,0,22⟩ ∨
      cmp v ⟨0,3,6,0,0,0,0,0⟩ ⟨0,5,0,0,0,0,1,22⟩ ∨
      cmp v ⟨0,3,6,0,0,0,0,0⟩ ⟨0,7,0,0,0,1,0,22⟩)
    (c5 : cmp v ⟨0,2,0,0,1,0,0,0⟩ ⟨0,3,0,0,0,0,1,18⟩ ∨
      cmp v ⟨0,2,0,0,1,0,0,0⟩ ⟨0,5,0,0,0,1,0,18⟩ ∨
      cmp v ⟨0,2,0,0,1,0,0,0⟩ ⟨5,1,0,0,0,1,0,18⟩ ∨
      cmp v ⟨0,2,0,3,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,18⟩ ∨
      cmp v ⟨0,2,0,3,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,18⟩ ∨
      cmp v ⟨0,2,0,3,0,0,0,0⟩ ⟨5,1,0,0,0,1,0,18⟩ ∨
      cmp v ⟨0,2,3,1,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,18⟩ ∨
      cmp v ⟨0,2,3,1,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,18⟩ ∨
      cmp v ⟨0,2,3,1,0,0,0,0⟩ ⟨5,1,0,0,0,1,0,18⟩ ∨
      cmp v ⟨0,2,5,0,0,0,0,0⟩ ⟨0,3,0,0,0,0,1,18⟩ ∨
      cmp v ⟨0,2,5,0,0,0,0,0⟩ ⟨0,5,0,0,0,1,0,18⟩ ∨
      cmp v ⟨0,2,5,0,0,0,0,0⟩ ⟨5,1,0,0,0,1,0,18⟩)
    : cmp v ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,58⟩ := by
  rcases c1 with v6|v6
  · rcases c3 with v7|v7|v7|v7|v7|v7
    · exact finish 3 ⟨0,7,0,0,0,15,0,0⟩ hu
          (mul (mul (raise 4 v0) (mul (raise 18 v2) (raise 3 v3))) (mul (raise 6 v4) (mul (raise 13 v5) (raise 13 v7)))) (by decide) rfl
    · exact finish 2 ⟨0,0,0,0,0,6,0,64⟩ hu
          (mul (mul (raise 5 v2) (mul (raise 6 v3) (raise 5 v4))) (mul (raise 3 v5) (mul (raise 3 v6) (raise 4 v7)))) (by decide) rfl
    · rcases c0 with v8|v8
      · exact finish 2 ⟨0,0,0,0,0,10,0,86⟩ hu
            (mul (mul (raise 3 v2) (raise 3 v4)) (mul v5 (mul v7 (raise 3 v8)))) (by decide) rfl
      · rcases c4 with v9|v9|v9|v9|v9|v9|v9|v9
        · exact finish 4 ⟨0,0,0,0,0,20,0,61⟩ hu
              (mul (mul (raise 12 v2) (mul (raise 3 v4) (raise 8 v5))) (mul (raise 5 v7) (mul (raise 6 v8) (raise 3 v9)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,17,0,58⟩ hu
              (mul (mul (raise 12 v2) (raise 3 v4)) (mul (raise 8 v5) (mul (raise 8 v7) (raise 3 v9)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,20,0,61⟩ hu
              (mul (mul (raise 12 v2) (raise 8 v5)) (mul (raise 5 v7) (mul (raise 6 v8) (raise 3 v9)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,17,0,58⟩ hu
              (mul (mul (raise 12 v2) (raise 8 v5)) (mul (raise 8 v7) (raise 3 v9))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,20,0,100⟩ hu
              (mul (mul (raise 9 v2) (mul (raise 3 v4) (raise 5 v5))) (mul (raise 2 v7) (mul (raise 6 v8) (raise 3 v9)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,17,0,97⟩ hu
              (mul (mul (raise 9 v2) (raise 3 v4)) (mul (raise 5 v5) (mul (raise 5 v7) (raise 3 v9)))) (by decide) rfl
        · rcases c5 with v10|v10|v10|v10|v10|v10|v10|v10|v10|v10|v10|v10
          · exact finish 19 ⟨0,0,0,0,0,95,0,630⟩ hu
                (mul (mul (raise 32 v2) (mul (raise 26 v4) (raise 13 v5))) (mul (raise 29 v8) (mul (raise 12 v9) v10))) (by decide) rfl
          · exact finish 23 ⟨0,0,0,0,0,114,0,768⟩ hu
                (mul (mul (raise 38 v2) (mul (raise 32 v4) (raise 15 v5))) (mul (raise 33 v8) (mul (raise 15 v9) v10))) (by decide) rfl
          · exact finish 39 ⟨0,0,0,0,0,193,0,1283⟩ hu
                (mul (mul (raise 60 v2) (mul (raise 54 v4) (raise 26 v5))) (mul (raise 57 v8) (mul (raise 26 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,0,25,0,153⟩ hu
                (mul (mul (raise 9 v2) (mul (raise 6 v4) (raise 4 v5))) (mul (raise 8 v8) (mul (raise 3 v9) v10))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,0,44,0,291⟩ hu
                (mul (mul (raise 15 v2) (mul (raise 12 v4) (raise 6 v5))) (mul (raise 12 v8) (mul (raise 6 v9) v10))) (by decide) rfl
          · exact finish 11 ⟨0,0,0,0,0,53,0,329⟩ hu
                (mul (mul (raise 14 v2) (mul (raise 14 v4) (raise 8 v5))) (mul (raise 15 v8) (mul (raise 8 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,5,0,27⟩ hu
                (mul (mul (raise 2 v2) v4) (mul v5 (mul (raise 2 v8) v10))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,0,24,0,165⟩ hu
                (mul (mul (raise 8 v2) (mul (raise 7 v4) (raise 3 v5))) (mul (raise 6 v8) (mul (raise 3 v9) v10))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,13,0,77⟩ hu
                (mul (mul (raise 4 v4) (raise 2 v5)) (mul (raise 3 v8) (mul (raise 2 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,15,0,102⟩ hu
                (mul (mul (raise 5 v2) (mul (raise 4 v4) (raise 2 v5))) (mul (raise 5 v8) (mul v9 v10))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,34,0,240⟩ hu
                (mul (mul (raise 11 v2) (mul (raise 10 v4) (raise 4 v5))) (mul (raise 9 v8) (mul (raise 4 v9) v10))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,33,0,227⟩ hu
                (mul (mul (raise 6 v2) (mul (raise 10 v4) (raise 4 v5))) (mul (raise 9 v8) (mul (raise 4 v9) (raise 2 v10)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,17,0,136⟩ hu
              (mul (mul (raise 6 v2) (raise 6 v4)) (mul (raise 2 v5) (mul (raise 2 v7) (raise 3 v9)))) (by decide) rfl
    · rcases c2 with v8|v8|v8|v8|v8|v8
      · exact finish 20 ⟨0,0,0,0,0,64,0,644⟩ hu
            (mul (mul (raise 45 v2) (mul (raise 17 v4) (raise 27 v5))) (mul (raise 23 v6) (mul (raise 36 v7) (raise 4 v8)))) (by decide) rfl
      · exact finish 8 ⟨0,0,0,0,0,24,0,258⟩ hu
            (mul (mul (raise 17 v2) (mul (raise 7 v4) (raise 11 v5))) (mul (raise 11 v6) (mul (raise 14 v7) (raise 2 v8)))) (by decide) rfl
      · exact finish 8 ⟨0,0,0,0,0,28,0,260⟩ hu
            (mul (mul (raise 15 v2) (mul (raise 7 v4) (raise 9 v5))) (mul (raise 5 v6) (mul (raise 12 v7) (raise 4 v8)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,3,0,33⟩ hu
            (mul (mul v2 (mul v4 v5)) (mul v6 (mul v7 v8))) (by decide) rfl
      · exact finish 20 ⟨0,0,0,0,0,68,0,700⟩ hu
            (mul (mul (raise 39 v2) (mul (raise 19 v4) (raise 21 v5))) (mul (raise 17 v6) (mul (raise 32 v7) (raise 4 v8)))) (by decide) rfl
      · exact finish 4 ⟨0,0,0,0,0,13,0,143⟩ hu
            (mul (mul (raise 7 v2) (mul (raise 4 v4) (raise 4 v5))) (mul (raise 4 v6) (mul (raise 6 v7) v8))) (by decide) rfl
    · rcases c0 with v8|v8
      · exact finish 4 ⟨0,0,0,0,0,20,0,185⟩ hu
            (mul (mul (raise 5 v2) (raise 7 v4)) (mul v5 (mul v7 (raise 6 v8)))) (by decide) rfl
      · rcases c4 with v9|v9|v9|v9|v9|v9|v9|v9
        · exact finish 8 ⟨0,0,0,0,0,40,0,187⟩ hu
              (mul (mul (raise 19 v2) (mul (raise 11 v4) (raise 11 v5))) (mul (raise 5 v7) (mul (raise 12 v8) (raise 6 v9)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,17,0,110⟩ hu
              (mul (mul (raise 8 v2) (raise 7 v4)) (mul (raise 4 v5) (mul (raise 4 v7) (raise 3 v9)))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,40,0,187⟩ hu
              (mul (mul (raise 19 v2) (mul (raise 5 v4) (raise 11 v5))) (mul (raise 5 v7) (mul (raise 12 v8) (raise 6 v9)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,17,0,110⟩ hu
              (mul (mul (raise 8 v2) (raise 4 v4)) (mul (raise 4 v5) (mul (raise 4 v7) (raise 3 v9)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,20,0,113⟩ hu
              (mul (mul (raise 8 v2) (mul (raise 4 v4) (raise 4 v5))) (mul v7 (mul (raise 6 v8) (raise 3 v9)))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,34,0,259⟩ hu
              (mul (mul (raise 13 v2) (raise 11 v4)) (mul (raise 5 v5) (mul (raise 5 v7) (raise 6 v9)))) (by decide) rfl
        · rcases c5 with v10|v10|v10|v10|v10|v10|v10|v10|v10|v10|v10|v10
          · exact finish 19 ⟨0,0,0,0,0,95,0,630⟩ hu
                (mul (mul (raise 32 v2) (mul (raise 26 v4) (raise 13 v5))) (mul (raise 29 v8) (mul (raise 12 v9) v10))) (by decide) rfl
          · exact finish 23 ⟨0,0,0,0,0,114,0,768⟩ hu
                (mul (mul (raise 38 v2) (mul (raise 32 v4) (raise 15 v5))) (mul (raise 33 v8) (mul (raise 15 v9) v10))) (by decide) rfl
          · exact finish 39 ⟨0,0,0,0,0,193,0,1283⟩ hu
                (mul (mul (raise 60 v2) (mul (raise 54 v4) (raise 26 v5))) (mul (raise 57 v8) (mul (raise 26 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,0,25,0,153⟩ hu
                (mul (mul (raise 9 v2) (mul (raise 6 v4) (raise 4 v5))) (mul (raise 8 v8) (mul (raise 3 v9) v10))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,0,44,0,291⟩ hu
                (mul (mul (raise 15 v2) (mul (raise 12 v4) (raise 6 v5))) (mul (raise 12 v8) (mul (raise 6 v9) v10))) (by decide) rfl
          · exact finish 11 ⟨0,0,0,0,0,53,0,329⟩ hu
                (mul (mul (raise 14 v2) (mul (raise 14 v4) (raise 8 v5))) (mul (raise 15 v8) (mul (raise 8 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,5,0,27⟩ hu
                (mul (mul (raise 2 v2) v4) (mul v5 (mul (raise 2 v8) v10))) (by decide) rfl
          · exact finish 5 ⟨0,0,0,0,0,24,0,165⟩ hu
                (mul (mul (raise 8 v2) (mul (raise 7 v4) (raise 3 v5))) (mul (raise 6 v8) (mul (raise 3 v9) v10))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,13,0,77⟩ hu
                (mul (mul (raise 4 v4) (raise 2 v5)) (mul (raise 3 v8) (mul (raise 2 v9) (raise 2 v10)))) (by decide) rfl
          · exact finish 3 ⟨0,0,0,0,0,15,0,102⟩ hu
                (mul (mul (raise 5 v2) (mul (raise 4 v4) (raise 2 v5))) (mul (raise 5 v8) (mul v9 v10))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,34,0,240⟩ hu
                (mul (mul (raise 11 v2) (mul (raise 10 v4) (raise 4 v5))) (mul (raise 9 v8) (mul (raise 4 v9) v10))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,33,0,227⟩ hu
                (mul (mul (raise 6 v2) (mul (raise 10 v4) (raise 4 v5))) (mul (raise 9 v8) (mul (raise 4 v9) (raise 2 v10)))) (by decide) rfl
        · exact finish 4 ⟨0,0,0,0,0,17,0,149⟩ hu
              (mul (mul (raise 5 v2) (raise 7 v4)) (mul v5 (mul v7 (raise 3 v9)))) (by decide) rfl
    · exact finish 1 ⟨0,0,0,0,0,4,0,46⟩ hu
          (mul (mul v2 v3) (mul (raise 2 v4) v7)) (by decide) rfl
  · exact finish 1 ⟨0,0,0,0,0,3,0,58⟩ hu
        (mul (mul (raise 2 v0) (raise 4 v1)) (mul v3 (mul (raise 2 v4) (raise 2 v6)))) (by decide) rfl

set_option maxHeartbeats 3300000 in
lemma four_same {a b q α β i T L : ℕ}
    (d : Interpolation.Setup a b q α β i T L 2 1)
    (hr : q^(min α β) ∣ b-a) (hc : α ≤ β) (hb : b ∣ row a) (pb : b.Prime)
    (ht : 0 < T) (hl : 0 < L) (hx : q^α ≤ a) (hbx : b*q^α ≤ a^2*2)
    (hi : (q^β)^4 ≤ q^i) (hu : a^2*b*T ≤ q^i*2)
    (h3 : (q^α)^3 ≤ b^2*2^5 ∨ q^α*q^β ≤ b^2*2^5)
    (hst : (q^α ≤ T ∨ q^α ≤ L)) :
    (q^α)^7*(q^β)^7 ≤ 2^58*a^2*b^2*(q^i)^2*L^5 := by
  have hp : ∀ r, 0 < val ⟨a,b,q^α,q^β,q^i,L,T,2⟩ r := by
    have := d.pa.pos
    have := pb.pos
    have := d.pq.pos
    intro r
    simp only [val]
    positivity
  have hw := four_same_coeff hp
  simp only [PairBudget.cmp,PairBudget.val,pow_zero,pow_one,mul_one,one_mul] at hw
  have f0 := four_00 d hr hc hb pb
  simp only [split_min,split_max,or_assoc] at f0
  have f1 := four_01 d hr hc hb pb
  simp only [split_min,split_max,or_assoc] at f1
  have f2 := four_02 d hr hc hb pb
  simp only [split_min,split_max,or_assoc] at f2
  have f3 := four_03 d hr hc hb pb
  simp only [split_min,split_max,or_assoc] at f3
  have hz := hw d.hab.le hx hbx (Nat.pow_le_pow_right d.pq.pos hc) hi hu h3 hst (by simpa only [mul_assoc,mul_left_comm,mul_comm,or_assoc,or_left_comm,or_comm] using f0)
    (by simpa only [mul_assoc,mul_left_comm,mul_comm,or_assoc,or_left_comm,or_comm] using f1)
    (by simpa only [mul_assoc,mul_left_comm,mul_comm,or_assoc,or_left_comm,or_comm] using f2)
    (by simpa only [mul_assoc,mul_left_comm,mul_comm,or_assoc,or_left_comm,or_comm] using f3)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hz

end Empty.SmallReturn

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

set_option maxHeartbeats 2000000 in
lemma outer_pack_plus {X Y F g h z G W q a u : ℕ}
    (hg : 0 < g)
    (hG : g*h*z ≤ G) (hw : W ≤ q*F*X^2*Y^2*G^2)
    (hx : X^19 ≤ u^408*a^2*g^114)
    (hy : Y^15 ≤ u^492*F*(z^105*h^7)) :
    W^285*h^3724 ≤ u^30936*q^285*a^60*F^323*G^4560 := by
  have hbudget : g^3420*(z^105*h^7)^38*G^570*h^3724 ≤ G^4560 := by
    calc
      _ = g^3420*(z*h)^3990*G^570 := by ring
      _ ≤ g^3990*(z*h)^3990*G^570 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg (by decide)))
      _ = (g*h*z)^3990*G^570 := by ring
      _ ≤ G^3990*G^570 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hG _)
      _ = G^4560 := by ring
  calc
    _ ≤ (q*F*X^2*Y^2*G^2)^285*h^3724 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)
    _ = ((X^19)^30*(Y^15)^38*(q*F*G^2)^285)*h^3724 := by ring
    _ ≤ ((u^408*a^2*g^114)^30*(u^492*F*(z^105*h^7))^38*(q*F*G^2)^285)*h^3724 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _)))
    _ = u^30936*q^285*a^60*F^323*(g^3420*(z^105*h^7)^38*G^570*h^3724) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hbudget

set_option maxHeartbeats 1500000 in
lemma Data.outer_rows_plus {a b c q e s t j G : ℕ}
    (d : Data a b c q e s) (hq : 7 ≤ q) (h3 : 3 ∣ q-1)
    (hj : 5 ≤ j) (hjq : ¬q ∣ j) (hG : sig s = tailQ q s*G)
    (hd : s ∣ G*(weight q s+j)) (ht : q^t ∣ row a) :
    (q^t)^5 ≤ 2^74*a^7*G^10 ∨
    ∃ F h : ℕ, 0 < F ∧ 0 < h ∧ h ≤ G ∧
      (weight q s)^285*h^3724 ≤ 2^30936*q^285*a^60*F^323*G^4560 ∧
      (F^2 ≤ weight q s ∨ F^3 ≤ 8*j^4*h ∨ F ≤ 2*G^4) ∧
      (F^2 ≤ weight q s ∨ F ≤ 2*G^4 ∨ ∃ p r : ℕ, p.Prime ∧ Odd p ∧ p<a ∧
        F=q^r ∧ sig (p^4)=F*h ∧ p^4 ∣ weight q s+j) := by
  obtain ⟨X,F,Y,g,h,z,_,hF,_,hg,hh,hz,hghz,hw,hX,hY,_,hsize,hrow⟩ :=
    d.cofactor_split hq h3 hj hjq hG hd
  rcases le_or_gt ((q^t)^5) (2^74*a^7*G^10) with hsmall|hbig
  · exact Or.inl hsmall
  right
  have hgt : g ≤ G := (Nat.le_mul_of_pos_right _ hh).trans
    ((Nat.le_mul_of_pos_right _ hz).trans hghz)
  have hht : h ≤ G := (Nat.le_mul_of_pos_left _ hg).trans
    ((Nat.le_mul_of_pos_right _ hz).trans hghz)
  have hx : X^19 ≤ 2^408*a^2*g^114 := by
    rcases hX with rfl|⟨p,i,hp,op,hpa,rfl,hr⟩
    · rw [one_pow]
      have := d.pa.pos
      exact Nat.succ_le_of_lt (by positivity)
    rcases SmallRows.outer_square hp op d.pa d.oa hpa d.pq hq hr ht with h0|h0
    · exact False.elim (hbig.not_ge (h0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgt _))))
    exact h0
  have hy : Y^15 ≤ 2^492*F*(z^105*h^7) := by
    rcases hY with rfl|⟨p,r,i,t',hp,op,hr,orr,hne,hit,rfl,rfl,hp',hr'⟩
    · rw [one_pow]
      exact Nat.succ_le_of_lt (by positivity)
    exact SmallRows.outer_fourth_plus hp op hr orr hne d.pq hq h3 hit hp' hr'
  exact ⟨F,h,hF,hh,hht,outer_pack_plus hg hghz hw hx hy,hsize,hrow⟩

end RedBOneOutsideHighValuationAux
