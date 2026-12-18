import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CCLast
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.AtReturn
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Interpolation

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtCC

structure Interp (b N I R L : ℕ) : Prop where
  hb : 13 ≤ b
  hb3 : ¬ 3 ∣ b
  hn3 : 3 ∣ N
  hl3 : ¬ 3 ∣ L
  hd : R ∣ row b
  he : I+L=b^2*N
  hi : 0 < I
  hl : L ≤ N

private lemma poly_count {D y z w u v : ℕ} (hy : D ∣ y) (hz : D ∣ z) (hw : D ∣ w)
    (i j k : ℤ) (he : (u:ℤ)-v = y*i+z*j+w*k) (hn : u ≠ v) :
    D+v ≤ u ∨ D+u ≤ v := by
  have h : (D:ℤ) ∣ (u:ℤ)-v := by
    rw [he]
    have hy' : (D:ℤ) ∣ (y:ℤ) := by exact_mod_cast hy
    have hz' : (D:ℤ) ∣ (z:ℤ) := by exact_mod_cast hz
    have hw' : (D:ℤ) ∣ (w:ℤ) := by exact_mod_cast hw
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hy' _) (dvd_mul_of_dvd_left hz' _))
      (dvd_mul_of_dvd_left hw' _)
  rcases lt_or_gt_of_ne hn with h1|h1
  · have h2 := Int.le_of_dvd (show 0 < -((u:ℤ)-v) by omega) (dvd_neg.mpr h)
    omega
  · have h2 := Int.le_of_dvd (show 0 < (u:ℤ)-v by omega) h
    omega

namespace Interp

variable {b N I R L D : ℕ}

lemma approx (d : Interp b N I R L) : 128*(b^2*N) ≤ 129*I := by
  have h : 129 ≤ b^2 := by nlinarith [d.hb]
  linarith only [d.he,d.hl,Nat.mul_le_mul_right N h]

private lemma mod_three (d : Interp b N I R L) :
    (b : ZMod 3) ≠ 0 ∧ (L : ZMod 3) ≠ 0 ∧ (N : ZMod 3) = 0 := by
  exact ⟨fun h => d.hb3 ((ZMod.natCast_eq_zero_iff _ 3).mp h),
    fun h => d.hl3 ((ZMod.natCast_eq_zero_iff _ 3).mp h),
    (ZMod.natCast_eq_zero_iff _ 3).mpr d.hn3⟩

set_option maxHeartbeats 3000000 in
private lemma poly0 (d : Interp b N I R L)
    (h0 : D ∣ R^3) (h1 : D ∣ I*R^0) (h2 : D ∣ I^2) :
    D+(N^2) ≤ (3+11*b)*N*L+(15+15*b+8*b^2+3*b^3)*L^2 ∨
    D+((3+11*b)*N*L+(15+15*b+8*b^2+3*b^3)*L^2) ≤ N^2 := by
  have h0' := h0.trans (pow_dvd_pow_of_dvd d.hd 3)
  have h1' := h1.trans (mul_dvd_mul (dvd_refl I) (pow_dvd_pow_of_dvd d.hd 0))
  refine poly_count h0' h1' h2 ((-1+3*(b:ℤ))*(N:ℤ)^2)
    ((-3-11*(b:ℤ)-30*(b:ℤ)^2-30*(b:ℤ)^3-16*(b:ℤ)^4-6*(b:ℤ)^5)*(N:ℤ))
    ((15+15*(b:ℤ)+8*(b:ℤ)^2+3*(b:ℤ)^3)*1) ?_ ?_
  · have he : (I:ℤ)+L=(b:ℤ)^2*N := by exact_mod_cast d.he
    unfold row
    push_cast
    rw [show (L:ℤ)=(b:ℤ)^2*N-I by omega]
    ring
  · intro h
    have ht := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at ht
    obtain ⟨h3,h4,h5⟩ := d.mod_three
    exact (show ∀ b L N : ZMod 3, b ≠ 0 → L ≠ 0 → N=0 →
      (3+11*b)*N*L+(15+15*b+8*b^2+3*b^3)*L^2 ≠
      N^2 by decide) _ _ _ h3 h4 h5 ht

set_option maxHeartbeats 3000000 in
private lemma poly3 (d : Interp b N I R L)
    (h0 : D ∣ R^6) (h1 : D ∣ I*R^3) (h2 : D ∣ I^2) :
    D+(N^3) ≤ (15+76*b+129*b^2+114*b^3)*N^2*L+(81+300*b+542*b^2+408*b^3+189*b^4+56*b^5)*N*L^2+(73+312*b+477*b^2+434*b^3+279*b^4+120*b^5+35*b^6+6*b^7)*L^3 ∨
    D+((15+76*b+129*b^2+114*b^3)*N^2*L+(81+300*b+542*b^2+408*b^3+189*b^4+56*b^5)*N*L^2+(73+312*b+477*b^2+434*b^3+279*b^4+120*b^5+35*b^6+6*b^7)*L^3) ≤ N^3 := by
  have h0' := h0.trans (pow_dvd_pow_of_dvd d.hd 6)
  have h1' := h1.trans (mul_dvd_mul (dvd_refl I) (pow_dvd_pow_of_dvd d.hd 3))
  refine poly_count h0' h1' h2 ((-1+6*(b:ℤ))*(N:ℤ)^3)
    ((-15-31*(b:ℤ)-108*(b:ℤ)^2-99*(b:ℤ)^3-51*(b:ℤ)^4-18*(b:ℤ)^5)*(N:ℤ)^2)
    ((81+300*(b:ℤ)+761*(b:ℤ)^2+1344*(b:ℤ)^3+1620*(b:ℤ)^4+1358*(b:ℤ)^5+837*(b:ℤ)^6+360*(b:ℤ)^7+105*(b:ℤ)^8+18*(b:ℤ)^9)*(N:ℤ)+(-73-312*(b:ℤ)-477*(b:ℤ)^2-434*(b:ℤ)^3-279*(b:ℤ)^4-120*(b:ℤ)^5-35*(b:ℤ)^6-6*(b:ℤ)^7)*(I:ℤ)) ?_ ?_
  · have he : (I:ℤ)+L=(b:ℤ)^2*N := by exact_mod_cast d.he
    unfold row
    push_cast
    rw [show (L:ℤ)=(b:ℤ)^2*N-I by omega]
    ring
  · intro h
    have ht := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at ht
    obtain ⟨h3,h4,h5⟩ := d.mod_three
    exact (show ∀ b L N : ZMod 3, b ≠ 0 → L ≠ 0 → N=0 →
      (15+76*b+129*b^2+114*b^3)*N^2*L+(81+300*b+542*b^2+408*b^3+189*b^4+56*b^5)*N*L^2+(73+312*b+477*b^2+434*b^3+279*b^4+120*b^5+35*b^6+6*b^7)*L^3 ≠
      N^3 by decide) _ _ _ h3 h4 h5 ht

set_option maxHeartbeats 3000000 in
private lemma poly4 (d : Interp b N I R L)
    (h0 : D ∣ R^6) (h1 : D ∣ I*R^3) (h2 : D ∣ I^2) :
    D+((109+78*b+9*b^2)*L^3) ≤ (1+6*b)*N^3+(21+50*b+75*b^2+120*b^3)*N^2*L+(15+6*b+250*b^2+204*b^3+99*b^4+34*b^5)*N*L^2+(16*b^3+21*b^4+6*b^5+b^6)*L^3 ∨
    D+((1+6*b)*N^3+(21+50*b+75*b^2+120*b^3)*N^2*L+(15+6*b+250*b^2+204*b^3+99*b^4+34*b^5)*N*L^2+(16*b^3+21*b^4+6*b^5+b^6)*L^3) ≤ (109+78*b+9*b^2)*L^3 := by
  have h0' := h0.trans (pow_dvd_pow_of_dvd d.hd 6)
  have h1' := h1.trans (mul_dvd_mul (dvd_refl I) (pow_dvd_pow_of_dvd d.hd 3))
  refine poly_count h0' h1' h2 (1*(N:ℤ)^3)
    ((-21+13*(b:ℤ)-18*(b:ℤ)^2-9*(b:ℤ)^3-3*(b:ℤ)^4)*(N:ℤ)^2)
    ((15+6*(b:ℤ)-77*(b:ℤ)^2-30*(b:ℤ)^3+72*(b:ℤ)^4+82*(b:ℤ)^5+63*(b:ℤ)^6+18*(b:ℤ)^7+3*(b:ℤ)^8)*(N:ℤ)+(109+78*(b:ℤ)+9*(b:ℤ)^2-16*(b:ℤ)^3-21*(b:ℤ)^4-6*(b:ℤ)^5-(b:ℤ)^6)*(I:ℤ)) ?_ ?_
  · have he : (I:ℤ)+L=(b:ℤ)^2*N := by exact_mod_cast d.he
    unfold row
    push_cast
    rw [show (L:ℤ)=(b:ℤ)^2*N-I by omega]
    ring
  · intro h
    have ht := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at ht
    obtain ⟨h3,h4,h5⟩ := d.mod_three
    exact (show ∀ b L N : ZMod 3, b ≠ 0 → L ≠ 0 → N=0 →
      (1+6*b)*N^3+(21+50*b+75*b^2+120*b^3)*N^2*L+(15+6*b+250*b^2+204*b^3+99*b^4+34*b^5)*N*L^2+(16*b^3+21*b^4+6*b^5+b^6)*L^3 ≠
      (109+78*b+9*b^2)*L^3 by decide) _ _ _ h3 h4 h5 ht

set_option maxHeartbeats 3000000 in
private lemma poly5 (d : Interp b N I R L)
    (h0 : D ∣ R^6) (h1 : D ∣ I*R^3) (h2 : D ∣ I^2) :
    D+(90*b^3*N^2*L^2+(72*b^2+58*b^3+33*b^4)*N*L^3) ≤ (1+6*b)*N^4+(21+50*b+36*b^2)*N^3*L+(54+126*b+6*b^2)*N^2*L^2+(135+216*b)*N*L^3+(162+108*b+54*b^2+6*b^3+b^4)*L^4 ∨
    D+((1+6*b)*N^4+(21+50*b+36*b^2)*N^3*L+(54+126*b+6*b^2)*N^2*L^2+(135+216*b)*N*L^3+(162+108*b+54*b^2+6*b^3+b^4)*L^4) ≤ 90*b^3*N^2*L^2+(72*b^2+58*b^3+33*b^4)*N*L^3 := by
  have h0' := h0.trans (pow_dvd_pow_of_dvd d.hd 6)
  have h1' := h1.trans (mul_dvd_mul (dvd_refl I) (pow_dvd_pow_of_dvd d.hd 3))
  refine poly_count h0' h1' h2 (1*(N:ℤ)^4)
    ((-21+13*(b:ℤ)-57*(b:ℤ)^2-12*(b:ℤ)^3-4*(b:ℤ)^4)*(N:ℤ)^3)
    ((54+126*(b:ℤ)+411*(b:ℤ)^2+558*(b:ℤ)^3+756*(b:ℤ)^4+474*(b:ℤ)^5+225*(b:ℤ)^6+36*(b:ℤ)^7+6*(b:ℤ)^8)*(N:ℤ)^2+(-135-216*(b:ℤ)-576*(b:ℤ)^2-374*(b:ℤ)^3-183*(b:ℤ)^4-24*(b:ℤ)^5-4*(b:ℤ)^6)*(I:ℤ)*(N:ℤ)+(162+108*(b:ℤ)+54*(b:ℤ)^2+6*(b:ℤ)^3+(b:ℤ)^4)*(I:ℤ)^2) ?_ ?_
  · have he : (I:ℤ)+L=(b:ℤ)^2*N := by exact_mod_cast d.he
    unfold row
    push_cast
    rw [show (L:ℤ)=(b:ℤ)^2*N-I by omega]
    ring
  · intro h
    have ht := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at ht
    obtain ⟨h3,h4,h5⟩ := d.mod_three
    exact (show ∀ b L N : ZMod 3, b ≠ 0 → L ≠ 0 → N=0 →
      (1+6*b)*N^4+(21+50*b+36*b^2)*N^3*L+(54+126*b+6*b^2)*N^2*L^2+(135+216*b)*N*L^3+(162+108*b+54*b^2+6*b^3+b^4)*L^4 ≠
      90*b^3*N^2*L^2+(72*b^2+58*b^3+33*b^4)*N*L^3 by decide) _ _ _ h3 h4 h5 ht

set_option maxHeartbeats 3000000 in
private lemma poly6 (d : Interp b N I R L)
    (h0 : D ∣ R^6) (h1 : D ∣ I*R^3) (h2 : D ∣ I^2) :
    D+(14*b^3*N^2*L) ≤ (3+18*b+34*b^2)*N^3+(29+150*b+123*b^2)*N^2*L+(147+392*b+240*b^2+102*b^3+25*b^4)*N*L^2+(183+276*b+245*b^2+150*b^3+63*b^4+18*b^5+3*b^6)*L^3 ∨
    D+((3+18*b+34*b^2)*N^3+(29+150*b+123*b^2)*N^2*L+(147+392*b+240*b^2+102*b^3+25*b^4)*N*L^2+(183+276*b+245*b^2+150*b^3+63*b^4+18*b^5+3*b^6)*L^3) ≤ 14*b^3*N^2*L := by
  have h0' := h0.trans (pow_dvd_pow_of_dvd d.hd 6)
  have h1' := h1.trans (mul_dvd_mul (dvd_refl I) (pow_dvd_pow_of_dvd d.hd 3))
  refine poly_count h0' h1' h2 (3*(N:ℤ)^3)
    ((-29-63*(b:ℤ)-54*(b:ℤ)^2-27*(b:ℤ)^3-9*(b:ℤ)^4)*(N:ℤ)^2)
    ((147+392*(b:ℤ)+789*(b:ℤ)^2+930*(b:ℤ)^3+760*(b:ℤ)^4+450*(b:ℤ)^5+189*(b:ℤ)^6+54*(b:ℤ)^7+9*(b:ℤ)^8)*(N:ℤ)+(-183-276*(b:ℤ)-245*(b:ℤ)^2-150*(b:ℤ)^3-63*(b:ℤ)^4-18*(b:ℤ)^5-3*(b:ℤ)^6)*(I:ℤ)) ?_ ?_
  · have he : (I:ℤ)+L=(b:ℤ)^2*N := by exact_mod_cast d.he
    unfold row
    push_cast
    rw [show (L:ℤ)=(b:ℤ)^2*N-I by omega]
    ring
  · intro h
    have ht := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at ht
    obtain ⟨h3,h4,h5⟩ := d.mod_three
    exact (show ∀ b L N : ZMod 3, b ≠ 0 → L ≠ 0 → N=0 →
      (3+18*b+34*b^2)*N^3+(29+150*b+123*b^2)*N^2*L+(147+392*b+240*b^2+102*b^3+25*b^4)*N*L^2+(183+276*b+245*b^2+150*b^3+63*b^4+18*b^5+3*b^6)*L^3 ≠
      14*b^3*N^2*L by decide) _ _ _ h3 h4 h5 ht

set_option maxHeartbeats 3000000 in
private lemma poly7 (d : Interp b N I R L)
    (h0 : D ∣ R^5) (h1 : D ∣ I*R^2) (h2 : D ∣ I^2) :
    D+((3+10*b)*N^3*L) ≤ N^4+(36*b+51*b^2)*N^2*L^2+(54+162*b+99*b^2+32*b^3)*N*L^3+(81+108*b+81*b^2+30*b^3+7*b^4)*L^4 ∨
    D+(N^4+(36*b+51*b^2)*N^2*L^2+(54+162*b+99*b^2+32*b^3)*N*L^3+(81+108*b+81*b^2+30*b^3+7*b^4)*L^4) ≤ (3+10*b)*N^3*L := by
  have h0' := h0.trans (pow_dvd_pow_of_dvd d.hd 5)
  have h1' := h1.trans (mul_dvd_mul (dvd_refl I) (pow_dvd_pow_of_dvd d.hd 2))
  refine poly_count h0' h1' h2 ((1-5*(b:ℤ)+7*(b:ℤ)^2)*(N:ℤ)^4)
    ((3+4*(b:ℤ)-17*(b:ℤ)^2-56*(b:ℤ)^3-112*(b:ℤ)^4-64*(b:ℤ)^5-28*(b:ℤ)^6)*(N:ℤ)^3)
    ((36*(b:ℤ)+213*(b:ℤ)^2+486*(b:ℤ)^3+783*(b:ℤ)^4+744*(b:ℤ)^5+486*(b:ℤ)^6+180*(b:ℤ)^7+42*(b:ℤ)^8)*(N:ℤ)^2+(-54-162*(b:ℤ)-423*(b:ℤ)^2-464*(b:ℤ)^3-324*(b:ℤ)^4-120*(b:ℤ)^5-28*(b:ℤ)^6)*(I:ℤ)*(N:ℤ)+(81+108*(b:ℤ)+81*(b:ℤ)^2+30*(b:ℤ)^3+7*(b:ℤ)^4)*(I:ℤ)^2) ?_ ?_
  · have he : (I:ℤ)+L=(b:ℤ)^2*N := by exact_mod_cast d.he
    unfold row
    push_cast
    rw [show (L:ℤ)=(b:ℤ)^2*N-I by omega]
    ring
  · intro h
    have ht := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at ht
    obtain ⟨h3,h4,h5⟩ := d.mod_three
    exact (show ∀ b L N : ZMod 3, b ≠ 0 → L ≠ 0 → N=0 →
      N^4+(36*b+51*b^2)*N^2*L^2+(54+162*b+99*b^2+32*b^3)*N*L^3+(81+108*b+81*b^2+30*b^3+7*b^4)*L^4 ≠
      (3+10*b)*N^3*L by decide) _ _ _ h3 h4 h5 ht

set_option maxHeartbeats 1200000 in
lemma bound0 (d : Interp b N I R L)
    (h0 : D ∣ R^3) (h1 : D ∣ I) :
    16384*(b^4*D) ≤ 16641*I^2 ∨ D ≤ b^3*L^2*64 := by
  have hb := d.hb
  rcases d.poly0 h0 (by simpa using h1) (h1.trans (dvd_pow_self _ (by decide))) with hs|hs
  · right
    have cf1 : 3+11*b ≤ 12*b^1 := by
      linarith only [Nat.pow_le_pow_left hb 1,
        Nat.zero_le (b^1)]
    have cf2 : 15+15*b+8*b^2+3*b^3 ≤ 4*b^3 := by
      linarith only [Nat.pow_le_pow_left hb 3,
        Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 2),
        Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 1),
        Nat.zero_le (b^3)]
    linarith only [hs,Nat.mul_le_mul_right (N*L) cf1,Nat.mul_le_mul_right (L^2) cf2,
      show 12*b*N*L ≤ N^2+36*b^2*L^2 by
        exact_mod_cast (show 12*(b:ℤ)*N*L ≤ (N:ℤ)^2+36*(b:ℤ)^2*L^2 by
          linarith only [sq_nonneg ((N:ℤ)-6*b*L)]),
      Nat.mul_le_mul_right (b^2*L^2) hb,Nat.zero_le (b^3*L^2)]
  · left
    have hv : D ≤ N^2 := by omega
    linarith only [Nat.mul_le_mul_left (b^4) hv,Nat.pow_le_pow_left d.approx 2]

set_option maxHeartbeats 3000000 in
lemma bound3 (d : Interp b N I R L)
    (h0 : D ∣ R^6) (h1 : D ∣ I*R^3) (h2 : D ∣ I^2) :
    b^6*D ≤ I^3*1024 ∨
    b*D ≤ I^2*L*1024 ∨
    D ≤ b^7*L^3*1024 := by
  have hs : D ≤ ((15+76*b+129*b^2+114*b^3)*N^2*L+(81+300*b+542*b^2+408*b^3+189*b^4+56*b^5)*N*L^2+(73+312*b+477*b^2+434*b^3+279*b^4+120*b^5+35*b^6+6*b^7)*L^3)+(N^3) := by
    rcases d.poly3 h0 h1 h2 with h|h <;> omega
  by_contra! ht
  obtain ⟨e0,e1,e2⟩ := ht
  have u0 : 512*(N^3) < D := by
    by_contra! hn
    linarith only [e0,Nat.mul_le_mul_left (1) (Nat.pow_le_pow_left d.approx 3),
      Nat.mul_le_mul_left (b^6) hn,Nat.zero_le (I^3)]
  have u1 : 512*(b^3*N^2*L) < D := by
    by_contra! hn
    linarith only [e1,Nat.mul_le_mul_left (L) (Nat.pow_le_pow_left d.approx 2),
      Nat.mul_le_mul_left (b) hn,Nat.zero_le (I^2*L)]
  have u2 : 512*(b^7*L^3) < D := by
    linarith only [e2,Nat.zero_le (b^7*L^3)]
  have hb := d.hb
  have cf1 : 15+76*b+129*b^2+114*b^3 ≤ 125*b^3 := by
    linarith only [Nat.pow_le_pow_left hb 3,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^3)]
  have cf2 : 81+300*b+542*b^2+408*b^3+189*b^4+56*b^5 ≤ 74*b^5 := by
    linarith only [Nat.pow_le_pow_left hb 5,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 4),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 3),
      Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^4) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^5)]
  have cf3 : 73+312*b+477*b^2+434*b^3+279*b^4+120*b^5+35*b^6+6*b^7 ≤ 10*b^7 := by
    linarith only [Nat.pow_le_pow_left hb 7,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 6),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 5),
      Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hb 4),
      Nat.mul_le_mul_left (b^4) (Nat.pow_le_pow_left hb 3),
      Nat.mul_le_mul_left (b^5) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^6) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^7)]
  have v2 : 512*(b^5*N*L^2) < D := by
    rcases le_total N (b^2*L) with hn|hn
    · linarith only [u2,Nat.mul_le_mul_left (b^5*L^2) (Nat.pow_le_pow_left hn 1)]
    · linarith only [u1,Nat.mul_le_mul_left (b^3*N*L) (Nat.pow_le_pow_left hn 1)]
  linarith only [hs,
    Nat.mul_le_mul_right (N^2*L) cf1,
    Nat.mul_le_mul_right (N*L^2) cf2,
    Nat.mul_le_mul_right (L^3) cf3,
    u0,
    u1,
    u2,
    v2,
    Nat.zero_le D]

set_option maxHeartbeats 3000000 in
lemma bound4 (d : Interp b N I R L)
    (h0 : D ∣ R^6) (h1 : D ∣ I*R^3) (h2 : D ∣ I^2) :
    b^5*D ≤ I^3*1024 ∨
    D ≤ b^3*I*L^2*1024 ∨
    D ≤ b^6*L^3*1024 := by
  have hs : D ≤ ((1+6*b)*N^3+(21+50*b+75*b^2+120*b^3)*N^2*L+(15+6*b+250*b^2+204*b^3+99*b^4+34*b^5)*N*L^2+(16*b^3+21*b^4+6*b^5+b^6)*L^3)+((109+78*b+9*b^2)*L^3) := by
    rcases d.poly4 h0 h1 h2 with h|h <;> omega
  by_contra! ht
  obtain ⟨e0,e1,e2⟩ := ht
  have u0 : 512*(b*N^3) < D := by
    by_contra! hn
    linarith only [e0,Nat.mul_le_mul_left (1) (Nat.pow_le_pow_left d.approx 3),
      Nat.mul_le_mul_left (b^5) hn,Nat.zero_le (I^3)]
  have u1 : 512*(b^5*N*L^2) < D := by
    by_contra! hn
    linarith only [e1,Nat.mul_le_mul_left (b^3*L^2) (Nat.pow_le_pow_left d.approx 1),
      Nat.mul_le_mul_left (1) hn,Nat.zero_le (b^3*I*L^2)]
  have u2 : 512*(b^6*L^3) < D := by
    linarith only [e2,Nat.zero_le (b^6*L^3)]
  have hb := d.hb
  have cf0 : 1+6*b ≤ 7*b^1 := by
    linarith only [Nat.pow_le_pow_left hb 1,
      Nat.zero_le (b^1)]
  have cf1 : 21+50*b+75*b^2+120*b^3 ≤ 127*b^3 := by
    linarith only [Nat.pow_le_pow_left hb 3,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^3)]
  have cf2 : 15+6*b+250*b^2+204*b^3+99*b^4+34*b^5 ≤ 43*b^5 := by
    linarith only [Nat.pow_le_pow_left hb 5,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 4),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 3),
      Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^4) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^5)]
  have cf3 : 109+78*b+9*b^2+16*b^3+21*b^4+6*b^5+b^6 ≤ 2*b^6 := by
    linarith only [Nat.pow_le_pow_left hb 6,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 5),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 4),
      Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hb 3),
      Nat.mul_le_mul_left (b^4) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^5) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^6)]
  have v1 : 512*(b^3*N^2*L) < D := by
    rcases le_total N (b^2*L) with hn|hn
    · linarith only [u1,Nat.mul_le_mul_left (b^3*N*L) (Nat.pow_le_pow_left hn 1)]
    · linarith only [u0,Nat.mul_le_mul_left (b*N^2) (Nat.pow_le_pow_left hn 1)]
  linarith only [hs,
    Nat.mul_le_mul_right (N^3) cf0,
    Nat.mul_le_mul_right (N^2*L) cf1,
    Nat.mul_le_mul_right (N*L^2) cf2,
    Nat.mul_le_mul_right (L^3) cf3,
    u0,
    u1,
    u2,
    v1,
    Nat.zero_le D]

set_option maxHeartbeats 3000000 in
lemma bound5 (d : Interp b N I R L)
    (h0 : D ∣ R^6) (h1 : D ∣ I*R^3) (h2 : D ∣ I^2) :
    b^7*D ≤ I^4*1024 ∨
    D ≤ b^2*I*L^3*1024 := by
  have hs : D ≤ ((1+6*b)*N^4+(21+50*b+36*b^2)*N^3*L+(54+126*b+6*b^2)*N^2*L^2+(135+216*b)*N*L^3+(162+108*b+54*b^2+6*b^3+b^4)*L^4)+(90*b^3*N^2*L^2+(72*b^2+58*b^3+33*b^4)*N*L^3) := by
    rcases d.poly5 h0 h1 h2 with h|h <;> omega
  by_contra! ht
  obtain ⟨e0,e1⟩ := ht
  have u0 : 512*(b*N^4) < D := by
    by_contra! hn
    linarith only [e0,Nat.mul_le_mul_left (1) (Nat.pow_le_pow_left d.approx 4),
      Nat.mul_le_mul_left (b^7) hn,Nat.zero_le (I^4)]
  have u1 : 512*(b^4*N*L^3) < D := by
    by_contra! hn
    linarith only [e1,Nat.mul_le_mul_left (b^2*L^3) (Nat.pow_le_pow_left d.approx 1),
      Nat.mul_le_mul_left (1) hn,Nat.zero_le (b^2*I*L^3)]
  have hb := d.hb
  have cf0 : 1+6*b ≤ 7*b^1 := by
    linarith only [Nat.pow_le_pow_left hb 1,
      Nat.zero_le (b^1)]
  have cf1 : 21+50*b+36*b^2 ≤ 40*b^2 := by
    linarith only [Nat.pow_le_pow_left hb 2,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^2)]
  have cf2 : 54+126*b+6*b^2+90*b^3 ≤ 92*b^3 := by
    linarith only [Nat.pow_le_pow_left hb 3,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^3)]
  have cf3 : 135+216*b+72*b^2+58*b^3+33*b^4 ≤ 38*b^4 := by
    linarith only [Nat.pow_le_pow_left hb 4,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 3),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^4)]
  have cf4 : 162+108*b+54*b^2+6*b^3+b^4 ≤ 2*b^4 := by
    linarith only [Nat.pow_le_pow_left hb 4,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 3),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^4)]
  have v1 : 512*(b^2*N^3*L) < D := by
    rcases le_total N (b^1*L) with hn|hn
    · linarith only [u1,Nat.mul_le_mul_left (b^2*N*L) (Nat.pow_le_pow_left hn 2)]
    · linarith only [u0,Nat.mul_le_mul_left (b*N^3) (Nat.pow_le_pow_left hn 1)]
  have v2 : 512*(b^3*N^2*L^2) < D := by
    rcases le_total N (b^1*L) with hn|hn
    · linarith only [u1,Nat.mul_le_mul_left (b^3*N*L^2) (Nat.pow_le_pow_left hn 1)]
    · linarith only [u0,Nat.mul_le_mul_left (b*N^2) (Nat.pow_le_pow_left hn 2)]
  have v4 : 512*(b^4*L^4) < D := by
    linarith only [u1,Nat.mul_le_mul_left (b^4*L^3) d.hl]
  linarith only [hs,
    Nat.mul_le_mul_right (N^4) cf0,
    Nat.mul_le_mul_right (N^3*L) cf1,
    Nat.mul_le_mul_right (N^2*L^2) cf2,
    Nat.mul_le_mul_right (N*L^3) cf3,
    Nat.mul_le_mul_right (L^4) cf4,
    u0,
    u1,
    v1,
    v2,
    v4,
    Nat.zero_le D]

set_option maxHeartbeats 3000000 in
lemma bound6 (d : Interp b N I R L)
    (h0 : D ∣ R^6) (h1 : D ∣ I*R^3) (h2 : D ∣ I^2) :
    b^4*D ≤ I^3*1024 ∨
    D ≤ b^6*L^3*1024 := by
  have hs : D ≤ ((3+18*b+34*b^2)*N^3+(29+150*b+123*b^2)*N^2*L+(147+392*b+240*b^2+102*b^3+25*b^4)*N*L^2+(183+276*b+245*b^2+150*b^3+63*b^4+18*b^5+3*b^6)*L^3)+(14*b^3*N^2*L) := by
    rcases d.poly6 h0 h1 h2 with h|h <;> omega
  by_contra! ht
  obtain ⟨e0,e1⟩ := ht
  have u0 : 512*(b^2*N^3) < D := by
    by_contra! hn
    linarith only [e0,Nat.mul_le_mul_left (1) (Nat.pow_le_pow_left d.approx 3),
      Nat.mul_le_mul_left (b^4) hn,Nat.zero_le (I^3)]
  have u1 : 512*(b^6*L^3) < D := by
    linarith only [e1,Nat.zero_le (b^6*L^3)]
  have hb := d.hb
  have hb0 : 0 < b := by omega
  have cf0 : 3+18*b+34*b^2 ≤ 36*b^2 := by
    linarith only [Nat.pow_le_pow_left hb 2,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^2)]
  have cf1 : 29+150*b+123*b^2+14*b^3 ≤ 25*b^3 := by
    linarith only [Nat.pow_le_pow_left hb 3,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^3)]
  have cf2 : 147+392*b+240*b^2+102*b^3+25*b^4 ≤ 35*b^4 := by
    linarith only [Nat.pow_le_pow_left hb 4,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 3),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^4)]
  have cf3 : 183+276*b+245*b^2+150*b^3+63*b^4+18*b^5+3*b^6 ≤ 5*b^6 := by
    linarith only [Nat.pow_le_pow_left hb 6,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 5),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 4),
      Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hb 3),
      Nat.mul_le_mul_left (b^4) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^5) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^6)]
  have v1 : 512*(b^3*N^2*L) < D := by
    rcases le_total N (b^1*L) with hn|hn
    · linarith only [u1,Nat.mul_le_mul_left (b^3*L) (Nat.pow_le_pow_left hn 2),
        Nat.le_mul_of_pos_right (b^5*L^3) (show 0 < b^1 by positivity)]
    · linarith only [u0,Nat.mul_le_mul_left (b^2*N^2) (Nat.pow_le_pow_left hn 1)]
  have v2 : 512*(b^4*N*L^2) < D := by
    rcases le_total N (b^1*L) with hn|hn
    · linarith only [u1,Nat.mul_le_mul_left (b^4*L^2) (Nat.pow_le_pow_left hn 1),
        Nat.le_mul_of_pos_right (b^5*L^3) (show 0 < b^1 by positivity)]
    · linarith only [u0,Nat.mul_le_mul_left (b^2*N) (Nat.pow_le_pow_left hn 2)]
  linarith only [hs,
    Nat.mul_le_mul_right (N^3) cf0,
    Nat.mul_le_mul_right (N^2*L) cf1,
    Nat.mul_le_mul_right (N*L^2) cf2,
    Nat.mul_le_mul_right (L^3) cf3,
    u0,
    u1,
    v1,
    v2,
    Nat.zero_le D]

set_option maxHeartbeats 3000000 in
lemma bound7 (d : Interp b N I R L)
    (h0 : D ∣ R^5) (h1 : D ∣ I*R^2) (h2 : D ∣ I^2) :
    b^8*D ≤ I^4*1024 ∨
    D ≤ b^4*L^4*1024 := by
  have hs : D ≤ (N^4+(36*b+51*b^2)*N^2*L^2+(54+162*b+99*b^2+32*b^3)*N*L^3+(81+108*b+81*b^2+30*b^3+7*b^4)*L^4)+((3+10*b)*N^3*L) := by
    rcases d.poly7 h0 h1 h2 with h|h <;> omega
  by_contra! ht
  obtain ⟨e0,e1⟩ := ht
  have u0 : 512*(N^4) < D := by
    by_contra! hn
    linarith only [e0,Nat.mul_le_mul_left (1) (Nat.pow_le_pow_left d.approx 4),
      Nat.mul_le_mul_left (b^8) hn,Nat.zero_le (I^4)]
  have u1 : 512*(b^4*L^4) < D := by
    linarith only [e1,Nat.zero_le (b^4*L^4)]
  have hb := d.hb
  have cf1 : 3+10*b ≤ 11*b^1 := by
    linarith only [Nat.pow_le_pow_left hb 1,
      Nat.zero_le (b^1)]
  have cf2 : 36*b+51*b^2 ≤ 54*b^2 := by
    linarith only [Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^2)]
  have cf3 : 54+162*b+99*b^2+32*b^3 ≤ 41*b^3 := by
    linarith only [Nat.pow_le_pow_left hb 3,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^3)]
  have cf4 : 81+108*b+81*b^2+30*b^3+7*b^4 ≤ 10*b^4 := by
    linarith only [Nat.pow_le_pow_left hb 4,
      Nat.mul_le_mul_left (b^1) (Nat.pow_le_pow_left hb 3),
      Nat.mul_le_mul_left (b^2) (Nat.pow_le_pow_left hb 2),
      Nat.mul_le_mul_left (b^3) (Nat.pow_le_pow_left hb 1),
      Nat.zero_le (b^4)]
  have v1 : 512*(b*N^3*L) < D := by
    rcases le_total N (b^1*L) with hn|hn
    · linarith only [u1,Nat.mul_le_mul_left (b*L) (Nat.pow_le_pow_left hn 3)]
    · linarith only [u0,Nat.mul_le_mul_left (N^3) (Nat.pow_le_pow_left hn 1)]
  have v2 : 512*(b^2*N^2*L^2) < D := by
    rcases le_total N (b^1*L) with hn|hn
    · linarith only [u1,Nat.mul_le_mul_left (b^2*L^2) (Nat.pow_le_pow_left hn 2)]
    · linarith only [u0,Nat.mul_le_mul_left (N^2) (Nat.pow_le_pow_left hn 2)]
  have v3 : 512*(b^3*N*L^3) < D := by
    rcases le_total N (b^1*L) with hn|hn
    · linarith only [u1,Nat.mul_le_mul_left (b^3*L^3) (Nat.pow_le_pow_left hn 1)]
    · linarith only [u0,Nat.mul_le_mul_left (N) (Nat.pow_le_pow_left hn 3)]
  linarith only [hs,
    Nat.mul_le_mul_right (N^3*L) cf1,
    Nat.mul_le_mul_right (N^2*L^2) cf2,
    Nat.mul_le_mul_right (N*L^3) cf3,
    Nat.mul_le_mul_right (L^4) cf4,
    u0,
    u1,
    v1,
    v2,
    v3,
    Nat.zero_le D]

end Interp

end AtCC

namespace AtCC

namespace Interp
variable {b N L q β i : ℕ}

private lemma square_dvd {I R : ℕ} (d : Interp b N I R L) : b^2 ∣ I+L := ⟨N,d.he⟩

set_option maxHeartbeats 1200000 in
lemma first (d : Interp b N (q^i) (q^β) L)
    (hq : 0 < q) (hlo : β ≤ i) (hhi : i ≤ 2*β) :
    B1 b (q^β) (q^i) L := by
  have hb := d.hb
  have hb0 : 0 < b := by omega
  let K := q^(i-β)
  let F := q^(2*β-i)
  have hk : 0 < K := pow_pos hq _
  have hI : q^i=K*q^β := by
    unfold K
    rw [← pow_add,Nat.sub_add_cancel hlo]
  have hR : q^β=K*F := by
    unfold K F
    rw [← pow_add,show i-β+(2*β-i)=β by omega]
  have hcmp : F ∣ K ∨ K ∣ F := (le_total (2*β-i) (i-β)).imp (pow_dvd_pow q) (pow_dvd_pow q)
  obtain ⟨M,hm⟩ := d.hd
  have hB' : row b=K*(F*M) := by rw [hm,hR,mul_assoc]
  have hdiv : b^2 ∣ K*(b+1)+L*M := by
    have hd : b^2 ∣ K*(q^β)^1+L := by rw [pow_one,← hI];exact d.square_dvd
    simpa only [one_mul,pow_one] using ScBounds.sq_shift hm hd
  have hM : 8*(q^β*M) ≤ 9*b^2 := by rw [← hm];unfold row;nlinarith
  have hml : L*M ≤ 2*b*K := by
    have h1 : b*L ≤ K*q^β := by
      rw [← hI]
      linarith only [d.approx,Nat.mul_le_mul_left (b^2) d.hl,
        Nat.mul_le_mul_right (b*L) hb,Nat.zero_le (b*L)]
    apply Nat.le_of_mul_le_mul_left _ hb0
    linarith only [Nat.mul_le_mul_right M h1,Nat.mul_le_mul_left K hM,Nat.zero_le (K*b^2)]
  obtain ⟨_,hw,hz⟩ := ScBounds.first_aux hb hk hB' rfl hcmp hdiv hml
  refine ⟨?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < b^10 by positivity)
    linarith only [Nat.mul_le_mul_right ((q^β)^7) hz,
      Nat.mul_le_mul_right (L^6) (Nat.pow_le_pow_left hM 7),Nat.zero_le (b^14*L^6)]
  · rw [hI]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    linarith only [Nat.mul_le_mul_right ((q^β)^2) hw,
      Nat.mul_le_mul_right (L^2) (Nat.pow_le_pow_left hM 2),Nat.zero_le (b^4*L^2)]

lemma small_digit {j : ℕ} (d : Interp b N (q^i) (q^β) L)
    (hq : 0 < q) (hj : j=2 ∨ j=3) (hlo : j*β ≤ i) :
    b*(q^β)^j ≤ q^i*2^3 ∨ (q^β)^j ≤ b^(2*j-2)*L*2^(j+1) := by
  let K := q^(i-j*β)
  have hk : 0 < K := pow_pos hq _
  have hir : q^i=K*(q^β)^j := by
    unfold K
    rw [← pow_mul,← pow_add,mul_comm β j,Nat.sub_add_cancel hlo]
  have hd := d.square_dvd
  rw [hir] at hd
  obtain ⟨M,hm⟩ := d.hd
  have hh := Nat.le_of_dvd (show 0 < K*(j*b+1)+L*M^j by positivity) (ScBounds.sq_shift hm hd)
  have hb := d.hb
  have hb0 : 0 < b := by omega
  by_cases hz : 2*L*M^j ≤ b^2
  · left
    have hb1 : b ≤ 8*K := by
      apply Nat.le_of_mul_le_mul_right _ hb0
      have : j*b+1 ≤ 4*b := by rcases hj with rfl|rfl <;> omega
      linarith only [hh,hz,Nat.mul_le_mul_left K this]
    rw [hir]
    linarith only [Nat.mul_le_mul_right ((q^β)^j) hb1]
  · right
    have hr : q^β*M ≤ 2*b^2 := hm.symm.le.trans (row_bound (by omega)).le
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    have h2 := Nat.mul_le_mul_left L (Nat.pow_le_pow_left hr j)
    have h3 := Nat.mul_le_mul_right ((q^β)^j) (le_of_not_ge hz)
    rcases hj with rfl|rfl <;> norm_num <;> linarith only [h2,h3]

set_option maxHeartbeats 1500000 in
lemma second (d : Interp b N (q^i) (q^β) L)
    (hq : 0 < q) (hlo : 2*β ≤ i) (hhi : i ≤ 3*β) :
    B2 b (q^β) (q^i) L := by
  have hb := d.hb
  have hb0 : 0 < b := by omega
  have hi := d.hi
  have hl : (q^β)^2 ∣ q^i := by rw [← pow_mul,mul_comm β 2];exact pow_dvd_pow _ hlo
  have hu : q^i ∣ (q^β)^3 := by rw [← pow_mul,mul_comm β 3];exact pow_dvd_pow _ hhi
  refine ⟨Nat.le_of_dvd hi hl,Nat.le_of_dvd (by positivity) hu,?_,?_,
    d.small_digit hq (.inl rfl) hlo,?_,?_,?_⟩
  · have hh := middle_second_power (by omega) hq hlo hhi d.hd d.square_dvd
    linarith only [hh,Nat.zero_le (L^6*b^16)]
  · let K := q^(i-2*β)
    let F := q^(3*β-i)
    have hk : 0 < K := pow_pos hq _
    have he : q^i = K*(q^β)^2 := by
      unfold K
      rw [← pow_mul,← pow_add,show i-2*β+β*2=i by omega]
    have hKF : q^β = K*F := by
      unfold K F
      rw [← pow_add,show i-2*β+(3*β-i)=β by omega]
    obtain ⟨M,hm⟩ := d.hd
    have hB' : row b=K*(F*M) := by rw [hm,hKF,mul_assoc]
    have hd := d.square_dvd
    rw [he] at hd
    have ht := (middle_return_bound (by omega) hk hB' (ScBounds.sq_shift hm hd)).1
    have hM : q^β*M ≤ 2*b^2 := hm.symm.le.trans (row_bound (by omega)).le
    rw [he]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    linarith only [Nat.mul_le_mul_right ((q^β)^4) ht,
      Nat.mul_le_mul_right (L^2) (Nat.pow_le_pow_left hM 4),Nat.zero_le (b^8*L^2)]
  · rcases d.bound0 hu (dvd_refl _) with h|h
    · left
      apply Nat.le_of_mul_le_mul_right _ hi
      linarith only [h,Nat.zero_le ((q^i)^2)]
    · exact .inr h
  · have h0 : (q^i)^2 ∣ (q^β)^6 := by
      rw [show (q^β)^6=((q^β)^3)^2 by ring]
      exact pow_dvd_pow_of_dvd hu 2
    have h1 : (q^i)^2 ∣ q^i*(q^β)^3 := by rw [sq (q^i)];exact mul_dvd_mul (dvd_refl _) hu
    rcases d.bound6 h0 h1 (dvd_refl _) with h|h
    · left
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (q^i)^2 by positivity)
      linarith only [h]
    · exact .inr h
  · have h0 : q^i*(q^β)^2 ∣ (q^β)^5 := by
      rw [show (q^β)^5=(q^β)^3*(q^β)^2 by ring]
      exact mul_dvd_mul hu (dvd_refl _)
    have h2 : q^i*(q^β)^2 ∣ (q^i)^2 := by rw [sq (q^i)];exact mul_dvd_mul (dvd_refl _) hl
    rcases d.bound7 h0 (dvd_refl _) h2 with h|h
    · left
      apply Nat.le_of_mul_le_mul_right _ hi
      linarith only [h]
    · right
      linarith only [h]

private lemma third_size (d : Interp b N (q^i) (q^β) L)
    (hq : 0 < q) (hlo : 3*β ≤ i) (hhi : i ≤ 4*β) :
    q^i ≤ b^6*L*2^6 := by
  have hb := d.hb
  have hB := d.hd
  have hd := d.square_dvd
  have hb0 : 0 < b := by omega
  let K := q^(i-3*β)
  let P := q^(4*β-i)
  have hk : 0 < K := pow_pos hq _
  have hI : q^i=K*(q^β)^3 := by
    unfold K
    rw [← pow_mul,← pow_add,mul_comm β 3,Nat.sub_add_cancel hlo]
  have hR : q^β=K*P := by
    unfold K P
    rw [← pow_add,show i-3*β+(4*β-i)=β by omega]
  have hP : (q^β)^4=P*q^i := by
    unfold P
    rw [← pow_mul,← pow_add,mul_comm β 4,Nat.sub_add_cancel hhi]
  obtain ⟨M,hm⟩ := hB
  have hr : q^β*M ≤ 2*b^2 := hm.symm.le.trans (row_bound (by omega)).le
  have hp : b^2 ∣ 1*(q^β)^4+P*L := by
    rw [one_mul,hP,← mul_add]
    exact dvd_mul_of_dvd_right hd P
  have hp' := Nat.le_of_dvd (show 0 < 1*(4*b+1)+P*L*M^4 by positivity) (ScBounds.sq_shift hm hp)
  have hk1 : b^2 ≤ 2*P*L*M^4 := by
    linarith only [hp',show 2*(4*b+1) ≤ b^2 by nlinarith]
  have hk2 : K ≤ 4*L*M^3 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    rw [hR] at hr
    linarith only [Nat.mul_le_mul_left K hk1,Nat.mul_le_mul_right (L*M^3) hr]
  rw [hI]
  linarith only [Nat.mul_le_mul_right ((q^β)^3) hk2,
    Nat.mul_le_mul_left L (Nat.pow_le_pow_left hr 3), Nat.zero_le (L*b^6)]

set_option maxHeartbeats 1200000 in
lemma third (d : Interp b N (q^i) (q^β) L)
    (hq : 0 < q) (hlo : 3*β ≤ i) (hhi : i ≤ 4*β) :
    B3 b (q^β) (q^i) L := by
  have hl : (q^β)^3 ∣ q^i := by rw [← pow_mul,mul_comm β 3];exact pow_dvd_pow _ hlo
  have h1 : (q^β)^6 ∣ q^i*(q^β)^3 := by
    rw [show (q^β)^6=(q^β)^3*(q^β)^3 by ring]
    exact mul_dvd_mul hl (dvd_refl _)
  have h2 : (q^β)^6 ∣ (q^i)^2 := by
    rw [show (q^β)^6=((q^β)^3)^2 by ring]
    exact pow_dvd_pow_of_dvd hl 2
  refine ⟨Nat.le_of_dvd d.hi hl,?_,third_size d hq hlo hhi,d.small_digit hq (.inr rfl) hlo,?_,?_,
    d.bound4 (dvd_refl _) h1 h2,d.bound5 (dvd_refl _) h1 h2⟩
  · simpa only [mul_one] using ScBounds.third d.hb hq hlo hhi d.hd d.square_dvd
      (show 1*L ≤ L by simp)
  · rcases d.bound3 (dvd_refl _) h1 h2 with h|h|h
    · exact .inl (by linarith only [h,Nat.zero_le ((q^i)^3)])
    · exact .inr (.inl (by linarith only [h,Nat.zero_le ((q^i)^2*L)]))
    · exact .inr (.inr (by linarith only [h,Nat.zero_le (b^7*L^3)]))
  · rcases d.bound0 (dvd_refl _) hl with h|h
    · exact .inl (by linarith only [h,Nat.zero_le ((q^i)^2)])
    · exact .inr (by linarith only [h,Nat.zero_le (b^3*L^2)])

lemma casesB (d : Interp b N (q^i) (q^β) L) (hq : 0 < q) (hi : β ≤ i) :
    B1 b (q^β) (q^i) L ∨ B2 b (q^β) (q^i) L ∨ B3 b (q^β) (q^i) L ∨
    B4 b (q^β) (q^i) L := by
  rcases le_total i (2*β) with h|h2
  · exact .inl (d.first hq hi h)
  rcases le_total i (3*β) with h|h3
  · exact .inr (.inl (d.second hq h2 h))
  rcases le_total i (4*β) with h|h4
  · exact .inr (.inr (.inl (d.third hq h3 h)))
  refine .inr (.inr (.inr ⟨?_⟩))
  rw [← pow_mul,mul_comm β 4]
  exact Nat.pow_le_pow_right hq h4
end Interp

end AtCC

namespace AtCC

private lemma six {a X U j : ℕ} (ha : 11 ≤ a) (hA : row a=X*U)
    (hj : j ≤ 6) : X^j*U^j ≤ 2*a^(2*j) := by
  have h : 9*(X*U) ≤ 10*a^2 := by rw [← hA];unfold row;nlinarith
  have h1 := Nat.pow_le_pow_left h j
  rw [mul_pow,mul_pow,mul_pow,← pow_mul] at h1
  have h2 : 10^j ≤ 2*9^j := by interval_cases j <;> decide
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^j by positivity)
  linarith only [h1,Nat.mul_le_mul_right (a^(2*j)) h2]

set_option maxHeartbeats 1500000 in
private lemma stage_size {a X U I L K P j : ℕ} (ha : 11 ≤ a)
    (hj : 1 ≤ j) (hj' : j ≤ 6) (hlo : X^j ≤ I) (hhi : I ≤ X^(j+1))
    (hA : row a=X*U) (hI : I=K*X^j) (hx : X=K*P)
    (u : K ≤ 32*(L*U^j)^2*U) (v : a ≤ 2*K ∨ a ≤ 2*(L*U^j))
    (w : a^2 ≤ 16*K ∨ K ≤ 16*(L*U^j)^2)
    (t : K ≤ 32*(L*U^j) ∨ P ≤ 32*(L*U^j)) :
    Stage j a X I L := by
  have ha0 : 0 < a := by omega
  have h1 := six ha hA hj'
  have h2 := Nat.pow_le_pow_left h1 2
  have hr : X*U ≤ 2*a^2 := hA.symm.le.trans (row_bound (by omega)).le
  refine ⟨hlo,hhi,?_,?_,?_,?_⟩
  · rw [hI,pow_succ X j,show 4*j+2=2*j*2+2 by omega,pow_add,pow_mul a (2*j) 2]
    linarith only [Nat.mul_le_mul_left (X*(X^j)^2) u,
      Nat.mul_le_mul_left (L^2) (Nat.mul_le_mul h2 hr),Nat.zero_le ((a^(2*j))^2*a^2*L^2)]
  · rcases v with h|h
    · left;rw [hI];linarith only [Nat.mul_le_mul_right (X^j) h]
    · right
      apply Nat.le_of_mul_le_mul_right _ ha0
      rw [show a^(2*j-1)*L*2^3*a = a^(2*j)*L*2^3 by
        have hh : a^(2*j-1)*a=a^(2*j) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
        linarith only [congrArg (fun x => x*L) hh]]
      linarith only [Nat.mul_le_mul_right (X^j) h,Nat.mul_le_mul_left L h1,
        Nat.zero_le (L*a^(2*j))]
  · rcases w with h|h
    · left;rw [hI];linarith only [Nat.mul_le_mul_right (X^j) h]
    · right
      rw [hI,show 4*j=2*j*2 by omega,pow_mul a (2*j) 2]
      linarith only [Nat.mul_le_mul_right ((X^j)^2) h,Nat.mul_le_mul_left (L^2) h2,
        Nat.zero_le (L^2*(a^(2*j))^2)]
  · rcases t with h|h
    · left
      rw [hI]
      linarith only [Nat.mul_le_mul_right (X^j) h,Nat.mul_le_mul_left L h1,
        Nat.zero_le (L*a^(2*j))]
    · right
      rw [hI,show 2*j+1=j*2+1 by omega,pow_succ X (j*2),pow_mul X j 2]
      linarith only [Nat.mul_le_mul_right (K*(X^j)^2) h,Nat.mul_le_mul_left (K*L*X^j) h1,
        congrArg (fun x => x*(X^j)^2) hx,Nat.zero_le (K*L*X^j*a^(2*j))]

lemma stages {a q α i L : ℕ} (hq : 1 < q) (ha : 11 ≤ a)
    (hA : q^α ∣ row a) (hl : 0 < L) (hd : a ∣ q^i+L) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 6 → (q^α)^j ≤ q^i → q^i ≤ (q^α)^(j+1) →
    Stage j a (q^α) (q^i) L := by
  intro j hj hj' hlo hhi
  have hlo' : j*α ≤ i := by
    apply (Nat.pow_le_pow_iff_right hq).mp
    rw [mul_comm,pow_mul]
    exact hlo
  have hhi' : i ≤ j*α+α := by
    apply (Nat.pow_le_pow_iff_right hq).mp
    rw [pow_add,mul_comm j,pow_mul,← pow_succ]
    exact hhi
  let K := q^(i-j*α)
  let P := q^(j*α+α-i)
  have hI : q^i=K*(q^α)^j := by
    unfold K
    rw [← pow_mul,mul_comm α j,← pow_add,Nat.sub_add_cancel hlo']
  have hx : q^α=K*P := by
    unfold K P
    rw [← pow_add,show i-j*α+(j*α+α-i)=α by omega]
  obtain ⟨U,hu⟩ := hA
  have hq0 : 0 < q := by omega
  have hU : 0 < U := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hu;unfold row at hu;omega
  have hk : 0 < K := pow_pos hq0 _
  have hp : 0 < P := pow_pos hq0 _
  have hr : row a=K*P*U := by rw [← hx,hu]
  rw [hI] at hd
  obtain ⟨u,v,w,t,_⟩ := SourceTiers.tier (q:=q) (k:=i-j*α) (p:=j*α+α-i)
    (by omega) hk hp hU (show 0 < L*U^j by positivity) hr (SourceTiers.shift hu hd) rfl rfl
  exact stage_size ha hj hj' hlo hhi hu hI hx u v w t

end AtCC

namespace AtCC

def Z (q α β j : ℕ) := q^(min (α*j) β)

structure Anchor (q α β : ℕ) (a L D u : ℤ) : Prop where
  hA : (q:ℤ)^α ∣ a^2+a+1
  hu : (q:ℤ)^β ∣ u^2+u+1
  hr : (q:ℤ)^β ∣ D-u*L
  hp : (q:ℤ)^(min α β) ∣ a-u

namespace Anchor

variable {q α β j : ℕ} {a L D u : ℤ}

private lemma step (d : Anchor q α β a L D u) {f g : ℤ}
    (h : (Z q α β j:ℤ) ∣ g*D-f*L) :
    (Z q α β (j+1):ℤ) ∣ (f+(a+1)*g)*D-(a*f-g)*L := by
  have h1 : (Z q α β (j+1):ℤ) ∣ (q:ℤ)^(min α β)*(Z q α β j:ℤ) := by
    unfold Z
    push_cast
    rw [← pow_add]
    apply pow_dvd_pow
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h2 : (Z q α β (j+1):ℤ) ∣ (q:ℤ)^β := by
    unfold Z
    push_cast
    exact pow_dvd_pow _ (min_le_right _ _)
  convert dvd_add (dvd_add (h1.trans (mul_dvd_mul d.hp h))
    (dvd_mul_of_dvd_left (h2.trans d.hr) (f+g*(1+u))))
    (dvd_mul_of_dvd_left (h2.trans d.hu) (g*L)) using 1
  ring

private lemma norm_dvd (d : Anchor q α β a L D u) {F G m n : ℤ}
    (hf : (Z q α β j:ℤ) ∣ F) (hg : (Z q α β (j+1):ℤ) ∣ G) :
    (Z q α β j:ℤ)*(Z q α β (j+1):ℤ) ∣
    (m*G-n*(2*a+1)*F)^2+3*n^2*F^2 := by
  have h1 : (Z q α β j:ℤ) ∣ (Z q α β (j+1):ℤ) := by
    unfold Z
    push_cast
    apply pow_dvd_pow
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h2 : (Z q α β (j+1):ℤ) ∣ (Z q α β j:ℤ)*(q:ℤ)^α := by
    unfold Z
    push_cast
    rw [← pow_add]
    apply pow_dvd_pow
    rw [Nat.mul_add,Nat.mul_one]
    omega
  convert dvd_add (mul_dvd_mul
    (dvd_sub (dvd_mul_of_dvd_right (h1.trans hg) (m^2))
      (dvd_mul_of_dvd_right hf (2*m*n*(2*a+1)))) hg)
    (mul_dvd_mul (dvd_mul_of_dvd_right hf (4*n^2)) (h2.trans (mul_dvd_mul hf d.hA))) using 1
  ring

private lemma linear_bound {u v N Z t : ℤ} (_hn : 0 ≤ N) (hl : 0 < L)
    (hz : 0 ≤ Z) (ht : 0 ≤ t) (hd : |D| ≤ 2*N)
    (hu : |u| ≤ Z) (hv : |v| ≤ t) :
    |u*D-v*L| ≤ Z*(2*N)+t*L := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hl]
  exact add_le_add (mul_le_mul hu hd (abs_nonneg _) hz)
    (mul_le_mul hv le_rfl hl.le ht)

set_option maxHeartbeats 1200000 in
private lemma norm_size (d : Anchor q α β a L D u)
    {f g r s m n N T : ℤ}
    (hn : 0 ≤ N) (hl : 0 < L) (ht : 0 ≤ T)
    (hd : |D| ≤ 2*N) (hm : 0 < m) (hk : 0 < n) (hk' : n ≤ 7)
    (hf : (Z q α β j:ℤ) ∣ g*D-f*L)
    (hg : (Z q α β (j+1):ℤ) ∣ s*D-r*L)
    (hw : 0 < f*s-r*g)
    (hfb : |f| ≤ 2*a^2*T) (hgb : |g| ≤ 8*T)
    (hra : |m*r-n*(2*a+1)*f| ≤ 4*a^2*T)
    (hsb : |m*s-n*(2*a+1)*g| ≤ 12*T) :
    (Z q α β j:ℤ)*(Z q α β (j+1):ℤ) ≤ 65536*T^2*N^2 ∨
    (Z q α β j:ℤ)*(Z q α β (j+1):ℤ) ≤ 65536*T^2*a^4*L^2 := by
  let F := g*D-f*L
  let G := s*D-r*L
  let W := m*G-n*(2*a+1)*F
  have hp : 0 < W^2+3*n^2*F^2 := by
    by_cases h : F=0
    · have hG : G ≠ 0 := by
        intro hh
        have hpos : 0 < (f*s-r*g)*L := mul_pos hw hl
        unfold F at h
        unfold G at hh
        linarith only [hpos,congrArg (fun x => x*s) h,congrArg (fun x => x*g) hh]
      have hW : W ≠ 0 := by
        unfold W
        rw [h,mul_zero,sub_zero]
        exact mul_ne_zero hm.ne' hG
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hW) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (sq_pos_of_ne_zero h))
  have hle := Int.le_of_dvd hp (d.norm_dvd (m:=m) (n:=n) hf hg)
  let M := max N (a^2*L)
  have h1 : T*N ≤ T*M := mul_le_mul_of_nonneg_left (le_max_left _ _) ht
  have h2 : T*(a^2*L) ≤ T*M := mul_le_mul_of_nonneg_left (le_max_right _ _) ht
  have hf' : |F| ≤ 18*T*M := by
    have h := linear_bound hn hl (by positivity) (by positivity) hd hgb hfb
    unfold F
    linarith only [h1,h2,h]
  have hw' : |W| ≤ 28*T*M := by
    have h := linear_bound hn hl (by positivity) (by positivity) hd hsb hra
    rw [show W=(m*s-n*(2*a+1)*g)*D-(m*r-n*(2*a+1)*f)*L by unfold W F G;ring]
    linarith only [h1,h2,h]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hf' 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hw' 2
  rw [sq_abs] at h3 h4
  have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hk' 2) (sq_nonneg F)
  have h6 : (Z q α β j:ℤ)*(Z q α β (j+1):ℤ) ≤ 65536*T^2*M^2 := by
    linarith only [hle,h3,h4,h5,sq_nonneg (T*M)]
  unfold M at h6
  rcases le_total N (a^2*L) with ht'|ht'
  · right;rw [max_eq_right ht'] at h6;linarith only [h6]
  · left;rw [max_eq_left ht'] at h6;exact h6

private lemma lift3
    {N : ℤ} (ha : 11 ≤ a) (hn : 0 ≤ N) (hl : 0 < L) (hd : |D| ≤ 2*N)
    (hal : ¬ a ∣ L)
    (h : (Z q α β 3:ℤ) ∣ (3*a+3*a^2)*D-(-1-3*a+a^3)*L) :
    (Z q α β 3:ℤ) ≤ 8*a^2*N ∨ (Z q α β 3:ℤ) ≤ 8*a^3*L := by
  have ha0 : 0 < a := by omega
  have hne : (3*a+3*a^2)*D-(-1-3*a+a^3)*L ≠ 0 := by
    intro h0
    apply hal
    refine ⟨-((3+3*a)*D+(3-a^2)*L),?_⟩
    linarith only [h0]
  have h1 := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h)
  have h2 : |2*(3*a+3*a^2)| ≤ 7*a^2 := by rw [abs_le];constructor <;> nlinarith
  have h3 : |-1-3*a+a^3| ≤ a^3 := by
    rw [abs_le]
    have h4 := mul_le_mul_of_nonneg_right ha (sq_nonneg a)
    constructor <;> nlinarith
  have h4 : |(3*a+3*a^2)*D-(-1-3*a+a^3)*L| ≤ 7*a^2*N+a^3*L := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hl]
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at h2
    apply add_le_add _ (mul_le_mul_of_nonneg_right h3 hl.le)
    linarith only [mul_le_mul_of_nonneg_right h2 hn,
      mul_le_mul_of_nonneg_left hd (abs_nonneg (3*a+3*a^2))]
  rcases le_total (a^2*N) (a^3*L) with hc|hc
  · exact .inr (by linarith only [h1,h4,hc])
  · exact .inl (by linarith only [h1,h4,hc])

end Anchor

def Budget (j a b X R I L : ℕ) :=
  b^4*X^(2*j+1) ≤ a^(2*j-2)*I^2*2^18 ∨ X^(2*j+1) ≤ a^(2*j+2)*L^2*2^18 ∨
  b^4*X^j*R ≤ a^(2*j-2)*I^2*2^18 ∨ X^j*R ≤ a^(2*j+2)*L^2*2^18 ∨
  b^4*R^2 ≤ a^(2*j-2)*I^2*2^18 ∨ R^2 ≤ a^(2*j+2)*L^2*2^18

def Triple (a b X R I L : ℕ) :=
  b^2*X^3 ≤ a^2*I*2^4 ∨ X^3 ≤ a^3*L*2^4 ∨
  b^2*R ≤ a^2*I*2^4 ∨ R ≤ a^3*L*2^4

def Norms (a b X R I L : ℕ) :=
  Triple a b X R I L ∧ Budget 3 a b X R I L ∧ Budget 4 a b X R I L ∧
  Budget 5 a b X R I L ∧ Budget 6 a b X R I L

private lemma convert_norm {a b N I L q α β j : ℕ} (hj : 1 ≤ j) (hi : b^2*N ≤ 2*I)
    (h : (Z q α β j:ℤ)*(Z q α β (j+1):ℤ) ≤ 65536*((a:ℤ)^(j-1))^2*N^2 ∨
      (Z q α β j:ℤ)*(Z q α β (j+1):ℤ) ≤ 65536*((a:ℤ)^(j-1))^2*a^4*L^2) :
    Budget j a b (q^α) (q^β) I L := by
  let U := Z q α β j*Z q α β (j+1)
  have hs : b^4*U ≤ a^(2*j-2)*I^2*2^18 ∨ U ≤ a^(2*j+2)*L^2*2^18 := by
    rcases h with h|h
    · have hv : U ≤ 65536*(a^(j-1))^2*N^2 := by unfold U;exact_mod_cast h
      left
      rw [show 2*j-2=(j-1)*2 by omega,pow_mul a (j-1)]
      linarith only [Nat.mul_le_mul_left (b^4) hv,
        Nat.mul_le_mul_left ((a^(j-1))^2) (Nat.pow_le_pow_left hi 2)]
    · have hv : U ≤ 65536*(a^(j-1))^2*a^4*L^2 := by unfold U;exact_mod_cast h
      right
      rw [show 2*j+2=(j-1)*2+4 by omega,pow_add a,pow_mul a (j-1)]
      linarith only [hv,Nat.zero_le ((a^(j-1))^2*a^4*L^2)]
  unfold Budget
  unfold U Z at hs
  rcases le_total (α*(j+1)) β with h1|h1
  · have h0 : α*j ≤ β := by rw [Nat.mul_add,Nat.mul_one] at h1;omega
    rw [min_eq_left h0,min_eq_left h1,pow_mul,pow_mul,← pow_add,
      show j+(j+1)=2*j+1 by omega] at hs
    exact hs.imp id (fun h => .inl h)
  rcases le_total (α*j) β with h2|h2
  · rw [min_eq_left h2,min_eq_right h1,pow_mul] at hs
    rw [mul_assoc (b^4) ((q^α)^j) (q^β)]
    exact .inr (.inr (hs.imp id (fun h => .inl h)))
  · rw [min_eq_right h2,min_eq_right h1,← sq] at hs
    exact .inr (.inr (.inr (.inr hs)))

private lemma convert_triple {a b N I L q α β : ℕ} (hi : b^2*N ≤ 2*I)
    (h : (Z q α β 3:ℤ) ≤ 8*(a:ℤ)^2*N ∨ (Z q α β 3:ℤ) ≤ 8*(a:ℤ)^3*L) :
    Triple a b (q^α) (q^β) I L := by
  have hs : b^2*Z q α β 3 ≤ a^2*I*2^4 ∨ Z q α β 3 ≤ a^3*L*2^4 := by
    rcases h with h|h
    · have hv : Z q α β 3 ≤ 8*a^2*N := by exact_mod_cast h
      exact .inl (by linarith only [Nat.mul_le_mul_left (b^2) hv,Nat.mul_le_mul_left (a^2) hi])
    · have hv : Z q α β 3 ≤ 8*a^3*L := by exact_mod_cast h
      exact .inr (by linarith only [hv,Nat.zero_le (a^3*L)])
  unfold Z at hs
  rcases le_total (α*3) β with h1|h1
  · rw [min_eq_left h1,pow_mul] at hs
    exact hs.imp id (fun h => .inl h)
  · rw [min_eq_right h1] at hs
    exact .inr (.inr hs)

namespace Anchor
variable {q α β : ℕ} {a L D u : ℤ}


private lemma lift_all (d : Anchor q α β a L D u) :
    (Z q α β 3:ℤ) ∣ (3*a+3*a^2)*D-(-1-3*a+a^3)*L ∧
    (Z q α β 4:ℤ) ∣ (-1+6*a^2+4*a^3)*D-(-4*a-6*a^2+a^4)*L ∧
    (Z q α β 5:ℤ) ∣ (-1-5*a+10*a^3+5*a^4)*D-(1-10*a^2-10*a^3+a^5)*L ∧
    (Z q α β 6:ℤ) ∣ (-6*a-15*a^2+15*a^4+6*a^5)*D-(1+6*a-20*a^3-15*a^4+a^6)*L ∧
    (Z q α β 7:ℤ) ∣ (1-21*a^2-35*a^3+21*a^5+7*a^6)*D-(7*a+21*a^2-35*a^4-21*a^5+a^7)*L := by
  have h0 : (Z q α β 0:ℤ) ∣ (0:ℤ)*D-1*L := by simp [Z]
  have h1 : (Z q α β 1:ℤ) ∣ 1*D-a*L := by
    convert d.step h0 using 1;ring
  have h2 : (Z q α β 2:ℤ) ∣ (1+2*a)*D-(-1+a^2)*L := by
    convert d.step h1 using 1;ring
  have h3 : (Z q α β 3:ℤ) ∣ (3*a+3*a^2)*D-(-1-3*a+a^3)*L := by
    convert d.step h2 using 1;ring
  have h4 : (Z q α β 4:ℤ) ∣ (-1+6*a^2+4*a^3)*D-(-4*a-6*a^2+a^4)*L := by
    convert d.step h3 using 1;ring
  have h5 : (Z q α β 5:ℤ) ∣ (-1-5*a+10*a^3+5*a^4)*D-(1-10*a^2-10*a^3+a^5)*L := by
    convert d.step h4 using 1;ring
  have h6 : (Z q α β 6:ℤ) ∣ (-6*a-15*a^2+15*a^4+6*a^5)*D-(1+6*a-20*a^3-15*a^4+a^6)*L := by
    convert d.step h5 using 1;ring
  have h7 : (Z q α β 7:ℤ) ∣ (1-21*a^2-35*a^3+21*a^5+7*a^6)*D-(7*a+21*a^2-35*a^4-21*a^5+a^7)*L := by
    convert d.step h6 using 1;ring
  exact ⟨h3,h4,h5,h6,h7⟩

set_option maxHeartbeats 2500000 in
private lemma size3 (d : Anchor q α β a L D u) {N : ℤ}
    (ha : 11 ≤ a) (hn : 0 ≤ N) (hl : 0 < L) (hd : |D| ≤ 2*N)
    (h1 : (Z q α β 3:ℤ) ∣ (3*a+3*a^2)*D-(-1-3*a+a^3)*L)
    (h2 : (Z q α β 4:ℤ) ∣ (-1+6*a^2+4*a^3)*D-(-4*a-6*a^2+a^4)*L) :
    (Z q α β 3:ℤ)*(Z q α β 4:ℤ) ≤ 65536*(a^2)^2*N^2 ∨
    (Z q α β 3:ℤ)*(Z q α β 4:ℤ) ≤ 65536*(a^2)^2*a^4*L^2 := by
  have ha0 : 0 < a := by omega
  have v1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^1 by positivity)
  have v2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^2 by positivity)
  have v3 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^3 by positivity)
  refine d.norm_size (T:=a^2) (m:=6) (n:=4) hn hl (by positivity)
    hd (by decide) (by decide) (by decide) h1 h2 ?_ ?_ ?_ ?_ ?_
  · rw [show (-1-3*a+a^3)*(-1+6*a^2+4*a^3)-(-4*a-6*a^2+a^4)*(3*a+3*a^2)=(a^2+a+1)^3 by ring]
    positivity
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,show 0 ≤ a^4 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,show 0 ≤ a^2 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,show 0 ≤ a^4 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,show 0 ≤ a^2 by positivity]

set_option maxHeartbeats 2500000 in
private lemma size4 (d : Anchor q α β a L D u) {N : ℤ}
    (ha : 11 ≤ a) (hn : 0 ≤ N) (hl : 0 < L) (hd : |D| ≤ 2*N)
    (h1 : (Z q α β 4:ℤ) ∣ (-1+6*a^2+4*a^3)*D-(-4*a-6*a^2+a^4)*L)
    (h2 : (Z q α β 5:ℤ) ∣ (-1-5*a+10*a^3+5*a^4)*D-(1-10*a^2-10*a^3+a^5)*L) :
    (Z q α β 4:ℤ)*(Z q α β 5:ℤ) ≤ 65536*(a^3)^2*N^2 ∨
    (Z q α β 4:ℤ)*(Z q α β 5:ℤ) ≤ 65536*(a^3)^2*a^4*L^2 := by
  have ha0 : 0 < a := by omega
  have v1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^1 by positivity)
  have v2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^2 by positivity)
  have v3 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^3 by positivity)
  have v4 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^4 by positivity)
  refine d.norm_size (T:=a^3) (m:=8) (n:=5) hn hl (by positivity)
    hd (by decide) (by decide) (by decide) h1 h2 ?_ ?_ ?_ ?_ ?_
  · rw [show (-4*a-6*a^2+a^4)*(-1-5*a+10*a^3+5*a^4)-(1-10*a^2-10*a^3+a^5)*(-1+6*a^2+4*a^3)=(a^2+a+1)^4 by ring]
    positivity
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,v4,show 0 ≤ a^5 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,show 0 ≤ a^3 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,v4,show 0 ≤ a^5 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,show 0 ≤ a^3 by positivity]

set_option maxHeartbeats 2500000 in
private lemma size5 (d : Anchor q α β a L D u) {N : ℤ}
    (ha : 11 ≤ a) (hn : 0 ≤ N) (hl : 0 < L) (hd : |D| ≤ 2*N)
    (h1 : (Z q α β 5:ℤ) ∣ (-1-5*a+10*a^3+5*a^4)*D-(1-10*a^2-10*a^3+a^5)*L)
    (h2 : (Z q α β 6:ℤ) ∣ (-6*a-15*a^2+15*a^4+6*a^5)*D-(1+6*a-20*a^3-15*a^4+a^6)*L) :
    (Z q α β 5:ℤ)*(Z q α β 6:ℤ) ≤ 65536*(a^4)^2*N^2 ∨
    (Z q α β 5:ℤ)*(Z q α β 6:ℤ) ≤ 65536*(a^4)^2*a^4*L^2 := by
  have ha0 : 0 < a := by omega
  have v1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^1 by positivity)
  have v2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^2 by positivity)
  have v3 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^3 by positivity)
  have v4 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^4 by positivity)
  have v5 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^5 by positivity)
  refine d.norm_size (T:=a^4) (m:=10) (n:=6) hn hl (by positivity)
    hd (by decide) (by decide) (by decide) h1 h2 ?_ ?_ ?_ ?_ ?_
  · rw [show (1-10*a^2-10*a^3+a^5)*(-6*a-15*a^2+15*a^4+6*a^5)-(1+6*a-20*a^3-15*a^4+a^6)*(-1-5*a+10*a^3+5*a^4)=(a^2+a+1)^5 by ring]
    positivity
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,v4,v5,show 0 ≤ a^6 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,show 0 ≤ a^4 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,v4,v5,show 0 ≤ a^6 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,show 0 ≤ a^4 by positivity]

set_option maxHeartbeats 2500000 in
private lemma size6 (d : Anchor q α β a L D u) {N : ℤ}
    (ha : 11 ≤ a) (hn : 0 ≤ N) (hl : 0 < L) (hd : |D| ≤ 2*N)
    (h1 : (Z q α β 6:ℤ) ∣ (-6*a-15*a^2+15*a^4+6*a^5)*D-(1+6*a-20*a^3-15*a^4+a^6)*L)
    (h2 : (Z q α β 7:ℤ) ∣ (1-21*a^2-35*a^3+21*a^5+7*a^6)*D-(7*a+21*a^2-35*a^4-21*a^5+a^7)*L) :
    (Z q α β 6:ℤ)*(Z q α β 7:ℤ) ≤ 65536*(a^5)^2*N^2 ∨
    (Z q α β 6:ℤ)*(Z q α β 7:ℤ) ≤ 65536*(a^5)^2*a^4*L^2 := by
  have ha0 : 0 < a := by omega
  have v1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^1 by positivity)
  have v2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^2 by positivity)
  have v3 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^3 by positivity)
  have v4 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^4 by positivity)
  have v5 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^5 by positivity)
  have v6 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^6 by positivity)
  refine d.norm_size (T:=a^5) (m:=12) (n:=7) hn hl (by positivity)
    hd (by decide) (by decide) (by decide) h1 h2 ?_ ?_ ?_ ?_ ?_
  · rw [show (1+6*a-20*a^3-15*a^4+a^6)*(1-21*a^2-35*a^3+21*a^5+7*a^6)-(7*a+21*a^2-35*a^4-21*a^5+a^7)*(-6*a-15*a^2+15*a^4+6*a^5)=(a^2+a+1)^6 by ring]
    positivity
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,v4,v5,v6,show 0 ≤ a^7 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,v4,show 0 ≤ a^5 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,v4,v5,v6,show 0 ≤ a^7 by positivity]
  · rw [abs_le]
    constructor <;> linarith only [ha,v1,v2,v3,v4,show 0 ≤ a^5 by positivity]

lemma estimates {b N I x l : ℕ} {D u : ℤ}
    (d : Anchor q α β x l D u)
    (ha : 11 ≤ x) (hl : 0 < l) (hd : |D| ≤ 2*(N:ℤ))
    (hal : ¬ x ∣ l) (hi : b^2*N ≤ 2*I) :
    Norms x b (q^α) (q^β) I l := by
  have ha' : 11 ≤ (x:ℤ) := by exact_mod_cast ha
  have hl' : 0 < (l:ℤ) := by exact_mod_cast hl
  have hh : ¬ (x:ℤ) ∣ (l:ℤ) := by exact_mod_cast hal
  obtain ⟨h3,h4,h5,h6,h7⟩ := d.lift_all
  exact ⟨convert_triple hi (lift3 ha' (Int.natCast_nonneg N) hl' hd hh h3),
    convert_norm (by decide) hi (d.size3 ha' (Int.natCast_nonneg N) hl' hd h3 h4),
    convert_norm (by decide) hi (d.size4 ha' (Int.natCast_nonneg N) hl' hd h4 h5),
    convert_norm (by decide) hi (d.size5 ha' (Int.natCast_nonneg N) hl' hd h5 h6),
    convert_norm (by decide) hi (d.size6 ha' (Int.natCast_nonneg N) hl' hd h6 h7)⟩

end Anchor
end AtCC

namespace AtCC

private lemma invert {u f g p : ℤ} (hd : p ∣ u*g-1)
    (he : p^2 ∣ f-g+(u*g-1)*g) : p^2 ∣ u*f-1 := by
  convert dvd_sub (dvd_mul_of_dvd_left he u) (pow_dvd_pow_of_dvd hd 2) using 1
  ring

private lemma second_inverse {a b J : ℤ} (ha : 11 ≤ a) (hab : a < b)
    (hA : J ∣ a^2+a+1) (hr : J ∣ b-a ∨ J ∣ a+b+1) :
    ∃ f, J^2 ∣ a*b^2*f-1 ∧ |f| ≤ 6*a^3+6*a*b := by
  have ha0 : 0 < a := by omega
  have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ b by omega)
  have h3 := mul_le_mul_of_nonneg_left hab.le ha0.le
  have h4 : 11*a ≤ a^2 := by nlinarith
  have h5 : 0 ≤ a*b := by
    have : 0 < b := by omega
    positivity
  rcases hr with hr|hr
  · refine ⟨2-a^3+2*(a+1)*(b-a),?_,?_⟩
    · apply invert (g:=1)
      · convert dvd_add (dvd_mul_of_dvd_left hA (a-1))
          (dvd_mul_of_dvd_left hr (a*(b+a))) using 1
        ring
      · rw [sq J]
        convert dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul hA hr) 2)
          (dvd_mul_of_dvd_left (mul_dvd_mul hr hr) a) using 1
        ring
    · rw [abs_le]
      constructor <;> linarith only [ha,h1,h2,h3,h4,h5,hab]
  · refine ⟨a+2*a*(a^2+a+1)+2*(a+1)*(a+b+1),?_,?_⟩
    · have hd : J ∣ a*b-1 := by
        convert dvd_sub (dvd_mul_of_dvd_left hr a) hA using 1
        ring
      apply invert (g:=a)
      · convert dvd_mul_of_dvd_left hd (a*b+1) using 1
        ring
      · rw [sq J]
        convert dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul hd hd) a)
          (dvd_mul_of_dvd_left (mul_dvd_mul hA hr) 2) using 1
        ring
    · rw [abs_le]
      constructor <;> linarith only [ha,h1,h2,h3,h4,h5,hab]

set_option maxHeartbeats 1100000 in
lemma second_estimate {a b J T L : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hA : J ∣ row a) (hr : J ∣ b-a ∨ J ∣ a+b+1)
    (hd : (J:ℤ)^2 ∣ (a:ℤ)*b^2*T-L) (ht : ¬ L ∣ T) :
    J^2 ≤ 8*T ∨ J^2 ≤ a^3*L*2^4 ∨ J^2 ≤ a*b*L*2^4 := by
  have hA' : (J:ℤ) ∣ (a:ℤ)^2+a+1 := by unfold row at hA;exact_mod_cast hA
  have hr' : (J:ℤ) ∣ (b:ℤ)-a ∨ (J:ℤ) ∣ (a:ℤ)+b+1 := by
    rcases hr with h|h
    · left
      rw [← Nat.cast_sub hab.le]
      exact_mod_cast h
    · right;exact_mod_cast h
  obtain ⟨f,hf,hs⟩ := second_inverse (by exact_mod_cast ha) (by exact_mod_cast hab) hA' hr'
  have hp : (J:ℤ)^2 ∣ (T:ℤ)-f*L := by
    convert dvd_sub (dvd_mul_of_dvd_left hd f) (dvd_mul_of_dvd_left hf (T:ℤ)) using 1
    ring
  have hn : (T:ℤ)-f*L ≠ 0 := by
    intro h
    have : (L:ℤ) ∣ (T:ℤ) := ⟨f,by linarith only [h]⟩
    exact ht (by exact_mod_cast this)
  have hh := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hp)
  have h1 := abs_sub (T:ℤ) (f*L)
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg T),abs_of_nonneg (Int.natCast_nonneg L)] at h1
  have h2 : J^2 ≤ T+(6*a^3+6*a*b)*L := by
    exact_mod_cast hh.trans (h1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg L))))
  by_contra! h
  linarith only [h2,h.1,h.2.1,h.2.2,Nat.zero_le (J^2)]

lemma seventh {a b q α γ i D G L : ℕ} (hq : 0 < q) (ha : 11 ≤ a)
    (hA : q^α ∣ row a) (hd : 6 ≤ D) (hg : 0 < G) (hl : 4 ≤ L)
    (hv : D=1+q^γ*L ∨ a*D=1+q^γ*L)
    (hi : b^2*(a*(D*G)) ≤ 2*q^i) :
    a*b^2*L ≤ q^i*2 ∨ a^2*b^2 ≤ q^i*L*2^3 ∨ a^2*b^4*q^α ≤ (q^i)^2*2^3 := by
  have hd0 : 0 < D := by omega
  have h1 : D ≤ D*G := Nat.le_mul_of_pos_right _ hg
  rcases hv with hv|hv
  · have h2 : L ≤ D := by linarith only [hv,Nat.le_mul_of_pos_left L (pow_pos hq γ)]
    left
    linarith only [hi,Nat.mul_le_mul_left (a*b^2) (h2.trans h1)]
  have hm : q^γ ∣ D*a-1 := ⟨L,by rw [mul_comm D,hv];omega⟩
  have hh := small_common hd (by omega) hA hm
  have hc := (Nat.le_of_dvd (show 0 < row D by unfold row;omega) hh).trans
    (row_bound (by omega)).le
  rcases le_total γ α with h|h
  · rw [min_eq_left h] at hc
    have h2 : a ≤ 4*(D*G)*L := by
      apply Nat.le_of_mul_le_mul_right _ hd0
      linarith only [hv,Nat.mul_le_mul_right L hc,
        Nat.mul_le_mul_right (D*L) h1,Nat.le_mul_of_pos_left L (show 0 < D^2 by positivity),hl]
    exact .inr (.inl (by linarith only [Nat.mul_le_mul_left (a*b^2) h2,Nat.mul_le_mul_right L hi]))
  · rw [min_eq_right h] at hc
    have h2 : q^α ≤ 2*(D*G)^2 := by linarith only [hc,Nat.pow_le_pow_left h1 2]
    exact .inr (.inr (by linarith only [Nat.mul_le_mul_left (a^2*b^4) h2,
      Nat.pow_le_pow_left hi 2]))

private lemma norm_cross {a b X R w : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hx : 0 < X) (hr : 0 < R) (hw : w=b-a ∨ w=a+b+1) (hd : X ∣ w)
    (hA : X ∣ row a) (hB : R ∣ row b) (hXR : X ∣ R)
    (hX : X^3 ∣ X*R ∨ X*R ∣ X^3) :
    X^3 ≤ a^4*2^3 ∨ X^3 ≤ b^2*2^3 ∨ X*R ≤ a^4*2^3 ∨ X*R ≤ b^2*2^3 := by
  have h1 : (row a)^2+3*w^2+((row b)^2+w^4) =
      2*(row b*w^2+row a*w^2+row a*row b) := by
    rcases hw with hw|hw
    · have hb : b=a+w := by omega
      rw [hb]
      unfold row
      ring
    · rw [hw]
      unfold row
      ring
  let J := min (X^3) (X*R)
  obtain ⟨j1,j2⟩ : J ∣ X^3 ∧ J ∣ X*R := by
    unfold J
    rcases hX with h|h
    · rw [min_eq_left (Nat.le_of_dvd (by positivity) h)]
      exact ⟨dvd_refl _,h⟩
    · rw [min_eq_right (Nat.le_of_dvd (by positivity) h)]
      exact ⟨h,dvd_refl _⟩
  have hxr : X ∣ row b := hXR.trans hB
  have hw2 := pow_dvd_pow_of_dvd hd 2
  have hu : J ∣ w^4 := by
    exact j1.trans ((pow_dvd_pow_of_dvd hd 3).trans (pow_dvd_pow _ (by decide)))
  have hu' : J ∣ (row b)^2 := by rw [sq];exact j2.trans (mul_dvd_mul hxr hB)
  have hv : J ∣ (row a)^2+3*w^2 := by
    apply (Nat.dvd_add_left (dvd_add hu' hu)).mp
    rw [h1]
    apply dvd_mul_of_dvd_right
    apply dvd_add
    · apply dvd_add
      · exact j1.trans (by rw [show X^3=X*X^2 by ring];exact mul_dvd_mul hxr hw2)
      · exact j1.trans (by rw [show X^3=X*X^2 by ring];exact mul_dvd_mul hA hw2)
    · exact j2.trans (mul_dvd_mul hA hB)
  have hv' := Nat.le_of_dvd (show 0 < (row a)^2+3*w^2 by unfold row;positivity) hv
  have hw3 : w ≤ a+b+1 := by omega
  have hA' : 2*row a ≤ 3*a^2 := by unfold row;nlinarith
  have hsq : 3*(a+b+1)^2 ≤ 4*b^2+12*(a+1)^2 := by
    exact_mod_cast (show 3*((a:ℤ)+b+1)^2 ≤ 4*(b:ℤ)^2+12*((a:ℤ)+1)^2 by
      linarith only [sq_nonneg ((b:ℤ)-3*(a+1))])
  have hs : J ≤ 4*a^4+4*b^2 := by
    linarith only [hv',Nat.pow_le_pow_left hw3 2,Nat.pow_le_pow_left hA' 2,hsq,
      Nat.pow_le_pow_left (show a+1 ≤ 2*a by omega) 2,
      Nat.mul_le_mul_left (a^2) (Nat.pow_le_pow_left ha 2),Nat.zero_le (a^2)]
  unfold J at hs
  norm_num
  omega

lemma cross {a b q α β : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a)
    (hA : q^α ∣ row a) (hB : q^β ∣ row b) :
    (q^α)^3 ≤ a^4*2^3 ∨ (q^α)^3 ≤ b^2*2^3 ∨
    q^α*q^β ≤ a^4*2^3 ∨ q^α*q^β ≤ b^2*2^3 := by
  have hx : 0 < q^α := pow_pos pq.pos _
  have hr : 0 < q^β := pow_pos pq.pos _
  have h1 := (Nat.le_of_dvd (show 0 < row a by unfold row;omega) hA).trans
    (row_bound (by omega)).le
  by_cases h : q^β ≤ 2*a^2
  · refine .inr (.inr (.inl ?_))
    linarith only [Nat.mul_le_mul h1 h,Nat.zero_le (a^4)]
  have hab : a < b := by
    by_contra! hn
    have h2 : row b ≤ row a := by unfold row;linarith only [hn,Nat.pow_le_pow_left hn 2]
    exact h ((Nat.le_of_dvd (show 0 < row b by unfold row;omega) hB).trans
      (h2.trans (row_bound (by omega)).le))
  have hlt : α ≤ β := by
    by_contra! hn
    exact h ((Nat.pow_le_pow_right pq.pos hn.le).trans h1)
  have hr' : q^α ∣ q^β := pow_dvd_pow _ hlt
  have hp : (q^α)^3 ∣ q^α*q^β ∨ q^α*q^β ∣ (q^α)^3 := by
    simp only [← pow_mul,← pow_add]
    rcases le_total (α*3) (α+β) with h|h
    · exact .inl (pow_dvd_pow _ h)
    · exact .inr (pow_dvd_pow _ h)
  rcases pair_cross_roots pq hq hab hA (hr'.trans hB) with h|h
  · exact norm_cross ha hab hx hr (.inl rfl) h hA hB hr' hp
  · exact norm_cross ha hab hx hr (.inr rfl) h hA hB hr' hp


end AtCC

namespace AtCC

lemma cancel {m n : ℕ} (h : m.Coprime n) (u : ℤ)
    (hd : (m:ℤ) ∣ u*n) : (m:ℤ) ∣ u := by
  rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast] at hd ⊢
  rw [Int.natAbs_mul] at hd
  exact h.dvd_of_dvd_mul_right hd

private lemma gap {d u v : ℤ} (hd : d ∣ u-v) (hn : u ≠ v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : d ≤ u ∨ d ≤ v := by
  rcases lt_or_gt_of_ne hn with h|h
  · have := Int.le_of_dvd (show 0 < -(u-v) by omega) (dvd_neg.mpr hd)
    omega
  · have := Int.le_of_dvd (show 0 < u-v by omega) hd
    omega

def Gains (a T L J Y W : ℤ) :=
  (Y ≤ 16*a*T ∨ Y ≤ 16*a*L ∨ J ≤ T ∨ J ≤ L) ∧
  (W ≤ 32*a^2*T ∨ W ≤ 32*a^4*L) ∧
  (Y ≤ 16*a*T ∨ Y ≤ 16*a^2*L) ∧
  (Y ≤ 16*a^2*T ∨ Y ≤ 16*a*L)

structure Lift (a T L J Y W : ℤ) : Prop where
  ha : 11 ≤ a
  ht : 0 < T
  hl : 0 < L
  hA : J ∣ a^2+a+1
  hj : J ∣ Y
  hy : Y ∣ J*J
  hw : W ∣ Y*J
  hq : W ∣ (a*T)^2+a*T*L+L^2
  hyp : Y ∣ W
  cy : ∀ z, Y ∣ z*L → Y ∣ z
  cw : ∀ z, W ∣ z*L → W ∣ z

namespace Lift

variable {a T L J Y W : ℤ}

private lemma mixed (d : Lift a T L J Y W) {S F : ℤ} (hs : J ∣ S)
    (hf : Y ∣ F) : W ∣ F*F ∧ W ∣ F*S ∧ W ∣ (a^2+a+1)*S^2 := by
  have h1 : W ∣ F*S := d.hw.trans (mul_dvd_mul hf hs)
  have h2 : Y ∣ S^2 := by rw [sq];exact d.hy.trans (mul_dvd_mul hs hs)
  have h3 : W ∣ (a^2+a+1)*S^2 := by
    rw [mul_comm]
    exact d.hw.trans (mul_dvd_mul h2 d.hA)
  exact ⟨d.hw.trans (mul_dvd_mul hf (d.hj.trans hf)),h1,h3⟩

set_option maxHeartbeats 1700000 in
lemma same (d : Lift a T L J Y W)
    (hs : J ∣ T-L) (htl : T ≠ L)
    (hne : (a^2+2*a+3)*L ≠ (a+2)*T)
    (oa : (a : ZMod 2)=1) (ol : (L : ZMod 2)=1) (et : (T : ZMod 2)=0) :
    Gains a T L J Y W := by
  let F := (a^2+2*a+3)*L-(a+2)*T
  have hf : Y ∣ F := by
    apply d.cy
    have hz := d.hy.trans (mul_dvd_mul d.hA hs)
    have hs2 := d.hy.trans (mul_dvd_mul hs hs)
    convert dvd_sub (dvd_sub (d.hyp.trans d.hq) (dvd_mul_of_dvd_left hz (2*L)))
      (dvd_mul_of_dvd_left hs2 (a^2)) using 1
    unfold F
    ring
  have hfp : Y ∣ (a^2-1)*T+(a+2)*L := by
    convert dvd_add hf (d.hy.trans (mul_dvd_mul d.hA hs)) using 1
    unfold F
    ring
  have hw : W ∣ (a^4+2*a^3+6*a^2+2*a-2)*L-(6*a^2+3*a)*T := by
    apply d.cw
    obtain ⟨h1,h2,h3⟩ := d.mixed hs hf
    convert dvd_sub (dvd_add (dvd_add h1 (dvd_mul_of_dvd_left h2 (2*(a+2))))
      (dvd_mul_of_dvd_left h3 4)) (dvd_mul_of_dvd_left d.hq 3) using 1
    unfold F
    ring
  have hg : (a^4+2*a^3+6*a^2+2*a-2)*L ≠ (6*a^2+3*a)*T := by
    intro h
    have h2 := congrArg (fun x : ℤ => (x : ZMod 2)) h
    push_cast at h2
    rw [oa,ol,et] at h2
    exact (by decide : (1^4+2*1^3+6*1^2+2*1-2 : ZMod 2)*1 ≠ (6*1^2+3*1)*0) h2
  have ha := d.ha
  have hl := d.hl
  have ht := d.ht
  have ha0 : 0 < a := by omega
  have h2 : 1 < a^2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right ha (sq_nonneg a)
  have h4 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^3 by positivity)
  have hu : 0 ≤ a^4+2*a^3+6*a^2+2*a-2 := by nlinarith
  refine ⟨.inr (.inr (gap hs htl ht.le hl.le)),?_,?_,?_⟩
  · rcases gap hw hg (mul_nonneg hu hl.le) (by positivity) with h|h
    · right
      have hc : a^4+2*a^3+6*a^2+2*a-2 ≤ 32*a^4 := by nlinarith
      exact h.trans (mul_le_mul_of_nonneg_right hc hl.le)
    · left
      exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith : 6*a^2+3*a ≤ 32*a^2) ht.le)
  · rcases gap hf hne (by positivity) (by positivity) with h|h
    · right
      exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith : a^2+2*a+3 ≤ 16*a^2) hl.le)
    · left
      exact h.trans (mul_le_mul_of_nonneg_right (by omega : a+2 ≤ 16*a) ht.le)
  · have h0 : 0 < a^2-1 := by omega
    have h := Int.le_of_dvd (show 0 < (a^2-1)*T+(a+2)*L by positivity) hfp
    have h1 := mul_le_mul_of_nonneg_right (by omega : a+2 ≤ 2*a) hl.le
    by_contra! hn
    linarith only [h,h1,hn.1,hn.2,ht,show 0 < a*L by positivity]

set_option maxHeartbeats 1400000 in
lemma opposite (d : Lift a T L J Y W)
    (hs : J ∣ a*L-T) (hc : ∀ z, Y ∣ z*a → Y ∣ z) :
    Gains a T L J Y W := by
  let F := (a+2)*L+(2*a+1)*T
  have hf : Y ∣ F := by
    apply d.cy
    apply hc
    have h1 : J ∣ (a^2+a+1)*L-a*(a*L-T) :=
      dvd_sub (dvd_mul_of_dvd_left d.hA L) (dvd_mul_of_dvd_right hs a)
    convert dvd_sub (d.hy.trans (mul_dvd_mul h1 h1)) (d.hyp.trans d.hq) using 1
    unfold F
    ring
  have hw : W ∣ (a^2+a+1)^2*L+3*a*F := by
    apply d.cw
    obtain ⟨h1,h2,h3⟩ := d.mixed hs hf
    convert dvd_sub (dvd_add (dvd_add h1 (dvd_mul_of_dvd_left h2 (a+2)))
      h3) (dvd_mul_of_dvd_left d.hq 3) using 1
    unfold F
    ring
  have ha := d.ha
  have hl := d.hl
  have ht := d.ht
  have ha0 : 0 < a := by omega
  have hf0 : 0 < F := by unfold F;positivity
  have h1 : Y ≤ 16*a*T ∨ Y ≤ 16*a*L := by
    have h := Int.le_of_dvd hf0 hf
    unfold F at h
    by_contra! hn
    linarith only [h,hn.1,hn.2,mul_le_mul_of_nonneg_right ha hl.le,
      mul_le_mul_of_nonneg_right ha ht.le,ht,hl]
  have h2 : W ≤ 32*a^2*T ∨ W ≤ 32*a^4*L := by
    have h := Int.le_of_dvd (show 0 < (a^2+a+1)^2*L+3*a*F by positivity) hw
    have v1 := mul_le_mul_of_nonneg_right ha ha0.le
    have v2 := mul_le_mul_of_nonneg_right ha (sq_nonneg a)
    have v3 := mul_le_mul_of_nonneg_right ha (show 0 ≤ a^3 by positivity)
    have h3 : (a^2+a+1)^2+3*a*(a+2) ≤ 16*a^4 := by linarith only [ha,v1,v2,v3]
    have h4 : 3*a*(2*a+1) ≤ 16*a^2 := by nlinarith
    unfold F at h
    by_contra! hn
    linarith only [h,hn.1,hn.2,mul_le_mul_of_nonneg_right h3 hl.le,
      mul_le_mul_of_nonneg_right h4 ht.le]
  have h3 : 16*a ≤ 16*a^2 := by nlinarith
  exact ⟨h1.imp id (fun h => .inl h),h2,
    h1.imp id (fun h => h.trans (mul_le_mul_of_nonneg_right h3 hl.le)),
    h1.imp (fun h => h.trans (mul_le_mul_of_nonneg_right h3 ht.le)) id⟩

end Lift

end AtCC

namespace AtCC

private lemma first_exception {a L D G H : ℕ} (hl : 4 ≤ L) (he : Even G)
    (ha : a+2=L*3) (ht : D*G=a*L+1) (hv : D=1+H*L) (hp : H=1 ∨ 7 ≤ H) :
    a=13 := by
  have hg1 : 1 ≤ G := by
    by_contra! h
    rw [show G=0 by omega,mul_zero] at ht
    omega
  have hg : L+1 ≤ G := by
    have hd : L ∣ G-1 := by
      have hv' : G+L*(H*G)=L*a+1 := by rw [hv] at ht;linarith only [ht]
      rw [show G-1=L*a-L*(H*G) by omega]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    have h : 0 < G-1 := by obtain ⟨t,ht⟩ := he;omega
    have := Nat.le_of_dvd h hd
    omega
  have hh : H < 3 := by
    by_contra! h
    have h1 : 1+3*L ≤ D := by rw [hv];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    linarith only [Nat.mul_le_mul h1 hg,ht,congrArg (fun t => t*L) ha,hl]
  have h : H=1 := by omega
  rw [h,one_mul] at hv
  have hd : D ∣ 6 := by
    have hi : D*G+D*5=D*(3*L)+6 := by
      rw [ht,hv]
      linarith only [congrArg (fun t => t*L) ha]
    apply (Nat.dvd_add_right (dvd_mul_right D (3*L))).mp
    rw [← hi]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hd' := Nat.le_of_dvd (by decide : 0 < 6) hd
  rcases (show D=5 ∨ D=6 by omega) with h|h
  · rw [h] at hd;exact False.elim ((by decide : ¬5 ∣ 6) hd)
  · omega

private lemma second_exception {a L D G H : ℕ} (hl : 4 ≤ L) (ol : Odd L)
    (he : Even G) (ha : a+2=L*3) (ht : D*G=a*L+1)
    (hv : a*D=1+H*L) (hh : H % 3 = 1) :
    False := by
  have he' : L ∣ G+2 := by
    have hz : G+2+L*(H*G)=L*(a^2+3) := by
      linarith only [congrArg (fun t => t*G) hv,congrArg (fun t => a*t) ht,ha]
    exact (Nat.dvd_add_left (dvd_mul_right L (H*G))).mp ⟨a^2+3,hz⟩
  obtain ⟨u,hu⟩ := he'
  have hu' : 2 ≤ u := by
    by_contra! h
    rcases (show u=0 ∨ u=1 by omega) with h|h
    · rw [h,mul_zero] at hu;omega
    · rw [h,mul_one] at hu
      obtain ⟨m,hm⟩ := he
      obtain ⟨n,hn⟩ := ol
      omega
  have hg : 2*L ≤ G+2 := by rw [hu,mul_comm 2];exact Nat.mul_le_mul_left _ hu'
  have hk : H < 3*D := by
    by_contra! hn
    linarith only [hv,congrArg (fun t => t*D) ha,Nat.mul_le_mul_right L hn,Nat.zero_le D]
  let k := 3*D-H
  have heq : L*k=2*D+1 := by
    have h1 : k+H=3*D := Nat.sub_add_cancel hk.le
    linarith only [hv,congrArg (fun t => t*D) ha,congrArg (fun t => L*t) h1]
  have hk' : 5 ≤ k := by
    have h1 : k+H=3*D := Nat.sub_add_cancel hk.le
    by_contra! hn
    have : k=2 := by omega
    rw [this] at heq
    omega
  have hd : 5*L ≤ 2*D+1 := by
    linarith only [heq,Nat.mul_le_mul_left L hk']
  let x := 2*L-2
  have hx : x+2=2*L := by unfold x;omega
  have hx' : x ≤ G := by omega
  linarith only [Nat.mul_le_mul_right x hd,Nat.mul_le_mul_left D hx',
    ht,congrArg (fun t => t*L) ha,congrArg (fun t => t*L) hx,hx,
    Nat.mul_le_mul_right L hl,hl]

lemma nonzero {a b q α γ i D G L : ℕ}
    (hq : 7 ≤ q) (hq3 : q % 3 = 1) (hqa : q < a) (ha3 : ¬ 3 ∣ a)
    (hA : q^α ∣ row a) (hX : 1 < q^α)
    (hd3 : 3 ∣ D) (hg : Even G) (hl : 4 ≤ L) (ol : Odd L) (hl3 : ¬ 3 ∣ L)
    (hco : L.Coprime (q^i))
    (hv : D=1+q^γ*L ∨ a*D=1+q^γ*L)
    (hi : q^i+L=b^2*(a*(D*G))) :
    (a^2+2*a+3)*L ≠ (a+2)*(D*G) := by
  intro h
  have hd : L ∣ a+2 := by
    apply hco.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_left (dvd_mul_left L (a+2))).mp
    rw [← mul_add,hi,show (a+2)*(b^2*(a*(D*G)))=b^2*a*((a+2)*(D*G)) by ring,← h]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨k,hk⟩ := hd
  have ht : a^2+2*a+3=k*(D*G) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < L by omega)
    linarith only [h,congrArg (fun t => t*(D*G)) hk]
  have h3 : k ∣ 3 := by
    apply (Nat.dvd_add_right (dvd_mul_right k (L*a))).mp
    exact ⟨D*G,by linarith only [ht,congrArg (fun t => t*a) hk]⟩
  have hk3 : k=3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 with h1|h3
    · rw [h1,one_mul] at ht
      rw [h1,mul_one] at hk
      have h2 : 3 ∣ a*L := by
        apply (Nat.dvd_add_left (dvd_refl 3)).mp
        rw [show a*L+3=D*G by linarith only [ht,congrArg (fun t => a*t) hk]]
        exact dvd_mul_of_dvd_left hd3 _
      exact False.elim (((by decide : Nat.Prime 3).dvd_mul.mp h2).elim ha3 hl3)
    · exact h3
  rw [hk3] at hk ht
  have ht' : D*G=a*L+1 := by
    linarith only [ht,congrArg (fun t => t*a) hk]
  rcases hv with hv|hv
  · have hp : q^γ=1 ∨ 7 ≤ q^γ := by
      by_cases h : γ=0
      · left;rw [h,pow_zero]
      · right;exact hq.trans (show q ≤ q^γ by simpa using Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ γ))
    have h13 := first_exception hl hg hk ht' hv hp
    have hqA : q ∣ row a := by
      have hpos : 0 < α := by
        by_contra! h0
        rw [show α=0 by omega,pow_zero] at hX
        omega
      exact (dvd_pow_self q hpos.ne').trans hA
    rw [h13] at hqA
    have hq' : q ≤ 12 := by omega
    interval_cases q <;> norm_num [row] at hqA
  · have hp : q^γ % 3 = 1 := by
      rw [Nat.pow_mod,hq3,one_pow]
      decide
    exact second_exception hl ol hg hk ht' hv hp

end AtCC

namespace AtCC

structure Roots (a b q α β i T L : ℕ) : Prop where
  pq : q.Prime
  ha : 11 ≤ a
  hab : a < b
  hl : 4 ≤ L
  ht : 0 < T
  oa : Odd a
  ol : Odd L
  et : Even T
  hq : 7 ≤ q
  hA : q^α ∣ row a
  hB : q^β ∣ row b
  hc : L.Coprime q
  he : q^i+L=b^2*(a*T)
  hi : α+β ≤ i
  hn : L ≤ a*T
  hne : (a^2+2*a+3)*L ≠ (a+2)*T

namespace Roots
variable {a b q α β i T L : ℕ}

lemma size (d : Roots a b q α β i T L) : b^2*(a*T) ≤ 2*q^i := by
  have ha := d.ha
  have hab := d.hab
  have h : 2 ≤ b^2 := by nlinarith
  linarith only [d.he,d.hn,Nat.mul_le_mul_right (a*T) h]

lemma nd (d : Roots a b q α β i T L) : ¬ a ∣ L ∧ ¬ L ∣ T := by
  have hg : Nat.gcd L (q^i)=1 := d.hc.pow_right i
  have ha := d.ha
  have hl := d.hl
  constructor
  · intro h
    have hi : a ∣ q^i := by
      apply (Nat.dvd_add_left h).mp
      rw [d.he]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have := Nat.dvd_gcd h hi
    rw [hg] at this
    have := Nat.le_of_dvd (by decide : 0 < 1) this
    omega
  · intro h
    have hi : L ∣ q^i := by
      apply (Nat.dvd_add_left (dvd_refl L)).mp
      rw [d.he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
    have := Nat.dvd_gcd (dvd_refl L) hi
    rw [hg] at this
    have := Nat.le_of_dvd (by decide : 0 < 1) this
    omega

lemma base (d : Roots a b q α β i T L) :
    ((q:ℤ)^β ∣ (a:ℤ)*T-b*L) ∧
    ((q:ℤ)^β ∣ ((a:ℤ)*T)^2+a*T*L+L^2) := by
  have hb : (q:ℤ)^β ∣ (b:ℤ)^2+b+1 := by
    have h := d.hB
    unfold row at h
    exact_mod_cast h
  have ht : (q:ℤ)^β ∣ (b:ℤ)^2*((a:ℤ)*T)-L := by
    have he : (q:ℤ)^i+L=(b:ℤ)^2*((a:ℤ)*T) := by exact_mod_cast d.he
    rw [← he,add_sub_cancel_right]
    exact pow_dvd_pow _ (by have := d.hi;omega)
  have hr : (q:ℤ)^β ∣ (a:ℤ)*T-b*L := by
    convert dvd_sub (dvd_mul_of_dvd_left ht (b:ℤ))
      (dvd_mul_of_dvd_left hb (((b:ℤ)-1)*a*T)) using 1
    ring
  refine ⟨hr,?_⟩
  convert dvd_add (dvd_mul_of_dvd_left hr ((a:ℤ)*T+(b+1)*L))
    (dvd_mul_of_dvd_left hb ((L:ℤ)^2)) using 1
  ring

lemma v12 (d : Roots a b q α β i T L) : b^4*q^β ≤ (q^i)^2*2^4 := by
  have hp : q^β ∣ (a*T)^2+a*T*L+L^2 := by exact_mod_cast d.base.2
  have hl : 0 < L := lt_of_lt_of_le (by decide) d.hl
  have h := Nat.le_of_dvd (show 0 < (a*T)^2+a*T*L+L^2 by positivity) hp
  have h1 : q^β ≤ 3*(a*T)^2 := by
    linarith only [h,Nat.mul_le_mul_left (a*T) d.hn,Nat.pow_le_pow_left d.hn 2]
  linarith only [Nat.mul_le_mul_left (b^4) h1,Nat.pow_le_pow_left d.size 2,
    Nat.zero_le ((q^i)^2)]

lemma lift (d : Roots a b q α β i T L) :
    Lift a T L ((q:ℤ)^(min α β)) ((q:ℤ)^(min (α*2) β)) ((q:ℤ)^(min (α*3) β)) := by
  have hA : q^(min α β) ∣ row a := (pow_dvd_pow q (min_le_left _ _)).trans d.hA
  unfold row at hA
  refine ⟨by exact_mod_cast d.ha,by exact_mod_cast d.ht,
    by exact_mod_cast (show 0 < L from lt_of_lt_of_le (by decide) d.hl),
    by exact_mod_cast hA,pow_dvd_pow _ (by omega),?_,?_,
    (pow_dvd_pow _ (min_le_right _ _)).trans d.base.2,pow_dvd_pow _ (by omega),?_,?_⟩
  · rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  · rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  · intro z h
    simpa only [Nat.cast_pow] using cancel (d.hc.symm.pow_left (min (α*2) β)) z
      (by simpa only [Nat.cast_pow] using h)
  · intro z h
    simpa only [Nat.cast_pow] using cancel (d.hc.symm.pow_left (min (α*3) β)) z
      (by simpa only [Nat.cast_pow] using h)

lemma pair (d : Roots a b q α β i T L) :
    q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1 :=
  pair_cross_roots d.pq d.hq d.hab ((pow_dvd_pow q (min_le_left _ _)).trans d.hA)
    ((pow_dvd_pow q (min_le_right _ _)).trans d.hB)

private lemma oddcast {r : ℕ} (h : Odd r) : ((r:ℤ) : ZMod 2)=1 := by
  obtain ⟨m,hm⟩ := h
  rw [hm]
  push_cast
  rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]

private lemma evencast {r : ℕ} (h : Even r) : ((r:ℤ) : ZMod 2)=0 := by
  obtain ⟨m,hm⟩ := h
  rw [hm,← two_mul]
  push_cast
  rw [show (2:ZMod 2)=0 by decide,zero_mul]

private lemma simple {a L T J : ℕ} (ha : 0 < a) (ht : ¬ L ∣ T)
    (h : (J:ℤ) ∣ (T:ℤ)-L ∨ (J:ℤ) ∣ (a:ℤ)*L-T) :
    J ≤ T ∨ J ≤ a*L := by
  have hn : T ≠ L := by intro he;apply ht;exact dvd_of_eq he.symm
  have hn' : T ≠ a*L := by intro he;apply ht;rw [he];exact dvd_mul_left _ _
  have hal := Nat.le_mul_of_pos_left L ha
  have hal' : (L:ℤ) ≤ (a:ℤ)*L := by exact_mod_cast hal
  rcases h with h|h
  · have h1 := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr
      (show (T:ℤ) ≠ L by exact_mod_cast hn))) ((dvd_abs _ _).mpr h)
    rcases le_total (T:ℤ) L with h2|h2
    · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at h1
      right;exact_mod_cast (show (J:ℤ) ≤ (a:ℤ)*L by omega)
    · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h1
      left;omega
  · have h1 := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr
      (show (a:ℤ)*L ≠ T by exact_mod_cast hn'.symm))) ((dvd_abs _ _).mpr h)
    rcases le_total ((a:ℤ)*L) T with h2|h2
    · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at h1
      have hp : 0 ≤ (a:ℤ)*L := by positivity
      left;omega
    · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h1
      right;exact_mod_cast (show (J:ℤ) ≤ (a:ℤ)*L by omega)

set_option maxHeartbeats 1600000 in
lemma joint (d : Roots a b q α β i T L) :
    Norms a b (q^α) (q^β) (q^i) L ∧
    Gains a T L ((q:ℤ)^(min α β)) ((q:ℤ)^(min (α*2) β)) ((q:ℤ)^(min (α*3) β)) ∧
    (q^(min α β) ≤ T ∨ q^(min α β) ≤ a*L) := by
  have hA : (q:ℤ)^α ∣ (a:ℤ)^2+a+1 := by
    have h := d.hA
    unfold row at h
    exact_mod_cast h
  have hB : (q:ℤ)^β ∣ (b:ℤ)^2+b+1 := by
    have h := d.hB
    unfold row at h
    exact_mod_cast h
  have ha0 : 0 < a := lt_of_lt_of_le (by decide) d.ha
  have hl0 : 0 < L := lt_of_lt_of_le (by decide) d.hl
  have hd := d.lift
  have hx := (pow_dvd_pow (q:ℤ) (min_le_right α β)).trans d.base.1
  have hc : ∀ z : ℤ, (q:ℤ)^(min (α*2) β) ∣ z*a → (q:ℤ)^(min (α*2) β) ∣ z := by
    intro z h
    convert dvd_sub (dvd_mul_of_dvd_left (hd.hy.trans (mul_dvd_mul hd.hA hd.hA)) z)
      (dvd_mul_of_dvd_left h ((a:ℤ)^3+2*(a:ℤ)^2+3*a+2)) using 1
    ring
  have hc' : ∀ z : ℤ, (q:ℤ)^(min α β) ∣ z*a → (q:ℤ)^(min α β) ∣ z := by
    intro z h
    convert dvd_sub (dvd_mul_of_dvd_left hd.hA z) (dvd_mul_of_dvd_left h ((a:ℤ)+1)) using 1
    ring
  rcases d.pair with hr|hr
  · have hr' : (q:ℤ)^(min α β) ∣ (b:ℤ)-a := by
      rw [← Nat.cast_sub d.hab.le]
      exact_mod_cast hr
    have hs : (q:ℤ)^(min α β) ∣ (T:ℤ)-L := by
      apply hc'
      convert dvd_add hx (dvd_mul_of_dvd_left hr' (L:ℤ)) using 1
      ring
    have h : Anchor q α β a L ((a:ℤ)*T) b :=
      ⟨hA,hB,d.base.1,by rw [← neg_sub];exact dvd_neg.mpr hr'⟩
    have htl : T ≠ L := by intro hx;apply d.nd.2;exact dvd_of_eq hx.symm
    have hs' : ((q^(min α β):ℕ):ℤ) ∣ (T:ℤ)-L := by simpa only [Nat.cast_pow] using hs
    exact ⟨h.estimates d.ha hl0 (by
      rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ (a:ℤ)*T)]
      push_cast
      linarith only [show (0:ℤ) ≤ (a:ℤ)*T by positivity]) d.nd.1 d.size,
      hd.same hs (by exact_mod_cast htl) (by exact_mod_cast d.hne)
        (oddcast d.oa) (oddcast d.ol) (evencast d.et),
      simple ha0 d.nd.2 (.inl hs')⟩
  · have hr' : (q:ℤ)^(min α β) ∣ (a:ℤ)+b+1 := by exact_mod_cast hr
    have hs : (q:ℤ)^(min α β) ∣ (a:ℤ)*L-T := by
      apply hc'
      convert dvd_sub (dvd_mul_of_dvd_left (dvd_sub hd.hA hr') (L:ℤ)) hx using 1
      ring
    have h : Anchor q α β a L (-((a:ℤ)*T)-L) (-(b:ℤ)-1) := by
      refine ⟨hA,?_,?_,?_⟩
      · convert hB using 1;ring
      · convert dvd_neg.mpr d.base.1 using 1;ring
      · convert hr' using 1;ring
    have hs' : ((q^(min α β):ℕ):ℤ) ∣ (a:ℤ)*L-T := by simpa only [Nat.cast_pow] using hs
    exact ⟨h.estimates d.ha hl0 (by
      have hp : (0:ℤ) ≤ (a:ℤ)*T := by positivity
      have hl : (L:ℤ) ≤ (a:ℤ)*T := by exact_mod_cast d.hn
      push_cast
      rw [abs_of_nonpos (by omega : -((a:ℤ)*T)-L ≤ 0)]
      omega) d.nd.1 d.size,
      hd.opposite hs hc,simple ha0 d.nd.2 (.inr hs')⟩

lemma second (d : Roots a b q α β i T L) :
    (q^(min α β))^2 ≤ 8*T ∨ (q^(min α β))^2 ≤ a^3*L*2^4 ∨
    (q^(min α β))^2 ≤ a*b*L*2^4 := by
  have he : (q:ℤ)^i+L=(b:ℤ)^2*((a:ℤ)*T) := by exact_mod_cast d.he
  have hd : ((q^(min α β):ℕ):ℤ)^2 ∣ (a:ℤ)*b^2*T-L := by
    rw [show (a:ℤ)*b^2*T-L=(q:ℤ)^i by linarith only [he],Nat.cast_pow,← pow_mul]
    exact pow_dvd_pow _ (by have := d.hi;omega)
  exact second_estimate d.ha d.hab ((pow_dvd_pow q (min_le_left _ _)).trans d.hA)
    d.pair hd d.nd.2

end Roots

end AtCC

namespace AtCC
namespace Roots

variable {a b q α β i T L : ℕ}

lemma v8 (d : Roots a b q α β i T L) :
    (q^β)^7 ≤ b^2*(q^i)^2*L^5*2^25 := by
  have hi := d.hi
  have h : q^i=q^(i-β)*q^β := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have ha := d.ha
  have hab := d.hab
  have he : b*L ≤ q^(i-β)*q^β := by
    rw [← h]
    linarith only [d.size,Nat.mul_le_mul_left (b^2) d.hn,
      Nat.mul_le_mul_right (b*L) (show 2 ≤ b by omega)]
  have hd : b^2 ∣ q^(i-β)*q^β+L := by rw [← h,d.he];exact dvd_mul_right _ _
  have hv := power_estimate (by omega) d.pq (lt_of_lt_of_le (by decide) d.hl) he d.hB hd
    ⟨β,rfl⟩ ⟨i-β,rfl⟩
  rw [h]
  linarith only [Nat.mul_le_mul_right ((q^β)^2) hv,
    Nat.zero_le (b^2*(q^(i-β))^2*L^5*(q^β)^2)]

lemma interp (d : Roots a b q α β i T L) (hb : 13 ≤ b) (hb3 : ¬ 3 ∣ b)
    (ht3 : 3 ∣ T) (hl3 : ¬ 3 ∣ L) :
    Interp b (a*T) (q^i) (q^β) L :=
  ⟨hb,hb3,dvd_mul_of_dvd_right ht3 a,hl3,d.hB,d.he,pow_pos d.pq.pos _,d.hn⟩

lemma either_power (q α β j : ℕ) : q^(min (α*j) β)=(q^α)^j ∨ q^(min (α*j) β)=q^β := by
  rcases le_total (α*j) β with h|h
  · left;rw [min_eq_left h,pow_mul]
  · right;rw [min_eq_right h]

set_option maxHeartbeats 2000000 in
private lemma convert_gains (d : Roots a b q α β i T L)
    (h : Gains a T L ((q:ℤ)^(min α β)) ((q:ℤ)^(min (α*2) β)) ((q:ℤ)^(min (α*3) β))) :
    (b^2*(q^α)^2 ≤ q^i*2^5 ∨ (q^α)^2 ≤ a*L*2^5 ∨ b^2*q^β ≤ q^i*2^5 ∨
      q^β ≤ a*L*2^5 ∨ a*b^2*q^α ≤ q^i*2 ∨ q^α ≤ L) ∧
    (b^2*(q^α)^3 ≤ a*q^i*2^6 ∨ (q^α)^3 ≤ a^4*L*2^6 ∨ b^2*q^β ≤ a*q^i*2^6 ∨
      q^β ≤ a^4*L*2^6) ∧
    (b^2*(q^α)^2 ≤ q^i*2^5 ∨ (q^α)^2 ≤ a^2*L*2^5 ∨ b^2*q^β ≤ q^i*2^5 ∨
      q^β ≤ a^2*L*2^5) ∧
    (b^2*(q^α)^2 ≤ a*q^i*2^5 ∨ (q^α)^2 ≤ a*L*2^5 ∨ b^2*q^β ≤ a*q^i*2^5 ∨
      q^β ≤ a*L*2^5) := by
  let Y := q^(min (α*2) β)
  let W := q^(min (α*3) β)
  have hv :
      (Y ≤ 16*a*T ∨ Y ≤ 16*a*L ∨ q^(min α β) ≤ T ∨ q^(min α β) ≤ L) ∧
      (W ≤ 32*a^2*T ∨ W ≤ 32*a^4*L) ∧
      (Y ≤ 16*a*T ∨ Y ≤ 16*a^2*L) ∧
      (Y ≤ 16*a^2*T ∨ Y ≤ 16*a*L) := by
    unfold Y W
    unfold Gains at h
    exact_mod_cast h
  obtain ⟨g4,g5,g8,g9⟩ := hv
  have hY : Y=(q^α)^2 ∨ Y=q^β := either_power q α β 2
  have hW : W=(q^α)^3 ∨ W=q^β := either_power q α β 3
  have h1 (h : Y ≤ 16*a*T) : b^2*Y ≤ q^i*2^5 := by
    linarith only [Nat.mul_le_mul_left (b^2) h,d.size]
  have h2 (h : Y ≤ 16*a*L) : Y ≤ a*L*2^5 := by
    linarith only [h,Nat.zero_le (a*L)]
  refine ⟨?_,?_,?_,?_⟩
  · rcases g4 with h|h|h|h
    · have := h1 h
      rcases hY with hy|hy
      · rw [hy] at this
        exact .inl this
      rw [hy] at this
      exact .inr (.inr (.inl this))
    · have := h2 h
      rcases hY with hy|hy
      · rw [hy] at this
        exact .inr (.inl this)
      rw [hy] at this
      exact .inr (.inr (.inr (.inl this)))
    · have hh : a*b^2*q^(min α β) ≤ q^i*2 := by
        linarith only [d.size,Nat.mul_le_mul_left (a*b^2) h]
      rcases le_total α β with he|he
      · rw [min_eq_left he] at hh
        exact .inr (.inr (.inr (.inr (.inl hh))))
      · rw [min_eq_right he] at hh
        have ha := d.ha
        exact .inr (.inr (.inl (by linarith only [hh,Nat.mul_le_mul_right (b^2*q^β) ha,Nat.zero_le (q^i)])))
    · rcases le_total α β with he|he
      · rw [min_eq_left he] at h
        exact .inr (.inr (.inr (.inr (.inr h))))
      · rw [min_eq_right he] at h
        exact .inr (.inr (.inr (.inl (by linarith only [h,Nat.mul_le_mul_right L d.ha,Nat.zero_le L]))))
  · have hh : b^2*W ≤ a*q^i*2^6 ∨ W ≤ a^4*L*2^6 := by
      rcases g5 with h|h
      · left;linarith only [Nat.mul_le_mul_left (b^2) h,Nat.mul_le_mul_left a d.size]
      · right;linarith only [h,Nat.zero_le (a^4*L)]
    rcases hW with hw|hw
    · rw [hw] at hh
      exact hh.elim Or.inl (fun h => .inr (.inl h))
    rw [hw] at hh
    exact .inr (.inr hh)
  · have hh : b^2*Y ≤ q^i*2^5 ∨ Y ≤ a^2*L*2^5 :=
      g8.imp h1 (fun h => by linarith only [h,Nat.zero_le (a^2*L)])
    rcases hY with hy|hy
    · rw [hy] at hh
      exact hh.elim Or.inl (fun h => .inr (.inl h))
    rw [hy] at hh
    exact .inr (.inr hh)
  · have hh : b^2*Y ≤ a*q^i*2^5 ∨ Y ≤ a*L*2^5 :=
      g9.imp (fun h => by linarith only [Nat.mul_le_mul_left (b^2) h,
        Nat.mul_le_mul_left a d.size]) h2
    rcases hY with hy|hy
    · rw [hy] at hh
      exact hh.elim Or.inl (fun h => .inr (.inl h))
    rw [hy] at hh
    exact .inr (.inr hh)

set_option maxHeartbeats 1800000 in
lemma core (d : Roots a b q α β i T L)
    (h3 : q^α*q^β*2^2 ≤ q^i) (h7 : a^9*2^33 ≤ (q^α)^7)
    (c7 : a*b^2*L ≤ q^i*2 ∨ a^2*b^2 ≤ q^i*L*2^3 ∨
      a^2*b^4*q^α ≤ (q^i)^2*2^3) :
    Core a b (q^α) (q^β) (q^i) L := by
  have ha := d.ha
  have hab := d.hab
  have hl := d.hl
  have hq := d.pq.pos
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hl0 : 0 < L := by omega
  obtain ⟨⟨c6,c11,c12,c13,c14⟩,hg,hj⟩ := d.joint
  obtain ⟨c4,c5,c8,c9⟩ := d.convert_gains hg
  refine ⟨?_,hab.le,?_,?_,h3,?_,?_,h7,d.v8,d.hl,d.v12,?_,cross d.pq d.hq ha d.hA d.hB,
    ?_,?_,c4,c5,c6,c7,c8,c9,c11,c12,c13,c14⟩
  · intro t
    simp only [PairBudget.val]
    positivity
  · rw [mul_comm]
    exact (Nat.le_of_dvd (by unfold row;omega) d.hA).trans (row_bound (by omega)).le
  · rw [mul_comm]
    exact (Nat.le_of_dvd (by unfold row;omega) d.hB).trans (row_bound (by omega)).le
  · linarith only [d.size,Nat.le_mul_of_pos_right (a*b^2) d.ht]
  · linarith only [d.size,Nat.mul_le_mul_left (b^2) d.hn]
  · have hh := common_row_sum hab d.pq d.hq
      ((pow_dvd_pow q (min_le_left α β)).trans d.hA)
      ((pow_dvd_pow q (min_le_right α β)).trans d.hB)
    rcases le_total α β with h|h
    · rw [min_eq_left h] at hh
      left;omega
    · rw [min_eq_right h] at hh
      right;omega
  · have hs : a*b^2*(q^(min α β))^2 ≤ q^i*2^4 ∨
        (q^(min α β))^2 ≤ a^3*L*2^4 ∨ (q^(min α β))^2 ≤ a*b*L*2^4 :=
      d.second.imp (fun h => by linarith only [d.size,Nat.mul_le_mul_left (a*b^2) h]) id
    rcases le_total α β with h|h
    · rw [min_eq_left h] at hs
      exact hs.imp id (fun hh => hh.imp id (fun h' => .inl h'))
    · rw [min_eq_right h] at hs
      exact .inr (.inr (.inr hs))
  · have hs : a*b^2*q^(min α β) ≤ q^i*2 ∨ q^(min α β) ≤ a*L*2 :=
      hj.imp (fun h => by linarith only [d.size,Nat.mul_le_mul_left (a*b^2) h])
        (fun h => by omega)
    rcases le_total α β with h|h
    · rw [min_eq_left h] at hs
      exact hs.imp id (fun h => .inl h)
    · rw [min_eq_right h] at hs
      exact .inr (.inr hs)

end Roots

set_option maxHeartbeats 1500000 in
lemma cost {a b q α β γ i D G L : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hq3 : q % 3 = 1) (hqa : q < a)
    (ha : 11 ≤ a) (hb : 13 ≤ b) (hab : a < b) (ha3 : ¬ 3 ∣ a) (hb3 : ¬ 3 ∣ b)
    (oa : Odd a) (hA : q^α ∣ row a) (hB : q^β ∣ row b)
    (hd : 6 ≤ D) (hd3 : 3 ∣ D) (hg : Even G)
    (hl : 4 ≤ L) (hl3 : ¬ 3 ∣ L) (ol : Odd L) (hlq : ¬ q ∣ L)
    (hv : D=1+q^γ*L ∨ a*D=1+q^γ*L)
    (hi : q^i+L=b^2*(a*(D*G)))
    (h3 : q^α*q^β*2^2 ≤ q^i) (h7 : a^9*2^33 ≤ (q^α)^7) :
    (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
  have hp := pq.pos
  have ha0 : 0 < a := by omega
  have hg0 : 0 < G := by
    by_contra! h
    rw [show G=0 by omega,mul_zero,mul_zero,mul_zero] at hi
    omega
  have ht : 0 < D*G := Nat.mul_pos (by omega) hg0
  have hn : L ≤ a*(D*G) := by
    have hh : L ≤ q^γ*L := Nat.le_mul_of_pos_left _ (pow_pos hp _)
    have hD := Nat.le_mul_of_pos_right D hg0
    rcases hv with hv|hv
    · exact (show L ≤ D*G by omega).trans (Nat.le_mul_of_pos_left _ ha0)
    · linarith only [hh,hv,Nat.mul_le_mul_left a hD]
  have hix : α+β ≤ i := by
    apply (Nat.pow_le_pow_iff_right pq.one_lt).mp
    rw [pow_add]
    linarith only [h3,Nat.zero_le (q^α*q^β)]
  have hX : 1 < q^α := by
    by_contra! hh
    have h := Nat.pow_le_pow_left hh 7
    have h1 : 0 < a^9 := by positivity
    rw [one_pow] at h
    omega
  have hco := (pq.coprime_iff_not_dvd.mpr hlq).symm
  have hne := nonzero hq hq3 hqa ha3 hA hX hd3 hg hl ol hl3 (hco.pow_right i) hv hi
  have d : Roots a b q α β i (D*G) L :=
    ⟨pq,ha,hab,hl,ht,oa,ol,hg.mul_left _,hq,hA,hB,hco,hi,hix,hn,hne⟩
  have c7 := seventh hp ha hA hd hg0 hl hv d.size
  have hda : a ∣ q^i+L := by rw [hi];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact PairBudget.at_cc_dispatch (d.core h3 h7 c7)
    (Nat.pow_le_pow_right hp (by omega)) (stages pq.one_lt ha hA (by omega) hda)
    ((d.interp hb hb3 (dvd_mul_of_dvd_left hd3 _) hl3).casesB hp (by omega))

end AtCC

lemma Data.at_high (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : a ∣ sig s) (hbC : b^2 ∣ (c+1)/2) :
    q^12*a^9 < (q^(row a).factorization q)^7 := by
  have hq := d.large_q bad
  have hdiv : b^2 ∣ sig (q^e)*((c+1)/2) := dvd_mul_of_dvd_right hbC _
  have hcop : Nat.Coprime (b^2) (q*c) :=
    (((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne').mul_right
      ((Nat.coprime_primes d.pb d.pc).mpr d.bc.ne)).pow_left 2
  let R := q^(row a).factorization q
  let Y := q * tailQ q s * R
  have hy : q^(loadQ a b q s + 1) = Y*q^(row b).factorization q := d.load_mul
  have hcst := d.return_cost hc d.b7 d.bc.le hcop hdiv
    (Nat.ordProj_dvd (row b) q) ⟨_,rfl⟩
    ⟨1+(sig s).factorization q+(row a).factorization q, by
      unfold Y tailQ R;rw [pow_add,pow_add,pow_one]⟩ hy
  have hbt := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right
    ((sig s).factorization q)
  have htq : a*tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
    (hbt.mul_dvd_of_dvd_of_dvd ht (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hyb : a*Y ≤ 2*q*s*R := by unfold Y;linarith only [Nat.mul_le_mul_right (q*R) htq]
  have hk : 33000000 < q^9 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hq _)
  change q^12*a^9 < R^7
  have hp : 0 < 2^7*b^2*q^16*s^7 := by
    have := d.pb.pos
    have := d.pq.pos
    have := d.ps
    positivity
  have hpR : 0 < R := pow_pos d.pq.pos _
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold Bound at bad
  linarith only [Nat.mul_le_mul_left (a^7) (le_of_not_gt bad), Nat.mul_le_mul_left (a^7) hcst,
    Nat.mul_le_mul_left (33000000*b^2) (Nat.pow_le_pow_left hyb 7),
    Nat.mul_lt_mul_of_pos_right hk (show 0 < 2^7*b^2*q^7*s^7*R^7 by
      have := d.pb.pos;have := d.pq.pos;have := d.ps;positivity)]


set_option maxHeartbeats 2400000 in
theorem Data.at_choice (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : a ∣ sig s) :
    (¬ a ∣ row b ∧ ∃ α β γ i D G L : ℕ, q^α ∣ row a ∧ q^β ∣ row b ∧ 6 ≤ D ∧ 3 ∣ D ∧
      Even G ∧ 4 ≤ L ∧ ¬ 3 ∣ L ∧ Odd L ∧ ¬ q ∣ L ∧
      (D=1+q^γ*L ∨ a*D=1+q^γ*L) ∧ q^i+L=b^2*(a*(D*G)) ∧
      q^α*q^β*2^2 ≤ q^i ∧ a^9*2^33 ≤ (q^α)^7 ∧
      ¬ (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5) ∨
    (a ∣ row b ∧ ∃ α β i T L : ℕ, Interpolation.Setup a b q α β i T L 0 2 ∧
      4 ≤ L ∧ L ≤ T ∧ q^α*q^β*2^2 ≤ q^i ∧ a^9*2^33 ≤ (q^α)^7 ∧
      ¬ (q^α)^7*(q^β)^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5) := by
  have hq := d.large_q bad
  have hab := d.ab
  obtain ⟨v,hS⟩ := hc
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let V := (q-1)*v
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V;ring
  have hc : c ∣ sig (q^e) := ⟨v,hS⟩
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let H := q^γ
  let E := (c+1)/H
  let X := q^α
  let R := q^β
  let Y := q * tailQ q s * X * R
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hp : 0 < H := pow_pos d.pq.pos _
  have hxa : q^α ∣ row a := Nat.ordProj_dvd _ _
  have hrb : q^β ∣ row b := Nat.ordProj_dvd _ _
  have hY : q^(e+1) = H*Y := d.high_exact
  have hγ : 4*γ ≤ e := geometric_valuation d.pq d.oq d.even d.oc hc
  obtain ⟨he,hh,_,_⟩ := d.geo_inputs hv hz (show γ ≤ e by omega)
  change 2 ≤ E at he
  change q^γ ∣ V-1 at hh
  have hy : Y ≤ V*E ∧ V*E ≤ 2*Y := by
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc, mul_comm H V, mul_assoc, ← hE, mul_comm]
    have h2 : H*Y = 1+c*V := hY.symm.trans hz
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hp
      rw [h1,h2];linarith only [hv]
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [h1,h2,Nat.le_mul_of_pos_left V d.pc.pos]
  have hbt := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right
    ((sig s).factorization q)
  have htq : a*tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
    (hbt.mul_dvd_of_dvd_of_dvd ht (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hst : a*V*E ≤ 4*q*s*X*R := by
    have hu := Nat.mul_le_mul_left a hy.2
    unfold Y at hu
    linarith only [hu,Nat.mul_le_mul_right (2*q*X*R) htq]
  have hh' : H ∣ V-1 := hh
  obtain ⟨L,hL⟩ := hh'
  have hL0 : 0 < L := by by_contra! h;rw [show L=0 by omega,mul_zero] at hL;omega
  have hve : Y+L = V*E := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc,mul_comm H V,mul_assoc,← hE,mul_comm]
    have h2 := hY.symm.trans hz
    rw [h1,mul_add,h2]
    linarith only [show V = 1+H*L by omega]
  have hqb := (Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne'
  let i := 1+(sig s).factorization q+α+β
  have hi : Y=q^i := by unfold Y i X R tailQ;rw [pow_add,pow_add,pow_add,pow_one]
  rw [hi] at hve
  have close : H^5*X^7*R^7 ≤ 2^40*a^9*b^2*E^2*V^7 → False := by
    intro hcost
    have hu := split_absorb (a:=b) hq d.pa.pos hp (show 0 < V by omega) (by omega) hE hst
      (by linarith only [hcost])
    apply bad
    unfold Bound at hu ⊢
    linarith only [hu]
  have hbC := (d.tail_at_return bad hc ht).2.2
  have h7 : a^9*2^33 ≤ X^7 := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ ((show 2^33 ≤ 7^12 by decide).trans
      (Nat.pow_le_pow_left hq 12))).trans (d.at_high bad hc ht hbC).le
  have h3 : 3 ∣ V := dvd_mul_of_dvd_left (d.q_mod_three bad) _
  have hlV : V=1+H*L := by omega
  have ho : Odd L := by
    have hh : Odd (H*L) := by
      rw [← hL]
      have ev : Even V := by
        obtain ⟨u,hu⟩ := d.oq
        exact (show Even (q-1) from ⟨u,by omega⟩).mul_right _
      obtain ⟨r,hr⟩ := ev
      exact ⟨r-1,by omega⟩
    exact hh.of_dvd_nat (dvd_mul_left _ _)
  have hq3 := d.q_mod_three bad
  have h4 : H % 3 = 1 := by
    have hq' : q ≡ 1 [MOD 3] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hq3).symm
    simpa only [H,Nat.ModEq,one_pow,show 1 % 3=1 by decide] using hq'.pow γ
  have hl3 : ¬ 3 ∣ L := by
    intro h
    exact (by decide : ¬ 3 ∣ 1)
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right h H)).mp (hlV ▸ h3))
  have hl4 : 4 ≤ L := by
    by_contra! h
    obtain ⟨u,hu⟩ := ho
    have : L=1 := by omega
    rw [this,mul_one] at hlV
    omega
  have hlq : ¬ q ∣ L := by
    intro h
    have hn : ¬ q ∣ E := d.pq.coprime_iff_not_dvd.mp
      (coprime_div_pow_factorization d.pq (by omega : c+1 ≠ 0)).symm
    have h' : q ∣ V*E := by
      rw [← hve]
      exact dvd_add (dvd_pow_self _ (by unfold i;omega)) h
    have h'' := (d.pq.dvd_mul.mp h').resolve_right hn
    rw [hlV] at h''
    exact d.pq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right h _)).mp h'')
  have hlim : ¬ X^7*R^7 ≤ 2^40*a^9*b^2*(q^i)^2*L^5 := by
    intro h
    apply close
    rw [← hi] at h
    calc
      _ = H^5*(X^7*R^7) := by ring
      _ ≤ H^5*(2^40*a^9*b^2*Y^2*L^5) := Nat.mul_le_mul_left _ h
      _ = 2^40*a^9*b^2*Y^2*(H*L)^5 := by ring
      _ ≤ 2^40*a^9*b^2*(V*E)^2*V^5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy.1 2))
          (Nat.pow_le_pow_left (by omega : H*L ≤ V) 5)
      _ = _ := by ring
  have hxr' : X*R*2^2 ≤ q^i := by
    rw [← hi]
    have hq' : 4 ≤ q * tailQ q s :=
      le_trans (by omega : 4 ≤ q) (Nat.le_mul_of_pos_right _ (pow_pos d.pq.pos _))
    unfold Y
    linarith only [Nat.mul_le_mul_right (X*R) hq']
  have he2 : 2*b^2 ∣ E := by
    have hh2 : Nat.Coprime 2 H :=
      (Nat.coprime_two_left.mpr d.oq).pow_right γ
    apply (hh2.mul_left ((hqb.pow_right γ).pow_left 2)).dvd_of_dvd_mul_left
    rw [← hE]
    have hc2 : 2 ∣ c+1 := by obtain ⟨u,hu⟩ := d.oc;exact ⟨u+1,by omega⟩
    exact (Nat.mul_dvd_mul_left 2 hbC).trans (dvd_of_eq (Nat.mul_div_cancel' hc2))
  obtain ⟨g,hg⟩ := he2
  by_cases haB : a ∣ row b
  · have ha := d.tail_eleven bad
    have ha3 : ¬ 3 ∣ a := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pa).mp h
      omega
    have hb3 : ¬ 3 ∣ b := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pb).mp h
      omega
    have hg0 : 0 < 2*g := by
      rw [hg] at he
      by_contra! h
      have : g=0 := by omega
      rw [this,mul_zero] at he
      omega
    have hlt : L ≤ V := by
      have := Nat.le_mul_of_pos_left L hp
      omega
    refine .inr ⟨haB,α,β,i,V*(2*g),L,?_,hl4,
      hlt.trans (Nat.le_mul_of_pos_right _ hg0),hxr',h7,hlim⟩
    refine ⟨d.pq,d.pa,d.qa,d.ab,hxa,hrb,?_,d.oa,d.ob,ho,
      (even_two_mul _).mul_left _,dvd_mul_of_dvd_left h3 _,ha3,hb3,hl3⟩
    rw [hve,hg];ring
  refine Or.inl ⟨haB,?_⟩
  have hSC : a ∣ sig (q^e)*((c+1)/2) := by
    by_contra h
    apply bad
    apply d.a2_from_tail hc
    apply ((d.pa.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left
    rw [mul_right_comm]
    exact d.a_input haB
  rcases d.pa.dvd_mul.mp hSC with h|h
  · rw [hS] at h
    obtain ⟨v',hv'⟩ := ((Nat.coprime_primes d.pa d.pc).mpr (hab.trans d.bc).ne).dvd_of_dvd_mul_left h
    have hv1 : 0 < v' := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hv';omega)
    let D := (q-1)*v'
    have hd : 6 ≤ D := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv1)
    have heq : V=a*D := by unfold V D;rw [hv'];ring
    refine ⟨α,β,γ,i,D,2*g,L,hxa,hrb,hd,dvd_mul_of_dvd_left hq3 _,even_two_mul _,
      hl4,hl3,ho,hlq,.inr (heq.symm.trans hlV),?_,hxr',h7,hlim⟩
    rw [hve,hg,heq];ring
  have hC : (c+1)/2 ∣ H*E := by
    rw [← hE]
    exact Nat.div_dvd_of_dvd (by obtain ⟨u,hu⟩ := d.oc;exact ⟨u+1,by omega⟩)
  have hqa := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right γ
  have haE : a ∣ E := hqa.dvd_of_dvd_mul_left (h.trans hC)
  have hab' := ((Nat.coprime_primes d.pa d.pb).mpr hab.ne).pow_right 2
  rw [hg] at haE
  obtain ⟨g',hg'⟩ := ((Nat.coprime_two_right.mpr d.oa).mul_right hab').dvd_of_dvd_mul_left haE
  have hd : 6 ≤ V := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  refine ⟨α,β,γ,i,V,2*g',L,hxa,hrb,hd,h3,even_two_mul _,hl4,hl3,ho,hlq,
    .inl hlV,?_,hxr',h7,hlim⟩
  rw [hve,hg,hg'];ring

theorem Data.tail_at_B (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : a ∣ sig s) : a ∣ row b := by
  by_contra h
  obtain ⟨α,β,γ,i,D,G,L,hA,hB,hd,hd3,hg,hl,hl3,ol,hlq,hv,hi,h3,h7,hnot⟩ :=
    ((d.at_choice bad hc ht).resolve_right (fun u => h u.1)).2
  have ha := d.tail_eleven bad
  have hb : 13 ≤ b := by have := odd_lt_add_two d.oa d.ob d.ab;omega
  have ha3 : ¬ 3 ∣ a := by
    intro h'
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pa).mp h'
    omega
  have hb3 : ¬ 3 ∣ b := by
    intro h'
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pb).mp h'
    omega
  have hq := d.large_q bad
  have hq3 : q % 3=1 := by have := d.q_mod_three bad;omega
  exact hnot (AtCC.cost d.pq hq hq3 d.qa ha hb d.ab ha3 hb3 d.oa hA hB hd hd3 hg hl hl3 ol
    hlq hv hi h3 h7)

end RedBOneOutsideHighValuationAux
