import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourB
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Interpolation
import Mathlib.Data.Nat.Choose.Sum

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Interpolation

lemma lift_root {q b n : ℕ} (h3 : 3 ∣ q-1) (hq : 7 ≤ q)
    (hn : 0 < n) (hb : q^n ∣ row b) (e : ℕ) :
    ∃ t : ℤ, (q:ℤ)^n ∣ t-b ∧ (q:ℤ)^e ∣ t^2+t+1 := by
  obtain ⟨w,hw⟩ := h3
  have hw' : (q:ℤ)=1-3*(-(w:ℤ)) := by omega
  suffices ∀ k : ℕ, ∃ t : ℤ, (q:ℤ)^n ∣ t-b ∧
      (q:ℤ)^(n+k) ∣ t^2+t+1 by
    obtain ⟨t,h,h'⟩ := this e
    exact ⟨t,h,(pow_dvd_pow _ (by omega : e ≤ n+e)).trans h'⟩
  intro k
  induction k with
  | zero =>
    refine ⟨b,by rw [sub_self];exact dvd_zero _,?_⟩
    unfold row at hb
    exact_mod_cast hb
  | succ k ih =>
    obtain ⟨t,h,h'⟩ := ih
    let z : ℤ := -w
    let r := t^2+t+1
    let f := z*(2*t+1)
    change (q:ℤ)^(n+k) ∣ r at h'
    have hq1 := (dvd_pow_self (q:ℤ) (show n+k ≠ 0 by omega)).trans h'
    refine ⟨t+r*f,?_,?_⟩
    · rw [add_sub_right_comm]
      exact dvd_add h (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : n ≤ n+k)).trans h') _)
    have he : (t+r*f)^2+(t+r*f)+1=r*(q+r*(4*z+f^2)) := by
      rw [hw']
      unfold f r z
      ring
    rw [he,Nat.add_succ,pow_succ]
    exact mul_dvd_mul h' (dvd_add (dvd_refl _) (dvd_mul_of_dvd_left hq1 _))

structure Point (q α β e : ℕ) (a b : ℤ) (s : ℕ) where
  t : ℤ
  x : ℤ
  y : ℤ
  ha : (q:ℤ)^e ∣ a-t*(1+x)
  hb : (q:ℤ)^e ∣ b-t^s*(1+y)
  hx : (q:ℤ)^α ∣ x
  hy : (q:ℤ)^β ∣ y
  ht : (q:ℤ)^e ∣ t^2+t+1

variable {a b q α β i T L m n : ℕ}

lemma scale {a t : ℤ} {q e s j : ℕ} (hs : s=1 ∨ s=2)
    (ht : (q:ℤ)^e ∣ t^2+t+1) (ha : (q:ℤ)^j ∣ a-t^s) :
    ∃ x : ℤ, (q:ℤ)^e ∣ a-t^s*(1+x) ∧ (q:ℤ)^j ∣ x := by
  refine ⟨(a-t^s)*t^(3-s),?_,dvd_mul_of_dvd_left ha _⟩
  have h : a-t^s*(1+(a-t^s)*t^(3-s))=(t^2+t+1)*((1-t)*(a-t^s)) := by
    rcases hs with rfl|rfl <;> norm_num <;> ring
  rw [h]
  exact dvd_mul_of_dvd_left ht _

lemma point_of {t : ℤ} {e s : ℕ} (hs : s=1 ∨ s=2)
    (ht : (q:ℤ)^e ∣ t^2+t+1)
    (ha : (q:ℤ)^α ∣ a-t) (hb : (q:ℤ)^β ∣ b-t^s) :
    Nonempty (Point q α β e a b s) := by
  obtain ⟨x,hx,hx'⟩ := scale (s:=1) (.inl rfl) ht (by simpa only [pow_one] using ha :
    (q:ℤ)^α ∣ (a:ℤ)-t^1)
  obtain ⟨y,hy,hy'⟩ := scale hs ht hb
  exact ⟨t,x,y,by simpa only [pow_one] using hx,hy,hx',hy',ht⟩

lemma Setup.point (d : Setup a b q α β i T L m n) (hq : 7 ≤ q) (h3 : 3 ∣ q-1)
    (hn : 0 < α ∨ 0 < β) {s : ℕ}
    (hr : (s=1 ∧ q^(min α β) ∣ b-a) ∨ (s=2 ∧ q^(min α β) ∣ a+b+1)) (e : ℕ) :
    Nonempty (Point q α β e a b s) := by
  rcases le_total β α with h|h
  · obtain ⟨t,ht,hu⟩ := lift_root h3 hq (show 0 < α by omega) d.hA (e+α)
    have hv := (pow_dvd_pow (q:ℤ) (show e ≤ e+α by omega)).trans hu
    have ha : (q:ℤ)^α ∣ a-t := by rw [← neg_sub];exact dvd_neg.mpr ht
    have hd := (pow_dvd_pow (q:ℤ) h).trans ht
    rw [min_eq_right h] at hr
    rcases hr with ⟨rfl,h'⟩|⟨rfl,h'⟩
    · refine point_of (.inl rfl) hv ha ?_
      have hb : (q:ℤ)^β ∣ (b:ℤ)-a := by rw [← Nat.cast_sub d.hab.le];exact_mod_cast h'
      rw [pow_one,show (b:ℤ)-t=(b-a)-(t-a) by ring]
      exact dvd_sub hb hd
    refine point_of (.inr rfl) hv ha ?_
    have hb : (q:ℤ)^β ∣ (a:ℤ)+b+1 := by exact_mod_cast h'
    rw [show (b:ℤ)-t^2=a+b+1+(t-a)-(t^2+t+1) by ring]
    exact dvd_sub (dvd_add hb hd) ((pow_dvd_pow _ (by omega : β ≤ e+α)).trans hu)
  obtain ⟨t,ht,hu⟩ := lift_root h3 hq (show 0 < β by omega) d.hB (e+β)
  have hv := (pow_dvd_pow (q:ℤ) (show e ≤ e+β by omega)).trans hu
  have hd := (pow_dvd_pow (q:ℤ) h).trans ht
  rw [min_eq_left h] at hr
  rcases hr with ⟨rfl,h'⟩|⟨rfl,h'⟩
  · have ha : (q:ℤ)^α ∣ (b:ℤ)-a := by rw [← Nat.cast_sub d.hab.le];exact_mod_cast h'
    refine point_of (.inl rfl) hv ?_ ?_
    · rw [show (a:ℤ)-t= -((t-b)+(b-a)) by ring]
      exact dvd_neg.mpr (dvd_add hd ha)
    rw [pow_one,← neg_sub]
    exact dvd_neg.mpr ht
  have ha : (q:ℤ)^α ∣ (a:ℤ)+b+1 := by exact_mod_cast h'
  have ht' : (q:ℤ)^(e+β) ∣ (-t-1)^2+(-t-1)+1 := by
    rw [show (-t-1)^2+(-t-1)+1=t^2+t+1 by ring];exact hu
  refine point_of (.inr rfl) ((pow_dvd_pow _ (by omega : e ≤ e+β)).trans ht') ?_ ?_
  · rw [show (a:ℤ)-(-t-1)=a+b+1+(t-b) by ring]
    exact dvd_add ha hd
  rw [show (b:ℤ)-(-t-1)^2= -((t-b)+(t^2+t+1)) by ring]
  exact dvd_neg.mpr (dvd_add ht ((pow_dvd_pow _ (by omega : β ≤ e+β)).trans hu))

end Interpolation

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Interpolation

open Finset

structure Term where
  p : ℕ
  r : ℕ
  j : ℕ
  c : ℤ

def Term.left (t : Term) (m k : ℕ) := t.p + m*(k-t.j)
def Term.right (t : Term) (n k : ℕ) := t.r + n*(k-t.j)

def Term.eval (t : Term) (a b T L : ℤ) (k : ℕ) : ℤ :=
  t.c*a^t.p*b^t.r*T^t.j*L^(k-t.j)

def value (f : List Term) (a b T L : ℤ) (k : ℕ) : ℤ :=
  (f.map (fun t => t.eval a b T L k)).sum

def Term.coeff (t : Term) (m n k u v h : ℕ) : ℤ :=
  t.c * ((t.left m k).choose u * (t.right n k).choose v * t.j.choose h : ℕ)

def Term.phase (t : Term) (m n k s : ℕ) : ℕ :=
  (t.left m k+s*t.right n k) % 3

def jet (f : List Term) (m n k s u v h j : ℕ) : ℤ :=
  ((f.filter fun t => t.phase m n k s == j).map fun t => t.coeff m n k u v h).sum

variable {A : Type*} [CommRing A]

private lemma pad (x y : A) {j k : ℕ} (hj : j ≤ k) :
    (x+y)^j * y^(k-j) = ∑ h ∈ range (k+1), x^h*y^(k-h)*(j.choose h:A) := by
  rw [add_pow,Finset.sum_mul]
  refine (Finset.sum_congr rfl (g:=fun h => x^h*y^(k-h)*(j.choose h:A)) ?_).trans
    (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj)) ?_)
  · intro h hh
    have hp : h ≤ j := Nat.le_of_lt_succ (mem_range.mp hh)
    rw [show k-h=j-h+(k-j) by omega,pow_add];ring
  intro h _ hh
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hh;omega : j < h)]
  simp

private lemma phase_pow (w : A) (hw : w^2+w+1=0) (j : ℕ) : w^j=w^(j % 3) := by
  have hw3 : w^3=1 := by linear_combination (w-1)*hw
  calc
    _ = w^(j % 3+3*(j/3)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,hw3,one_pow,mul_one]

set_option maxHeartbeats 1000000 in
private lemma expand (t : Term) {a b T L w x y I : A} {m n k s P R : ℕ}
    (ha : a=w*(1+x)) (hb : b=w^s*(1+y)) (hw : w^2+w+1=0)
    (he : I+L=a^m*b^n*T) (hp : t.left m k ≤ P) (hr : t.right n k ≤ R) (hj : t.j ≤ k) :
    (t.c:A)*a^t.p*b^t.r*T^t.j*L^(k-t.j)*(a^m*b^n)^k =
    ∑ h ∈ range (k+1), ∑ v ∈ range (R+1), ∑ u ∈ range (P+1),
      x^u*y^v*I^h*L^(k-h)*((t.coeff m n k u v h:A)*w^(t.phase m n k s)) := by
  have hx : (1+x)^(t.left m k) = ∑ u ∈ range (P+1), x^u*((t.left m k).choose u:A) := by
    simpa only [add_comm x,one_pow,mul_one] using pad x 1 hp
  have hy : (1+y)^(t.right n k) = ∑ v ∈ range (R+1), y^v*((t.right n k).choose v:A) := by
    simpa only [add_comm y,one_pow,mul_one] using pad y 1 hr
  calc
    _ = (t.c:A)*a^(t.left m k)*b^(t.right n k)*((I+L)^t.j*L^(k-t.j)) := by
      rw [he]
      unfold Term.left Term.right
      rw [pow_add,pow_add, pow_mul,pow_mul,mul_pow _ T]
      rw [show (a^m*b^n)^k=(a^m*b^n)^t.j*(a^m*b^n)^(k-t.j) by
        rw [← pow_add,Nat.add_sub_of_le hj]]
      simp only [mul_pow]
      ring
    _ = (t.c:A)*w^(t.phase m n k s)*(1+x)^(t.left m k)*(1+y)^(t.right n k)*
        ((I+L)^t.j*L^(k-t.j)) := by
      unfold Term.phase
      rw [ha,hb,← phase_pow _ hw,pow_add,pow_mul,mul_pow,mul_pow]
      ring
    _ = _ := by
      rw [hx,hy,pad I L hj]
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      unfold Term.coeff
      push_cast
      ring

lemma series (f : List Term) {a b T L : ℤ} {w x y I : A} {m n k s P R : ℕ}
    (ha : (a:A)=w*(1+x)) (hb : (b:A)=w^s*(1+y)) (hw : w^2+w+1=0)
    (he : I+L=(a:A)^m*b^n*T)
    (hd : ∀ t ∈ f, t.left m k ≤ P ∧ t.right n k ≤ R ∧ t.j ≤ k) :
    (value f a b T L k : A)*((a:A)^m*b^n)^k =
    ∑ h ∈ range (k+1), ∑ v ∈ range (R+1), ∑ u ∈ range (P+1),
      x^u*y^v*I^h*(L:A)^(k-h)*((jet f m n k s u v h 0:A)+
       w*(jet f m n k s u v h 1:A)+w^2*(jet f m n k s u v h 2:A)) := by
  induction f with
  | nil => simp [value,jet]
  | cons t f ih =>
    obtain ⟨hp,hr,hj⟩ := hd t List.mem_cons_self
    have hi := ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))
    rw [show value (t::f) a b T L k=t.eval a b T L k+value f a b T L k by simp [value],
      Int.cast_add,add_mul,hi]
    unfold Term.eval
    push_cast
    rw [expand t ha hb hw he hp hr hj]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl
      (fun v _ => Finset.sum_congr rfl (fun u _ => ?_)))
    have h0 : t.phase m n k s < 3 := Nat.mod_lt _ (by decide)
    rcases (show t.phase m n k s=0 ∨ t.phase m n k s=1 ∨ t.phase m n k s=2 by omega)
      with hm|hm|hm <;> simp [jet,hm] <;> ring

end Interpolation

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Interpolation

open Finset

structure Index where
  u : ℕ
  v : ℕ
  h : ℕ

def high (O : List Index) (u v h : ℕ) : Bool :=
  O.any fun t => decide (t.u ≤ u ∧ t.v ≤ v ∧ t.h ≤ h)

def checked (f : List Term) (m n k s P R : ℕ) (O : List Index) : Bool :=
  (f.all fun t => decide (t.left m k ≤ P ∧ t.right n k ≤ R ∧ t.j ≤ k)) &&
  ((List.range (k+1)).all fun h => (List.range (R+1)).all fun v =>
    (List.range (P+1)).all fun u => high O u v h ||
      decide (jet f m n k s u v h 0 = jet f m n k s u v h 2 ∧
        jet f m n k s u v h 1 = jet f m n k s u v h 2))

variable {a b q α β i T L m n e k s P R : ℕ} {f : List Term} {O : List Index}

private lemma vanish (d : Point q α β e a b s)
    {u v h : ℕ} (h1 : high O u v h = true)
    (h2 : ∀ t ∈ O, e ≤ α*t.u+β*t.v+i*t.h) :
    (d.x:ZMod (q^e))^u*(d.y:ZMod (q^e))^v*(↑(q^i : ℕ):ZMod (q^e))^h=0 := by
  obtain ⟨t,ht,hh⟩ := List.any_eq_true.mp h1
  obtain ⟨hu,hv,hh'⟩ := of_decide_eq_true hh
  have hv' : (q:ℤ)^e ∣ d.x^u*d.y^v*((q:ℤ)^i)^h := by
    apply (pow_dvd_pow (q:ℤ) (h2 t ht)).trans
    rw [pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact mul_dvd_mul (mul_dvd_mul ((pow_dvd_pow_of_dvd d.hx t.u).trans (pow_dvd_pow _ hu))
      ((pow_dvd_pow_of_dvd d.hy t.v).trans (pow_dvd_pow _ hv))) (pow_dvd_pow _ hh')
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q^e)).mpr
    (show ((q^e:ℕ):ℤ) ∣ d.x^u*d.y^v*((q:ℤ)^i)^h by rw [Nat.cast_pow];exact hv')
  push_cast at h0 ⊢
  exact h0

set_option maxHeartbeats 1800000 in
theorem weighted_jet {J : ℕ} (pa : a.Prime) (pb : b.Prime) (pq : q.Prime)
    (hqa : q < a) (hab : a < b)
    (hI : q^i*J+L=a^m*b^n*T)
    (point : Point q α β e a b s) (hc : checked f m n k s P R O = true)
    (he : ∀ t ∈ O, e ≤ α*t.u+β*t.v+i*t.h) :
    (q:ℤ)^e ∣ value f a b T L k := by
  simp only [checked,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    decide_eq_true_eq] at hc
  have eq {x y : ℤ} (h : (q:ℤ)^e ∣ x-y) : (x:ZMod (q^e))=(y:ZMod (q^e)) := by
    apply sub_eq_zero.mp
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
    exact h
  have ha := eq point.ha
  have hb := eq point.hb
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q^e)).mpr
    (show ((q^e : ℕ):ℤ) ∣ point.t^2+point.t+1 by rw [Nat.cast_pow];exact point.ht)
  have hi : (↑(q^i*J:ℕ):ZMod (q^e))+((L:ℤ):ZMod (q^e))=
      ((a:ℤ):ZMod (q^e))^m*((b:ℤ):ZMod (q^e))^n*((T:ℤ):ZMod (q^e)) := by
    simpa using congrArg (fun x : ℕ => (x:ZMod (q^e))) hI
  simp only [Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_one] at ha hb ht
  have h := series f ha hb ht hi hc.1
  have hz : (value f a b T L k:ZMod (q^e))*
      (((a:ℤ):ZMod (q^e))^m*((b:ℤ):ZMod (q^e))^n)^k=0 := by
    rw [h]
    refine Finset.sum_eq_zero (fun h hh => Finset.sum_eq_zero (fun v hv =>
      Finset.sum_eq_zero (fun u hu => ?_)))
    rcases hc.2 h (mem_range.mp hh) v (mem_range.mp hv) u (mem_range.mp hu) with h'|⟨h0,h1⟩
    · rw [Nat.cast_mul,mul_pow,← mul_assoc _ _ ((J:ZMod (q^e))^h),
          vanish point h' he,zero_mul,zero_mul,zero_mul]
    rw [h0,h1]
    linear_combination (point.x:ZMod (q^e))^u*(point.y:ZMod (q^e))^v*
      (↑(q^i*J:ℕ):ZMod (q^e))^h*((L:ℤ):ZMod (q^e))^(k-h)*
      (jet f m n k s u v h 2:ZMod (q^e))*ht
  have ha' := (Nat.coprime_primes pa pq).mpr hqa.ne'
  have hbq := (Nat.coprime_primes pb pq).mpr (hqa.trans hab).ne'
  have hu : IsUnit ((((a:ℤ):ZMod (q^e))^m*((b:ℤ):ZMod (q^e))^n)^k) := by
    rw [Int.cast_natCast,Int.cast_natCast]
    exact ((((ZMod.isUnit_iff_coprime _ _).mpr (ha'.pow_right e)).pow m).mul
      (((ZMod.isUnit_iff_coprime _ _).mpr (hbq.pow_right e)).pow n)).pow k
  have hh : (value f a b T L k:ZMod (q^e))=0 := hu.mul_right_cancel (by rw [hz,zero_mul])
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow] at hh
  exact hh

theorem Setup.jet_dvd (d : Setup a b q α β i T L m n)
    (pb : b.Prime) (point : Point q α β e a b s) (hc : checked f m n k s P R O = true)
    (he : ∀ t ∈ O, e ≤ α*t.u+β*t.v+i*t.h) :
    (q:ℤ)^e ∣ value f a b T L k := by
  exact weighted_jet (J:=1) d.pa pb d.pq d.hqa d.hab (by rw [mul_one]; exact d.he) point hc he

end Interpolation

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Interpolation

variable {a b q α β i T L m n e k s P R M C : ℕ} {f : List Term} {O U : List Index}

def nonzero (f : List Term) (k : ℕ) : Bool :=
  decide (¬ 2 ∣ value f 1 1 0 1 k) ||
    decide (¬ 3 ∣ value f 1 1 0 1 k) &&
    decide (¬ 3 ∣ value f (-1) 1 0 1 k) &&
    decide (¬ 3 ∣ value f 1 (-1) 0 1 k) &&
    decide (¬ 3 ∣ value f (-1) (-1) 0 1 k)

lemma reduce {p : ℕ} {x y : ℤ} (f : List Term) (k : ℕ)
    (ha : (a:ZMod p)=(x:ZMod p)) (hb : (b:ZMod p)=(y:ZMod p)) (ht : (T:ZMod p)=0) :
    (value f a b T L k : ZMod p) = (value f x y 0 1 k:ZMod p)*(L:ZMod p)^k := by
  induction f with
  | nil => simp [value]
  | cons t f ih =>
    have eq (A B D E : ℤ) : value (t::f) A B D E k=t.eval A B D E k+value f A B D E k :=
      by simp [value]
    rw [eq,eq,Int.cast_add,Int.cast_add,add_mul,ih]
    congr 1
    unfold Term.eval
    by_cases hj : t.j=0
    · simp [hj,ha,hb]
    simp [ha,hb,ht,zero_pow hj]

lemma Setup.value_ne (d : Setup a b q α β i T L m n) (hn : nonzero f k=true) :
    value f a b T L k ≠ 0 := by
  intro hz
  simp only [nonzero,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hn
  rcases hn with h|h
  · obtain ⟨ha,hb,ht,hl⟩ := d.mod_two
    have he := reduce (x:=1) (y:=1) (L:=L) f k (by simpa using ha : (a:ZMod 2)=↑(1:ℤ))
      (by simpa using hb : (b:ZMod 2)=↑(1:ℤ)) ht
    rw [hz,Int.cast_zero,hl,one_pow,mul_one] at he
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he.symm)
  obtain ⟨ha,hb,ht,hl⟩ := d.mod_three
  have sign : ∀ z : ZMod 3, z ≠ 0 → z=↑(1:ℤ) ∨ z=↑(-1:ℤ) := by decide
  have bad {x y : ℤ} (hx : (a:ZMod 3)=↑x) (hy : (b:ZMod 3)=↑y) :
      3 ∣ value f x y 0 1 k := by
    have he := reduce (L:=L) f k hx hy ht
    rw [hz,Int.cast_zero] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      ((mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hl))
  rcases sign _ ha with h1|h1 <;> rcases sign _ hb with h2|h2 <;>
    have := bad h1 h2 <;> tauto

def dominates (U : List Index) (up : Bool) (k : ℕ) (t : Term) : Bool :=
  U.any fun z => decide (t.p+t.r ≤ z.u+z.v ∧ t.r ≤ z.v ∧ t.j ≤ k ∧ z.h ≤ k ∧
    (if up then t.j ≤ z.h else z.h ≤ t.j))

def mass (f : List Term) := (f.map (fun t => t.c.natAbs)).sum

lemma Setup.bounded (d : Setup a b q α β i T L m n) {up : Bool}
    (hlt : if up then L ≤ T else T ≤ L)
    (hu : ∀ z ∈ U, a^z.u*b^z.v*T^z.h*L^(k-z.h) ≤ M)
    (hf : f.all (dominates U up k) = true) :
    (value f a b T L k).natAbs ≤ mass f*M := by
  induction f with
  | nil => simp [mass,value]
  | cons t f ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hf
    obtain ⟨hd,hf⟩ := hf
    obtain ⟨z,hz,hc0⟩ := List.any_eq_true.mp hd
    obtain ⟨h1,h2,hj,hh,hh'⟩ := of_decide_eq_true hc0
    have h3 : a^t.p*b^t.r*T^t.j*L^(k-t.j) ≤ M := by
      refine le_trans ?_ (hu z hz)
      cases up
      · simp only [Bool.false_eq_true,ite_false] at hlt hh'
        refine (d.term _ _ t.j _ _ t.j k h1 h2 le_rfl hj (.inr rfl)).trans ?_
        rw [show t.j=z.h+(t.j-z.h) by omega,pow_add]
        rw [show k-(z.h+(t.j-z.h))=k-t.j by omega,show k-z.h=(t.j-z.h)+(k-t.j) by omega,pow_add L]
        rw [← mul_assoc _ (T^z.h),mul_assoc _ (T^(t.j-z.h))]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlt _))
      · simp only [ite_true] at hlt hh'
        exact d.term _ _ _ _ _ _ k h1 h2 hh' hh (.inl hlt)
    rw [show value (t::f) a b T L k=t.eval a b T L k+value f a b T L k by simp [value],
        show mass (t::f)=t.c.natAbs+mass f by simp [mass],add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (ih hf))
    simpa only [Term.eval,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,mul_assoc] using
      Nat.mul_le_mul_left t.c.natAbs h3

theorem Setup.certificate (d : Setup a b q α β i T L m n) (pb : b.Prime)
    (pt : Point q α β e a b s) {up : Bool} (hlt : if up then L ≤ T else T ≤ L)
    (hc : checked f m n k s P R O = true) (hn : nonzero f k=true)
    (hh : f.all (dominates U up k) = true) (hm : mass f ≤ C)
    (ho : ∀ t ∈ O, e ≤ α*t.u+β*t.v+i*t.h)
    (hu : ∀ z ∈ U, a^z.u*b^z.v*T^z.h*L^(k-z.h) ≤ M) :
    q^e ≤ C*M := by
  have hd := d.jet_dvd pb pt hc ho
  have h' : q^e ∣ (value f a b T L k).natAbs := by
    rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,Nat.cast_pow]
    exact hd
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (d.value_ne hn)) h').trans
    ((d.bounded hlt hu hh).trans (Nat.mul_le_mul_right _ hm))

end Interpolation

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid
open Interpolation

variable {a b q α β i T L m n k s P R r e d : ℕ} {f : List Term}

/-- A layer in the second variable, and the quotient after removing this layer. -/
def layer (f : List Term) := f.filter (fun t => t.r == 0)
def rest (f : List Term) :=
  (f.filter fun t => t.r != 0).map fun t => { t with r := t.r-1 }
def flipTerms (f : List Term) := f.map (fun t => { t with p := t.r, r := t.p })

private lemma split_value (f : List Term) (a b T L : ℤ) (k : ℕ) :
    value f a b T L k = value (layer f) a 1 T L k + b*value (rest f) a b T L k := by
  induction f with
  | nil => simp [value,layer,rest]
  | cons t f ih =>
    by_cases h : t.r=0
    · simp only [value,layer,rest,List.map_cons,List.sum_cons,List.filter_cons,h,
        beq_self_eq_true,bne_self_eq_false,↓reduceIte] at ih ⊢
      rw [ih]
      simp [Term.eval,h,add_assoc]
    have he : b^t.r=b^(t.r-1)*b := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have h' : (t.r==0)=false := by simpa using h
    have h'' : (t.r != 0)=true := by simpa using h
    simp only [value,layer,rest,List.map_cons,List.sum_cons,List.filter_cons,h',h'',
      Bool.false_eq_true,↓reduceIte] at ih ⊢
    rw [ih]
    simp only [Term.eval,he]
    ring

lemma flip_value (f : List Term) (a b T L : ℤ) (k : ℕ) :
    value (flipTerms f) b a T L k = value f a b T L k := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    simp only [value,flipTerms,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    unfold Term.eval
    ring

def layerCheck (f : List Term) (k P d e : ℕ) :=
  (List.range (P+1)).all fun u => decide (e ≤ d*u) ||
    (List.range (k+1)).all fun h =>
      decide (jet f 0 0 k 0 u 0 h 0 = jet f 0 0 k 0 u 0 h 2 ∧
        jet f 0 0 k 0 u 0 h 1 = jet f 0 0 k 0 u 0 h 2)

def layers (k P d : ℕ) : ℕ → List Term → Bool
  | 0, _ => true
  | e+1, f =>
    ((layer f).all fun t => decide (t.p ≤ P ∧ t.r=0 ∧ t.j ≤ k)) &&
    layerCheck (layer f) k P d (e+1) && layers k P d e (rest f)

set_option maxHeartbeats 1800000 in
private lemma div_layer (a b T L : ℕ) (hb : 7 ≤ b) (h3 : 3 ∣ b-1)
    (hd : 0 < d) (ha : b^d ∣ row a)
    (hf : f.all (fun t => decide (t.p ≤ P ∧ t.r=0 ∧ t.j ≤ k))=true)
    (hc : layerCheck f k P d e=true) :
    (b:ℤ)^e ∣ value f a 1 T L k := by
  obtain ⟨t,ht,hu⟩ := lift_root h3 hb hd ha e
  obtain ⟨x,hx,hy⟩ := Interpolation.scale (s:=1) (.inl rfl) hu
    (show (b:ℤ)^d ∣ (a:ℤ)-t^1 by rw [pow_one,← neg_sub];exact dvd_neg.mpr ht)
  rw [pow_one] at hx
  have he {z : ℤ} (h : (b:ℤ)^e ∣ z) : (z:ZMod (b^e))=0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
    exact h
  have hw := he hu
  have hx' := he hx
  simp only [Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_one] at hw hx'
  simp only [List.all_eq_true,decide_eq_true_eq] at hf
  simp only [layerCheck,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at hc
  have h := series (A:=ZMod (b^e)) (a:=a) (b:=1) (m:=0) (n:=0)
    (T:=T) (L:=L) (x:=x) (y:=0) (w:=t) (s:=0) (I:=(T:ZMod (b^e))-L)
    (P:=P) (R:=0) (k:=k) f (sub_eq_zero.mp hx') (by simp) hw (by simp)
    (fun u h => by simpa [Term.left,Term.right] using hf u h)
  simp only [pow_zero,one_mul,one_pow,mul_one,Nat.zero_add,Finset.range_one,Finset.sum_singleton] at h
  suffices (value f a 1 T L k : ZMod (b^e))=0 by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow] at this
    exact this
  rw [h]
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun u hu' => ?_
  rcases hc u (Finset.mem_range.mp hu') with h1|h1
  · have hv := he ((pow_dvd_pow _ h1).trans
      (by rw [pow_mul];exact pow_dvd_pow_of_dvd hy u : (b:ℤ)^(d*u) ∣ x^u))
    rw [Int.cast_pow] at hv
    simp [hv]
  obtain ⟨h0,h1⟩ := h1 j (Finset.mem_range.mp hj)
  rw [h0,h1]
  have eq (z : ZMod (b^e)) : z+t*z+(t:ZMod (b^e))^2*z=0 := by
    linear_combination z*hw
  rw [eq,mul_zero]

lemma div_layers (a b T L : ℕ) (hb : 7 ≤ b) (h3 : 3 ∣ b-1)
    (hd : 0 < d) (ha : b^d ∣ row a)
    (hc : layers k P d e f=true) :
    (b:ℤ)^e ∣ value f a b T L k := by
  induction e generalizing f with
  | zero => simp
  | succ e ih =>
    simp only [layers,Bool.and_eq_true] at hc
    rw [split_value]
    refine dvd_add (div_layer _ _ _ _ hb h3 hd ha hc.1.1 hc.1.2) ?_
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (ih hc.2)

end Empty.Grid

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Supply
variable {s q G : ℕ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p3 (d : Small s q G) (hp3 : 3 ∈ s.primeFactors) : Allowed s q 3 := by
  have h0 := start s q
  rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
  · by_cases u13 : q=13
    · subst q
      have h1 := h0.step hp3 (by decide) h (m:=1) (by decide) (by decide)
      exact .inl ⟨rfl,rfl,e3⟩
    have h1 := h0.step hp3 (by decide) h (m:=13) (by decide) (d.apart pr13 u13)
    have hp13 := d.member h1 pr13 (by decide)
    rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
    · by_cases u61 : q=61
      · subst q
        have h2 := h1.step hp13 (by decide) h (m:=3) (by decide) (by decide)
        exact .inr (.inl ⟨by decide,by decide,e3⟩)
      have h2 := h1.step hp13 (by decide) h (m:=183) (by decide) (Supply.cop (d.apart pr61 u61) (d.apart pr3 (d.skip (by decide))))
      have hp61 := d.member h2 pr61 (by decide)
      rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
      · by_cases u97 : q=97
        · subst q
          have h3 := h2.step hp61 (by decide) h (m:=39) (by decide) (by decide)
          exact .inr (.inl ⟨by decide,by decide,e3⟩)
        have h3 := h2.step hp61 (by decide) h (m:=3783) (by decide) (Supply.cop (d.apart pr97 u97) (Supply.cop (d.apart pr13 u13) (d.apart pr3 (d.skip (by decide)))))
        have hp97 := d.member h3 pr97 (by decide)
        rcases d.row hp97 with ⟨e97,i97,h⟩ | ⟨e97,i97,h⟩
        · by_cases u3169 : q=3169
          · subst q
            have h4 := h3.step hp97 (by decide) h (m:=3) (by decide) (by decide)
            exact (d.excess h4 hp3 e3 (by decide)).elim
          have h4 := h3.step hp97 (by decide) h (m:=9507) (by decide) (Supply.cop (d.apart pr3169 u3169) (d.apart pr3 (d.skip (by decide))))
          exact (d.excess h4 hp3 e3 (by decide)).elim
        · by_cases u31 : q=31
          · subst q
            have h4 := h3.step hp97 (by decide) h (m:=2885531) (by decide) (by decide)
            have hp262321 := d.member h4 pr262321 (by decide)
            rcases d.row hp262321 with ⟨e262321,i262321,h⟩ | ⟨e262321,i262321,h⟩
            · have h5 := h4.step hp262321 (by decide) h (m:=68812569363) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp262321 (by decide) h (m:=0x100b16e0aefcdfdb0e5) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          by_cases u262321 : q=262321
          · subst q
            have h4 := h3.step hp97 (by decide) h (m:=341) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          have h4 := h3.step hp97 (by decide) h (m:=89451461) (by decide) (Supply.cop (d.apart pr262321 u262321) (Supply.cop (d.apart pr31 u31) (d.apart pr11 (d.skip (by decide)))))
          have hp262321 := d.member h4 pr262321 (by decide)
          rcases d.row hp262321 with ⟨e262321,i262321,h⟩ | ⟨e262321,i262321,h⟩
          · exact (d.high h4 hp262321 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
          · exact (d.high h4 hp262321 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
      · have h3 := h2.step hp61 (by decide) h (m:=14076605) (by decide) (Supply.cop (d.apart pr21491 (d.skip (by decide))) (Supply.cop (d.apart pr131 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide)))))
        have hp21491 := d.member h3 pr21491 (by decide)
        rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
        · exact (d.high h3 hp21491 (by decide) h (by decide)
            (d.no4 h3 (N:=24) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp21491 (by decide) h (by decide)
            (d.no4 h3 (N:=54) (by decide) (by decide) (by decide))).elim
    · have h2 := h1.step hp13 (by decide) h (m:=30941) (by decide) (d.apart pr30941 (d.skip (by decide)))
      have hp30941 := d.member h2 pr30941 (by decide)
      rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
      · by_cases u157 : q=157
        · subst q
          have h3 := h2.step hp30941 (by decide) h (m:=6097939) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u433 : q=433
        · subst q
          have h3 := h2.step hp30941 (by decide) h (m:=2211031) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u14083 : q=14083
        · subst q
          have h3 := h2.step hp30941 (by decide) h (m:=67981) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp30941 (by decide) h (m:=957376423) (by decide) (Supply.cop (d.apart pr14083 u14083) (Supply.cop (d.apart pr433 u433) (d.apart pr157 u157)))
        have hp14083 := d.member h3 pr14083 (by decide)
        rcases d.row hp14083 with ⟨e14083,i14083,h⟩ | ⟨e14083,i14083,h⟩
        · exact (d.high h3 hp14083 (by decide) h (by decide)
            (d.no4 h3 (N:=2) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp14083 (by decide) h (by decide)
            (d.no4 h3 (N:=2) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp30941 (by decide) h (by decide)
          (d.no4 h2 (N:=2367) (by decide) (by decide) (by decide +kernel))).elim
  · have h1 := h0.step hp3 (by decide) h (m:=121) (by decide) (Supply.cop (d.apart pr11 (d.skip (by decide))) (d.apart pr11 (d.skip (by decide))))
    have hp11 := d.member h1 pr11 (by decide)
    rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
    · by_cases u7 : q=7
      · subst q
        have h2 := h1.step hp11 (by decide) h (m:=19) (by decide) (by decide)
        have hp19 := d.member h2 pr19 (by decide)
        rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
        · have h3 := h2.step hp19 (by decide) h (m:=381) (by decide) (by decide)
          have hp127 := d.member h3 pr127 (by decide)
          rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
          · have h4 := h3.step hp127 (by decide) h (m:=16257) (by decide) (by decide)
            have hp5419 := d.member h4 pr5419 (by decide)
            rcases d.row hp5419 with ⟨e5419,i5419,h⟩ | ⟨e5419,i5419,h⟩
            · have h5 := h4.step hp5419 (by decide) h (m:=29370981) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp5419 (by decide) h (m:=862495334190761) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp127 (by decide) h (m:=262209281) (by decide) (by decide)
            have hp262209281 := d.member h4 pr262209281 (by decide)
            rcases d.row hp262209281 with ⟨e262209281,i262209281,h⟩ | ⟨e262209281,i262209281,h⟩
            · have h5 := h4.step hp262209281 (by decide) h (m:=0xf44321ece3fd03) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp262209281 (by decide) h (m:=0xe9100a376f8c4f4736c20353f605) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        · have h3 := h2.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
          have hp911 := d.member h3 pr911 (by decide)
          rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
          · have h4 := h3.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
            have hp830833 := d.member h4 pr830833 (by decide)
            rcases d.row hp830833 with ⟨e830833,i830833,h⟩ | ⟨e830833,i830833,h⟩
            · have h5 := h4.step hp830833 (by decide) h (m:=690284304723) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp830833 (by decide) h (m:=0x64e6acc1a425e9d3a065) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      by_cases u19 : q=19
      · subst q
        have h2 := h1.step hp11 (by decide) h (m:=7) (by decide) (by decide)
        have hp7 := d.member h2 pr7 (by decide)
        rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
        · have h3 := h2.step hp7 (by decide) h (m:=3) (by decide) (by decide)
          exact .inr (.inr (.inr ⟨by decide,e3,e7,e11,.inl rfl⟩))
        · have h3 := h2.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
          have hp2801 := d.member h3 pr2801 (by decide)
          rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
          · have h4 := h3.step hp2801 (by decide) h (m:=7848403) (by decide) (by decide)
            have hp4933 := d.member h4 pr4933 (by decide)
            rcases d.row hp4933 with ⟨e4933,i4933,h⟩ | ⟨e4933,i4933,h⟩
            · have h5 := h4.step hp4933 (by decide) h (m:=24339423) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp4933 (by decide) h (m:=592287421264781) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp2801 (by decide) h (m:=61575438428005) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      have h2 := h1.step hp11 (by decide) h (m:=133) (by decide) (Supply.cop (d.apart pr19 u19) (d.apart pr7 u7))
      have hp19 := d.member h2 pr19 (by decide)
      rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
      · by_cases u127 : q=127
        · subst q
          have h3 := h2.step hp19 (by decide) h (m:=3) (by decide) (by decide)
          have hp7 := d.member h3 pr7 (by decide)
          rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
          · have h4 := h3.step hp7 (by decide) h (m:=57) (by decide) (by decide)
            exact .inr (.inr (.inr ⟨by decide,e3,e7,e11,.inr e19⟩))
          · have h4 := h3.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
            have hp2801 := d.member h4 pr2801 (by decide)
            rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
            · have h5 := h4.step hp2801 (by decide) h (m:=7848403) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp2801 (by decide) h (m:=61575438428005) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        have h3 := h2.step hp19 (by decide) h (m:=381) (by decide) (Supply.cop (d.apart pr127 u127) (d.apart pr3 (d.skip (by decide))))
        have hp127 := d.member h3 pr127 (by decide)
        rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
        · by_cases u5419 : q=5419
          · subst q
            have h4 := h3.step hp127 (by decide) h (m:=3) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          have h4 := h3.step hp127 (by decide) h (m:=16257) (by decide) (Supply.cop (d.apart pr5419 u5419) (d.apart pr3 (d.skip (by decide))))
          have hp5419 := d.member h4 pr5419 (by decide)
          rcases d.row hp5419 with ⟨e5419,i5419,h⟩ | ⟨e5419,i5419,h⟩
          · exact (d.high h4 hp5419 (by decide) h (by decide)
              (d.no4 h4 (N:=12) (by decide) (by decide) (by decide))).elim
          · exact (d.high h4 hp5419 (by decide) h (by decide)
              (d.no4 h4 (N:=37) (by decide) (by decide) (by decide))).elim
        · have h4 := h3.step hp127 (by decide) h (m:=262209281) (by decide) (d.apart pr262209281 (d.skip (by decide)))
          have hp262209281 := d.member h4 pr262209281 (by decide)
          rcases d.row hp262209281 with ⟨e262209281,i262209281,h⟩ | ⟨e262209281,i262209281,h⟩
          · exact (d.high h4 hp262209281 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
          · exact (d.high h4 hp262209281 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
      · by_cases u151 : q=151
        · subst q
          have h3 := h2.step hp19 (by decide) h (m:=911) (by decide) (by decide)
          have hp911 := d.member h3 pr911 (by decide)
          rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
          · have h4 := h3.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        have h3 := h2.step hp19 (by decide) h (m:=137561) (by decide) (Supply.cop (d.apart pr911 (d.skip (by decide))) (d.apart pr151 u151))
        have hp911 := d.member h3 pr911 (by decide)
        rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
        · by_cases u830833 : q=830833
          · subst q
            have h4 := h3.step hp911 (by decide) h (m:=1) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          have h4 := h3.step hp911 (by decide) h (m:=830833) (by decide) (d.apart pr830833 u830833)
          have hp830833 := d.member h4 pr830833 (by decide)
          rcases d.row hp830833 with ⟨e830833,i830833,h⟩ | ⟨e830833,i830833,h⟩
          · exact (d.high h4 hp830833 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
          · exact (d.high h4 hp830833 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp911 (by decide) h (by decide)
            (d.no4 h3 (N:=133) (by decide) (by decide) (by decide))).elim
    · have h2 := h1.step hp11 (by decide) h (m:=16105) (by decide) (Supply.cop (d.apart pr3221 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide))))
      have hp3221 := d.member h2 pr3221 (by decide)
      rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
      · have h3 := h2.step hp3221 (by decide) h (m:=10378063) (by decide) (d.apart pr10378063 (d.skip (by decide)))
        have hp10378063 := d.member h3 pr10378063 (by decide)
        rcases d.row hp10378063 with ⟨e10378063,i10378063,h⟩ | ⟨e10378063,i10378063,h⟩
        · exact (d.high h3 hp10378063 (by decide) h (by decide)
            (d.no4 h3 (N:=6) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp10378063 (by decide) h (by decide)
            (d.no4 h3 (N:=6) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp3221 (by decide) h (by decide)
          (d.no4 h2 (N:=536) (by decide) (by decide) (by decide +kernel))).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p5 (d : Small s q G) (hp5 : 5 ∈ s.primeFactors) : Allowed s q 5 := by
  have h0 := start s q
  rcases d.row hp5 with ⟨e5,i5,h⟩ | ⟨e5,i5,h⟩
  · by_cases u31 : q=31
    · subst q
      have h1 := h0.step hp5 (by decide) h (m:=1) (by decide) (by decide)
      exact .inr (.inr (.inl ⟨by decide,by decide,by decide⟩))
    have h1 := h0.step hp5 (by decide) h (m:=31) (by decide) (d.apart pr31 u31)
    have hp31 := d.member h1 pr31 (by decide)
    rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
    · by_cases u331 : q=331
      · subst q
        have h2 := h1.step hp31 (by decide) h (m:=3) (by decide) (by decide)
        have hp3 := d.member h2 pr3 (by decide)
        rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
        · have h3 := h2.step hp3 (by decide) h (m:=13) (by decide) (by decide)
          have hp13 := d.member h3 pr13 (by decide)
          rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
          · have h4 := h3.step hp13 (by decide) h (m:=183) (by decide) (by decide)
            have hp61 := d.member h4 pr61 (by decide)
            rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
            · have h5 := h4.step hp61 (by decide) h (m:=3783) (by decide) (by decide)
              exact (d.excess h5 hp3 e3 (by decide)).elim
            · have h5 := h4.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
            have hp30941 := d.member h4 pr30941 (by decide)
            rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
            · have h5 := h4.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        · have h3 := h2.step hp3 (by decide) h (m:=121) (by decide) (by decide)
          have hp11 := d.member h3 pr11 (by decide)
          rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
          · have h4 := h3.step hp11 (by decide) h (m:=133) (by decide) (by decide)
            have hp19 := d.member h4 pr19 (by decide)
            rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
            · have h5 := h4.step hp19 (by decide) h (m:=381) (by decide) (by decide)
              have hp127 := d.member h5 pr127 (by decide)
              rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
              · have h6 := h5.step hp127 (by decide) h (m:=16257) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
              · have h6 := h5.step hp127 (by decide) h (m:=262209281) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
            · have h5 := h4.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
            have hp3221 := d.member h4 pr3221 (by decide)
            rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
            · have h5 := h4.step hp3221 (by decide) h (m:=10378063) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp3221 (by decide) h (m:=0x61ed0d041aad) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
      have h2 := h1.step hp31 (by decide) h (m:=993) (by decide) (Supply.cop (d.apart pr331 u331) (d.apart pr3 (d.skip (by decide))))
      have hp331 := d.member h2 pr331 (by decide)
      rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
      · by_cases u7 : q=7
        · subst q
          have h3 := h2.step hp331 (by decide) h (m:=15699) (by decide) (by decide)
          have hp5233 := d.member h3 pr5233 (by decide)
          rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
          · have h4 := h3.step hp5233 (by decide) h (m:=3912789) (by decide) (by decide)
            have hp42073 := d.member h4 pr42073 (by decide)
            rcases d.row hp42073 with ⟨e42073,i42073,h⟩ | ⟨e42073,i42073,h⟩
            · have h5 := h4.step hp42073 (by decide) h (m:=1770179403) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp42073 (by decide) h (m:=0x2b7c49d9bd6527f5) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp5233 (by decide) h (m:=750042613409381) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        by_cases u5233 : q=5233
        · subst q
          have h3 := h2.step hp331 (by decide) h (m:=21) (by decide) (by decide)
          have hp7 := d.member h3 pr7 (by decide)
          rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
          · have h4 := h3.step hp7 (by decide) h (m:=57) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        have h3 := h2.step hp331 (by decide) h (m:=109893) (by decide) (Supply.cop (d.apart pr5233 u5233) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide)))))
        have hp5233 := d.member h3 pr5233 (by decide)
        rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
        · by_cases u42073 : q=42073
          · subst q
            have h4 := h3.step hp5233 (by decide) h (m:=651) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          have h4 := h3.step hp5233 (by decide) h (m:=27389523) (by decide) (Supply.cop (d.apart pr42073 u42073) (Supply.cop (d.apart pr31 u31) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide))))))
          exact (d.fail h4 d.hq (by decide)).elim
        · exact (d.high h3 hp5233 (by decide) h (by decide)
            (d.no4 h3 (N:=116) (by decide) (by decide) (by decide))).elim
      · by_cases u63601 : q=63601
        · subst q
          have h3 := h2.step hp331 (by decide) h (m:=189305) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u37861 : q=37861
        · subst q
          have h3 := h2.step hp331 (by decide) h (m:=318005) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp331 (by decide) h (m:=12039987305) (by decide) (Supply.cop (d.apart pr37861 u37861) (Supply.cop (d.apart pr63601 u63601) (d.apart pr5 (d.skip (by decide)))))
        have hp63601 := d.member h3 pr63601 (by decide)
        rcases d.row hp63601 with ⟨e63601,i63601,h⟩ | ⟨e63601,i63601,h⟩
        · exact (d.high h3 hp63601 (by decide) h (by decide)
            (d.no4 h3 (N:=2) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp63601 (by decide) h (by decide)
            (d.no4 h3 (N:=2) (by decide) (by decide) (by decide))).elim
    · have h2 := h1.step hp31 (by decide) h (m:=954305) (by decide) (Supply.cop (d.apart pr17351 (d.skip (by decide))) (Supply.cop (d.apart pr11 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide)))))
      have hp17351 := d.member h2 pr17351 (by decide)
      rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
      · by_cases u13 : q=13
        · subst q
          have h3 := h2.step hp17351 (by decide) h (m:=23159581) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u1063 : q=1063
        · subst q
          have h3 := h2.step hp17351 (by decide) h (m:=283231) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u21787 : q=21787
        · subst q
          have h3 := h2.step hp17351 (by decide) h (m:=13819) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp17351 (by decide) h (m:=301074553) (by decide) (Supply.cop (d.apart pr21787 u21787) (Supply.cop (d.apart pr1063 u1063) (d.apart pr13 u13)))
        exact (d.fail h3 d.hq (by decide)).elim
      · exact (d.high h2 hp17351 (by decide) h (by decide)
          (d.no4 h2 (N:=564) (by decide) (by decide) (by decide +kernel))).elim
  · have h1 := h0.step hp5 (by decide) h (m:=781) (by decide) (Supply.cop (d.apart pr71 (d.skip (by decide))) (d.apart pr11 (d.skip (by decide))))
    have hp71 := d.member h1 pr71 (by decide)
    rcases d.row hp71 with ⟨e71,i71,h⟩ | ⟨e71,i71,h⟩
    · by_cases u5113 : q=5113
      · subst q
        have h2 := h1.step hp71 (by decide) h (m:=1) (by decide) (by decide)
        have hp11 := d.member h2 pr11 (by decide)
        rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
        · have h3 := h2.step hp11 (by decide) h (m:=133) (by decide) (by decide)
          have hp19 := d.member h3 pr19 (by decide)
          rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
          · have h4 := h3.step hp19 (by decide) h (m:=381) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      have h2 := h1.step hp71 (by decide) h (m:=5113) (by decide) (d.apart pr5113 u5113)
      have hp5113 := d.member h2 pr5113 (by decide)
      rcases d.row hp5113 with ⟨e5113,i5113,h⟩ | ⟨e5113,i5113,h⟩
      · have h3 := h2.step hp5113 (by decide) h (m:=26147883) (by decide) (Supply.cop (d.apart pr8715961 (d.skip (by decide))) (d.apart pr3 (d.skip (by decide))))
        have hp8715961 := d.member h3 pr8715961 (by decide)
        rcases d.row hp8715961 with ⟨e8715961,i8715961,h⟩ | ⟨e8715961,i8715961,h⟩
        · exact (d.high h3 hp8715961 (by decide) h (by decide)
            (d.no4 h3 (N:=3) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp8715961 (by decide) h (by decide)
            (d.no4 h3 (N:=3) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp5113 (by decide) h (by decide)
          (d.no4 h2 (N:=852) (by decide) (by decide) (by decide +kernel))).elim
    · by_cases u211 : q=211
      · subst q
        have h2 := h1.step hp71 (by decide) h (m:=122155) (by decide) (by decide)
        have hp2221 := d.member h2 pr2221 (by decide)
        rcases d.row hp2221 with ⟨e2221,i2221,h⟩ | ⟨e2221,i2221,h⟩
        · have h3 := h2.step hp2221 (by decide) h (m:=4935063) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp2221 (by decide) h (m:=24343881106205) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u2221 : q=2221
      · subst q
        have h2 := h1.step hp71 (by decide) h (m:=11605) (by decide) (by decide)
        have hp211 := d.member h2 pr211 (by decide)
        rcases d.row hp211 with ⟨e211,i211,h⟩ | ⟨e211,i211,h⟩
        · have h3 := h2.step hp211 (by decide) h (m:=44733) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp211 (by decide) h (m:=1991558105) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      have h2 := h1.step hp71 (by decide) h (m:=25774705) (by decide) (Supply.cop (d.apart pr2221 u2221) (Supply.cop (d.apart pr211 u211) (Supply.cop (d.apart pr11 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide))))))
      have hp2221 := d.member h2 pr2221 (by decide)
      rcases d.row hp2221 with ⟨e2221,i2221,h⟩ | ⟨e2221,i2221,h⟩
      · by_cases u7 : q=7
        · subst q
          have h3 := h2.step hp2221 (by decide) h (m:=705009) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u235003 : q=235003
        · subst q
          have h3 := h2.step hp2221 (by decide) h (m:=21) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp2221 (by decide) h (m:=4935063) (by decide) (Supply.cop (d.apart pr235003 u235003) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide)))))
        exact (d.fail h3 d.hq (by decide)).elim
      · exact (d.high h2 hp2221 (by decide) h (by decide)
          (d.no4 h2 (N:=64) (by decide) (by decide) (by decide))).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p7 (d : Small s q G) (hp7 : 7 ∈ s.primeFactors) : Allowed s q 7 := by
  have h0 := start s q
  rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
  · by_cases u19 : q=19
    · subst q
      have h1 := h0.step hp7 (by decide) h (m:=3) (by decide) (by decide)
      have hp3 := d.member h1 pr3 (by decide)
      rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
      · have h2 := h1.step hp3 (by decide) h (m:=13) (by decide) (by decide)
        have hp13 := d.member h2 pr13 (by decide)
        rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
        · have h3 := h2.step hp13 (by decide) h (m:=183) (by decide) (by decide)
          have hp61 := d.member h3 pr61 (by decide)
          rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
          · have h4 := h3.step hp61 (by decide) h (m:=3783) (by decide) (by decide)
            exact (d.excess h4 hp3 e3 (by decide)).elim
          · have h4 := h3.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
            have hp21491 := d.member h4 pr21491 (by decide)
            rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
            · have h5 := h4.step hp21491 (by decide) h (m:=461884573) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp21491 (by decide) h (m:=0x2f5e42b4a5aff99) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        · have h3 := h2.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
          have hp30941 := d.member h3 pr30941 (by decide)
          rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
          · have h4 := h3.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp3 (by decide) h (m:=121) (by decide) (by decide)
        have hp11 := d.member h2 pr11 (by decide)
        rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
        · have h3 := h2.step hp11 (by decide) h (m:=7) (by decide) (by decide)
          exact .inr (.inr (.inr ⟨by decide,e3,e7,e11,.inl rfl⟩))
        · have h3 := h2.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
          have hp3221 := d.member h3 pr3221 (by decide)
          rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
          · have h4 := h3.step hp3221 (by decide) h (m:=10378063) (by decide) (by decide)
            have hp10378063 := d.member h4 pr10378063 (by decide)
            rcases d.row hp10378063 with ⟨e10378063,i10378063,h⟩ | ⟨e10378063,i10378063,h⟩
            · have h5 := h4.step hp10378063 (by decide) h (m:=0x61f4d6b39db1) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp10378063 (by decide) h (m:=0x257b74a17fe85d618ed9bd61) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp3221 (by decide) h (m:=0x61ed0d041aad) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
    have h1 := h0.step hp7 (by decide) h (m:=57) (by decide) (Supply.cop (d.apart pr19 u19) (d.apart pr3 (d.skip (by decide))))
    have hp19 := d.member h1 pr19 (by decide)
    rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
    · by_cases u127 : q=127
      · subst q
        have h2 := h1.step hp19 (by decide) h (m:=3) (by decide) (by decide)
        have hp3 := d.member h2 pr3 (by decide)
        rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
        · have h3 := h2.step hp3 (by decide) h (m:=13) (by decide) (by decide)
          have hp13 := d.member h3 pr13 (by decide)
          rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
          · have h4 := h3.step hp13 (by decide) h (m:=183) (by decide) (by decide)
            exact (d.excess h4 hp3 e3 (by decide)).elim
          · have h4 := h3.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
            have hp30941 := d.member h4 pr30941 (by decide)
            rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
            · have h5 := h4.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        · have h3 := h2.step hp3 (by decide) h (m:=121) (by decide) (by decide)
          have hp11 := d.member h3 pr11 (by decide)
          rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
          · have h4 := h3.step hp11 (by decide) h (m:=133) (by decide) (by decide)
            exact .inr (.inr (.inr ⟨by decide,e3,e7,e11,.inr e19⟩))
          · have h4 := h3.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
            have hp3221 := d.member h4 pr3221 (by decide)
            rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
            · have h5 := h4.step hp3221 (by decide) h (m:=10378063) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp3221 (by decide) h (m:=0x61ed0d041aad) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
      have h2 := h1.step hp19 (by decide) h (m:=381) (by decide) (Supply.cop (d.apart pr127 u127) (d.apart pr3 (d.skip (by decide))))
      have hp127 := d.member h2 pr127 (by decide)
      rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
      · by_cases u5419 : q=5419
        · subst q
          have h3 := h2.step hp127 (by decide) h (m:=3) (by decide) (by decide)
          have hp3 := d.member h3 pr3 (by decide)
          rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
          · have h4 := h3.step hp3 (by decide) h (m:=13) (by decide) (by decide)
            exact (d.excess h4 hp3 e3 (by decide)).elim
          · have h4 := h3.step hp3 (by decide) h (m:=121) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        have h3 := h2.step hp127 (by decide) h (m:=16257) (by decide) (Supply.cop (d.apart pr5419 u5419) (d.apart pr3 (d.skip (by decide))))
        have hp5419 := d.member h3 pr5419 (by decide)
        rcases d.row hp5419 with ⟨e5419,i5419,h⟩ | ⟨e5419,i5419,h⟩
        · by_cases u31 : q=31
          · subst q
            have h4 := h3.step hp5419 (by decide) h (m:=947451) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          by_cases u313 : q=313
          · subst q
            have h4 := h3.step hp5419 (by decide) h (m:=93837) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          by_cases u1009 : q=1009
          · subst q
            have h4 := h3.step hp5419 (by decide) h (m:=29109) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          have h4 := h3.step hp5419 (by decide) h (m:=29370981) (by decide) (Supply.cop (d.apart pr1009 u1009) (Supply.cop (d.apart pr313 u313) (Supply.cop (d.apart pr31 u31) (d.apart pr3 (d.skip (by decide))))))
          exact (d.fail h4 d.hq (by decide)).elim
        · exact (d.high h3 hp5419 (by decide) h (by decide)
            (d.no4 h3 (N:=247) (by decide) (by decide) (by decide +kernel))).elim
      · have h3 := h2.step hp127 (by decide) h (m:=262209281) (by decide) (d.apart pr262209281 (d.skip (by decide)))
        have hp262209281 := d.member h3 pr262209281 (by decide)
        rcases d.row hp262209281 with ⟨e262209281,i262209281,h⟩ | ⟨e262209281,i262209281,h⟩
        · exact (d.high h3 hp262209281 (by decide) h (by decide)
            (d.no4 h3 (N:=9) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp262209281 (by decide) h (by decide)
            (d.no4 h3 (N:=9) (by decide) (by decide) (by decide))).elim
    · by_cases u151 : q=151
      · subst q
        have h2 := h1.step hp19 (by decide) h (m:=911) (by decide) (by decide)
        have hp911 := d.member h2 pr911 (by decide)
        rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
        · have h3 := h2.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
          have hp830833 := d.member h3 pr830833 (by decide)
          rcases d.row hp830833 with ⟨e830833,i830833,h⟩ | ⟨e830833,i830833,h⟩
          · have h4 := h3.step hp830833 (by decide) h (m:=690284304723) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp830833 (by decide) h (m:=0x64e6acc1a425e9d3a065) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      have h2 := h1.step hp19 (by decide) h (m:=137561) (by decide) (Supply.cop (d.apart pr911 (d.skip (by decide))) (d.apart pr151 u151))
      have hp911 := d.member h2 pr911 (by decide)
      rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
      · by_cases u830833 : q=830833
        · subst q
          have h3 := h2.step hp911 (by decide) h (m:=1) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp911 (by decide) h (m:=830833) (by decide) (d.apart pr830833 u830833)
        have hp830833 := d.member h3 pr830833 (by decide)
        rcases d.row hp830833 with ⟨e830833,i830833,h⟩ | ⟨e830833,i830833,h⟩
        · exact (d.high h3 hp830833 (by decide) h (by decide)
            (d.no4 h3 (N:=9) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp830833 (by decide) h (by decide)
            (d.no4 h3 (N:=9) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp911 (by decide) h (by decide)
          (d.no4 h2 (N:=151) (by decide) (by decide) (by decide))).elim
  · have h1 := h0.step hp7 (by decide) h (m:=2801) (by decide) (d.apart pr2801 (d.skip (by decide)))
    have hp2801 := d.member h1 pr2801 (by decide)
    rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
    · by_cases u37 : q=37
      · subst q
        have h2 := h1.step hp2801 (by decide) h (m:=212119) (by decide) (by decide)
        have hp4933 := d.member h2 pr4933 (by decide)
        rcases d.row hp4933 with ⟨e4933,i4933,h⟩ | ⟨e4933,i4933,h⟩
        · have h3 := h2.step hp4933 (by decide) h (m:=24339423) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp4933 (by decide) h (m:=592287421264781) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u43 : q=43
      · subst q
        have h2 := h1.step hp2801 (by decide) h (m:=182521) (by decide) (by decide)
        have hp4933 := d.member h2 pr4933 (by decide)
        rcases d.row hp4933 with ⟨e4933,i4933,h⟩ | ⟨e4933,i4933,h⟩
        · have h3 := h2.step hp4933 (by decide) h (m:=24339423) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp4933 (by decide) h (m:=592287421264781) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u4933 : q=4933
      · subst q
        have h2 := h1.step hp2801 (by decide) h (m:=1591) (by decide) (by decide)
        have hp43 := d.member h2 pr43 (by decide)
        rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
        · have h3 := h2.step hp43 (by decide) h (m:=1893) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp43 (by decide) h (m:=3500201) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      have h2 := h1.step hp2801 (by decide) h (m:=7848403) (by decide) (Supply.cop (d.apart pr4933 u4933) (Supply.cop (d.apart pr43 u43) (d.apart pr37 u37)))
      have hp4933 := d.member h2 pr4933 (by decide)
      rcases d.row hp4933 with ⟨e4933,i4933,h⟩ | ⟨e4933,i4933,h⟩
      · by_cases u127 : q=127
        · subst q
          have h3 := h2.step hp4933 (by decide) h (m:=191649) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u193 : q=193
        · subst q
          have h3 := h2.step hp4933 (by decide) h (m:=126111) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u331 : q=331
        · subst q
          have h3 := h2.step hp4933 (by decide) h (m:=73533) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp4933 (by decide) h (m:=24339423) (by decide) (Supply.cop (d.apart pr331 u331) (Supply.cop (d.apart pr193 u193) (Supply.cop (d.apart pr127 u127) (d.apart pr3 (d.skip (by decide))))))
        exact (d.fail h3 d.hq (by decide)).elim
      · exact (d.high h2 hp4933 (by decide) h (by decide)
          (d.no4 h2 (N:=62) (by decide) (by decide) (by decide))).elim
    · have h2 := h1.step hp2801 (by decide) h (m:=61575438428005) (by decide) (Supply.cop (d.apart pr6294091 (d.skip (by decide))) (Supply.cop (d.apart pr1956611 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide)))))
      exact (d.fail h2 d.hq (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p11 (d : Small s q G) (hp11 : 11 ∈ s.primeFactors) : Allowed s q 11 := by
  have h0 := start s q
  rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
  · by_cases u7 : q=7
    · subst q
      have h1 := h0.step hp11 (by decide) h (m:=19) (by decide) (by decide)
      have hp19 := d.member h1 pr19 (by decide)
      rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
      · have h2 := h1.step hp19 (by decide) h (m:=381) (by decide) (by decide)
        have hp127 := d.member h2 pr127 (by decide)
        rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
        · have h3 := h2.step hp127 (by decide) h (m:=16257) (by decide) (by decide)
          have hp5419 := d.member h3 pr5419 (by decide)
          rcases d.row hp5419 with ⟨e5419,i5419,h⟩ | ⟨e5419,i5419,h⟩
          · have h4 := h3.step hp5419 (by decide) h (m:=29370981) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp5419 (by decide) h (m:=862495334190761) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp127 (by decide) h (m:=262209281) (by decide) (by decide)
          have hp262209281 := d.member h3 pr262209281 (by decide)
          rcases d.row hp262209281 with ⟨e262209281,i262209281,h⟩ | ⟨e262209281,i262209281,h⟩
          · have h4 := h3.step hp262209281 (by decide) h (m:=0xf44321ece3fd03) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp262209281 (by decide) h (m:=0xe9100a376f8c4f4736c20353f605) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
        have hp911 := d.member h2 pr911 (by decide)
        rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
        · have h3 := h2.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
          have hp830833 := d.member h3 pr830833 (by decide)
          rcases d.row hp830833 with ⟨e830833,i830833,h⟩ | ⟨e830833,i830833,h⟩
          · have h4 := h3.step hp830833 (by decide) h (m:=690284304723) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp830833 (by decide) h (m:=0x64e6acc1a425e9d3a065) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
    by_cases u19 : q=19
    · subst q
      have h1 := h0.step hp11 (by decide) h (m:=7) (by decide) (by decide)
      have hp7 := d.member h1 pr7 (by decide)
      rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
      · have h2 := h1.step hp7 (by decide) h (m:=3) (by decide) (by decide)
        have hp3 := d.member h2 pr3 (by decide)
        rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
        · have h3 := h2.step hp3 (by decide) h (m:=13) (by decide) (by decide)
          have hp13 := d.member h3 pr13 (by decide)
          rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
          · have h4 := h3.step hp13 (by decide) h (m:=183) (by decide) (by decide)
            have hp61 := d.member h4 pr61 (by decide)
            rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
            · have h5 := h4.step hp61 (by decide) h (m:=3783) (by decide) (by decide)
              exact (d.excess h5 hp3 e3 (by decide)).elim
            · have h5 := h4.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
              have hp21491 := d.member h5 pr21491 (by decide)
              rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
              · have h6 := h5.step hp21491 (by decide) h (m:=461884573) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
              · have h6 := h5.step hp21491 (by decide) h (m:=0x2f5e42b4a5aff99) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
          · have h4 := h3.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
            have hp30941 := d.member h4 pr30941 (by decide)
            rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
            · have h5 := h4.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        · have h3 := h2.step hp3 (by decide) h (m:=121) (by decide) (by decide)
          exact .inr (.inr (.inr ⟨by decide,e3,e7,e11,.inl rfl⟩))
      · have h2 := h1.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
        have hp2801 := d.member h2 pr2801 (by decide)
        rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
        · have h3 := h2.step hp2801 (by decide) h (m:=7848403) (by decide) (by decide)
          have hp4933 := d.member h3 pr4933 (by decide)
          rcases d.row hp4933 with ⟨e4933,i4933,h⟩ | ⟨e4933,i4933,h⟩
          · have h4 := h3.step hp4933 (by decide) h (m:=24339423) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp4933 (by decide) h (m:=592287421264781) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp2801 (by decide) h (m:=61575438428005) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
    have h1 := h0.step hp11 (by decide) h (m:=133) (by decide) (Supply.cop (d.apart pr19 u19) (d.apart pr7 u7))
    have hp19 := d.member h1 pr19 (by decide)
    rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
    · by_cases u127 : q=127
      · subst q
        have h2 := h1.step hp19 (by decide) h (m:=3) (by decide) (by decide)
        have hp7 := d.member h2 pr7 (by decide)
        rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
        · have h3 := h2.step hp7 (by decide) h (m:=57) (by decide) (by decide)
          have hp3 := d.member h3 pr3 (by decide)
          rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
          · have h4 := h3.step hp3 (by decide) h (m:=13) (by decide) (by decide)
            have hp13 := d.member h4 pr13 (by decide)
            rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
            · have h5 := h4.step hp13 (by decide) h (m:=183) (by decide) (by decide)
              exact (d.excess h5 hp3 e3 (by decide)).elim
            · have h5 := h4.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
              have hp30941 := d.member h5 pr30941 (by decide)
              rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
              · have h6 := h5.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
              · have h6 := h5.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
          · have h4 := h3.step hp3 (by decide) h (m:=121) (by decide) (by decide)
            exact .inr (.inr (.inr ⟨by decide,e3,e7,e11,.inr e19⟩))
        · have h3 := h2.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
          have hp2801 := d.member h3 pr2801 (by decide)
          rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
          · have h4 := h3.step hp2801 (by decide) h (m:=7848403) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp2801 (by decide) h (m:=61575438428005) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      have h2 := h1.step hp19 (by decide) h (m:=381) (by decide) (Supply.cop (d.apart pr127 u127) (d.apart pr3 (d.skip (by decide))))
      have hp127 := d.member h2 pr127 (by decide)
      rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
      · by_cases u5419 : q=5419
        · subst q
          have h3 := h2.step hp127 (by decide) h (m:=3) (by decide) (by decide)
          have hp7 := d.member h3 pr7 (by decide)
          rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
          · have h4 := h3.step hp7 (by decide) h (m:=57) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        have h3 := h2.step hp127 (by decide) h (m:=16257) (by decide) (Supply.cop (d.apart pr5419 u5419) (d.apart pr3 (d.skip (by decide))))
        have hp5419 := d.member h3 pr5419 (by decide)
        rcases d.row hp5419 with ⟨e5419,i5419,h⟩ | ⟨e5419,i5419,h⟩
        · by_cases u31 : q=31
          · subst q
            have h4 := h3.step hp5419 (by decide) h (m:=947451) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          by_cases u313 : q=313
          · subst q
            have h4 := h3.step hp5419 (by decide) h (m:=93837) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          by_cases u1009 : q=1009
          · subst q
            have h4 := h3.step hp5419 (by decide) h (m:=29109) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          have h4 := h3.step hp5419 (by decide) h (m:=29370981) (by decide) (Supply.cop (d.apart pr1009 u1009) (Supply.cop (d.apart pr313 u313) (Supply.cop (d.apart pr31 u31) (d.apart pr3 (d.skip (by decide))))))
          exact (d.fail h4 d.hq (by decide)).elim
        · exact (d.high h3 hp5419 (by decide) h (by decide)
            (d.no4 h3 (N:=186) (by decide) (by decide) (by decide))).elim
      · have h3 := h2.step hp127 (by decide) h (m:=262209281) (by decide) (d.apart pr262209281 (d.skip (by decide)))
        have hp262209281 := d.member h3 pr262209281 (by decide)
        rcases d.row hp262209281 with ⟨e262209281,i262209281,h⟩ | ⟨e262209281,i262209281,h⟩
        · exact (d.high h3 hp262209281 (by decide) h (by decide)
            (d.no4 h3 (N:=7) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp262209281 (by decide) h (by decide)
            (d.no4 h3 (N:=7) (by decide) (by decide) (by decide))).elim
    · by_cases u151 : q=151
      · subst q
        have h2 := h1.step hp19 (by decide) h (m:=911) (by decide) (by decide)
        have hp911 := d.member h2 pr911 (by decide)
        rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
        · have h3 := h2.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
          have hp830833 := d.member h3 pr830833 (by decide)
          rcases d.row hp830833 with ⟨e830833,i830833,h⟩ | ⟨e830833,i830833,h⟩
          · have h4 := h3.step hp830833 (by decide) h (m:=690284304723) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp830833 (by decide) h (m:=0x64e6acc1a425e9d3a065) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      have h2 := h1.step hp19 (by decide) h (m:=137561) (by decide) (Supply.cop (d.apart pr911 (d.skip (by decide))) (d.apart pr151 u151))
      have hp911 := d.member h2 pr911 (by decide)
      rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
      · by_cases u830833 : q=830833
        · subst q
          have h3 := h2.step hp911 (by decide) h (m:=1) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp911 (by decide) h (m:=830833) (by decide) (d.apart pr830833 u830833)
        have hp830833 := d.member h3 pr830833 (by decide)
        rcases d.row hp830833 with ⟨e830833,i830833,h⟩ | ⟨e830833,i830833,h⟩
        · exact (d.high h3 hp830833 (by decide) h (by decide)
            (d.no4 h3 (N:=6) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp830833 (by decide) h (by decide)
            (d.no4 h3 (N:=6) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp911 (by decide) h (by decide)
          (d.no4 h2 (N:=151) (by decide) (by decide) (by decide))).elim
  · have h1 := h0.step hp11 (by decide) h (m:=16105) (by decide) (Supply.cop (d.apart pr3221 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide))))
    have hp3221 := d.member h1 pr3221 (by decide)
    rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
    · have h2 := h1.step hp3221 (by decide) h (m:=10378063) (by decide) (d.apart pr10378063 (d.skip (by decide)))
      have hp10378063 := d.member h2 pr10378063 (by decide)
      rcases d.row hp10378063 with ⟨e10378063,i10378063,h⟩ | ⟨e10378063,i10378063,h⟩
      · exact (d.high h2 hp10378063 (by decide) h (by decide)
          (d.no4 h2 (N:=31) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp10378063 (by decide) h (by decide)
          (d.no4 h2 (N:=31) (by decide) (by decide) (by decide))).elim
    · exact (d.high h1 hp3221 (by decide) h (by decide)
        (d.no4 h1 (N:=536) (by decide) (by decide) (by decide +kernel))).elim


end Supply

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Supply
variable {s q G : ℕ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p13 (d : Small s q G) (hp13 : 13 ∈ s.primeFactors) : Allowed s q 13 := by
  have h0 := start s q
  rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
  · by_cases u61 : q=61
    · subst q
      have h1 := h0.step hp13 (by decide) h (m:=3) (by decide) (by decide)
      have hp3 := d.member h1 pr3 (by decide)
      rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
      · have h2 := h1.step hp3 (by decide) h (m:=13) (by decide) (by decide)
        exact .inr (.inl ⟨by decide,by decide,e13⟩)
      · have h2 := h1.step hp3 (by decide) h (m:=121) (by decide) (by decide)
        have hp11 := d.member h2 pr11 (by decide)
        rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
        · have h3 := h2.step hp11 (by decide) h (m:=133) (by decide) (by decide)
          have hp19 := d.member h3 pr19 (by decide)
          rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
          · have h4 := h3.step hp19 (by decide) h (m:=381) (by decide) (by decide)
            have hp127 := d.member h4 pr127 (by decide)
            rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
            · have h5 := h4.step hp127 (by decide) h (m:=16257) (by decide) (by decide)
              have hp5419 := d.member h5 pr5419 (by decide)
              rcases d.row hp5419 with ⟨e5419,i5419,h⟩ | ⟨e5419,i5419,h⟩
              · have h6 := h5.step hp5419 (by decide) h (m:=29370981) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
              · have h6 := h5.step hp5419 (by decide) h (m:=862495334190761) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
            · have h5 := h4.step hp127 (by decide) h (m:=262209281) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
            have hp911 := d.member h4 pr911 (by decide)
            rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
            · have h5 := h4.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        · have h3 := h2.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
          have hp3221 := d.member h3 pr3221 (by decide)
          rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
          · have h4 := h3.step hp3221 (by decide) h (m:=10378063) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp3221 (by decide) h (m:=0x61ed0d041aad) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
    have h1 := h0.step hp13 (by decide) h (m:=183) (by decide) (Supply.cop (d.apart pr61 u61) (d.apart pr3 (d.skip (by decide))))
    have hp61 := d.member h1 pr61 (by decide)
    rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
    · by_cases u13 : q=13
      · subst q
        have h2 := h1.step hp61 (by decide) h (m:=291) (by decide) (by decide)
        exact (d.avoid hp13 rfl).elim
      by_cases u97 : q=97
      · subst q
        have h2 := h1.step hp61 (by decide) h (m:=39) (by decide) (by decide)
        have hp3 := d.member h2 pr3 (by decide)
        rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
        · have h3 := h2.step hp3 (by decide) h (m:=13) (by decide) (by decide)
          exact .inr (.inl ⟨by decide,by decide,e13⟩)
        · have h3 := h2.step hp3 (by decide) h (m:=121) (by decide) (by decide)
          have hp11 := d.member h3 pr11 (by decide)
          rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
          · have h4 := h3.step hp11 (by decide) h (m:=133) (by decide) (by decide)
            have hp19 := d.member h4 pr19 (by decide)
            rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
            · have h5 := h4.step hp19 (by decide) h (m:=381) (by decide) (by decide)
              have hp127 := d.member h5 pr127 (by decide)
              rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
              · have h6 := h5.step hp127 (by decide) h (m:=16257) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
              · have h6 := h5.step hp127 (by decide) h (m:=262209281) (by decide) (by decide)
                exact (d.fail h6 le_rfl (by decide)).elim
            · have h5 := h4.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
            have hp3221 := d.member h4 pr3221 (by decide)
            rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
            · have h5 := h4.step hp3221 (by decide) h (m:=10378063) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp3221 (by decide) h (m:=0x61ed0d041aad) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
      have h2 := h1.step hp61 (by decide) h (m:=3783) (by decide) (Supply.cop (d.apart pr97 u97) (Supply.cop (d.apart pr13 u13) (d.apart pr3 (d.skip (by decide)))))
      have hp97 := d.member h2 pr97 (by decide)
      rcases d.row hp97 with ⟨e97,i97,h⟩ | ⟨e97,i97,h⟩
      · by_cases u3169 : q=3169
        · subst q
          have h3 := h2.step hp97 (by decide) h (m:=3) (by decide) (by decide)
          have hp3 := d.member h3 pr3 (by decide)
          rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
          · have h4 := h3.step hp3 (by decide) h (m:=13) (by decide) (by decide)
            exact (d.excess h4 hp3 e3 (by decide)).elim
          · have h4 := h3.step hp3 (by decide) h (m:=121) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        have h3 := h2.step hp97 (by decide) h (m:=9507) (by decide) (Supply.cop (d.apart pr3169 u3169) (d.apart pr3 (d.skip (by decide))))
        have hp3169 := d.member h3 pr3169 (by decide)
        rcases d.row hp3169 with ⟨e3169,i3169,h⟩ | ⟨e3169,i3169,h⟩
        · have h4 := h3.step hp3169 (by decide) h (m:=10045731) (by decide) (Supply.cop (d.apart pr3348577 (d.skip (by decide))) (d.apart pr3 (d.skip (by decide))))
          exact (d.fail h4 d.hq (by decide)).elim
        · exact (d.high h3 hp3169 (by decide) h (by decide)
            (d.no4 h3 (N:=93) (by decide) (by decide) (by decide))).elim
      · by_cases u31 : q=31
        · subst q
          have h3 := h2.step hp97 (by decide) h (m:=2885531) (by decide) (by decide)
          have hp262321 := d.member h3 pr262321 (by decide)
          rcases d.row hp262321 with ⟨e262321,i262321,h⟩ | ⟨e262321,i262321,h⟩
          · have h4 := h3.step hp262321 (by decide) h (m:=68812569363) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp262321 (by decide) h (m:=0x100b16e0aefcdfdb0e5) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        by_cases u262321 : q=262321
        · subst q
          have h3 := h2.step hp97 (by decide) h (m:=341) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp97 (by decide) h (m:=89451461) (by decide) (Supply.cop (d.apart pr262321 u262321) (Supply.cop (d.apart pr31 u31) (d.apart pr11 (d.skip (by decide)))))
        have hp262321 := d.member h3 pr262321 (by decide)
        rcases d.row hp262321 with ⟨e262321,i262321,h⟩ | ⟨e262321,i262321,h⟩
        · exact (d.high h3 hp262321 (by decide) h (by decide)
            (d.no4 h3 (N:=4) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp262321 (by decide) h (by decide)
            (d.no4 h3 (N:=4) (by decide) (by decide) (by decide))).elim
    · have h2 := h1.step hp61 (by decide) h (m:=14076605) (by decide) (Supply.cop (d.apart pr21491 (d.skip (by decide))) (Supply.cop (d.apart pr131 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide)))))
      have hp21491 := d.member h2 pr21491 (by decide)
      rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
      · exact (d.high h2 hp21491 (by decide) h (by decide)
          (d.no4 h2 (N:=24) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp21491 (by decide) h (by decide)
          (d.no4 h2 (N:=127) (by decide) (by decide) (by decide))).elim
  · have h1 := h0.step hp13 (by decide) h (m:=30941) (by decide) (d.apart pr30941 (d.skip (by decide)))
    have hp30941 := d.member h1 pr30941 (by decide)
    rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
    · by_cases u157 : q=157
      · subst q
        have h2 := h1.step hp30941 (by decide) h (m:=6097939) (by decide) (by decide)
        have hp14083 := d.member h2 pr14083 (by decide)
        rcases d.row hp14083 with ⟨e14083,i14083,h⟩ | ⟨e14083,i14083,h⟩
        · have h3 := h2.step hp14083 (by decide) h (m:=198344973) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp14083 (by decide) h (m:=0x8bc1a4af5e8279) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u433 : q=433
      · subst q
        have h2 := h1.step hp30941 (by decide) h (m:=2211031) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u14083 : q=14083
      · subst q
        have h2 := h1.step hp30941 (by decide) h (m:=67981) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp30941 (by decide) h (m:=957376423) (by decide) (Supply.cop (d.apart pr14083 u14083) (Supply.cop (d.apart pr433 u433) (d.apart pr157 u157)))
      have hp14083 := d.member h2 pr14083 (by decide)
      rcases d.row hp14083 with ⟨e14083,i14083,h⟩ | ⟨e14083,i14083,h⟩
      · exact (d.high h2 hp14083 (by decide) h (by decide)
          (d.no4 h2 (N:=5) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp14083 (by decide) h (by decide)
          (d.no4 h2 (N:=5) (by decide) (by decide) (by decide))).elim
    · exact (d.high h1 hp30941 (by decide) h (by decide)
        (d.no4 h1 (N:=5156) (by decide) (by decide) (by decide +kernel))).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p17 (d : Small s q G) (hp17 : 17 ∈ s.primeFactors) : Allowed s q 17 := by
  have h0 := start s q
  rcases d.row hp17 with ⟨e17,i17,h⟩ | ⟨e17,i17,h⟩
  · by_cases u307 : q=307
    · subst q
      have h1 := h0.step hp17 (by decide) h (m:=1) (by decide) (by decide)
      exact .inr (.inr (.inl ⟨by decide,by decide,by decide⟩))
    have h1 := h0.step hp17 (by decide) h (m:=307) (by decide) (d.apart pr307 u307)
    have hp307 := d.member h1 pr307 (by decide)
    rcases d.row hp307 with ⟨e307,i307,h⟩ | ⟨e307,i307,h⟩
    · by_cases u43 : q=43
      · subst q
        have h2 := h1.step hp307 (by decide) h (m:=2199) (by decide) (by decide)
        have hp733 := d.member h2 pr733 (by decide)
        rcases d.row hp733 with ⟨e733,i733,h⟩ | ⟨e733,i733,h⟩
        · have h3 := h2.step hp733 (by decide) h (m:=538023) (by decide) (by decide)
          have hp9439 := d.member h3 pr9439 (by decide)
          rcases d.row hp9439 with ⟨e9439,i9439,h⟩ | ⟨e9439,i9439,h⟩
          · have h4 := h3.step hp9439 (by decide) h (m:=89104161) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp9439 (by decide) h (m:=7938710364243521) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp733 (by decide) h (m:=289073840381) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u733 : q=733
      · subst q
        have h2 := h1.step hp307 (by decide) h (m:=129) (by decide) (by decide)
        have hp43 := d.member h2 pr43 (by decide)
        rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
        · have h3 := h2.step hp43 (by decide) h (m:=1893) (by decide) (by decide)
          have hp631 := d.member h3 pr631 (by decide)
          rcases d.row hp631 with ⟨e631,i631,h⟩ | ⟨e631,i631,h⟩
          · have h4 := h3.step hp631 (by decide) h (m:=398793) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp631 (by decide) h (m:=158783820305) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp43 (by decide) h (m:=3500201) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      have h2 := h1.step hp307 (by decide) h (m:=94557) (by decide) (Supply.cop (d.apart pr733 u733) (Supply.cop (d.apart pr43 u43) (d.apart pr3 (d.skip (by decide)))))
      have hp733 := d.member h2 pr733 (by decide)
      rcases d.row hp733 with ⟨e733,i733,h⟩ | ⟨e733,i733,h⟩
      · by_cases u19 : q=19
        · subst q
          have h3 := h2.step hp733 (by decide) h (m:=28317) (by decide) (by decide)
          have hp9439 := d.member h3 pr9439 (by decide)
          rcases d.row hp9439 with ⟨e9439,i9439,h⟩ | ⟨e9439,i9439,h⟩
          · have h4 := h3.step hp9439 (by decide) h (m:=89104161) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp9439 (by decide) h (m:=7938710364243521) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        by_cases u9439 : q=9439
        · subst q
          have h3 := h2.step hp733 (by decide) h (m:=57) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp733 (by decide) h (m:=538023) (by decide) (Supply.cop (d.apart pr9439 u9439) (Supply.cop (d.apart pr19 u19) (d.apart pr3 (d.skip (by decide)))))
        have hp9439 := d.member h3 pr9439 (by decide)
        rcases d.row hp9439 with ⟨e9439,i9439,h⟩ | ⟨e9439,i9439,h⟩
        · exact (d.high h3 hp9439 (by decide) h (by decide)
            (d.no4 h3 (N:=6) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp9439 (by decide) h (by decide)
            (d.no4 h3 (N:=6) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp733 (by decide) h (by decide)
          (d.no4 h2 (N:=122) (by decide) (by decide) (by decide))).elim
    · by_cases u1051 : q=1051
      · subst q
        have h2 := h1.step hp307 (by decide) h (m:=8479451) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u1621 : q=1621
      · subst q
        have h2 := h1.step hp307 (by decide) h (m:=5497781) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp307 (by decide) h (m:=8911903001) (by decide) (Supply.cop (d.apart pr5231 (d.skip (by decide))) (Supply.cop (d.apart pr1621 u1621) (d.apart pr1051 u1051)))
      have hp5231 := d.member h2 pr5231 (by decide)
      rcases d.row hp5231 with ⟨e5231,i5231,h⟩ | ⟨e5231,i5231,h⟩
      · exact (d.high h2 hp5231 (by decide) h (by decide)
          (d.no4 h2 (N:=11) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp5231 (by decide) h (by decide)
          (d.no4 h2 (N:=12) (by decide) (by decide) (by decide))).elim
  · by_cases u88741 : q=88741
    · subst q
      have h1 := h0.step hp17 (by decide) h (m:=1) (by decide) (by decide)
      exact .inr (.inr (.inl ⟨by decide,by decide,by decide⟩))
    have h1 := h0.step hp17 (by decide) h (m:=88741) (by decide) (d.apart pr88741 u88741)
    have hp88741 := d.member h1 pr88741 (by decide)
    rcases d.row hp88741 with ⟨e88741,i88741,h⟩ | ⟨e88741,i88741,h⟩
    · by_cases u7 : q=7
      · subst q
        have h2 := h1.step hp88741 (by decide) h (m:=1125007689) (by decide) (by decide)
        have hp24889 := d.member h2 pr24889 (by decide)
        rcases d.row hp24889 with ⟨e24889,i24889,h⟩ | ⟨e24889,i24889,h⟩
        · have h3 := h2.step hp24889 (by decide) h (m:=88498173) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp24889 (by decide) h (m:=0x55359ab4ef9dcb5) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u13 : q=13
      · subst q
        have h2 := h1.step hp88741 (by decide) h (m:=605773371) (by decide) (by decide)
        have hp24889 := d.member h2 pr24889 (by decide)
        rcases d.row hp24889 with ⟨e24889,i24889,h⟩ | ⟨e24889,i24889,h⟩
        · have h3 := h2.step hp24889 (by decide) h (m:=619487211) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp24889 (by decide) h (m:=0x55359ab4ef9dcb5) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u19 : q=19
      · subst q
        have h2 := h1.step hp88741 (by decide) h (m:=414476517) (by decide) (by decide)
        have hp24889 := d.member h2 pr24889 (by decide)
        rcases d.row hp24889 with ⟨e24889,i24889,h⟩ | ⟨e24889,i24889,h⟩
        · have h3 := h2.step hp24889 (by decide) h (m:=619487211) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp24889 (by decide) h (m:=0x55359ab4ef9dcb5) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      by_cases u61 : q=61
      · subst q
        have h2 := h1.step hp88741 (by decide) h (m:=129099243) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u24889 : q=24889
      · subst q
        have h2 := h1.step hp88741 (by decide) h (m:=316407) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp88741 (by decide) h (m:=7875053823) (by decide) (Supply.cop (d.apart pr24889 u24889) (Supply.cop (d.apart pr61 u61) (Supply.cop (d.apart pr19 u19) (Supply.cop (d.apart pr13 u13) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide))))))))
      have hp24889 := d.member h2 pr24889 (by decide)
      rcases d.row hp24889 with ⟨e24889,i24889,h⟩ | ⟨e24889,i24889,h⟩
      · exact (d.high h2 hp24889 (by decide) h (by decide)
          (d.no4 h2 (N:=1) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp24889 (by decide) h (by decide)
          (d.no4 h2 (N:=1) (by decide) (by decide) (by decide))).elim
    · exact (d.high h1 hp88741 (by decide) h (by decide)
        (d.no4 h1 (N:=3917) (by decide) (by decide) (by decide +kernel))).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p19 (d : Small s q G) (hp19 : 19 ∈ s.primeFactors) : Allowed s q 19 := by
  have h0 := start s q
  rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
  · by_cases u127 : q=127
    · subst q
      have h1 := h0.step hp19 (by decide) h (m:=3) (by decide) (by decide)
      have hp3 := d.member h1 pr3 (by decide)
      rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
      · have h2 := h1.step hp3 (by decide) h (m:=13) (by decide) (by decide)
        have hp13 := d.member h2 pr13 (by decide)
        rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
        · have h3 := h2.step hp13 (by decide) h (m:=183) (by decide) (by decide)
          have hp61 := d.member h3 pr61 (by decide)
          rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
          · have h4 := h3.step hp61 (by decide) h (m:=3783) (by decide) (by decide)
            exact (d.excess h4 hp3 e3 (by decide)).elim
          · have h4 := h3.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
            have hp21491 := d.member h4 pr21491 (by decide)
            rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
            · have h5 := h4.step hp21491 (by decide) h (m:=461884573) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp21491 (by decide) h (m:=0x2f5e42b4a5aff99) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        · have h3 := h2.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
          have hp30941 := d.member h3 pr30941 (by decide)
          rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
          · have h4 := h3.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp3 (by decide) h (m:=121) (by decide) (by decide)
        have hp11 := d.member h2 pr11 (by decide)
        rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
        · have h3 := h2.step hp11 (by decide) h (m:=133) (by decide) (by decide)
          have hp7 := d.member h3 pr7 (by decide)
          rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
          · have h4 := h3.step hp7 (by decide) h (m:=57) (by decide) (by decide)
            exact .inr (.inr (.inr ⟨by decide,e3,e7,e11,.inr e19⟩))
          · have h4 := h3.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
            have hp2801 := d.member h4 pr2801 (by decide)
            rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
            · have h5 := h4.step hp2801 (by decide) h (m:=7848403) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp2801 (by decide) h (m:=61575438428005) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
        · have h3 := h2.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
          have hp3221 := d.member h3 pr3221 (by decide)
          rcases d.row hp3221 with ⟨e3221,i3221,h⟩ | ⟨e3221,i3221,h⟩
          · have h4 := h3.step hp3221 (by decide) h (m:=10378063) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp3221 (by decide) h (m:=0x61ed0d041aad) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
    have h1 := h0.step hp19 (by decide) h (m:=381) (by decide) (Supply.cop (d.apart pr127 u127) (d.apart pr3 (d.skip (by decide))))
    have hp127 := d.member h1 pr127 (by decide)
    rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
    · by_cases u5419 : q=5419
      · subst q
        have h2 := h1.step hp127 (by decide) h (m:=3) (by decide) (by decide)
        have hp3 := d.member h2 pr3 (by decide)
        rcases d.row hp3 with ⟨e3,i3,h⟩ | ⟨e3,i3,h⟩
        · have h3 := h2.step hp3 (by decide) h (m:=13) (by decide) (by decide)
          have hp13 := d.member h3 pr13 (by decide)
          rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
          · have h4 := h3.step hp13 (by decide) h (m:=183) (by decide) (by decide)
            exact (d.excess h4 hp3 e3 (by decide)).elim
          · have h4 := h3.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp3 (by decide) h (m:=121) (by decide) (by decide)
          have hp11 := d.member h3 pr11 (by decide)
          rcases d.row hp11 with ⟨e11,i11,h⟩ | ⟨e11,i11,h⟩
          · have h4 := h3.step hp11 (by decide) h (m:=133) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp11 (by decide) h (m:=16105) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      have h2 := h1.step hp127 (by decide) h (m:=16257) (by decide) (Supply.cop (d.apart pr5419 u5419) (d.apart pr3 (d.skip (by decide))))
      have hp5419 := d.member h2 pr5419 (by decide)
      rcases d.row hp5419 with ⟨e5419,i5419,h⟩ | ⟨e5419,i5419,h⟩
      · by_cases u31 : q=31
        · subst q
          have h3 := h2.step hp5419 (by decide) h (m:=947451) (by decide) (by decide)
          have hp1009 := d.member h3 pr1009 (by decide)
          rcases d.row hp1009 with ⟨e1009,i1009,h⟩ | ⟨e1009,i1009,h⟩
          · have h4 := h3.step hp1009 (by decide) h (m:=1019091) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp1009 (by decide) h (m:=0xf190d7e165) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        by_cases u313 : q=313
        · subst q
          have h3 := h2.step hp5419 (by decide) h (m:=93837) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        by_cases u1009 : q=1009
        · subst q
          have h3 := h2.step hp5419 (by decide) h (m:=29109) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        have h3 := h2.step hp5419 (by decide) h (m:=29370981) (by decide) (Supply.cop (d.apart pr1009 u1009) (Supply.cop (d.apart pr313 u313) (Supply.cop (d.apart pr31 u31) (d.apart pr3 (d.skip (by decide))))))
        have hp1009 := d.member h3 pr1009 (by decide)
        rcases d.row hp1009 with ⟨e1009,i1009,h⟩ | ⟨e1009,i1009,h⟩
        · exact (d.high h3 hp1009 (by decide) h (by decide)
            (d.no4 h3 (N:=2) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp1009 (by decide) h (by decide)
            (d.no4 h3 (N:=2) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp5419 (by decide) h (by decide)
          (d.no4 h2 (N:=903) (by decide) (by decide) (by decide +kernel))).elim
    · have h2 := h1.step hp127 (by decide) h (m:=262209281) (by decide) (d.apart pr262209281 (d.skip (by decide)))
      have hp262209281 := d.member h2 pr262209281 (by decide)
      rcases d.row hp262209281 with ⟨e262209281,i262209281,h⟩ | ⟨e262209281,i262209281,h⟩
      · exact (d.high h2 hp262209281 (by decide) h (by decide)
          (d.no4 h2 (N:=37) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp262209281 (by decide) h (by decide)
          (d.no4 h2 (N:=37) (by decide) (by decide) (by decide))).elim
  · by_cases u151 : q=151
    · subst q
      have h1 := h0.step hp19 (by decide) h (m:=911) (by decide) (by decide)
      have hp911 := d.member h1 pr911 (by decide)
      rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
      · have h2 := h1.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
        have hp830833 := d.member h2 pr830833 (by decide)
        rcases d.row hp830833 with ⟨e830833,i830833,h⟩ | ⟨e830833,i830833,h⟩
        · have h3 := h2.step hp830833 (by decide) h (m:=690284304723) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp830833 (by decide) h (m:=0x64e6acc1a425e9d3a065) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      · have h2 := h1.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
    have h1 := h0.step hp19 (by decide) h (m:=137561) (by decide) (Supply.cop (d.apart pr911 (d.skip (by decide))) (d.apart pr151 u151))
    have hp911 := d.member h1 pr911 (by decide)
    rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
    · by_cases u830833 : q=830833
      · subst q
        have h2 := h1.step hp911 (by decide) h (m:=1) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp911 (by decide) h (m:=830833) (by decide) (d.apart pr830833 u830833)
      have hp830833 := d.member h2 pr830833 (by decide)
      rcases d.row hp830833 with ⟨e830833,i830833,h⟩ | ⟨e830833,i830833,h⟩
      · exact (d.high h2 hp830833 (by decide) h (by decide)
          (d.no4 h2 (N:=35) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp830833 (by decide) h (by decide)
          (d.no4 h2 (N:=35) (by decide) (by decide) (by decide))).elim
    · have h2 := h1.step hp911 (by decide) h (m:=689525755105) (by decide) (Supply.cop (d.apart pr17884211 (d.skip (by decide))) (Supply.cop (d.apart pr701 (d.skip (by decide))) (Supply.cop (d.apart pr11 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide))))))
      exact (d.fail h2 d.hq (by decide)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p23 (d : Small s q G) (hp23 : 23 ∈ s.primeFactors) : Allowed s q 23 := by
  have h0 := start s q
  rcases d.row hp23 with ⟨e23,i23,h⟩ | ⟨e23,i23,h⟩
  · by_cases u7 : q=7
    · subst q
      have h1 := h0.step hp23 (by decide) h (m:=79) (by decide) (by decide)
      have hp79 := d.member h1 pr79 (by decide)
      rcases d.row hp79 with ⟨e79,i79,h⟩ | ⟨e79,i79,h⟩
      · have h2 := h1.step hp79 (by decide) h (m:=129) (by decide) (by decide)
        have hp43 := d.member h2 pr43 (by decide)
        rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
        · have h3 := h2.step hp43 (by decide) h (m:=1893) (by decide) (by decide)
          have hp631 := d.member h3 pr631 (by decide)
          rcases d.row hp631 with ⟨e631,i631,h⟩ | ⟨e631,i631,h⟩
          · have h4 := h3.step hp631 (by decide) h (m:=398793) (by decide) (by decide)
            have hp433 := d.member h4 pr433 (by decide)
            rcases d.row hp433 with ⟨e433,i433,h⟩ | ⟨e433,i433,h⟩
            · have h5 := h4.step hp433 (by decide) h (m:=187923) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp433 (by decide) h (m:=35233495781) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp631 (by decide) h (m:=158783820305) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp43 (by decide) h (m:=3500201) (by decide) (by decide)
          have hp3500201 := d.member h3 pr3500201 (by decide)
          rcases d.row hp3500201 with ⟨e3500201,i3500201,h⟩ | ⟨e3500201,i3500201,h⟩
          · have h4 := h3.step hp3500201 (by decide) h (m:=0xb2480f9283b) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp3500201 (by decide) h (m:=0x7c28479d658f1a174a3715) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp79 (by decide) h (m:=39449441) (by decide) (by decide)
        have hp39449441 := d.member h2 pr39449441 (by decide)
        rcases d.row hp39449441 with ⟨e39449441,i39449441,h⟩ | ⟨e39449441,i39449441,h⟩
        · have h3 := h2.step hp39449441 (by decide) h (m:=0x58768a72d3e23) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp39449441 (by decide) h (m:=0x1e91b605de407ecf89c244e9c5) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
    by_cases u79 : q=79
    · subst q
      have h1 := h0.step hp23 (by decide) h (m:=7) (by decide) (by decide)
      have hp7 := d.member h1 pr7 (by decide)
      rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
      · have h2 := h1.step hp7 (by decide) h (m:=57) (by decide) (by decide)
        have hp19 := d.member h2 pr19 (by decide)
        rcases d.row hp19 with ⟨e19,i19,h⟩ | ⟨e19,i19,h⟩
        · have h3 := h2.step hp19 (by decide) h (m:=381) (by decide) (by decide)
          have hp127 := d.member h3 pr127 (by decide)
          rcases d.row hp127 with ⟨e127,i127,h⟩ | ⟨e127,i127,h⟩
          · have h4 := h3.step hp127 (by decide) h (m:=16257) (by decide) (by decide)
            have hp5419 := d.member h4 pr5419 (by decide)
            rcases d.row hp5419 with ⟨e5419,i5419,h⟩ | ⟨e5419,i5419,h⟩
            · have h5 := h4.step hp5419 (by decide) h (m:=29370981) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp5419 (by decide) h (m:=862495334190761) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp127 (by decide) h (m:=262209281) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp19 (by decide) h (m:=137561) (by decide) (by decide)
          have hp911 := d.member h3 pr911 (by decide)
          rcases d.row hp911 with ⟨e911,i911,h⟩ | ⟨e911,i911,h⟩
          · have h4 := h3.step hp911 (by decide) h (m:=830833) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp911 (by decide) h (m:=689525755105) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
        have hp2801 := d.member h2 pr2801 (by decide)
        rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
        · have h3 := h2.step hp2801 (by decide) h (m:=7848403) (by decide) (by decide)
          have hp4933 := d.member h3 pr4933 (by decide)
          rcases d.row hp4933 with ⟨e4933,i4933,h⟩ | ⟨e4933,i4933,h⟩
          · have h4 := h3.step hp4933 (by decide) h (m:=24339423) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp4933 (by decide) h (m:=592287421264781) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp2801 (by decide) h (m:=61575438428005) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
    have h1 := h0.step hp23 (by decide) h (m:=553) (by decide) (Supply.cop (d.apart pr79 u79) (d.apart pr7 u7))
    have hp79 := d.member h1 pr79 (by decide)
    rcases d.row hp79 with ⟨e79,i79,h⟩ | ⟨e79,i79,h⟩
    · by_cases u43 : q=43
      · subst q
        have h2 := h1.step hp79 (by decide) h (m:=147) (by decide) (by decide)
        have hp7 := d.member h2 pr7 (by decide)
        rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
        · have h3 := h2.step hp7 (by decide) h (m:=57) (by decide) (by decide)
          exact (d.excess h3 hp7 e7 (by decide)).elim
        · have h3 := h2.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
          have hp2801 := d.member h3 pr2801 (by decide)
          rcases d.row hp2801 with ⟨e2801,i2801,h⟩ | ⟨e2801,i2801,h⟩
          · have h4 := h3.step hp2801 (by decide) h (m:=182521) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp2801 (by decide) h (m:=61575438428005) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      have h2 := h1.step hp79 (by decide) h (m:=6321) (by decide) (Supply.cop (d.apart pr43 u43) (Supply.cop (d.apart pr7 u7) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide))))))
      have hp43 := d.member h2 pr43 (by decide)
      rcases d.row hp43 with ⟨e43,i43,h⟩ | ⟨e43,i43,h⟩
      · by_cases u631 : q=631
        · subst q
          have h3 := h2.step hp43 (by decide) h (m:=3) (by decide) (by decide)
          have hp7 := d.member h3 pr7 (by decide)
          rcases d.row hp7 with ⟨e7,i7,h⟩ | ⟨e7,i7,h⟩
          · have h4 := h3.step hp7 (by decide) h (m:=57) (by decide) (by decide)
            exact (d.excess h4 hp7 e7 (by decide)).elim
          · have h4 := h3.step hp7 (by decide) h (m:=2801) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        have h3 := h2.step hp43 (by decide) h (m:=1893) (by decide) (Supply.cop (d.apart pr631 u631) (d.apart pr3 (d.skip (by decide))))
        have hp631 := d.member h3 pr631 (by decide)
        rcases d.row hp631 with ⟨e631,i631,h⟩ | ⟨e631,i631,h⟩
        · by_cases u307 : q=307
          · subst q
            have h4 := h3.step hp631 (by decide) h (m:=1299) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          by_cases u433 : q=433
          · subst q
            have h4 := h3.step hp631 (by decide) h (m:=921) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          have h4 := h3.step hp631 (by decide) h (m:=398793) (by decide) (Supply.cop (d.apart pr433 u433) (Supply.cop (d.apart pr307 u307) (d.apart pr3 (d.skip (by decide)))))
          have hp433 := d.member h4 pr433 (by decide)
          rcases d.row hp433 with ⟨e433,i433,h⟩ | ⟨e433,i433,h⟩
          · exact (d.high h4 hp433 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
          · exact (d.high h4 hp433 (by decide) h (by decide)
              (d.no4 h4 (N:=1) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp631 (by decide) h (by decide)
            (d.no4 h3 (N:=92) (by decide) (by decide) (by decide))).elim
      · have h3 := h2.step hp43 (by decide) h (m:=3500201) (by decide) (d.apart pr3500201 (d.skip (by decide)))
        have hp3500201 := d.member h3 pr3500201 (by decide)
        rcases d.row hp3500201 with ⟨e3500201,i3500201,h⟩ | ⟨e3500201,i3500201,h⟩
        · exact (d.high h3 hp3500201 (by decide) h (by decide)
            (d.no4 h3 (N:=7) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp3500201 (by decide) h (by decide)
            (d.no4 h3 (N:=7) (by decide) (by decide) (by decide))).elim
    · have h2 := h1.step hp79 (by decide) h (m:=39449441) (by decide) (d.apart pr39449441 (d.skip (by decide)))
      have hp39449441 := d.member h2 pr39449441 (by decide)
      rcases d.row hp39449441 with ⟨e39449441,i39449441,h⟩ | ⟨e39449441,i39449441,h⟩
      · exact (d.high h2 hp39449441 (by decide) h (by decide)
          (d.no4 h2 (N:=62) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp39449441 (by decide) h (by decide)
          (d.no4 h2 (N:=62) (by decide) (by decide) (by decide))).elim
  · by_cases u292561 : q=292561
    · subst q
      have h1 := h0.step hp23 (by decide) h (m:=1) (by decide) (by decide)
      exact .inr (.inr (.inl ⟨by decide,by decide,by decide⟩))
    have h1 := h0.step hp23 (by decide) h (m:=292561) (by decide) (d.apart pr292561 u292561)
    have hp292561 := d.member h1 pr292561 (by decide)
    rcases d.row hp292561 with ⟨e292561,i292561,h⟩ | ⟨e292561,i292561,h⟩
    · by_cases u13 : q=13
      · subst q
        have h2 := h1.step hp292561 (by decide) h (m:=506462907) (by decide) (by decide)
        have hp168820969 := d.member h2 pr168820969 (by decide)
        rcases d.row hp168820969 with ⟨e168820969,i168820969,h⟩ | ⟨e168820969,i168820969,h⟩
        · have h3 := h2.step hp168820969 (by decide) h (m:=0x6541125b30d4fb) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp168820969 (by decide) h (m:=0x280c69024d48a84c13e0930e0195) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
      have h2 := h1.step hp292561 (by decide) h (m:=85592231283) (by decide) (Supply.cop (d.apart pr168820969 (d.skip (by decide))) (Supply.cop (d.apart pr13 u13) (Supply.cop (d.apart pr13 u13) (d.apart pr3 (d.skip (by decide))))))
      exact (d.fail h2 d.hq (by decide)).elim
    · exact (d.high h1 hp292561 (by decide) h (by decide)
        (d.no4 h1 (N:=2632) (by decide) (by decide) (by decide +kernel))).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma Small.p29 (d : Small s q G) (hp29 : 29 ∈ s.primeFactors) : Allowed s q 29 := by
  have h0 := start s q
  rcases d.row hp29 with ⟨e29,i29,h⟩ | ⟨e29,i29,h⟩
  · by_cases u13 : q=13
    · subst q
      have h1 := h0.step hp29 (by decide) h (m:=67) (by decide) (by decide)
      have hp67 := d.member h1 pr67 (by decide)
      rcases d.row hp67 with ⟨e67,i67,h⟩ | ⟨e67,i67,h⟩
      · have h2 := h1.step hp67 (by decide) h (m:=4557) (by decide) (by decide)
        have hp31 := d.member h2 pr31 (by decide)
        rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
        · have h3 := h2.step hp31 (by decide) h (m:=993) (by decide) (by decide)
          have hp331 := d.member h3 pr331 (by decide)
          rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
          · have h4 := h3.step hp331 (by decide) h (m:=109893) (by decide) (by decide)
            have hp5233 := d.member h4 pr5233 (by decide)
            rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
            · have h5 := h4.step hp5233 (by decide) h (m:=27389523) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp5233 (by decide) h (m:=750042613409381) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp331 (by decide) h (m:=12039987305) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp31 (by decide) h (m:=954305) (by decide) (by decide)
          have hp17351 := d.member h3 pr17351 (by decide)
          rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
          · have h4 := h3.step hp17351 (by decide) h (m:=23159581) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp17351 (by decide) h (m:=90640662218523505) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp67 (by decide) h (m:=20456441) (by decide) (by decide)
        have hp26881 := d.member h2 pr26881 (by decide)
        rcases d.row hp26881 with ⟨e26881,i26881,h⟩ | ⟨e26881,i26881,h⟩
        · have h3 := h2.step hp26881 (by decide) h (m:=722615043) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp26881 (by decide) h (m:=0x73f0f748bae1a05) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
    by_cases u67 : q=67
    · subst q
      have h1 := h0.step hp29 (by decide) h (m:=13) (by decide) (by decide)
      have hp13 := d.member h1 pr13 (by decide)
      rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
      · have h2 := h1.step hp13 (by decide) h (m:=183) (by decide) (by decide)
        have hp61 := d.member h2 pr61 (by decide)
        rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
        · have h3 := h2.step hp61 (by decide) h (m:=3783) (by decide) (by decide)
          have hp97 := d.member h3 pr97 (by decide)
          rcases d.row hp97 with ⟨e97,i97,h⟩ | ⟨e97,i97,h⟩
          · have h4 := h3.step hp97 (by decide) h (m:=9507) (by decide) (by decide)
            have hp3169 := d.member h4 pr3169 (by decide)
            rcases d.row hp3169 with ⟨e3169,i3169,h⟩ | ⟨e3169,i3169,h⟩
            · have h5 := h4.step hp3169 (by decide) h (m:=10045731) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp3169 (by decide) h (m:=0x5bc1169f63c5) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp97 (by decide) h (m:=89451461) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
          have hp21491 := d.member h3 pr21491 (by decide)
          rcases d.row hp21491 with ⟨e21491,i21491,h⟩ | ⟨e21491,i21491,h⟩
          · have h4 := h3.step hp21491 (by decide) h (m:=461884573) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp21491 (by decide) h (m:=0x2f5e42b4a5aff99) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      · have h2 := h1.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
        have hp30941 := d.member h2 pr30941 (by decide)
        rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
        · have h3 := h2.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
        · have h3 := h2.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
          exact (d.fail h3 le_rfl (by decide)).elim
    have h1 := h0.step hp29 (by decide) h (m:=871) (by decide) (Supply.cop (d.apart pr67 u67) (d.apart pr13 u13))
    have hp67 := d.member h1 pr67 (by decide)
    rcases d.row hp67 with ⟨e67,i67,h⟩ | ⟨e67,i67,h⟩
    · by_cases u7 : q=7
      · subst q
        have h2 := h1.step hp67 (by decide) h (m:=93) (by decide) (by decide)
        have hp31 := d.member h2 pr31 (by decide)
        rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
        · have h3 := h2.step hp31 (by decide) h (m:=993) (by decide) (by decide)
          have hp331 := d.member h3 pr331 (by decide)
          rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
          · have h4 := h3.step hp331 (by decide) h (m:=15699) (by decide) (by decide)
            have hp5233 := d.member h4 pr5233 (by decide)
            rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
            · have h5 := h4.step hp5233 (by decide) h (m:=3912789) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp5233 (by decide) h (m:=750042613409381) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp331 (by decide) h (m:=12039987305) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp31 (by decide) h (m:=954305) (by decide) (by decide)
          have hp17351 := d.member h3 pr17351 (by decide)
          rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
          · have h4 := h3.step hp17351 (by decide) h (m:=301074553) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp17351 (by decide) h (m:=90640662218523505) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      by_cases u31 : q=31
      · subst q
        have h2 := h1.step hp67 (by decide) h (m:=147) (by decide) (by decide)
        have hp13 := d.member h2 pr13 (by decide)
        rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
        · have h3 := h2.step hp13 (by decide) h (m:=183) (by decide) (by decide)
          have hp61 := d.member h3 pr61 (by decide)
          rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
          · have h4 := h3.step hp61 (by decide) h (m:=3783) (by decide) (by decide)
            have hp97 := d.member h4 pr97 (by decide)
            rcases d.row hp97 with ⟨e97,i97,h⟩ | ⟨e97,i97,h⟩
            · have h5 := h4.step hp97 (by decide) h (m:=9507) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp97 (by decide) h (m:=2885531) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        · have h3 := h2.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
          have hp30941 := d.member h3 pr30941 (by decide)
          rcases d.row hp30941 with ⟨e30941,i30941,h⟩ | ⟨e30941,i30941,h⟩
          · have h4 := h3.step hp30941 (by decide) h (m:=957376423) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          · have h4 := h3.step hp30941 (by decide) h (m:=0xcb8344450081cfd) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
      have h2 := h1.step hp67 (by decide) h (m:=4557) (by decide) (Supply.cop (d.apart pr31 u31) (Supply.cop (d.apart pr7 u7) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide))))))
      have hp31 := d.member h2 pr31 (by decide)
      rcases d.row hp31 with ⟨e31,i31,h⟩ | ⟨e31,i31,h⟩
      · by_cases u331 : q=331
        · subst q
          have h3 := h2.step hp31 (by decide) h (m:=3) (by decide) (by decide)
          have hp13 := d.member h3 pr13 (by decide)
          rcases d.row hp13 with ⟨e13,i13,h⟩ | ⟨e13,i13,h⟩
          · have h4 := h3.step hp13 (by decide) h (m:=183) (by decide) (by decide)
            have hp61 := d.member h4 pr61 (by decide)
            rcases d.row hp61 with ⟨e61,i61,h⟩ | ⟨e61,i61,h⟩
            · have h5 := h4.step hp61 (by decide) h (m:=3783) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
            · have h5 := h4.step hp61 (by decide) h (m:=14076605) (by decide) (by decide)
              exact (d.fail h5 le_rfl (by decide)).elim
          · have h4 := h3.step hp13 (by decide) h (m:=30941) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
        have h3 := h2.step hp31 (by decide) h (m:=993) (by decide) (Supply.cop (d.apart pr331 u331) (d.apart pr3 (d.skip (by decide))))
        have hp331 := d.member h3 pr331 (by decide)
        rcases d.row hp331 with ⟨e331,i331,h⟩ | ⟨e331,i331,h⟩
        · by_cases u5233 : q=5233
          · subst q
            have h4 := h3.step hp331 (by decide) h (m:=21) (by decide) (by decide)
            exact (d.fail h4 le_rfl (by decide)).elim
          have h4 := h3.step hp331 (by decide) h (m:=109893) (by decide) (Supply.cop (d.apart pr5233 u5233) (Supply.cop (d.apart pr7 u7) (d.apart pr3 (d.skip (by decide)))))
          have hp5233 := d.member h4 pr5233 (by decide)
          rcases d.row hp5233 with ⟨e5233,i5233,h⟩ | ⟨e5233,i5233,h⟩
          · exact (d.high h4 hp5233 (by decide) h (by decide)
              (d.no4 h4 (N:=2) (by decide) (by decide) (by decide))).elim
          · exact (d.high h4 hp5233 (by decide) h (by decide)
              (d.no4 h4 (N:=2) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp331 (by decide) h (by decide)
            (d.no4 h3 (N:=55) (by decide) (by decide) (by decide))).elim
      · have h3 := h2.step hp31 (by decide) h (m:=954305) (by decide) (Supply.cop (d.apart pr17351 (d.skip (by decide))) (Supply.cop (d.apart pr11 (d.skip (by decide))) (d.apart pr5 (d.skip (by decide)))))
        have hp17351 := d.member h3 pr17351 (by decide)
        rcases d.row hp17351 with ⟨e17351,i17351,h⟩ | ⟨e17351,i17351,h⟩
        · exact (d.high h3 hp17351 (by decide) h (by decide)
            (d.no4 h3 (N:=11) (by decide) (by decide) (by decide))).elim
        · exact (d.high h3 hp17351 (by decide) h (by decide)
            (d.no4 h3 (N:=11) (by decide) (by decide) (by decide))).elim
    · by_cases u26881 : q=26881
      · subst q
        have h2 := h1.step hp67 (by decide) h (m:=761) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp67 (by decide) h (m:=20456441) (by decide) (Supply.cop (d.apart pr26881 u26881) (d.apart pr761 (d.skip (by decide))))
      have hp26881 := d.member h2 pr26881 (by decide)
      rcases d.row hp26881 with ⟨e26881,i26881,h⟩ | ⟨e26881,i26881,h⟩
      · exact (d.high h2 hp26881 (by decide) h (by decide)
          (d.no4 h2 (N:=27) (by decide) (by decide) (by decide))).elim
      · exact (d.high h2 hp26881 (by decide) h (by decide)
          (d.no4 h2 (N:=66) (by decide) (by decide) (by decide))).elim
  · by_cases u732541 : q=732541
    · subst q
      have h1 := h0.step hp29 (by decide) h (m:=1) (by decide) (by decide)
      exact .inr (.inr (.inl ⟨by decide,by decide,by decide⟩))
    have h1 := h0.step hp29 (by decide) h (m:=732541) (by decide) (d.apart pr732541 u732541)
    have hp732541 := d.member h1 pr732541 (by decide)
    rcases d.row hp732541 with ⟨e732541,i732541,h⟩ | ⟨e732541,i732541,h⟩
    · by_cases u43 : q=43
      · subst q
        have h2 := h1.step hp732541 (by decide) h (m:=12479466261) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      by_cases u271 : q=271
      · subst q
        have h2 := h1.step hp732541 (by decide) h (m:=1980136713) (by decide) (by decide)
        exact (d.fail h2 le_rfl (by decide)).elim
      have h2 := h1.step hp732541 (by decide) h (m:=536617049223) (by decide) (Supply.cop (d.apart pr15349897 (d.skip (by decide))) (Supply.cop (d.apart pr271 u271) (Supply.cop (d.apart pr43 u43) (d.apart pr3 (d.skip (by decide))))))
      exact (d.fail h2 d.hq (by decide)).elim
    · exact (d.high h1 hp732541 (by decide) h (by decide)
        (d.no4 h1 (N:=1938) (by decide) (by decide) (by decide +kernel))).elim


end Supply

end RedBOneOutsideHighValuationAux
