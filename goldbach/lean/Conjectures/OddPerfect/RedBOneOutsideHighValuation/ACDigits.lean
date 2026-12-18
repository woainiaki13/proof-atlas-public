import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Reciprocity

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace TailAC

lemma i_exact {a b X U l W n p i : ℤ} (hx : 0 < X) (hu : 0 < U)
    (hA : a^2+a+1=b*X*U)
    (hp : n*b=p+l*(a+X*U))
    (hn : a^2*n=l*(1+X*U+(X*U)^2+a*(2+X*U))+W*U^2)
    (hi : X*U*i=n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2) :
    W*U^2=X*U*(p-l)-(n+2*l)*a-(n+l) ∧
    i=X*U*(p-l)^2-(2*a+1)*(p-l)*(n+2*l)+b*(n+2*l)^2 := by
  have hw : W*U^2=X*U*(p-l)-(n+2*l)*a-(n+l) := by
    linarith only [hn,congrArg (fun t : ℤ => n*t) hA,congrArg (fun t : ℤ => X*U*t) hp]
  refine ⟨hw,?_⟩
  apply mul_left_cancel₀ (mul_pos hx hu).ne'
  rw [hi,hw]
  linarith only [congrArg (fun t : ℤ => (n+2*l)^2*t) hA]

structure PlusExact (a b X U l n p v V : ℤ) (T : ℕ) : Prop where
  v_eq : l*X*v=p^2+(n-l)*p+n^2-2*n*l+l^2
  V_eq : X*V=v+U*(3*p+n-l)
  extra : ∃ w m : ℤ, (T : ℤ) ∣ m ∧ a=b+X*w ∧
    b^2+b+1=l*X^2*m ∧ (2*b+1)*w+X*w^2=b*U-l*X*m ∧
    V=(n-l)^2*m+(n-l)*(w^2+l*m)+l*(U+w)^2-3*l*U*(U+w)

structure MinusExact (a b X U l n p v V : ℤ) (T : ℕ) : Prop where
  v_eq : l*X*v=p^2+(n-l)*p+n^2+n*l+l^2
  V_eq : X*V=v+U*(p+n)
  extra : ∃ w m : ℤ, (T : ℤ) ∣ m ∧ -a-1=b+X*w ∧
    b^2+b+1=l*X^2*m ∧ (2*b+1)*w+X*w^2=b*U-l*X*m ∧
    V=(n+l)^2*m-(n+l)*(w^2+l*m)+l*(U-w)^2-l*U*(U-w)

lemma plus_lift {a b X U l n p : ℤ} {T : ℕ} (hx : 0 < X)
    (hA : a^2+a+1=b*X*U) (hB : l*X^2*(T : ℤ) ∣ b^2+b+1)
    (hp : n*b=p+l*(a+X*U)) (hroot : X ∣ a-b) :
    ∃ v V : ℤ, PlusExact a b X U l n p v V T := by
  obtain ⟨w,hw⟩ := hroot
  obtain ⟨s,hs⟩ := hB
  let m := (T : ℤ)*s
  have hm : b^2+b+1=l*X^2*m := by unfold m; rw [hs];ring
  have ha : a=b+X*w := by linarith only [hw]
  have hd : (2*b+1)*w+X*w^2=b*U-l*X*m := by
    apply mul_left_cancel₀ hx.ne'
    rw [ha] at hA
    linarith only [hA,hm]
  have hpr : p=(n-l)*b-l*X*(U+w) := by
    rw [ha] at hp
    linarith only [hp]
  let v := (n-l)^2*X*m-(n-l)*(2*b+1)*(U+w)+l*X*(U+w)^2
  let V := (n-l)^2*m+(n-l)*(w^2+l*m)+l*(U+w)^2-3*l*U*(U+w)
  refine ⟨v,V,?_,?_,w,m,dvd_mul_right _ _,ha,hm,hd,rfl⟩
  · unfold v
    rw [hpr]
    linarith only [congrArg (fun t : ℤ => (n-l)^2*t) hm]
  · unfold v V
    rw [hpr]
    linarith only [congrArg (fun t : ℤ => (n-l)*t) hd]

lemma minus_lift {a b X U l n p : ℤ} {T : ℕ} (hx : 0 < X)
    (hA : a^2+a+1=b*X*U) (hB : l*X^2*(T : ℤ) ∣ b^2+b+1)
    (hp : n*b=p+l*(a+X*U)) (hroot : X ∣ -a-1-b) :
    ∃ v V : ℤ, MinusExact a b X U l n p v V T := by
  obtain ⟨w,hw⟩ := hroot
  obtain ⟨s,hs⟩ := hB
  let m := (T : ℤ)*s
  have hm : b^2+b+1=l*X^2*m := by unfold m; rw [hs];ring
  have ha : -a-1=b+X*w := by linarith only [hw]
  have ha' : a= -1-b-X*w := by linarith only [hw]
  have hd : (2*b+1)*w+X*w^2=b*U-l*X*m := by
    apply mul_left_cancel₀ hx.ne'
    rw [ha'] at hA
    linarith only [hA,hm]
  have hpr : p=(n+l)*b+l-l*X*(U-w) := by
    rw [ha'] at hp
    linarith only [hp]
  let v := (n+l)^2*X*m-(n+l)*(2*b+1)*(U-w)+l*X*(U-w)^2
  let V := (n+l)^2*m-(n+l)*(w^2+l*m)+l*(U-w)^2-l*U*(U-w)
  refine ⟨v,V,?_,?_,w,m,dvd_mul_right _ _,ha,hm,hd,rfl⟩
  · unfold v
    rw [hpr]
    linarith only [congrArg (fun t : ℤ => (n+l)^2*t) hm]
  · unfold v V
    rw [hpr]
    linarith only [congrArg (fun t : ℤ => (n+l)*t) hd]

private lemma w_root {R : Type*} [CommRing R] {b w U : R}
    (hb : b^2+b+1=0) (hd : (2*b+1)*w=b*U) :
    3*w=(b+2)*U ∧ 3*w^2=(b+1)*U^2 := by
  have h : 3*w=(b+2)*U := by
    calc
      _ = 4*(b^2+b+1)*w-(2*b+1)*((2*b+1)*w) := by ring
      _ = 4*(b^2+b+1)*w+(b+2)*U-2*(b^2+b+1)*U := by rw [hd];ring
      _ = _ := by rw [hb];ring
  refine ⟨h,?_⟩
  calc
    _ = (3*w)*w := by ring
    _ = U*((b+2)*w) := by rw [h];ring
    _ = U*(-b*((2*b+1)*w)+2*(b^2+b+1)*w) := by ring
    _ = U*(-b*(b*U)+2*0*w) := by rw [hd,hb]
    _ = (b+1)*U^2-(b^2+b+1)*U^2 := by ring
    _ = _ := by rw [hb];ring

structure PlusRes {R : Type*} [CommRing R] (b l n p i A B V : R) : Prop where
  hb : b^2+b+1=0
  hp : p=(n-l)*b
  hi : i= -(2*b+1)*(p-l)*(n+2*l)+b*(n+2*l)^2
  hA : A=((n+2*l)*b+(n+l))*(3*p+n-l)
  hB : B= -((n+2*l)*b+(n+l))*(3*p+n-l)^2
  hV : V= -((n+2*l)*b+(n+l))*(p+n-8*l)

structure MinusRes {R : Type*} [CommRing R] (b l n p i A B V : R) : Prop where
  hb : b^2+b+1=0
  hp : p=(n+l)*b+l
  hi : i=(2*b+1)*(p-l)*(n+2*l)+b*(n+2*l)^2
  hA : A= -((n+2*l)*b+l)*(p+n)
  hB : B=((n+2*l)*b+l)*(p+n)^2
  hV : V= -((n+2*l)*b+l)*(p+n+l)

private lemma plus_res_ring {R : Type*} [CommRing R] {b w U W l n p i v V : R}
    (hb : b^2+b+1=0) (hd : (2*b+1)*w=b*U)
    (hw : W*U^2= -((n+2*l)*b+(n+l))) (hp : p=(n-l)*b)
    (hi : i= -(2*b+1)*(p-l)*(n+2*l)+b*(n+2*l)^2)
    (hv : v= -U*(3*p+n-l)) (hV : V=(n-l)*w^2+l*(U+w)^2-3*l*U*(U+w)) :
    PlusRes b l n p i (W*U*v) (W*v^2) (3*W*V) := by
  obtain ⟨h1,h2⟩ := w_root hb hd
  have h3 : 3*V=U^2*(p+n-8*l) := by
    calc
      _ = n*(3*w^2)-l*U*(3*w)-6*l*U^2 := by rw [hV];ring
      _ = _ := by rw [h1,h2,hp];ring
  refine ⟨hb,hp,hi,?_,?_,?_⟩
  · calc
      _ = -(W*U^2)*(3*p+n-l) := by rw [hv];ring
      _ = _ := by rw [hw];ring
  · calc
      _ = (W*U^2)*(3*p+n-l)^2 := by rw [hv];ring
      _ = _ := by rw [hw]
  · calc
      _ = W*(3*V) := by ring
      _ = W*U^2*(p+n-8*l) := by rw [h3];ring
      _ = _ := by rw [hw]

private lemma minus_res_ring {R : Type*} [CommRing R] {b w U W l n p i v V : R}
    (hb : b^2+b+1=0) (hd : (2*b+1)*w=b*U)
    (hw : W*U^2=(n+2*l)*b+l) (hp : p=(n+l)*b+l)
    (hi : i=(2*b+1)*(p-l)*(n+2*l)+b*(n+2*l)^2)
    (hv : v= -U*(p+n)) (hV : V= -(n+l)*w^2+l*(U-w)^2-l*U*(U-w)) :
    MinusRes b l n p i (W*U*v) (W*v^2) (3*W*V) := by
  obtain ⟨h1,h2⟩ := w_root hb hd
  have h3 : 3*V= -U^2*(p+n+l) := by
    calc
      _ = -n*(3*w^2)-l*U*(3*w) := by rw [hV];ring
      _ = _ := by rw [h1,h2,hp];ring
  refine ⟨hb,hp,hi,?_,?_,?_⟩
  · calc
      _ = -(W*U^2)*(p+n) := by rw [hv];ring
      _ = _ := by rw [hw]
  · calc
      _ = (W*U^2)*(p+n)^2 := by rw [hv];ring
      _ = _ := by rw [hw]
  · calc
      _ = W*(3*V) := by ring
      _ = -(W*U^2)*(p+n+l) := by rw [h3];ring
      _ = _ := by rw [hw]


lemma PlusExact.res {a b X U l n p v V W i : ℤ} {T : ℕ}
    (h : PlusExact a b X U l n p v V T)
    (ht : (T : ℤ) ∣ X)
    (hp : n*b=p+l*(a+X*U))
    (hw : W*U^2=X*U*(p-l)-(n+2*l)*a-(n+l))
    (hi : i=X*U*(p-l)^2-(2*a+1)*(p-l)*(n+2*l)+b*(n+2*l)^2) :
    PlusRes (b : ZMod T) l n p i ((W*U*v : ℤ) : ZMod T) ((W*v^2 : ℤ) : ZMod T)
      ((3*W*V : ℤ) : ZMod T) := by
  obtain ⟨w,m,hm,ha,hb,hd,hV⟩ := h.extra
  have hv := h.V_eq
  rw [ha] at hp hw hi
  have hx0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X T).mpr ht
  have hm0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m T).mpr hm
  have hb0 := congrArg (fun t : ℤ => (t : ZMod T)) hb
  have hd0 := congrArg (fun t : ℤ => (t : ZMod T)) hd
  have hp0 := congrArg (fun t : ℤ => (t : ZMod T)) hp
  have hw0 := congrArg (fun t : ℤ => (t : ZMod T)) hw
  have hi0 := congrArg (fun t : ℤ => (t : ZMod T)) hi
  have hv0 := congrArg (fun t : ℤ => (t : ZMod T)) hv
  have hV0 := congrArg (fun t : ℤ => (t : ZMod T)) hV
  push_cast at hb0 hd0 hp0 hw0 hi0 hv0 hV0 ⊢
  simp only [hx0,hm0,mul_zero,zero_mul,zero_add,add_zero,sub_zero] at hb0 hd0 hp0 hw0 hi0 hv0 hV0
  refine plus_res_ring (w := (w : ZMod T)) hb0 hd0 ?_ ?_ ?_ ?_ ?_
  · rw [hw0];ring
  · calc
      _ = (n : ZMod T)*b-l*((b : ZMod T)) := by rw [hp0];ring
      _ = _ := by ring
  · rw [hi0];ring
  · calc
      _ = (v : ZMod T)+U*(3*(p : ZMod T)+n-l)-U*(3*(p : ZMod T)+n-l) := by ring
      _ = _ := by rw [← hv0];ring
  · exact hV0


lemma MinusExact.res {a b X U l n p v V W i : ℤ} {T : ℕ}
    (h : MinusExact a b X U l n p v V T)
    (ht : (T : ℤ) ∣ X)
    (hp : n*b=p+l*(a+X*U))
    (hw : W*U^2=X*U*(p-l)-(n+2*l)*a-(n+l))
    (hi : i=X*U*(p-l)^2-(2*a+1)*(p-l)*(n+2*l)+b*(n+2*l)^2) :
    MinusRes (b : ZMod T) l n p i ((W*U*v : ℤ) : ZMod T) ((W*v^2 : ℤ) : ZMod T)
      ((3*W*V : ℤ) : ZMod T) := by
  obtain ⟨w,m,hm,ha,hb,hd,hV⟩ := h.extra
  have hv := h.V_eq
  have ha' : a= -1-b-X*w := by linarith only [ha]
  rw [ha'] at hp hw hi
  have hx0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X T).mpr ht
  have hm0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m T).mpr hm
  have hb0 := congrArg (fun t : ℤ => (t : ZMod T)) hb
  have hd0 := congrArg (fun t : ℤ => (t : ZMod T)) hd
  have hp0 := congrArg (fun t : ℤ => (t : ZMod T)) hp
  have hw0 := congrArg (fun t : ℤ => (t : ZMod T)) hw
  have hi0 := congrArg (fun t : ℤ => (t : ZMod T)) hi
  have hv0 := congrArg (fun t : ℤ => (t : ZMod T)) hv
  have hV0 := congrArg (fun t : ℤ => (t : ZMod T)) hV
  push_cast at hb0 hd0 hp0 hw0 hi0 hv0 hV0 ⊢
  simp only [hx0,hm0,mul_zero,zero_mul,add_zero,sub_zero] at hb0 hd0 hp0 hw0 hi0 hv0 hV0
  refine minus_res_ring (w := (w : ZMod T)) hb0 hd0 ?_ ?_ ?_ ?_ ?_
  · rw [hw0];ring
  · calc
      _ = (n : ZMod T)*b-l*(-1-(b : ZMod T)) := by rw [hp0];ring
      _ = _ := by ring
  · rw [hi0];ring
  · calc
      _ = (v : ZMod T)+U*((p : ZMod T)+n)-U*((p : ZMod T)+n) := by ring
      _ = _ := by rw [← hv0];ring
  · rw [hV0];ring


end TailAC

namespace TailAC

private lemma i_mod {a b X U l n p i : ℤ} (hl : l ∣ X)
    (hp : n*b=p+l*(a+X*U))
    (hi : i=X*U*(p-l)^2-(2*a+1)*(p-l)*(n+2*l)+b*(n+2*l)^2) :
    l ∣ i+2*a*b*n^2 := by
  obtain ⟨k,hk⟩ := hl
  refine ⟨k*U*(p-l)^2-(2*a+1)*(2*p-2*l-n*(1+a+X*U))+4*b*(n+l),?_⟩
  linarith only [hi,congrArg (fun t : ℤ => t*U*(p-l)^2) hk,
    congrArg (fun t : ℤ => (2*a+1)*n*t) hp]

lemma PlusExact.r_one {a b X U l n p i J v V : ℤ} {T : ℕ}
    (h : PlusExact a b X U l n p v V T) (hl : l ∣ X)
    (hp : n*b=p+l*(a+X*U))
    (hi : i=X*U*(p-l)^2-(2*a+1)*(p-l)*(n+2*l)+b*(n+2*l)^2)
    (hj : J=n*p-2*l^2-4*n*l+n^2) :
    l ∣ i-2*J := by
  obtain ⟨w,m,_,ha,hb,_⟩ := h.extra
  obtain ⟨k,hk⟩ := i_mod hl hp hi
  obtain ⟨u,hu⟩ := hl
  refine ⟨k-2*n^2*(X^2*m+u*w*b)+2*n*(a+X*U)+4*l+8*n,?_⟩
  linarith only [hk,hj,congrArg (fun t : ℤ => 2*n*t) hp,
    congrArg (fun t : ℤ => 2*n^2*t) hb,congrArg (fun t : ℤ => 2*n^2*b*t) ha,
    congrArg (fun t : ℤ => 2*n^2*b*w*t) hu]

lemma MinusExact.r_one {a b X U l n p i v V : ℤ} {T : ℕ}
    (h : MinusExact a b X U l n p v V T) (hl : l ∣ X)
    (hp : n*b=p+l*(a+X*U))
    (hi : i=X*U*(p-l)^2-(2*a+1)*(p-l)*(n+2*l)+b*(n+2*l)^2) :
    l ∣ i+2*n^2 := by
  obtain ⟨w,m,_,ha,hb,_⟩ := h.extra
  obtain ⟨k,hk⟩ := i_mod hl hp hi
  obtain ⟨u,hu⟩ := hl
  refine ⟨k+2*n^2*(X^2*m+u*w*b),?_⟩
  linarith only [hk,congrArg (fun t : ℤ => 2*n^2*t) hb,
    congrArg (fun t : ℤ => 2*n^2*b*t) ha,congrArg (fun t : ℤ => 2*n^2*b*w*t) hu]


set_option maxHeartbeats 2000000 in
lemma PlusRes.zeros {R : Type*} [CommRing R] {b l n p i J F A B V : R}
    (h : PlusRes b l n p i A B V) (hl : l^2=0)
    (hj : J=n*p-2*l^2-4*n*l+n^2) (hf : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2) :
    A+i+3*V-l*(26*b*n+52*b*l+24*n+21*l)=0 ∧
    3*A-i+J+7*n^2+2*V=0 ∧
    6*A-5*J+17*n^2-10*n*l+V=0 ∧
    20*n*l+14*J-4*i-6*n^2+6*V=0 ∧
    n^3+n*J+10*l*J-n*V+2*F=0 ∧
    -5364*n^3+4768*n*J+1788*l*J+1194*n*V+689*B+7007*F+231*(2*l*V-9*n*A)=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _ = (b^2+b+1)*(-2*n^2-2*n*l+4*l^2) := by
        rw [h.hA,h.hV,h.hi,h.hp];ring
      _ = 0 := by rw [h.hb];ring
  · calc
      _ = (b^2+b+1)*(9*n^2+9*n*l-18*l^2)+l^2*(27*b+27) := by
        rw [hj,h.hA,h.hV,h.hi,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring
  · calc
      _ = (b^2+b+1)*(17*n^2+17*n*l-34*l^2)+l^2*(21*b+46) := by
        rw [hj,h.hA,h.hV,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring
  · calc
      _ = (b^2+b+1)*(2*n^2+2*n*l-4*l^2)+l^2*(66*b+16) := by
        rw [hj,h.hV,h.hi,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring
  · calc
      _ = (b^2+b+1)*(3*n^3-3*n^2*l)+l^2*(-25*b*n+4*b*l-54*n-24*l) := by
        rw [hj,hf,h.hV,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring
  · calc
      _ = (b^2+b+1)*(-6201*b*n^3+18603*b*n*l^2-12402*b*l^3-4558*n^3-15706*n^2*l+21407*n*l^2-1143*l^3)+l^2*(4875*b*n+29901*b*l-36555*n-13440*l) := by
        rw [hj,hf,h.hA,h.hB,h.hV,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring

set_option maxHeartbeats 1200000 in
lemma PlusRes.dvd {b l n p i J F A B V : ℤ} {T N : ℕ}
    (h : PlusRes (b : ZMod T) l n p i A B V)
    (ht : (T : ℤ) ∣ l^2) (hN : (N : ℤ) ∣ T) (hl : (N : ℤ) ∣ l)
    (hj : J=n*p-2*l^2-4*n*l+n^2) (hf : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2) :
    (N : ℤ) ∣ A+i+3*V ∧
    (T : ℤ) ∣ 3*A-i+J+7*n^2+2*V ∧
    (T : ℤ) ∣ 6*A-5*J+17*n^2-10*n*l+V ∧
    (T : ℤ) ∣ 20*n*l+14*J-4*i-6*n^2+6*V ∧
    (T : ℤ) ∣ n^3+n*J+10*l*J-n*V+2*F ∧
    (T : ℤ) ∣ -5364*n^3+4768*n*J+1788*l*J+1194*n*V+689*B+7007*F+231*(2*l*V-9*n*A) := by
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (l^2) T).mpr ht
  have h1 := congrArg (fun t : ℤ => (t : ZMod T)) hj
  have h2 := congrArg (fun t : ℤ => (t : ZMod T)) hf
  push_cast at h0 h1 h2
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := h.zeros h0 h1 h2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have ha : (T : ℤ) ∣ A+i+3*V-l*(26*b*n+52*b*l+24*n+21*l) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
      push_cast
      exact a0
    have hb := dvd_add (hN.trans ha) (dvd_mul_of_dvd_left hl (26*b*n+52*b*l+24*n+21*l))
    rwa [sub_add_cancel] at hb
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a1
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a2
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a3
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a4
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a5

set_option maxHeartbeats 2000000 in
lemma MinusRes.zeros {R : Type*} [CommRing R] {b l n p i J F A B V : R}
    (h : MinusRes b l n p i A B V) (hl : l^2=0)
    (hj : J=n*p-2*l^2-4*n*l+n^2) (hf : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2) :
    3*A+i-V-l*(2*b*l-2*n-l)=0 ∧
    -5*A-i+n^2+2*V=0 ∧
    -2*A+n^2+2*n*l+V=0 ∧
    4*i+6*n^2+20*n*l+2*V=0 ∧
    -n^3+n*J+4*l*J+n*V+F=0 ∧
    27*n^3-24*n*J-9*l*J+66*n*V+143*B-167*F+31*(2*l*V-3*n*A)=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _ = (b^2+b+1)*(0) := by
        rw [h.hA,h.hV,h.hi,h.hp];ring
      _ = 0 := by rw [h.hb];ring
  · calc
      _ = (b^2+b+1)*(n^2+3*n*l+2*l^2)+l^2*(-3*b-1) := by
        rw [h.hA,h.hV,h.hi,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring
  · calc
      _ = (b^2+b+1)*(n^2+3*n*l+2*l^2)+l^2*(-b-2) := by
        rw [h.hA,h.hV,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring
  · calc
      _ = (b^2+b+1)*(6*n^2+18*n*l+12*l^2)+l^2*(2*b-16) := by
        rw [h.hV,h.hi,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring
  · calc
      _ = (b^2+b+1)*(-n^2*l-n*l^2)+l^2*(-3*b*n-2*b*l-19*n-12*l) := by
        rw [hj,hf,h.hV,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring
  · calc
      _ = (b^2+b+1)*(143*b*n^3+572*b*n^2*l+715*b*n*l^2+286*b*l^3+3*n^3+400*n^2*l+702*n*l^2+305*l^3)+l^2*(b*n+5*b*l+226*n+400*l) := by
        rw [hj,hf,h.hA,h.hB,h.hV,h.hp];ring
      _ = 0 := by rw [h.hb,hl];ring

set_option maxHeartbeats 1200000 in
lemma MinusRes.dvd {b l n p i J F A B V : ℤ} {T N : ℕ}
    (h : MinusRes (b : ZMod T) l n p i A B V)
    (ht : (T : ℤ) ∣ l^2) (hN : (N : ℤ) ∣ T) (hl : (N : ℤ) ∣ l)
    (hj : J=n*p-2*l^2-4*n*l+n^2) (hf : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2) :
    (N : ℤ) ∣ 3*A+i-V ∧
    (T : ℤ) ∣ -5*A-i+n^2+2*V ∧
    (T : ℤ) ∣ -2*A+n^2+2*n*l+V ∧
    (T : ℤ) ∣ 4*i+6*n^2+20*n*l+2*V ∧
    (T : ℤ) ∣ -n^3+n*J+4*l*J+n*V+F ∧
    (T : ℤ) ∣ 27*n^3-24*n*J-9*l*J+66*n*V+143*B-167*F+31*(2*l*V-3*n*A) := by
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (l^2) T).mpr ht
  have h1 := congrArg (fun t : ℤ => (t : ZMod T)) hj
  have h2 := congrArg (fun t : ℤ => (t : ZMod T)) hf
  push_cast at h0 h1 h2
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := h.zeros h0 h1 h2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have ha : (T : ℤ) ∣ 3*A+i-V-l*(2*b*l-2*n-l) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
      push_cast
      exact a0
    have hb := dvd_add (hN.trans ha) (dvd_mul_of_dvd_left hl (2*b*l-2*n-l))
    rwa [sub_add_cancel] at hb
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a1
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a2
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a3
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a4
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ T).mp
    push_cast
    exact a5

end TailAC

namespace TailAC

private lemma odd_two {x : ℤ} (h : Odd x) : (x : ZMod 2)=1 := by
  obtain ⟨k,hk⟩ := h
  have e : (2 : ℤ) ∣ x-1 := ⟨k,by linarith only [hk]⟩
  have f : ((x-1 : ℤ) : ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr e
  push_cast at f
  exact sub_eq_zero.mp f

private lemma odd_four {x : ℤ} (h : Odd x) : (x : ZMod 4)=1 ∨ (x : ZMod 4)=3 := by
  obtain ⟨k,hk⟩ := h
  rw [hk]
  push_cast
  exact (show ∀ t : ZMod 4, 2*t+1=1 ∨ 2*t+1=3 by decide) _

private lemma three_one {x : ℤ} (h : 3 ∣ x-1) : (x : ZMod 3)=1 := by
  have e : ((x-1 : ℤ) : ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  push_cast at e
  exact sub_eq_zero.mp e

private lemma i_nine {X U W n l i : ℤ}
    (hn : 3 ∣ n) (hw : 3 ∣ W) (hl : 3 ∣ l-1)
    (hi : X*U*i=n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2) :
    9 ∣ X*U*i-3 := by
  obtain ⟨N,hN⟩ := hn
  obtain ⟨M,hM⟩ := hw
  obtain ⟨k,hk⟩ := hl
  rw [hi,hM,hN,show l=1+3*k by omega]
  refine ⟨N^2+N*(1+3*k)+k*(2+3*k)+N*M*U^2+M^2*U^4,?_⟩
  ring

lemma three_res {a b X U W l n p i : ℤ}
    (ha : ¬ 3 ∣ a) (hb : 3 ∣ b-1) (hx : 3 ∣ X-1)
    (hl : 3 ∣ l-1) (hw : 3 ∣ W) (hn : 3 ∣ n)
    (hA : a^2+a+1=b*X*U) (hp : n*b=p+l*(a+X*U))
    (hi : X*U*i=n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2) :
    (3 ∣ p+1 ∧ 3 ∣ i-1) ∨ (3 ∣ p ∧ 3 ∣ U-1 ∧ 9 ∣ i-3) := by
  have h9 := i_nine hn hw hl hi
  obtain ⟨N,hN⟩ := hn
  obtain ⟨k,hk⟩ := hl
  obtain ⟨s,hs⟩ := hb
  have hpt : 3 ∣ p+a+X*U := by
    refine ⟨N*b-k*(a+X*U),?_⟩
    linarith only [hp,congrArg (fun t : ℤ => t*b) hN,
      congrArg (fun t : ℤ => t*(a+X*U)) hk]
  rcases (show 3 ∣ a-1 ∨ 3 ∣ a+1 by omega) with h|h
  · obtain ⟨u,hu⟩ := h
    have hz : X*U+3*s*(X*U)=3+9*(u+u^2) := by
      rw [show a=1+3*u by omega,show b=1+3*s by omega] at hA
      linarith only [hA]
    obtain ⟨v,hv⟩ : 3 ∣ X*U := by
      refine ⟨1+3*(u+u^2)-s*(X*U),?_⟩
      linarith only [hz]
    have hz9 : 9 ∣ X*U-3 := by
      refine ⟨u+u^2-s*v,?_⟩
      linarith only [hz,congrArg (fun t : ℤ => 3*s*t) hv]
    have hh := dvd_mul_of_dvd_left hz9 i
    rw [sub_mul] at hh
    exact .inl ⟨by omega,by omega⟩
  · obtain ⟨u,hu⟩ := h
    have hz : 3 ∣ X*U-1 := by
      refine ⟨3*u^2-u-s*X*U,?_⟩
      rw [show a=3*u-1 by omega,show b=1+3*s by omega] at hA
      linarith only [hA]
    have hu3 : 3 ∣ U-1 := by
      have hh := dvd_mul_of_dvd_left hx U
      rw [sub_mul,one_mul] at hh
      omega
    have hi3 : 3 ∣ i := by
      have hh := dvd_mul_of_dvd_left hz i
      rw [sub_mul,one_mul] at hh
      omega
    have hh : 9 ∣ X*U*i-i := by
      rw [← sub_one_mul]
      exact mul_dvd_mul hz hi3
    exact .inr ⟨by omega,hu3,by omega⟩

private lemma two_res {X U W l n p i J F : ℤ}
    (hx : Odd X) (hu : Odd U) (hw : Odd W) (hl : Odd l) (hn : Odd n) (hp : Odd p)
    (hi : X*U*i=n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2)
    (hj : J=n*p-2*l^2-4*n*l+n^2) (hf : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2) :
    (i : ZMod 2)=1 ∧ (J : ZMod 2)=0 ∧ (F : ZMod 2)=1 := by
  have hi' := congrArg (fun t : ℤ => (t : ZMod 2)) hi
  push_cast at hi'
  rw [odd_two hx,odd_two hu,odd_two hw,odd_two hl,odd_two hn,one_mul,one_mul] at hi'
  refine ⟨hi'.trans (by decide),?_,?_⟩
  · rw [hj]
    push_cast
    rw [odd_two hn,odd_two hp,odd_two hl]
    decide
  · rw [hf]
    push_cast
    rw [odd_two hn,odd_two hp,odd_two hl]
    decide

lemma PlusExact.pos {a b X U l n p v V : ℤ} {T : ℕ}
    (h : PlusExact a b X U l n p v V T)
    (hx : 0 < X) (hu : 0 < U) (hl : 0 < l) (hn : 0 < n) (hp : l ≤ p) :
    0 < v ∧ 0 < V := by
  have h1 : 0 < p^2 := pow_pos (hl.trans_le hp) _
  have h2 : 0 ≤ p*(p-l) := mul_nonneg (hl.trans_le hp).le (sub_nonneg.mpr hp)
  have hv : 0 < v := by
    by_contra! h0
    linarith only [h.v_eq,h1,h2,sq_nonneg (n-l),mul_pos hn (hl.trans_le hp),
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hl hx).le h0]
  refine ⟨hv,?_⟩
  by_contra! h0
  linarith only [h.V_eq,hv,mul_nonpos_of_nonneg_of_nonpos hx.le h0,
    mul_pos hu (show 0 < 3*p+n-l by omega)]

lemma MinusExact.pos {a b X U l n p v V : ℤ} {T : ℕ}
    (h : MinusExact a b X U l n p v V T)
    (hx : 0 < X) (hu : 0 < U) (hl : 0 < l) (hn : 0 < n) (hp : l ≤ p) :
    0 < v ∧ 0 < V := by
  have h2 : 0 ≤ p*(p-l) := mul_nonneg (hl.trans_le hp).le (sub_nonneg.mpr hp)
  have hv : 0 < v := by
    by_contra! h0
    linarith only [h.v_eq,h2,sq_nonneg n,sq_nonneg l,mul_pos hn hl,mul_pos hn (hl.trans_le hp),
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hl hx).le h0]
  refine ⟨hv,?_⟩
  by_contra! h0
  linarith only [h.V_eq,hv,mul_nonpos_of_nonneg_of_nonpos hx.le h0,
    mul_pos hu (show 0 < p+n by omega)]

private lemma nz2 {z : ℤ} (h : (z : ZMod 2) ≠ 0) : z ≠ 0 := by
  intro e
  exact h (by rw [e,Int.cast_zero])

private lemma nz3 {z : ℤ} (h : (z : ZMod 3) ≠ 0) : z ≠ 0 := by
  intro e
  exact h (by rw [e,Int.cast_zero])

private lemma nz4 {z : ℤ} (h : (z : ZMod 4) ≠ 0) : z ≠ 0 := by
  intro e
  exact h (by rw [e,Int.cast_zero])

lemma PlusExact.ne {a b X U W l n p i J F v V A B D G Q : ℤ} {T : ℕ}
    (h : PlusExact a b X U l n p v V T)
    (hx : Odd X) (hu : Odd U) (hw : Odd W) (hl : Odd l) (hn : Odd n) (hp : Odd p)
    (hi : X*U*i=n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2)
    (hj : J=n*p-2*l^2-4*n*l+n^2) (hf : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2)
    (hl3 : 3 ∣ l-1) (hn3 : 3 ∣ n)
    (hres : (3 ∣ p+1 ∧ 3 ∣ i-1) ∨ (3 ∣ p ∧ 3 ∣ U-1 ∧ 9 ∣ i-3))
    (hA : A=W*U*v) (hB : B=W*v^2) (hD : D=3*W*V)
    (hG : G=3*A-i+J+7*n^2+2*D) (hQ : Q=6*A-5*J+17*n^2-10*n*l+D) :
    i-2*J ≠ 0 ∧ G ≠ 0 ∧
    20*n*l+14*J-4*i-6*n^2+6*D ≠ 0 ∧
    n^3+n*J+10*l*J-n*D+2*F ≠ 0 ∧
    -5364*n^3+4768*n*J+1788*l*J+1194*n*D+689*B+7007*F+231*(2*l*D-9*n*A) ≠ 0 ∧
    v*X*G-28*l^3 ≠ 0 ∧ v*X*Q^2-400*l^5+4*Q*l^3 ≠ 0 := by
  obtain ⟨hi2,hj2,hf2⟩ := two_res hx hu hw hl hn hp hi hj hf
  have hn2 := odd_two hn
  have hp2 := odd_two hp
  have hl2 := odd_two hl
  have hx2 := odd_two hx
  have hu2 := odd_two hu
  have hw2 := odd_two hw
  have hv2 := congrArg (fun t : ℤ => (t : ZMod 2)) h.v_eq
  push_cast at hv2
  rw [hl2,hx2,hp2,hn2,one_mul,one_mul] at hv2
  replace hv2 : (v : ZMod 2)=1 := hv2.trans (by decide)
  have hV2 := congrArg (fun t : ℤ => (t : ZMod 2)) h.V_eq
  push_cast at hV2
  rw [hx2,hu2,hv2,hp2,hn2,hl2,one_mul] at hV2
  replace hV2 : (V : ZMod 2)=0 := hV2.trans (by decide)
  have hA2 : (A : ZMod 2)=1 := by
    rw [hA];push_cast;rw [hw2,hu2,hv2];decide
  have hB2 : (B : ZMod 2)=1 := by
    rw [hB];push_cast;rw [hw2,hv2];decide
  have hD2 : (D : ZMod 2)=0 := by
    rw [hD];push_cast;rw [hw2,hV2];decide
  have hG2 : (G : ZMod 2)=1 := by
    rw [hG];push_cast;rw [hA2,hi2,hj2,hn2,hD2];decide
  have hQ2 : (Q : ZMod 2)=1 := by
    rw [hQ];push_cast;rw [hA2,hj2,hn2,hl2,hD2];decide
  refine ⟨nz2 ?_,nz2 ?_,nz3 ?_,nz2 ?_,nz2 ?_,nz2 ?_,nz2 ?_⟩
  · push_cast;rw [hi2,hj2];decide
  · rw [hG2];decide
  · have n3 : (n : ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hn3
    have l3 := three_one hl3
    have j3 : (J : ZMod 3)=1 := by
      rw [hj];push_cast;rw [n3,l3,zero_mul];decide
    have d3 : (D : ZMod 3)=0 := by
      rw [hD];push_cast
      rw [show (3 : ZMod 3)=0 by decide,zero_mul,zero_mul]
    push_cast
    rw [n3,l3,j3,d3]
    rcases hres with h|h
    · rw [three_one h.2];decide
    · have i3 : (i : ZMod 3)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (show (3 : ℤ) ∣ i by omega)
      rw [i3];decide
  · push_cast;rw [hn2,hj2,hl2,hD2,hf2];decide
  · push_cast;rw [hn2,hj2,hl2,hD2,hf2,hB2,hA2];decide
  · push_cast;rw [hv2,hx2,hG2,hl2];decide
  · push_cast;rw [hv2,hx2,hQ2,hl2];decide

private lemma minus_four {l n p X v : ℤ} (hl : Odd l) (hn : Odd n)
    (hp : Odd p) (hx : Odd X) (hv : l*X*v=p^2+(n-l)*p+n^2+n*l+l^2) :
    (v : ZMod 4)=0 := by
  have h := congrArg (fun t : ℤ => (t : ZMod 4)) hv
  push_cast at h
  have he := (show ∀ l n p : ZMod 4, (l=1 ∨ l=3) → (n=1 ∨ n=3) → (p=1 ∨ p=3) →
      p^2+(n-l)*p+n^2+n*l+l^2=0 by decide) _ _ _ (odd_four hl) (odd_four hn) (odd_four hp)
  exact (show ∀ l X v : ZMod 4, (l=1 ∨ l=3) → (X=1 ∨ X=3) →
    l*X*v=0 → v=0 by decide) _ _ _ (odd_four hl) (odd_four hx) (h.trans he)

private lemma six_mul {z : ℤ} (h : 3 ∣ z-1) : 9 ∣ 6*z-6 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨2*w,?_⟩
  linarith only [hw]

private lemma minus_G {X U W l n p i v V A D G : ℤ} (hX : 3 ∣ X-1)
    (hl : 3 ∣ l-1) (hn : 3 ∣ n) (hw : 9 ∣ W-6)
    (hres : (3 ∣ p+1 ∧ 3 ∣ i-1) ∨ (3 ∣ p ∧ 3 ∣ U-1 ∧ 9 ∣ i-3))
    (hv : l*X*v=p^2+(n-l)*p+n^2+n*l+l^2)
    (hA : A=W*U*v) (hD : D=3*W*V) (hG : G= -5*A-i+n^2+2*D) : G ≠ 0 := by
  have hw3 : (3 : ℤ) ∣ W := by omega
  have hd9 : 9 ∣ D := by
    obtain ⟨s,hs⟩ := hw3
    exact ⟨s*V,by rw [hD,hs];ring⟩
  have hn9 : 9 ∣ n^2 := by rw [sq];exact mul_dvd_mul hn hn
  rcases hres with h|⟨hp,hu,hi⟩
  · have ha3 : 3 ∣ A := by
      rw [hA];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hw3 _) _
    omega
  have hv3 : 3 ∣ v-1 := by
    have hp3 : (p : ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hp
    have hn3 : (n : ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hn
    have h := congrArg (fun t : ℤ => (t : ZMod 3)) hv
    push_cast at h
    rw [three_one hX,three_one hl,hn3,hp3,one_mul,one_mul] at h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    rw [h];decide
  have h1 := dvd_mul_of_dvd_left hw (U*v)
  have h2 := dvd_mul_of_dvd_left (six_mul hu) v
  have h3 := six_mul hv3
  have ha9 : 9 ∣ A-6 := by
    rw [show A-6=(W-6)*(U*v)+(6*U-6)*v+(6*v-6) by rw [hA];ring]
    exact dvd_add (dvd_add h1 h2) h3
  omega

set_option maxHeartbeats 1200000 in
private lemma minus_K {n l p J F A B D : ℤ} (hn : Odd n) (hl : Odd l) (hp : Odd p)
    (hj : J=n*p-2*l^2-4*n*l+n^2) (hf : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2)
    (ha : (A : ZMod 4)=0) (hb : (B : ZMod 4)=0) :
    27*n^3-24*n*J-9*l*J+66*n*D+143*B-167*F+31*(2*l*D-3*n*A) ≠ 0 := by
  apply nz4
  rw [hj,hf]
  push_cast
  rw [ha,hb]
  exact (show ∀ n l p : ZMod 4, (n=1 ∨ n=3) → (l=1 ∨ l=3) → (p=1 ∨ p=3) →
      ∀ D : ZMod 4,
        let J := n*p-2*l^2-4*n*l+n^2
        let F := (p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2
        27*n^3-24*n*J-9*l*J+66*n*D+143*0-167*F+31*(2*l*D-3*n*0) ≠ 0
    by decide) _ _ _ (odd_four hn) (odd_four hl) (odd_four hp) _

lemma MinusExact.ne {a b X U W l n p i J F v V A B D G Q : ℤ} {T : ℕ}
    (h : MinusExact a b X U l n p v V T)
    (hx : Odd X) (hu : Odd U) (hw : Odd W) (hl : Odd l) (hn : Odd n) (hp : Odd p)
    (hi : X*U*i=n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2)
    (hj : J=n*p-2*l^2-4*n*l+n^2) (hf : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2)
    (hx3 : 3 ∣ X-1) (hl3 : 3 ∣ l-1) (hn3 : 3 ∣ n) (hw9 : 9 ∣ W-6)
    (hres : (3 ∣ p+1 ∧ 3 ∣ i-1) ∨ (3 ∣ p ∧ 3 ∣ U-1 ∧ 9 ∣ i-3))
    (hA : A=W*U*v) (hB : B=W*v^2) (hD : D=3*W*V)
    (hG : G= -5*A-i+n^2+2*D) (hQ : Q= -2*A+n^2+2*n*l+D) :
    i+2*n^2 ≠ 0 ∧ G ≠ 0 ∧ 3*A+i-D ≠ 0 ∧
    -n^3+n*J+4*l*J+n*D+F ≠ 0 ∧
    27*n^3-24*n*J-9*l*J+66*n*D+143*B-167*F+31*(2*l*D-3*n*A) ≠ 0 ∧
    v*X*G-4*l^3 ≠ 0 ∧ v*X*Q^2-16*l^5-36*Q*l^3 ≠ 0 := by
  obtain ⟨hi2,_,_⟩ := two_res hx hu hw hl hn hp hi hj hf
  have hn2 := odd_two hn
  have hp2 := odd_two hp
  have hl2 := odd_two hl
  have hx2 := odd_two hx
  have hu2 := odd_two hu
  have hw2 := odd_two hw
  have hv4 := minus_four hl hn hp hx h.v_eq
  have hv40 : 4 ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hv4
  have hv2 : (v : ZMod 2)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (show (2 : ℤ) ∣ v by omega)
  have hV2 := congrArg (fun t : ℤ => (t : ZMod 2)) h.V_eq
  push_cast at hV2
  rw [hx2,hu2,hv2,hp2,hn2,one_mul] at hV2
  replace hV2 : (V : ZMod 2)=0 := hV2.trans (by decide)
  have hA2 : (A : ZMod 2)=0 := by
    rw [hA];push_cast;rw [hw2,hu2,hv2];decide
  have hA4 : (A : ZMod 4)=0 := by
    rw [hA];push_cast;rw [hv4,mul_zero]
  have hB4 : (B : ZMod 4)=0 := by
    rw [hB];push_cast;rw [hv4,sq,zero_mul,mul_zero]
  have hD2 : (D : ZMod 2)=0 := by
    rw [hD];push_cast;rw [hw2,hV2];decide
  have hG2 : (G : ZMod 2)=0 := by
    rw [hG];push_cast;rw [hA2,hi2,hn2,hD2];decide
  have hw3 : (W : ZMod 3)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (show (3 : ℤ) ∣ W by omega)
  have hn' : (n : ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hn3
  have hl' := three_one hl3
  have hd' : (D : ZMod 3)=0 := by
    rw [hD];push_cast;rw [hw3,mul_zero,zero_mul]
  refine ⟨nz2 ?_,minus_G hx3 hl3 hn3 hw9 hres h.v_eq hA hD hG,nz2 ?_,
    nz3 ?_,minus_K hn hl hp hj hf hA4 hB4,?_,nz3 ?_⟩
  · push_cast;rw [hi2,hn2];decide
  · push_cast;rw [hA2,hi2,hD2];decide
  · rw [hj,hf]
    push_cast
    rw [hn',hl',hd']
    rcases hres with h|h
    · have hp0 : ((p+1 : ℤ) : ZMod 3)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h.1
      push_cast at hp0
      rw [eq_neg_of_add_eq_zero_left hp0]
      decide
    · have hp0 : (p : ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h.1
      rw [hp0]
      decide
  · obtain ⟨k,hk⟩ := hv40
    intro h0
    have h1 : k*X*G=l^3 := by rw [hk] at h0;linarith only [h0]
    have h2 := congrArg (fun t : ℤ => (t : ZMod 2)) h1
    push_cast at h2
    rw [hG2,hl2,mul_zero] at h2
    exact (by decide : (0 : ZMod 2) ≠ 1^3) h2
  · have hq3 : (Q : ZMod 3)=0 := by
      rw [hQ,hA]
      push_cast
      rw [hn',hl',hd',hw3]
      simp only [zero_mul,mul_zero]
      decide
    push_cast
    rw [hq3,hl']
    rw [sq,zero_mul,mul_zero]
    decide

end TailAC

namespace TailAC

lemma digit_mod {b u Z X N : ℤ} (h : u^2+u+1=b*Z) (hB : N ∣ b^2+b+1)
    (hx : N ∣ X^3) (hd : X ∣ u-b) (hz : X ∣ Z) :
    N ∣ 3*((3-Z)*u-3*b-2*Z+Z^2) := by
  let d := u-b
  let D := 2*b+1
  let B := b^2+b+1
  let F := (3-Z)*u-3*b-2*Z+Z^2
  have ht : D*F = B*(Z^2-3-Z-2*d^2-2*b*Z+B)+d^2*(Z+d^2-2*b*Z) := by
    unfold D F B d
    linear_combination (3-Z+(2*b+1)*(u-b)+b*Z-(b^2+b+1)-(u-b)^2)*h
  have hD : N ∣ D*F := by
    rw [ht]
    apply dvd_add (dvd_mul_of_dvd_left hB _)
    apply hx.trans
    rw [show X^3=X^2*X by ring]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hd 2)
      (dvd_sub (dvd_add hz (hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))))
        (dvd_mul_of_dvd_right hz _))
  change N ∣ 3*F
  rw [show 3*F = B*(4*F)-D*(D*F) by unfold B D;ring]
  exact dvd_sub (dvd_mul_of_dvd_left hB _) (dvd_mul_of_dvd_right hD _)

lemma digit_ne {a b Z : ℤ} (hz : 20 ≤ Z) (hA : a^2+a+1=b*Z) :
    (3-Z)*(-a-1)-3*b-2*Z+Z^2 ≠ 0 := by
  intro he
  let M := Z^2+3*Z-9
  let N := 6*a+(3+3*Z-Z^2)
  have h : N^2=M^2+36*(Z-3) := by
    unfold M N
    linear_combination 36*hA-12*Z*he
  have hM : 0 < M := by unfold M;nlinarith only [hz]
  have hl : M^2 < N^2 := by linarith only [h,hz]
  have hu : N^2 < (M+1)^2 := by
    have hh : 36*(Z-3) < 2*M+1 := by unfold M;nlinarith only [hz]
    linarith only [h,hh]
  have hN : M < N ∨ N < -M := by
    by_contra! ht
    linarith only [hl,mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  rcases hN with hN|hN
  · nlinarith only [hu,hM,show M+1 ≤ N by omega]
  · nlinarith only [hu,hM,show M+1 ≤ -N by omega]

lemma third_bound {X Z i : ℕ} (hq : 7 ≤ q) (pq : q.Prime) (ha : 11 ≤ a)
    (hab : a < b) (hz : 20 ≤ Z) (hza : Z ≤ a) (hb : b ≤ a*Z)
    (hA : row a=b*Z) (hB : q^i ∣ row b) (hx : q^i ∣ X^3) (hzx : X ∣ Z)
    (hroot : X ∣ b-a ∨ X ∣ a+b+1) : q^i ≤ 10*a*Z := by
  have hA' : (a:ℤ)^2+a+1=b*Z := by exact_mod_cast hA
  have hB' : (q^i:ℤ) ∣ (b:ℤ)^2+b+1 := by exact_mod_cast hB
  have hp : (q^i).Coprime 3 := (pq.coprime_iff_not_dvd.mpr (fun h =>
    False.elim (by have := Nat.le_of_dvd (by decide : 0 < 3) h;omega))).pow_left _
  have hcost : ∀ u : ℤ, u^2+u+1=b*(Z:ℤ) → (X:ℤ) ∣ u-b →
      (3-(Z:ℤ))*u-3*b-2*Z+Z^2 ≠ 0 → -(a:ℤ)-1 ≤ u → u ≤ a → q^i ≤ 10*a*Z := by
    intro u h hd hn hl hu
    let F := (3-(Z:ℤ))*u-3*b-2*Z+Z^2
    have hm : (q^i:ℤ) ∣ 3*F := digit_mod h hB' (by exact_mod_cast hx) hd
      (by exact_mod_cast hzx)
    have hm' : q^i ∣ 3*F.natAbs := by
      rw [show (3:ℕ)=(3:ℤ).natAbs by rfl,← Int.natAbs_mul,← Int.natCast_dvd_natCast,Int.dvd_natAbs]
      exact_mod_cast hm
    apply le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (hp.dvd_of_dvd_mul_left hm'))
    have h1 : (b:ℤ) ≤ a*(Z:ℤ) := by exact_mod_cast hb
    have h2 : (Z:ℤ) ≤ a := by exact_mod_cast hza
    have h3 : (20:ℤ) ≤ Z := by exact_mod_cast hz
    have h4 : (11:ℤ) ≤ a := by exact_mod_cast ha
    have h5 : -(10*(a:ℤ)*Z) ≤ F ∧ F ≤ 10*(a:ℤ)*Z := by
      unfold F
      constructor <;> nlinarith only [h1,h2,h3,h4,hl,hu,show (0:ℤ) ≤ b by omega]
    have h6 : |F| ≤ ((10*a*Z : ℕ) : ℤ) := by push_cast;exact abs_le.mpr h5
    rw [abs_le] at h6
    omega
  rcases hroot with h|h
  · refine hcost a hA' ?_ ?_ (by omega) le_rfl
    · have hd := Int.ofNat_dvd.mpr h
      rw [Int.ofNat_sub hab.le] at hd
      exact (dvd_neg.mpr hd).trans (by rw [neg_sub])
    · have h1 : (a:ℤ) < b := by exact_mod_cast hab
      have h2 : (Z:ℤ) ≤ a := by exact_mod_cast hza
      have h3 : (20:ℤ) ≤ Z := by exact_mod_cast hz
      nlinarith only [h1,h2,h3]
  · refine hcost (-(a:ℤ)-1) (by linarith only [hA']) ?_
      (digit_ne (by omega) hA') le_rfl (by omega)
    have hd : (X:ℤ) ∣ (a:ℤ)+b+1 := by exact_mod_cast h
    rw [show -(a:ℤ)-1-b=-(a+b+1:ℤ) by ring]
    exact dvd_neg.mpr hd

end TailAC

namespace TailAC

lemma digit_three {Z n l F : ℕ} (ha : ¬ 3 ∣ a) (hb : 3 ∣ b-1) (hb0 : 1 ≤ b)
    (hA : row a=b*Z) (hF : 3 ∣ F)
    (hn : l*(1+Z+Z^2+a*(2+Z))+F=a^2*n) : 3 ∣ n := by
  have ha' : (a:ZMod 3) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hb' : (b:ZMod 3) = 1 := by
    rw [← (Nat.cast_one (R:=ZMod 3)), ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' hb0).mpr hb).symm
  unfold row at hA
  have h := congrArg (fun t : ℕ => (t:ZMod 3)) hA
  have h' := congrArg (fun t : ℕ => (t:ZMod 3)) hn
  push_cast at h h'
  rw [hb'] at h
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hF] at h'
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  exact (show ∀ A Z L N : ZMod 3, A ≠ 0 → A^2+A+1=1*Z →
    L*(1+Z+Z^2+A*(2+Z))+0=A^2*N → N=0 by decide) _ _ _ _ ha' h h'

lemma digit_small {Z n l F : ℕ} (ha : 512 ≤ a) (hz : Z ≤ a) (hl : 1 ≤ l)
    (hF : 512*F ≤ a^2) (hn : l*(1+Z+Z^2+a*(2+Z))+F=a^2*n) :
    100*n ≤ 201*l := by
  have ha0 : 0 < a := by omega
  have hh : 512*(1+Z+Z^2+a*(2+Z)) ≤ 1028*a^2 := by
    linarith only [Nat.pow_le_pow_left hz 2,Nat.mul_le_mul_left a hz,
      Nat.mul_le_mul_left a ha,ha,hz]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 512*a^2 by positivity)
  linarith only [congrArg (fun t => 512*t) hn,Nat.mul_le_mul_left l hh,hF,
    Nat.mul_le_mul_right (a^2) hl,Nat.zero_le (l*a^2)]

lemma low {X Y W U Z : ℕ} (ha : ¬ 3 ∣ a) (hb : 3 ∣ b-1) (hb0 : 1 ≤ b)
    (hy : 0 < Y) (hw : 0 < W) (hu : 0 < U) (h3 : 3 ∣ W) (hzy : Z=X*U)
    (hz : Z ≤ a) (hA : row a=b*Z)
    (hbad : 2^42*Y^2*U*W^5 < X^4)
    (hdiv : a^2 ∣ Y*(1+Z+Z^2+a*(2+Z))+W*X*U^2) (hcp : (a^2).Coprime Y)
    (hd : Y ∣ X) : False := by
  have hx : 512*W ≤ X := by
    have h0 : 512^4*W^4 ≤ 2^42*Y^2*U*W^5 := by
      have h1 : 512^4 ≤ 2^42*Y^2*U := (show 512^4 ≤ 2^42 by decide).trans
        ((Nat.le_mul_of_pos_right _ (pow_pos hy _)).trans (Nat.le_mul_of_pos_right _ hu))
      exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right hw (by decide))
    by_contra! h
    have h1 := Nat.pow_le_pow_left h.le 4
    rw [mul_pow] at h1
    exact hbad.not_ge (h1.trans h0)
  have ha0 : 512 ≤ a := (Nat.le_mul_of_pos_right 512 hw).trans
    (hx.trans ((Nat.le_mul_of_pos_right X hu).trans (hzy ▸ hz)))
  obtain ⟨y,hxy⟩ := hd
  have hyx : y ≤ X := hxy.symm ▸ Nat.le_mul_of_pos_left _ hy
  let F := W*y*U^2
  have hF : 512*F ≤ a^2 := by
    unfold F
    have h1 := Nat.mul_le_mul_right (U^2) (Nat.mul_le_mul hx hyx)
    rw [hzy] at hz
    linarith only [h1,Nat.pow_le_pow_left hz 2]
  have hdiv' : a^2 ∣ Y*(1*(1+Z+Z^2+a*(2+Z))+F) := by
    rw [mul_add,one_mul,show Y*F=W*X*U^2 by unfold F;rw [hxy];ring]
    exact hdiv
  obtain ⟨n,hn⟩ := hcp.dvd_of_dvd_mul_left hdiv'
  have h1 := digit_three ha hb hb0 hA
    (show 3 ∣ F from dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _) hn
  have h2 := digit_small ha0 hz (by decide : 1 ≤ 1) hF hn
  have hn0 : n ≠ 0 := by intro h;rw [h,mul_zero] at hn;omega
  omega

end TailAC

namespace TailAC

lemma difficult {X R D H E Y L M U : ℕ}
    (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b)
    (hy : 0 < Y) (hu : 0 < U) (hm : 0 < M) (hl : 0 < L)
    (hd : 0 < D) (he : 0 < E) (hh : 0 < H) (hc : c+1=H*E)
    (hg : H*L ≤ D) (hi : Y*X*R ≤ D*E)
    (hst : b*D*E ≤ 4*q*s*X*R) (hA : row a=b*X*U) (hB : row b=R*M)
    (bad : ¬ Bound a b c q s) :
    2^42*Y^2*U*(L*M)^5 < X^4 := by
  by_contra! h
  have hb : 0 < b := by omega
  have ha0 : 0 < a := by omega
  have h1 : b*X*U ≤ 2*a^2 := hA.symm.le.trans (row_bound (by omega)).le
  have h2 : R*M ≤ 2*b^2 := hB.symm.le.trans (row_bound (by omega)).le
  have h3 : X^5*R^5 ≤ 2^48*a^2*b^9*Y^2*L^5 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b*U*M^5 by positivity)
    calc
      _ = X^4*(b*X*U)*(R*M)^5 := by ring
      _ ≤ (2^42*Y^2*U*(L*M)^5)*(2*a^2)*(2*b^2)^5 :=
        Nat.mul_le_mul (Nat.mul_le_mul h h1) (Nat.pow_le_pow_left h2 _)
      _ = _ := by ring
  have hcost : H^5*X^7*R^7 ≤ 2^48*a^2*b^9*E^2*D^7 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Y^2*L^5 by positivity)
    calc
      _ = (X^5*R^5)*(H*L)^5*(Y*X*R)^2 := by ring
      _ ≤ (2^48*a^2*b^9*Y^2*L^5)*D^5*(D*E)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 (Nat.pow_le_pow_left hg 5)) (Nat.pow_le_pow_left hi 2)
      _ = _ := by ring
  apply bad
  have hconst : 4^7*2^48 ≤ 2^7*q^21 :=
    (show 4^7*2^48 ≤ 2^7*7^21 by decide).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
  unfold Bound
  refine lt_of_lt_of_le (Nat.pow_lt_pow_left (show c < H*E by omega) (by decide : 5 ≠ 0)) ?_
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H*b^7*D^7*E^2 by positivity)
  linarith only [Nat.mul_le_mul_left (H^6) (Nat.pow_le_pow_left hst 7),
    Nat.mul_le_mul_left (H*(4*q*s)^7) hcost,
    Nat.mul_le_mul_right (H*b^9*D^7*E^2*a^2*q^7*s^7) hconst]

end TailAC

namespace TailAC

structure Raw (a b q α β η U L M : ℕ) : Prop where
  pa : a.Prime
  pb : b.Prime
  pq : q.Prime
  oa : Odd a
  ob : Odd b
  oq : Odd q
  ha : 11 ≤ a
  hab : a < b
  hq : 7 ≤ q
  h3 : 3 ∣ q-1
  hb3 : 3 ∣ b-1
  haq : a.Coprime q
  hu : 0 < U
  hl : 0 < L
  hm : 0 < M
  hol : Odd L
  hl3 : 3 ∣ L+1
  hz : q^α*U ≤ a
  hA : row a=b*q^α*U
  hB : row b=q^β*M
  hdiv : a^2 ∣ q^η*(1+q^α*U+(q^α*U)^2+a*(2+q^α*U))+L*M*q^α*U^2
  gap : 2^42*(q^η)^2*U*(L*M)^5 < (q^α)^4

end TailAC

set_option maxHeartbeats 1800000 in
theorem Data.tail_raw (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) :
    ∃ α β η U L M : ℕ, TailAC.Raw a b q α β η U L M := by
  obtain ⟨_,_,haC⟩ := d.tail_only bad hc ht
  have hbA := (d.b_return bad hc).resolve_right (d.tail_no_bC bad hc ht)
  obtain ⟨v,hS⟩ := hc
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let V := (q-1)*v
  have hq := d.large_q bad
  have hab := d.ab
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let H := q^γ
  let E := (c+1)/H
  let X := q^α
  let R := q^β
  let I := q * tailQ q s * X * R
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hp : 0 < H := pow_pos d.pq.pos _
  have hxa : q^α ∣ row a := Nat.ordProj_dvd _ _
  have hrb : q^β ∣ row b := Nat.ordProj_dvd _ _
  have hY : q^(e+1) = H*I := d.high_exact
  have ha11 := d.tail_eleven bad
  have hv6 : 6 ≤ V := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hv : 2 ≤ V := by omega
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V;ring
  have hc : c ∣ sig (q^e) := ⟨v,hS⟩
  have hγ : 4*γ ≤ e := geometric_valuation d.pq d.oq d.even d.oc hc
  obtain ⟨he,hh,_⟩ := d.geo_inputs hv hz (show (c+1).factorization q ≤ e by change 4*(c+1).factorization q ≤ e at hγ;omega)
  change 2 ≤ E at he
  have hy : I ≤ V*E ∧ V*E ≤ 2*I := by
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc, mul_comm H V, mul_assoc, ← hE, mul_comm]
    have h2 : H*I = 1+c*V := hY.symm.trans hz
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hp
      rw [h1,h2];linarith only [hv]
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [h1,h2,Nat.le_mul_of_pos_left V d.pc.pos]
  have hh' : H ∣ V-1 := hh
  obtain ⟨L,hL⟩ := hh'
  have hL0 : 0 < L := by by_contra! h;rw [show L=0 by omega,mul_zero] at hL;omega
  have hve : I+L = V*E := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc,mul_comm H V,mul_assoc,← hE,mul_comm]
    have h2 := hY.symm.trans hz
    rw [h1,mul_add,h2]
    linarith only [show V = 1+H*L by omega]
  have haH := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right γ
  have hCH : (c+1)/2 ∣ H*E := by
    rw [← hE]
    exact Nat.div_dvd_of_dvd (by obtain ⟨i,hi⟩ := d.oc;exact ⟨i+1,by omega⟩)
  have ha2E : a^2 ∣ E := (haH.pow_left 2).dvd_of_dvd_mul_left (haC.trans hCH)
  have hq3 := d.q_mod_three bad
  have h3 : 3 ∣ b-1 := by
    have hrow : sig (a^2) = row a := by
      rw [sig_pp d.pa]
      simp [Finset.sum_range_succ,row]
      ring
    rw [← hrow] at hbA
    exact (prime_index d.pa d.pb (by decide) hbA).resolve_left (by omega)
  have hol : Odd L := by
    have hh : Odd (H*L) := by
      rw [← hL]
      have ev : Even V := by
        obtain ⟨i,hi⟩ := d.oq
        exact (show Even (q-1) from ⟨i,by omega⟩).mul_right _
      obtain ⟨r,hr⟩ := ev
      exact ⟨r-1,by omega⟩
    exact hh.of_dvd_nat (dvd_mul_left _ _)
  have hl3 : 3 ∣ L+1 := by
    have hV3 : 3 ∣ V := dvd_mul_of_dvd_left hq3 _
    have hq' : q ≡ 1 [MOD 3] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hq3).symm
    have hh' : H ≡ 1 [MOD 3] := by simpa only [one_pow] using hq'.pow γ
    have h : V ≡ L+1 [MOD 3] := by
      rw [show V=H*L+1 by omega]
      simpa only [one_mul] using (hh'.mul_right L).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (h.symm.trans hV3.modEq_zero_nat)
  have hbq := (Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne'
  obtain ⟨U,hA⟩ := (hbq.pow_right α).mul_dvd_of_dvd_of_dvd hbA hxa
  obtain ⟨M,hB⟩ := hrb
  have hu : 0 < U := by
    by_contra! h
    rw [show U=0 by omega,mul_zero] at hA
    unfold row at hA;omega
  have hm : 0 < M := by
    by_contra! h
    rw [show M=0 by omega,mul_zero] at hB
    unfold row at hB;omega
  have hza : X*U ≤ a := by
    by_contra! h
    change row a=b*X*U at hA
    unfold row at hA
    linarith only [hA,Nat.mul_le_mul (show a+1 ≤ b from hab) (show a+1 ≤ X*U from h),ha11]
  let η := 1+(sig s).factorization q
  have hη : I=q^η*q^α*q^β := by unfold I η X R tailQ;rw [pow_add,pow_one]
  have hdv : a^2 ∣ q^η*q^α*q^β+L := by
    rw [← hη,hve]
    exact dvd_mul_of_dvd_right ha2E _
  have hdiv := TailA.scale_divisor hA hB hdv
  have hbt := hbq.pow_right ((sig s).factorization q)
  have htq : b*tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
    (hbt.mul_dvd_of_dvd_of_dvd ht (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hst : b*V*E ≤ 4*q*s*X*R := by
    have h' := Nat.mul_le_mul_left b hy.2
    unfold I at h'
    linarith only [h',Nat.mul_le_mul_right (2*q*X*R) htq]
  refine ⟨α,β,η,U,L,M,d.pa,d.pb,d.pq,d.oa,d.ob,d.oq,ha11,hab,hq,hq3,h3,
    (Nat.coprime_primes d.pa d.pq).mpr d.qa.ne',hu,hL0,hm,hol,hl3,hza,hA,hB,hdiv,?_⟩
  exact TailAC.difficult hq ha11 hab (pow_pos d.pq.pos η) hu hm hL0 (by omega)
    (show 0 < E by omega) hp hE (by rw [← hL];omega)
    (by rw [← hη];exact hy.1) hst hA hB bad

namespace TailAC

lemma mod_nine {R L M : ℕ} (hb0 : 1 ≤ b) (hb3 : 3 ∣ b-1)
    (hB : row b=R*M) (hR : R ≡ 1 [MOD 3]) (hL : 3 ∣ L+1) :
    3 ∣ M ∧ (9:ℤ) ∣ (L:ℤ)*M-6 := by
  obtain ⟨k,hk⟩ := hb3
  have hb : b=3*k+1 := by omega
  have hB3 : row b=3*(3*k^2+3*k+1) := by unfold row;rw [hb];ring
  have h1 : 3 ∣ M := by
    have h2 : 3 ∣ R*M := by rw [← hB,hB3];exact dvd_mul_right _ _
    have h3 : ¬3 ∣ R := by
      intro h
      have he := h.modEq_zero_nat.symm.trans hR
      exact (by decide : ¬ (0:ℕ) ≡ 1 [MOD 3]) he
    exact ((show Nat.Prime 3 by decide).dvd_mul.mp h2).resolve_left h3
  refine ⟨h1,?_⟩
  obtain ⟨v,hv⟩ := h1
  obtain ⟨u,hu⟩ := Nat.modEq_iff_dvd.mp hR.symm
  obtain ⟨l,hl⟩ := hL
  have h : (R:ℤ)*M=3*(3*(k:ℤ)^2+3*k+1) := by exact_mod_cast hB.symm.trans hB3
  have hv' : (M:ℤ)=3*v := by exact_mod_cast hv
  have hl' : (L:ℤ)+1=3*l := by exact_mod_cast hl
  push_cast at hu
  refine ⟨(l:ℤ)*v+u*v-k^2-k-1,?_⟩
  rw [hv'] at h ⊢
  linarith only [h,congrArg (fun z : ℤ => z*(3*v)) hl',congrArg (fun z : ℤ => z*(3*v)) hu]

lemma invariant {X l W U Z n : ℕ} (hx : 0 < X) (hl : 0 < l) (hw : 0 < W)
    (hu : 0 < U) (hz : Z=X*U) (hza : Z ≤ a)
    (hg : 2^42*l^2*U*W^5 < X^2) (hA : row a=b*Z)
    (hn : l*(1+Z+Z^2+a*(2+Z))+W*U^2=a^2*n) :
    2^21*l*W ≤ X ∧ 100*n ≤ 201*l ∧ U ≤ 16*l^2 ∧
      ∃ p i, l ≤ p ∧ 0 < i ∧ n*b=p+l*(a+Z) ∧
        Z*i=n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2 := by
  have hx' : 2^21*l*W ≤ X := by
    have h1 : (2^21*l*W)^2 ≤ 2^42*l^2*U*W^5 := by
      rw [mul_pow,mul_pow,← pow_mul]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hu) (Nat.pow_le_pow_right hw (by decide))
    by_contra! h
    exact hg.not_ge ((Nat.pow_le_pow_left h.le 2).trans h1)
  have hz0 : 0 < Z := by rw [hz];positivity
  have h0 : 512*W ≤ X := (Nat.mul_le_mul_right _ ((show 512 ≤ 2^21 by decide).trans
    (Nat.le_mul_of_pos_right _ hl))).trans hx'
  have ha : 512 ≤ a := (Nat.le_mul_of_pos_right 512 hw).trans
    (h0.trans ((Nat.le_mul_of_pos_right X hu).trans (hz ▸ hza)))
  have hF : 512*(W*U^2) ≤ a^2 := by
    rw [hz] at hza
    linarith only [Nat.pow_le_pow_left hza 2,Nat.mul_le_mul_right (U^2) h0,
      Nat.mul_le_mul_right (U^2) (show X ≤ X^2 by nlinarith only [hx])]
  have hn' := digit_small ha hza hl hF hn
  have hi := TailA.scale_norm hA hn
  let R := n^2+3*n*l+3*l^2
  have hd : U ∣ R := by
    have h1 : U ∣ Z := by rw [hz];exact dvd_mul_left _ _
    have h2 : U ∣ W*U^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h2 n)).mp
      ((Nat.dvd_add_left (h2.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp (h1.trans hi))
  have hu' : U ≤ 16*l^2 := by
    apply le_trans (Nat.le_of_dvd (by unfold R;positivity) hd)
    unfold R
    linarith only [Nat.pow_le_pow_left hn' 2,Nat.mul_le_mul_right l hn',Nat.zero_le (l^2)]
  obtain ⟨i,hi⟩ := hi
  have hi0 : 0 < i := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hi
    exact (show 0 < n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2 by positivity).ne' hi)
  have hp : l+l*(a+Z) ≤ n*b := by
    apply Nat.le_of_mul_le_mul_right _ hz0
    unfold row at hA
    linarith only [congrArg (fun t => n*t) hA,hn,Nat.zero_le n,Nat.zero_le (a*n),
      Nat.zero_le l,Nat.zero_le (a*l),Nat.zero_le (W*U^2)]
  obtain ⟨p,hp'⟩ := Nat.exists_eq_add_of_le
    (show l*(a+Z) ≤ n*b by omega)
  exact ⟨hx',hn',hu',p,i,by omega,hi0,by omega,hi.symm⟩

end TailAC

namespace TailAC

structure Seed (a b q α β k U W M n p i : ℕ) : Prop where
  pq : q.Prime
  oq : Odd q
  hq : 7 ≤ q
  hq3 : 3 ∣ q-1
  ha3 : ¬ 3 ∣ a
  hb3 : 3 ∣ b-1
  ha : 11 ≤ a
  hab : a < b
  hu : 0 < U
  hm : 0 < M
  hmw : M ≤ W
  hw3 : 3 ∣ W
  hw9 : (9:ℤ) ∣ (W:ℤ)-6
  ou : Odd U
  ow : Odd W
  on' : Odd n
  op : Odd p
  hn3 : 3 ∣ n
  hn : 3 ≤ n
  hp : q^k ≤ p
  hi : 0 < i
  hA : row a=b*(q^α*U)
  hB : row b=q^β*M
  hza : q^α*U ≤ a
  he : q^k*(1+q^α*U+(q^α*U)^2+a*(2+q^α*U))+W*U^2=a^2*n
  he' : n*b=p+q^k*(a+q^α*U)
  hi' : q^α*U*i=n^2+3*n*q^k+3*(q^k)^2+n*(W*U^2)+(W*U^2)^2
  gap : 2^42*(q^k)^2*U*W^5 < (q^α)^2
  big : 2^21*q^k*W ≤ q^α
  small : 100*n ≤ 201*q^k
  u16 : U ≤ 16*(q^k)^2

lemma Raw.seed {α β η U L M : ℕ} (d : Raw a b q α β η U L M) :
    ∃ k n p i, Seed a b q α β k U (L*M) M n p i := by
  have ha3 : ¬ 3 ∣ a := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pa).mp h
    have := d.ha
    omega
  have hb0 : 1 ≤ b := d.pb.pos
  have hr : q^β ≡ 1 [MOD 3] := by
    have hq' : q ≡ 1 [MOD 3] :=
      ((Nat.modEq_iff_dvd' (show 1 ≤ q from d.pq.pos)).mpr d.h3).symm
    simpa only [one_pow] using hq'.pow β
  obtain ⟨hm3,hw9⟩ := mod_nine hb0 d.hb3 d.hB hr d.hl3
  have hw3 : 3 ∣ L*M := dvd_mul_of_dvd_right hm3 _
  have hA : row a=b*(q^α*U) := d.hA.trans (mul_assoc _ _ _)
  have hx := pow_pos d.pq.pos α
  have hw := Nat.mul_pos d.hl d.hm
  have haη : α < η := by
    by_contra! h
    exact low ha3 d.hb3 hb0 (pow_pos d.pq.pos η) hw d.hu hw3 rfl d.hz hA
      d.gap d.hdiv ((d.haq.pow_left 2).pow_right η) (pow_dvd_pow q h)
  let k := η-α
  have hy : q^η=q^k*q^α := by rw [← pow_add, Nat.sub_add_cancel haη.le]
  have hg : 2^42*(q^k)^2*U*(L*M)^5 < (q^α)^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((q^α)^2))
    have h := d.gap
    rw [hy] at h
    linarith only [h]
  have hd : a^2 ∣ q^α*(q^k*(1+q^α*U+(q^α*U)^2+a*(2+q^α*U))+L*M*U^2) := by
    have h := d.hdiv
    rw [hy] at h
    convert h using 1
    ring
  obtain ⟨n,he⟩ := ((d.haq.pow_left 2).pow_right α).dvd_of_dvd_mul_left hd
  have hn3 := digit_three ha3 d.hb3 hb0 hA (dvd_mul_of_dvd_left hw3 (U^2)) he
  obtain ⟨h1,h2,h3,p,i,hp,hi,hp',hi'⟩ :=
    invariant hx (pow_pos d.pq.pos k) hw d.hu rfl d.hz hg hA he
  have ou := (row_odd d.oa).of_dvd_nat
    (show U ∣ row a by rw [d.hA];exact dvd_mul_left _ _)
  have ow := d.hol.mul ((row_odd d.ob).of_dvd_nat
    (show M ∣ row b by rw [d.hB];exact dvd_mul_left _ _))
  have oz : Odd (q^α*U) := d.oq.pow.mul ou
  have on' : Odd n := by
    have h1' : Even (1+q^α*U+(q^α*U)^2+a*(2+q^α*U)) :=
      by rw [add_assoc (1+q^α*U)];exact (odd_one.add_odd oz).add (oz.pow.add_odd (d.oa.mul (even_two.add_odd oz)))
    have h2' : Odd (a^2*n) := he ▸ ((h1'.mul_left _).add_odd (ow.mul ou.pow))
    exact h2'.of_dvd_nat (dvd_mul_left _ _)
  have op : Odd p := by
    have h1' : Odd (p+q^k*(a+q^α*U)) := hp' ▸ on'.mul d.ob
    obtain ⟨r,hr⟩ := h1'
    obtain ⟨s,hs⟩ := (d.oa.add_odd oz).mul_left (q^k)
    exact ⟨r-s,by omega⟩
  have hn : 3 ≤ n := Nat.le_of_dvd (by obtain ⟨r,hr⟩ := on';omega) hn3
  exact ⟨k,n,p,i,d.pq,d.oq,d.hq,d.h3,ha3,d.hb3,d.ha,d.hab,d.hu,d.hm,
    Nat.le_mul_of_pos_left _ d.hl,hw3,hw9,ou,ow,on',op,hn3,hn,hp,hi,hA,d.hB,d.hz,
    he,hp',hi',hg,h1,h2,h3⟩

end TailAC

namespace TailAC

lemma prelim {Z X U l W n p : ℕ}
    (hl : 0 < l) (hu : 0 < U) (hw : 0 < W) (hza : Z ≤ a) (hz : Z=X*U)
    (hA : row a=b*Z) (hn : 3 ≤ n) (hn' : 100*n ≤ 201*l)
    (he : l*(1+Z+Z^2+a*(2+Z))+W*U^2=a^2*n)
    (he' : n*b=p+l*(a+Z))
    (hbig : 2^21*l*W ≤ X) (hu' : U ≤ 16*l^2) :
    1024*W*U ≤ l*X ∧ a^2*n ≤ 6*l*a*Z ∧ b ≤ 4*l*a ∧ b ≤ a*Z ∧ a*p ≤ 6*l*b := by
  have hz' : 2^21*l ≤ Z := (Nat.le_mul_of_pos_right _ hw).trans (hbig.trans
    ((Nat.le_mul_of_pos_right X hu).trans hz.ge))
  have hZ : 512 ≤ Z := by omega
  have ha : 512 ≤ a := hZ.trans hza
  have ha0 : 0 < a := by omega
  have hz0 : 0 < Z := by omega
  have hwu : 1024*W*U ≤ l*X := by
    linarith only [Nat.mul_le_mul_left l hbig,Nat.mul_le_mul_left W hu',Nat.zero_le (W*l^2)]
  have hD : 1024*(W*U^2) ≤ l*Z := by rw [hz];linarith only [Nat.mul_le_mul_right U hwu]
  have hA' : a^2 ≤ b*Z ∧ b*Z ≤ 2*a^2 := by
    unfold row at hA
    constructor <;> nlinarith only [hA,ha]
  have he1 : a^2*n ≤ 6*l*a*Z := by
    have h : 1+Z+Z^2+a*(2+Z) ≤ 5*a*Z := by nlinarith only [hza,hZ,ha]
    linarith only [he,hD,Nat.mul_le_mul_left l h,Nat.mul_le_mul_right (l*Z) ha,Nat.zero_le (l*Z)]
  have hb : b ≤ 4*l*a := by
    apply Nat.le_of_mul_le_mul_right _ hz0
    have h : a^2*3 ≤ a^2*n := Nat.mul_le_mul_left _ hn
    linarith only [h,hA'.2,he1]
  refine ⟨hwu,he1,hb,?_,?_⟩
  · linarith only [hb,Nat.mul_le_mul_left a (show 4*l ≤ Z by omega)]
  have hZp : Z*p=l*(1+Z+2*a)+W*U^2+n*(a+1) := by
    unfold row at hA
    linarith only [he,congrArg (fun x => n*x) hA,congrArg (fun x => Z*x) he']
  have hZp' : Z*p ≤ 6*l*a := by
    linarith only [hZp,hD,Nat.mul_le_mul_left l hza,Nat.mul_le_mul_left l ha,
      Nat.mul_le_mul_right (a+1) hn',Nat.zero_le l]
  apply Nat.le_of_mul_le_mul_right _ hz0
  linarith only [Nat.mul_le_mul_left a hZp',Nat.mul_le_mul_left l hA'.1]

lemma first_lift {a b X U l n p : ℤ} (hB : l*X ∣ b^2+b+1)
    (hp : n*b=p+l*(a+X*U)) (hroot : X ∣ a-b ∨ X ∣ -a-1-b)
    (hl : 0 < l) (hn : 0 < n) (hp' : l ≤ p) :
    l*X ≤ p^2+n*p+n^2+n*l+l^2 := by
  obtain ⟨m,hm⟩ := hB
  rcases hroot with ⟨w,hw⟩|⟨w,hw⟩
  · have hpr : p=(n-l)*b-l*X*(U+w) := by
      rw [show a=b+X*w by linarith only [hw]] at hp
      linarith only [hp]
    have h : l*X ∣ p^2+(n-l)*p+n^2-2*n*l+l^2 := by
      refine ⟨(n-l)^2*m-(n-l)*(2*b+1)*(U+w)+l*X*(U+w)^2,?_⟩
      rw [hpr]
      linarith only [congrArg (fun t : ℤ => (n-l)^2*t) hm]
    have hp0 : 0 < p^2+(n-l)*p+n^2-2*n*l+l^2 := by
      nlinarith only [sq_nonneg (n-l),mul_pos hn hl,mul_le_mul_of_nonneg_right hp' (hl.le.trans hp'),
        mul_le_mul_of_nonneg_left hp' hn.le]
    linarith only [Int.le_of_dvd hp0 h,mul_pos hn hl,mul_pos hl (hl.trans_le hp')]
  · have hpr : p=(n+l)*b+l-l*X*(U-w) := by
      rw [show a= -1-b-X*w by linarith only [hw]] at hp
      linarith only [hp]
    have h : l*X ∣ p^2+(n-l)*p+n^2+n*l+l^2 := by
      refine ⟨(n+l)^2*m-(n+l)*(2*b+1)*(U-w)+l*X*(U-w)^2,?_⟩
      rw [hpr]
      linarith only [congrArg (fun t : ℤ => (n+l)^2*t) hm]
    have hp0 : 0 < p^2+(n-l)*p+n^2+n*l+l^2 := by
      nlinarith only [sq_nonneg n,sq_nonneg l,mul_pos hn hl,mul_pos hn (hl.trans_le hp'),
        mul_le_mul_of_nonneg_right hp' (hl.le.trans hp')]
    linarith only [Int.le_of_dvd hp0 h,mul_pos hl (hl.trans_le hp')]

lemma early_root {X U l n p : ℕ} (hab : a < b) (hl : 0 < l) (hn : 3 ≤ n)
    (hp : l ≤ p) (he' : n*b=p+l*(a+X*U)) (hroot : X ∣ b-a ∨ X ∣ a+b+1)
    (hB : l*X ∣ row b) (hap : a*p ≤ 6*l*b) (hn' : 100*n ≤ 201*l) :
    a^2*X ≤ 64*l*b^2 := by
  have hroot' : (X:ℤ) ∣ (a:ℤ)-b ∨ (X:ℤ) ∣ -(a:ℤ)-1-b := by
    rcases hroot with h|h
    · left
      have hd := Int.ofNat_dvd.mpr h
      rw [Int.ofNat_sub hab.le] at hd
      simpa only [neg_sub] using dvd_neg.mpr hd
    right
    have hd : (X:ℤ) ∣ (a:ℤ)+b+1 := by exact_mod_cast h
    rw [show -(a:ℤ)-1-b=-(a+b+1:ℤ) by ring]
    exact dvd_neg.mpr hd
  have h : l*X ≤ p^2+n*p+n^2+n*l+l^2 := by
    have h' := first_lift (l:=(l:ℤ)) (U:=(U:ℤ)) (p:=(p:ℤ)) (n:=(n:ℤ))
      (by exact_mod_cast hB) (by exact_mod_cast he') hroot' (by omega) (by omega) (by omega)
    exact_mod_cast h'
  have hn0 : 100*(a*n) ≤ 201*(l*b) := by
    linarith only [Nat.mul_le_mul_left a hn',Nat.mul_le_mul_left l hab.le]
  have hl0 : a*l ≤ l*b := by linarith only [Nat.mul_le_mul_left l hab.le]
  apply Nat.le_of_mul_le_mul_left _ hl
  linarith only [Nat.mul_le_mul_left (a^2) h,Nat.pow_le_pow_left hap 2,
    Nat.mul_le_mul hn0 hap,Nat.pow_le_pow_left hn0 2,
    Nat.mul_le_mul hn0 hl0,Nat.pow_le_pow_left hl0 2,Nat.zero_le (l^2*b^2)]

end TailAC

namespace TailAC

lemma Seed.wide {α β k U W M n p i : ℕ} (d : Seed a b q α β k U W M n p i) :
    1024*W*U ≤ q^k*q^α ∧ 1024 ≤ q^α*U ∧ b ≤ 4*q^k*a ∧
    128*a ≤ b ∧ U ≤ 8*(q^k)^2 ∧ q^α*a ≤ 64*U^2*b ∧
    k ≤ α ∧ k+2*α ≤ β ∧ (q^α ∣ b-a ∨ q^α ∣ a+b+1) := by
  let X := q^α
  let Z := X*U
  let l := q^k
  let R := q^β
  have hx : 0 < X := pow_pos d.pq.pos _
  have hl : 0 < l := pow_pos d.pq.pos _
  have hr : 0 < R := pow_pos d.pq.pos _
  have hw := d.hm.trans_le d.hmw
  have ha : 0 < a := lt_of_lt_of_le (by decide) d.ha
  have hza : Z ≤ a := d.hza
  have hA : row a=b*Z := d.hA
  have hB : row b=R*M := d.hB
  have hbig : 2^21*l*W ≤ X := d.big
  have hX : 2^21*l ≤ X := (Nat.le_mul_of_pos_right _ hw).trans hbig
  have hz : X ≤ Z := Nat.le_mul_of_pos_right _ d.hu
  have hz' : 1024 ≤ Z := by omega
  have hka : k ≤ α := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp (by change l ≤ X;omega)
  obtain ⟨hwu,hn,hb,hbz,hp⟩ := prelim hl d.hu hw hza (rfl : Z=X*U) hA d.hn d.small
    d.he d.he' hbig d.u16
  have hBR : l*X ≤ R := by
    have h1 : l*M ≤ X := (Nat.mul_le_mul_left l d.hmw).trans
      ((Nat.mul_le_mul_right W (Nat.le_mul_of_pos_left l (by decide : 0 < 2^21))).trans hbig)
    have h2 := (hz.trans hza).trans d.hab.le
    apply Nat.le_of_mul_le_mul_right _ d.hm
    unfold row at hB
    linarith only [Nat.mul_le_mul h1 h2,Nat.mul_le_mul_right b h2,hB,Nat.zero_le b]
  have hkβ : k+α ≤ β := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp (by rw [pow_add];exact hBR)
  have hdiv : l*X ∣ row b := by
    rw [hB]
    exact dvd_mul_of_dvd_left (show q^k*q^α ∣ q^β by rw [← pow_add];exact pow_dvd_pow q hkβ) _
  have hroot : X ∣ b-a ∨ X ∣ a+b+1 :=
    pair_cross_roots d.pq d.hq d.hab (by
      rw [hA]
      exact dvd_mul_of_dvd_right (show X ∣ Z from dvd_mul_right _ _) _) ((dvd_mul_left _ l).trans hdiv)
  have ht : a^2*X ≤ 64*l*b^2 := early_root d.hab hl d.hn d.hp d.he' hroot hdiv hp d.small
  have ht' : 2^15*W*a^2 ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*l by positivity)
    linarith only [ht,Nat.mul_le_mul_left (a^2) hbig]
  have h128 : 128*a ≤ b := by
    by_contra! h
    linarith only [ht',Nat.mul_le_mul_right (2^15*a^2) hw,
      Nat.pow_le_pow_left h.le 2,show 0 < a^2 by positivity]
  have hR : 2^15*a^2 ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ d.hm
    unfold row at hB
    linarith only [ht',hB,Nat.mul_le_mul_left (2^15*a^2) d.hmw,Nat.zero_le b]
  have hd : X^3 ≤ 10*a*Z := by
    rcases le_total (α*3) β with h|h
    · have h3 : X^3=q^(α*3) := (pow_mul _ _ _).symm
      rw [h3]
      exact third_bound d.hq d.pq d.ha d.hab (by omega : 20 ≤ Z) hza hbz hA
        ((pow_dvd_pow q h).trans (show R ∣ row b from ⟨M,hB⟩)) (dvd_of_eq h3.symm)
        (dvd_mul_right X U) hroot
    have h3 : R ∣ X^3 := by unfold X;rw [← pow_mul];exact pow_dvd_pow q h
    have h' := third_bound d.hq d.pq d.ha d.hab (by omega : 20 ≤ Z) hza hbz hA
      (show q^β ∣ row b from ⟨M,hB⟩) h3 (dvd_mul_right X U) hroot
    change R ≤ 10*a*Z at h'
    linarith only [h',hR,Nat.mul_le_mul_left a hza,show 0 < a^2 by positivity]
  have hβ : k+2*α ≤ β := by
    have h3 : X^3 ≤ R := by
      linarith only [hd,hR,Nat.mul_le_mul_left a hza,Nat.zero_le (a^2)]
    have h3' : α*3 ≤ β := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp
      (by rw [pow_mul];exact h3)
    omega
  refine ⟨hwu,hz',hb,h128,?_,?_,hka,hβ,hroot⟩
  · have hnl : n ≤ l := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
      have hZ : 6*Z ≤ a := by
        apply Nat.le_of_mul_le_mul_left _ ha
        unfold row at hA
        linarith only [Nat.mul_le_mul_right Z h128,hA,
          show 2*a^2 ≥ a^2+a+1 by have := d.ha;nlinarith,Nat.zero_le (a*Z)]
      linarith only [hn,Nat.mul_le_mul_left (l*a) hZ]
    have h0 : U ∣ n^2+3*n*l+3*l^2 := by
      have h1 : U ∣ Z*i := dvd_mul_of_dvd_left (show U ∣ Z from dvd_mul_left _ _) _
      have h2 : U ∣ W*U^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
      rw [show Z*i=n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2 from d.hi'] at h1
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h2 n)).mp
        ((Nat.dvd_add_left (h2.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp h1)
    apply le_trans (Nat.le_of_dvd (by positivity) h0)
    change _ ≤ 8*l^2
    linarith only [Nat.pow_le_pow_left hnl 2,Nat.mul_le_mul_right l hnl,Nat.zero_le (l^2)]
  · change X*a ≤ 64*U^2*b
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hx 2)
    unfold row at hA
    unfold Z at hA hd
    linarith only [Nat.mul_le_mul_right a hd,congrArg (fun z => 10*X*U*z) hA,
      Nat.zero_le (a*X*U),Nat.zero_le (X*U),Nat.zero_le (b*X^2*U^2)]

end TailAC

namespace TailAC

def Strong (m z : ℤ) : Prop := m ∣ z ∧ z ≠ 0

lemma Strong.floor {m z : ℤ} (h : Strong m z) : (m:ℚ) ≤ |(z:ℚ)| := by
  have h0 : m ≤ |z| := by
    apply Int.le_of_dvd (abs_pos.mpr h.2)
    rcases le_total 0 z with h1|h1
    · rw [abs_of_nonneg h1]
      exact h.1
    rw [abs_of_nonpos h1]
    exact dvd_neg.mpr h.1
  exact_mod_cast h0

structure Cuts (X l n p i W U v V J F A B D G Q K : ℤ) (T m : ℕ) (c : ℚ) : Prop where
  hv : 0 < v
  hJ : J=n*p-2*l^2-4*n*l+n^2
  hF : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2
  hA : A=W*U*v
  hB : B=W*v^2
  hD : D=3*W*V
  ve : l*X*v=p^2+(n-l)*p+n^2-2*n*l+l^2 ∨ l*X*v=p^2+(n-l)*p+n^2+n*l+l^2
  Ve : (X*V=v+U*(3*p+n-l) ∧ c=9) ∨ (X*V=v+U*(p+n) ∧ c=3)
  hs : Strong m (A+i+3*D) ∨ Strong m (3*A+i-D)
  hr : Strong l (i-2*J) ∨ Strong l (i+2*n^2)
  hp : Strong T (20*n*l+14*J-4*i-6*n^2+6*D) ∨ Strong T (4*i+6*n^2+20*n*l+2*D)
  hc : Strong T (n^3+n*J+10*l*J-n*D+2*F) ∨ Strong T (-n^3+n*J+4*l*J+n*D+F)
  hg : Strong T G
  hq : (T:ℤ) ∣ Q
  hk : Strong T K
  ge : (G=3*A-i+J+7*n^2+2*D ∧ v*X*G-28*l^3 ≠ 0) ∨
    (G= -5*A-i+n^2+2*D ∧ v*X*G-4*l^3 ≠ 0)
  qe : (Q=6*A-5*J+17*n^2-10*n*l+D ∧ v*X*Q^2-400*l^5+4*Q*l^3 ≠ 0) ∨
    (Q= -2*A+n^2+2*n*l+D ∧ v*X*Q^2-16*l^5-36*Q*l^3 ≠ 0)
  ke : (c=9 ∧ K= -5364*n^3+4768*n*J+1788*l*J+1194*n*D+689*B+7007*F+231*(2*l*D-9*n*A)) ∨
    (c=3 ∧ K=27*n^3-24*n*J-9*l*J+66*n*D+143*B-167*F+31*(2*l*D-3*n*A))

set_option maxHeartbeats 2000000 in
lemma get_cuts {a b X l n p i W U : ℤ} {T m : ℕ}
    (hx : 0 < X) (hu : 0 < U) (hl : 0 < l) (hn : 0 < n) (hp : l ≤ p)
    (hi : 0 < i) (hw : 0 < W)
    (ox : Odd X) (ou : Odd U) (ow : Odd W) (ol : Odd l) (on' : Odd n) (op : Odd p)
    (ha3 : ¬ 3 ∣ a) (hb3 : 3 ∣ b-1) (hx3 : 3 ∣ X-1) (hl3 : 3 ∣ l-1)
    (hw3 : 3 ∣ W) (hn3 : 3 ∣ n) (hw9 : 9 ∣ W-6)
    (hA : a^2+a+1=b*X*U) (hB : l*X^2*(T:ℤ) ∣ b^2+b+1)
    (he : a^2*n=l*(1+X*U+(X*U)^2+a*(2+X*U))+W*U^2)
    (he' : n*b=p+l*(a+X*U)) (hi' : X*U*i=n^2+3*n*l+3*l^2+n*(W*U^2)+(W*U^2)^2)
    (hlx : l ∣ X) (ht : (T:ℤ) ∣ X) (ht' : (T:ℤ) ∣ l^2)
    (hm : (m:ℤ) ∣ T) (hm' : (m:ℤ) ∣ l)
    (hroot : X ∣ a-b ∨ X ∣ -a-1-b) :
    ∃ v V J F A B D G Q K : ℤ, ∃ c : ℚ, Cuts X l n p i W U v V J F A B D G Q K T m c := by
  let J := n*p-2*l^2-4*n*l+n^2
  let F := (p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2
  have hj : J=n*p-2*l^2-4*n*l+n^2 := rfl
  have hf : F=(p-l)*(n*(p-2*l)-2*l^2)-l*(n+2*l)^2 := rfl
  obtain ⟨h1,h2⟩ := i_exact hx hu hA he' he hi'
  have h3 := three_res ha3 hb3 hx3 hl3 hw3 hn3 hA he' hi'
  rcases hroot with h|h
  · obtain ⟨v,V,hv⟩ := plus_lift hx hA hB he' h
    obtain ⟨hv0,hV0⟩ := hv.pos hx hu hl hn hp
    let A := W*U*v
    let B := W*v^2
    let D := 3*W*V
    have hD : D=3*W*V := rfl
    have g : 3*A-i+J+7*n^2+2*D=3*A-i+J+7*n^2+2*D := rfl
    have z : 6*A-5*J+17*n^2-10*n*l+D=6*A-5*J+17*n^2-10*n*l+D := rfl
    obtain ⟨hs,hg,hq,hp',hc,hk⟩ := (hv.res ht he' h1 h2).dvd ht' hm hm' hj hf
    obtain ⟨hr0,hg0,hp0,hc0,hk0,hg',hq'⟩ := hv.ne ox ou ow ol on' op hi' hj hf hl3 hn3 h3
      (show A=W*U*v from rfl) (show B=W*v^2 from rfl) hD g z
    have hs0 : A+i+3*D ≠ 0 := by unfold A D;positivity
    exact ⟨v,V,J,F,A,B,D,_,_,_,9,hv0,hj,hf,rfl,rfl,hD,.inl hv.v_eq,
      .inl ⟨hv.V_eq,rfl⟩,.inl ⟨hs,hs0⟩,.inl ⟨hv.r_one hlx he' h2 hj,hr0⟩,
      .inl ⟨hp',hp0⟩,.inl ⟨hc,hc0⟩,⟨hg,hg0⟩,hq,⟨hk,hk0⟩,
      .inl ⟨g,hg'⟩,.inl ⟨z,hq'⟩,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨v,V,hv⟩ := minus_lift hx hA hB he' h
  obtain ⟨hv0,hV0⟩ := hv.pos hx hu hl hn hp
  let A := W*U*v
  let B := W*v^2
  let D := 3*W*V
  have hD : D=3*W*V := rfl
  have g : -5*A-i+n^2+2*D= -5*A-i+n^2+2*D := rfl
  have z : -2*A+n^2+2*n*l+D= -2*A+n^2+2*n*l+D := rfl
  obtain ⟨hs,hg,hq,hp',hc,hk⟩ := (hv.res ht he' h1 h2).dvd ht' hm hm' hj hf
  obtain ⟨hr0,hg0,hs0,hc0,hk0,hg',hq'⟩ := hv.ne ox ou ow ol on' op hi' hj hf hx3 hl3 hn3 hw9 h3
    (show A=W*U*v from rfl) (show B=W*v^2 from rfl) hD g z
  have hp0 : 4*i+6*n^2+20*n*l+2*D ≠ 0 := by unfold D;positivity
  exact ⟨v,V,J,F,A,B,D,_,_,_,3,hv0,hj,hf,rfl,rfl,hD,.inr hv.v_eq,
    .inr ⟨hv.V_eq,rfl⟩,.inr ⟨hs,hs0⟩,.inr ⟨hv.r_one hlx he' h2,hr0⟩,
    .inr ⟨hp',hp0⟩,.inr ⟨hc,hc0⟩,⟨hg,hg0⟩,hq,⟨hk,hk0⟩,
    .inr ⟨g,hg'⟩,.inr ⟨z,hq'⟩,.inr ⟨rfl,rfl⟩⟩

end TailAC

namespace TailAC

lemma Cuts.normalized {X l n p i W U v V j f a b d g u k : ℤ} {T m : ℕ} {c : ℚ}
    (h : Cuts X l n p i W U v V j f a b d g u k T m c)
    {t L N I A B J F z D G Q K : ℚ}
    (hl : 0 < L) (hel : (l:ℚ) = L)
    (hn : (n:ℚ) = t*N*L) (hi : (i:ℚ) = I*L^2)
    (ha : (a:ℚ) = A*z*L^2) (hb : (b:ℚ) = B*z^2*L^3)
    (hd : (d:ℚ) = t*A*D*L^2) (hj : (j:ℚ) = J*L^2) (hf : (f:ℚ) = F*L^3)
    (hg : G*L^2=g) (hq : Q*L^2=u) (hk : K*L^3=k) :
    ((c=9 ∧ K= -5364*(t*N)^3+4768*(t*N)*J+1788*J+1194*(t*N)*(t*A*D)
        +689*(B*z^2)+7007*F+231*(2*(t*A*D)-9*(t*N)*(A*z))) ∨
      (c=3 ∧ K=27*(t*N)^3-24*(t*N)*J-9*J+66*(t*N)*(t*A*D)
        +143*(B*z^2)-167*F+31*(2*(t*A*D)-3*(t*N)*(A*z)))) ∧
    (∃ c' : ℚ, (c'=7 ∧ G=3*(A*z)-I+J+7*(t*N)^2+2*(t*A*D) ∧ v*X*g-28*l^3 ≠ 0) ∨
      (c'=1 ∧ G= -5*(A*z)-I+(t*N)^2+2*(t*A*D) ∧ v*X*g-4*l^3 ≠ 0)) ∧
    (∃ c' k' : ℚ, (c'=400 ∧ k'=4 ∧ Q=6*(A*z)-5*J+17*(t*N)^2-10*(t*N)+t*A*D ∧
        v*X*u^2-400*l^5+4*u*l^3 ≠ 0) ∨
      (c'=16 ∧ k'= -36 ∧ Q= -2*(A*z)+(t*N)^2+2*(t*N)+t*A*D ∧
        v*X*u^2-16*l^5-36*u*l^3 ≠ 0)) := by
  have h2 := (pow_pos hl 2).ne'
  have h3 := (pow_pos hl 3).ne'
  refine ⟨?_,?_,?_⟩
  · rcases h.ke with ⟨hc,e⟩|⟨hc,e⟩
    · refine .inl ⟨hc,mul_right_cancel₀ h3 ?_⟩
      rw [hk,e]
      push_cast
      rw [hn,hj,hel,hd,hb,hf,ha]
      ring
    refine .inr ⟨hc,mul_right_cancel₀ h3 ?_⟩
    rw [hk,e]
    push_cast
    rw [hn,hj,hel,hd,hb,hf,ha]
    ring
  · rcases h.ge with ⟨e,h'⟩|⟨e,h'⟩
    · refine ⟨7,.inl ⟨rfl,mul_right_cancel₀ h2 ?_,h'⟩⟩
      rw [hg,e]
      push_cast
      rw [hn,hj,hi,hd,ha]
      ring
    refine ⟨1,.inr ⟨rfl,mul_right_cancel₀ h2 ?_,h'⟩⟩
    rw [hg,e]
    push_cast
    rw [hn,hi,hd,ha]
    ring
  rcases h.qe with ⟨e,h'⟩|⟨e,h'⟩
  · refine ⟨400,4,.inl ⟨rfl,rfl,mul_right_cancel₀ h2 ?_,h'⟩⟩
    rw [hq,e]
    push_cast
    rw [hn,hj,hel,hd,ha]
    ring
  refine ⟨16,-36,.inr ⟨rfl,rfl,mul_right_cancel₀ h2 ?_,h'⟩⟩
  rw [hq,e]
  push_cast
  rw [hn,hel,hd,ha]
  ring

end TailAC

namespace TailAC

lemma cost_S {t l I A i a d L : ℚ}
    (hl : 0 < l) (ht : t ≤ 1) (hi0 : 0 ≤ i) (ha0 : 0 ≤ a) (hd0 : 0 ≤ d)
    (hi : i ≤ 8*l^2*I) (ha : a ≤ 8*l^2*A) (hd : d ≤ 32*l^2*(t*A))
    (h : L ≤ |a+i+3*d| ∨ L ≤ |3*a+i-d|) :
    L ≤ 2^10*l^2*max I A := by
  have ha' : 0 ≤ A := nonneg_of_mul_nonneg_right (ha0.trans ha) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left I A) (sq_nonneg l)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right I A) (sq_nonneg l)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ha' ht) (sq_nonneg l)
  rcases h with h|h <;> apply le_trans h <;> apply abs_le.mpr <;> constructor <;>
    linarith only [h1,h2,h3,hi,ha,hd,hi0,ha0,hd0]

lemma cost_G {t l I J A i j a d n T : ℚ}
    (hl : 0 < l) (ht : t ≤ 1) (hi0 : 0 ≤ i) (ha0 : 0 ≤ a) (hd0 : 0 ≤ d) (hj0 : 0 ≤ j)
    (hi : i ≤ 8*l^2*I) (ha : a ≤ 8*l^2*A) (hd : d ≤ 32*l^2*(t*A))
    (hj : j ≤ 32*l^2*J) (hn : n^2 ≤ 4*l^2*t^2)
    (h : T ≤ |3*a-i+j+7*n^2+2*d| ∨ T ≤ |-5*a-i+n^2+2*d|) :
    T ≤ 2^14*l^2*max J (max I (max A (t^2))) := by
  let H := max J (max I (max A (t^2)))
  have ha' : 0 ≤ A := nonneg_of_mul_nonneg_right (ha0.trans ha) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (show J ≤ H from le_max_left _ _) (sq_nonneg l)
  have h2 := mul_le_mul_of_nonneg_left
    (show I ≤ H from le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg l)
  have hm : max A (t^2) ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  have h3 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hm) (sq_nonneg l)
  have h4 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hm) (sq_nonneg l)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ha' ht) (sq_nonneg l)
  change _ ≤ 2^14*l^2*H
  rcases h with h|h <;> apply le_trans h <;> apply abs_le.mpr <;> constructor <;>
    linarith only [h1,h2,h3,h4,h5,hi,ha,hd,hj,hn,hi0,ha0,hd0,hj0,sq_nonneg n]

lemma cost_C {t l J A F j d f n T : ℚ}
    (hl : 0 < l) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hn0 : 0 ≤ n)
    (hd0 : 0 ≤ d) (hj0 : 0 ≤ j) (hf0 : 0 ≤ f)
    (hd : d ≤ 32*l^2*(t*A)) (hj : j ≤ 32*l^2*J) (hf : f ≤ 32*l^3*F) (hn : n ≤ 2*l*t)
    (h : T ≤ |n^3+n*j+10*l*j-n*d+2*f| ∨ T ≤ |-n^3+n*j+4*l*j+n*d+f|) :
    T ≤ 2^16*l^3*max (t^3) (max J (max (t^2*A) F)) := by
  let H := max (t^3) (max J (max (t^2*A) F))
  have h1 := mul_le_mul_of_nonneg_left (show t^3 ≤ H from le_max_left _ _)
    (show 0 ≤ l^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (show J ≤ H from le_trans (le_max_left _ _) (le_max_right _ _)) (show 0 ≤ l^3 by positivity)
  have hm : max (t^2*A) F ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  have h3 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hm) (show 0 ≤ l^3 by positivity)
  have h4 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hm) (show 0 ≤ l^3 by positivity)
  have h5 : n ≤ 2*l := hn.trans (mul_le_of_le_one_right (by positivity) ht1)
  have h6 := mul_le_mul hn hd hd0 (by positivity)
  have h7 := mul_le_mul_of_nonneg_right h5 hj0
  have h8 := mul_le_mul_of_nonneg_left hj hl.le
  have h9 := pow_le_pow_left₀ hn0 hn 3
  change _ ≤ 2^16*l^3*H
  rcases h with h|h <;> apply le_trans h <;> apply abs_le.mpr <;> constructor <;>
    linarith only [h1,h2,h3,h4,h6,h7,h8,h9,hf,hf0,mul_nonneg hn0 hj0,mul_nonneg hl.le hj0,
      mul_nonneg hn0 hd0,show 0 ≤ n^3 by positivity]

lemma cost_R {t l I J i j n : ℚ}
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j)
    (hi : i ≤ 8*l^2*I) (hj : j ≤ 32*l^2*J) (hn : n^2 ≤ 4*l^2*t^2)
    (h : l ≤ |i-2*j| ∨ l ≤ |i+2*n^2|) :
    l ≤ 2^9*l^2*max J (max I (t^2)) := by
  let H := max J (max I (t^2))
  have h1 := mul_le_mul_of_nonneg_left (show J ≤ H from le_max_left _ _) (sq_nonneg l)
  have hm : max I (t^2) ≤ H := le_max_right _ _
  have h2 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hm) (sq_nonneg l)
  have h3 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hm) (sq_nonneg l)
  change _ ≤ 2^9*l^2*H
  rcases h with h|h <;> apply le_trans h <;> apply abs_le.mpr <;> constructor <;>
    linarith only [h1,h2,h3,hi0,hj0,hi,hj,hn,sq_nonneg n]

lemma cost_P {t l I J A i j d n T : ℚ}
    (hl : 0 < l) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hn0 : 0 ≤ n)
    (hi0 : 0 ≤ i) (hd0 : 0 ≤ d) (hj0 : 0 ≤ j)
    (hi : i ≤ 8*l^2*I) (hd : d ≤ 32*l^2*(t*A)) (hj : j ≤ 32*l^2*J)
    (hn : n ≤ 2*l*t) (hn2 : n^2 ≤ 4*l^2*t^2)
    (h : T ≤ |20*n*l+14*j-4*i-6*n^2+6*d| ∨ T ≤ |4*i+6*n^2+20*n*l+2*d|) :
    T ≤ 2^14*l^2*max J (max I (max t (t*A))) := by
  let H := max J (max I (max t (t*A)))
  have h1 := mul_le_mul_of_nonneg_left (show J ≤ H from le_max_left _ _) (sq_nonneg l)
  have h2 := mul_le_mul_of_nonneg_left
    (show I ≤ H from le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg l)
  have hm : max t (t*A) ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  have h3 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hm) (sq_nonneg l)
  have h4 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hm) (sq_nonneg l)
  have h5 := mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith only [ht,ht1]) (sq_nonneg l)
  have h6 := mul_le_mul_of_nonneg_right hn hl.le
  change _ ≤ 2^14*l^2*H
  rcases h with h|h <;> apply le_trans h <;> apply abs_le.mpr <;> constructor <;>
    linarith only [h1,h2,h3,h4,h5,h6,hi,hd,hj,hn2,hi0,hd0,hj0,sq_nonneg n,mul_nonneg hn0 hl.le]

end TailAC

namespace TailAC

lemma Cuts.simple {X l n p i W U v V j f a b d g u k : ℤ} {T m : ℕ} {c : ℚ}
    (h : Cuts X l n p i W U v V j f a b d g u k T m c)
    {t L A I J F : ℚ}
    (hl : 0 < L) (hel : (l:ℚ) = L) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hn0 : (0:ℚ) ≤ n) (hi0 : (0:ℚ) ≤ i) (ha0 : (0:ℚ) ≤ a) (hd0 : (0:ℚ) ≤ d)
    (hj0 : (0:ℚ) ≤ j) (hf0 : (0:ℚ) ≤ f)
    (hn : (n:ℚ) ≤ 2*L*t) (hi : (i:ℚ) ≤ 8*L^2*I)
    (ha : (a:ℚ) ≤ 8*L^2*A) (hd : (d:ℚ) ≤ 32*L^2*(t*A))
    (hj : (j:ℚ) ≤ 32*L^2*J) (hf : (f:ℚ) ≤ 32*L^3*F) :
    (m:ℚ) ≤ 2^10*L^2*max I A ∧
    (T:ℚ) ≤ 2^14*L^2*max J (max I (max A (t^2))) ∧
    (T:ℚ) ≤ 2^16*L^3*max (t^3) (max J (max (t^2*A) F)) ∧
    L ≤ 2^9*L^2*max J (max I (t^2)) ∧
    (T:ℚ) ≤ 2^14*L^2*max J (max I (max t (t*A))) := by
  have hn2 : (n:ℚ)^2 ≤ 4*L^2*t^2 := by
    linarith only [pow_le_pow_left₀ hn0 hn 2]
  refine ⟨cost_S hl ht1 hi0 ha0 hd0 hi ha hd ?_,
    cost_G hl ht1 hi0 ha0 hd0 hj0 hi ha hd hj hn2 ?_,
    cost_C hl ht ht1 hn0 hd0 hj0 hf0 hd hj hf hn ?_,
    cost_R hi0 hj0 hi hj hn2 ?_,
    cost_P hl ht ht1 hn0 hi0 hd0 hj0 hi hd hj hn hn2 ?_⟩
  · rcases h.hs with e|e
    · left;have hh := e.floor;push_cast at hh;exact hh
    right;have hh := e.floor;push_cast at hh;exact hh
  · have hh := h.hg.floor
    rcases h.ge with ⟨e,_⟩|⟨e,_⟩
    · left;rw [e] at hh;push_cast at hh;exact hh
    right;rw [e] at hh;push_cast at hh;exact hh
  · rcases h.hc with e|e
    · left;have hh := e.floor;push_cast at hh;rw [hel] at hh;exact hh
    right;have hh := e.floor;push_cast at hh;rw [hel] at hh;exact hh
  · rcases h.hr with e|e
    · left;have hh := e.floor;push_cast at hh;rw [hel] at hh;exact hh
    right;have hh := e.floor;push_cast at hh;rw [hel] at hh;exact hh
  rcases h.hp with e|e
  · left;have hh := e.floor;push_cast at hh;rw [hel] at hh;exact hh
  right;have hh := e.floor;push_cast at hh;rw [hel] at hh;exact hh

end TailAC

end RedBOneOutsideHighValuationAux
