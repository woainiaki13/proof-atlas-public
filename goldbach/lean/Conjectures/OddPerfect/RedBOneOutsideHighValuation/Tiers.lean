import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Middle

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

/- When c is supplied by the high row and b by the remaining part,
   bound the quotients at the first two powers of the q-part of row b. -/
namespace SourceTiers

/-- For a cubic row with K P as a factor, reduce K + F modulo b. -/
lemma digits {b K P F M z : ℕ} (hK : 0 < K)
    (hB : row b = K*P*M) (hz : b*z = K+F) :
    ∃ s, K*s = F^2+F*z+z^2 ∧ M*P*z^2 = K+2*F+z+s := by
  unfold row at hB
  have h : K*(M*P*z^2) = K*(K+2*F+z)+(F^2+F*z+z^2) := by
    linarith only [congrArg (fun t => t*z^2) hB,congrArg (fun t => t^2) hz,
      congrArg (fun t => t*z) hz]
  have hle := Nat.le_of_mul_le_mul_left
    (show K*(K+2*F+z) ≤ K*(M*P*z^2) by omega) hK
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨s,?_,hs⟩
  rw [hs,mul_add] at h
  exact Nat.add_left_cancel h

lemma reverse {b K P F M z : ℕ} (hb : 7 ≤ b)
    (hP : 0 < P) (hM : 0 < M) (hF : 0 < F)
    (hB : row b = K*P*M) (hz : b*z = K+F) :
    K ≤ 32*F^2*M := by
  have hB2 : K*P*M ≤ 2*b^2 := hB.symm.trans_le (row_bound (by omega)).le
  unfold row at hB
  have hd : b ∣ 1+P*M*F := by
    apply (Nat.dvd_add_right (dvd_mul_right b (b+1))).mp
    rw [show b*(b+1)+(1+P*M*F) = b*(z*P*M) by
      linarith only [hB,congrArg (fun t => t*P*M) hz]]
    exact dvd_mul_right _ _
  obtain ⟨y,hy⟩ := hd
  have hy0 : 0 < y := by by_contra! h; rw [show y=0 by omega,mul_zero] at hy;omega
  have hdy : P ∣ y^2+y+1 := by
    have he : K*P*M*y^2 = (y^2+y+1)+P*((P*M*F+2)*M*F+M*F*y) := by
      linarith only [congrArg (fun t => t*y^2) hB,congrArg (fun t => t^2) hy,
        congrArg (fun t => t*y) hy]
    apply (Nat.dvd_add_left (dvd_mul_right P ((P*M*F+2)*M*F+M*F*y))).mp
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have h1 : P ≤ 3*y^2 := by
    have := Nat.le_of_dvd (show 0 < y^2+y+1 by omega) hdy
    nlinarith
  have h2 : P*b^2 ≤ 12*(P*M*F)^2 := by
    have h3 : b*y ≤ 2*(P*M*F) := by
      have : 0 < P*M*F := by positivity
      omega
    linarith only [Nat.mul_le_mul_right (b^2) h1,Nat.pow_le_pow_left h3 2]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P^2*M by positivity)
  linarith only [Nat.mul_le_mul_right P hB2,h2,Nat.zero_le ((P*M*F)^2)]

lemma basic {b K P F M z s : ℕ} (hb : 7 ≤ b)
    (hK : 0 < K) (hM : 0 < M) (hF : 0 < F)
    (hB : row b = K*P*M) (hz : b*z = K+F)
    (hs : K*s = F^2+F*z+z^2) (hp : M*P*z^2 = K+2*F+z+s)
    (hpow : K ∣ P ∨ P ∣ K) :
    (b ≤ 2*K ∨ b ≤ 2*F) ∧ (b^2 ≤ 16*K ∨ K ≤ 16*F^2) ∧
      (K ≤ 32*F ∨ P ≤ 32*F) := by
  have hb0 : 0 < b := by omega
  have hz0 : 0 < z := by by_contra! h; rw [show z=0 by omega,mul_zero] at hz;omega
  have hz1 : b ≤ K+F := (Nat.le_mul_of_pos_right b hz0).trans_eq hz
  refine ⟨by omega,?_⟩
  have hF2 : F ≤ F^2 := by nlinarith only [hF]
  by_cases h : K ≤ F
  · exact ⟨Or.inr (by omega),Or.inl (by omega)⟩
  by_cases h' : b^2 ≤ 16*K
  · refine ⟨Or.inl h',Or.inr ?_⟩
    have hB2 : K*P*M ≤ 2*b^2 := hB.symm.trans_le (row_bound (by omega)).le
    have hP : P ≤ 32 := by
      apply Nat.le_of_mul_le_mul_left _ hK
      linarith only [hB2,h',Nat.le_mul_of_pos_right (K*P) hM]
    omega
  have hz2 : b*z ≤ 2*K := by omega
  have hzs : 4*z^2 ≤ K := by
    apply Nat.le_of_mul_le_mul_left _ hK
    linarith only [Nat.mul_le_mul_right (z^2) (le_of_not_ge h'),Nat.pow_le_pow_left hz2 2]
  have hs0 : 1 ≤ s := by
    by_contra! h0
    rw [show s=0 by omega,mul_zero] at hs
    have : 0 < F^2 := by positivity
    omega
  have hs1 : K*s ≤ 2*F^2+2*z^2 := by
    rcases le_total F z with hu|hu <;> nlinarith only [hs,hu]
  have hKF : K ≤ 16*F^2 := by
    linarith only [hs1,hzs,Nat.mul_le_mul_left K hs0,Nat.zero_le (F^2)]
  have hzf : z ≤ 2*F := by nlinarith only [hzs,hKF]
  have hsf : s ≤ 3*F := by
    apply Nat.le_of_mul_le_mul_left _ hK
    linarith only [hs1,hzs,Nat.mul_le_mul_right F (le_of_not_ge h),Nat.le_mul_of_pos_right K hF,hK]
  have hdiv : K ∣ 2*F+z+s ∨ P ∣ 2*F+z+s := by
    rw [show K+2*F+z+s = K+(2*F+z+s) by ring] at hp
    rcases hpow with hx|hx
    · left
      apply (Nat.dvd_add_right (dvd_refl K)).mp
      rw [← hp]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _
    · right
      apply (Nat.dvd_add_right hx).mp
      rw [← hp]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨Or.inr hKF,?_⟩
  have h0 : 0 < 2*F+z+s := by omega
  rcases hdiv with hdiv|hdiv
  · left;have := Nat.le_of_dvd h0 hdiv;omega
  · right;have := Nat.le_of_dvd h0 hdiv;omega

set_option maxHeartbeats 1000000 in
lemma second {b K P F M z s L Q : ℕ} (hb : 7 ≤ b) (hK : 0 < K)
    (hP : 0 < P) (hF : 0 < F) (hFK : F ≤ K)
    (hz : b*z = K+F) (hs : K*s = F^2+F*z+z^2)
    (hp : M*P*z^2 = K+2*F+z+s) (hL : F = L*M)
    (hQ : K = P*Q) (hpow : Q ∣ P ∨ P ∣ Q) :
    min P Q * b^3*P ≤ 128*max (max (K^3*P) (K*F^2*b*P)) (max (L*F*b^3) (L*K*b^2)) := by
  have hle : Q ≤ M*z^2 := by
    apply Nat.le_of_mul_le_mul_left _ hP
    linarith only [hp,hQ,Nat.zero_le s,Nat.zero_le z,hF]
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le hle
  have hPJ : P*J = 2*F+z+s := by
    linarith only [hp,hQ,congrArg (fun t => P*t) hJ]
  have hd : min P Q ∣ z^2*(z+s)+2*L*J := by
    have heq : P*J*z^2 = 2*L*Q+(z^2*(z+s)+2*L*J) := by
      rw [hL] at hPJ
      linarith only [congrArg (fun t => t*z^2) hPJ,congrArg (fun t => 2*L*t) hJ]
    have hQ0 : 0 < Q := by by_contra! h;rw [show Q=0 by omega,mul_zero] at hQ;omega
    have ⟨hdP,hdQ⟩ : min P Q ∣ P ∧ min P Q ∣ Q := by
      rcases hpow with h|h
      · rw [min_eq_right (Nat.le_of_dvd hP h)];exact ⟨h,dvd_refl _⟩
      · rw [min_eq_left (Nat.le_of_dvd hQ0 h)];exact ⟨dvd_refl _,h⟩
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hdQ (2*L))).mp
    rw [← heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdP _) _
  have hb0 : 0 < b := by omega
  have hz0 : 0 < z := by by_contra! h;rw [show z=0 by omega,mul_zero] at hz;omega
  have hn := Nat.le_of_dvd (show 0 < z^2*(z+s)+2*L*J by positivity) hd
  have hu : b*z ≤ 2*K := by omega
  have hs' : K*s ≤ 2*F^2+2*z^2 := by
    rcases le_total F z with h|h <;> nlinarith only [hs,h]
  have hz' : b*z^2 ≤ K^2 := by
    linarith only [Nat.pow_le_pow_left hu 2,Nat.mul_le_mul_right (b*z^2) hb,
      Nat.zero_le (K^2)]
  have ht : b*K*(z+s) ≤ 4*K^2+2*b*F^2 := by
    linarith only [Nat.mul_le_mul_left b hs',Nat.mul_le_mul_right K hu,hz']
  have hJ' : b*P*J ≤ 4*b*F+4*K := by
    apply Nat.le_of_mul_le_mul_right _ hK
    linarith only [ht,congrArg (fun t => b*K*t) hPJ,Nat.mul_le_mul_left (b*F) hFK]
  let T := max (max (K^3*P) (K*F^2*b*P)) (max (L*F*b^3) (L*K*b^2))
  have h1 : K^3*P ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : K*F^2*b*P ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : L*F*b^3 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : L*K*b^2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  change min P Q * b^3*P ≤ 128*T
  linarith only [Nat.mul_le_mul_right (b^3*P) hn,
    Nat.mul_le_mul_right (b*P*(z+s)) (Nat.pow_le_pow_left hu 2),
    Nat.mul_le_mul_left (K*P) ht,Nat.mul_le_mul_left (L*b^2) hJ',h1,h2,h3,h4,Nat.zero_le T]

def Sharp (b R H E V : ℕ) : Prop :=
  V^2*E^2 ≤ R^3*2^2 ∨ H*E ≤ b^2*2^2 ∨
  b^3*R^5 ≤ V^4*E^4*2^7 ∨ R^5*H^2 ≤ V^4*b^2*E^2*2^9 ∨
  b*R^5*H ≤ V^4*E^3*2^7 ∨ b^3 ≤ V*E*2^7 ∨ H^2*E ≤ V*b^2*2^10 ∨ b*H ≤ V*2^7

set_option maxHeartbeats 1400000 in
lemma sharpen {b K P H E V F L : ℕ}
    (hb : 0 < b) (hK : 0 < K) (_hP : 0 < P) (hv : 0 < V)
    (hl : L*H ≤ V) (hf : F*(K*P)*H ≤ 2*V*b^2)
    (hi : K*(K*P) ≤ V*E) (hi' : V*E ≤ 2*(K*(K*P)))
    (hsmall : K ≤ P ∨ K ≤ F ∨
      min (P*P) K * b^3 ≤ 128*max (max (K^3*P) (K*F^2*b*P)) (max (L*F*b^3) (L*K*b^2))) :
    Sharp b (K*P) H E V := by
  unfold Sharp
  rcases hsmall with h|h|h
  · left
    linarith only [Nat.pow_le_pow_left hi' 2,Nat.mul_le_mul_right (K^3*P^2) h]
  · right;left
    apply Nat.le_of_mul_le_mul_left _ hv
    linarith only [Nat.mul_le_mul_right H hi',Nat.mul_le_mul_right (K*P*H) h,hf]
  right;right
  have hh : L*F*(K*P)*H^2 ≤ 2*V^2*b^2 := by linarith only [Nat.mul_le_mul hl hf]
  have hff := Nat.pow_le_pow_left hf 2
  have hmax : min (P*P) K * b^3 ≤ 128*(K^3*P) ∨
      min (P*P) K * b^3 ≤ 128*(K*F^2*b*P) ∨
      min (P*P) K * b^3 ≤ 128*(L*F*b^3) ∨ min (P*P) K * b^3 ≤ 128*(L*K*b^2) := by
    omega
  rcases le_total (P*P) K with hpk|hpk
  · rw [min_eq_left hpk] at hmax
    rcases hmax with h|h|h|h
    · left
      linarith only [Nat.mul_le_mul_right (K^5*P^3) h,Nat.pow_le_pow_left hi 4]
    · right;left
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b^3 by positivity)
      linarith only [Nat.mul_le_mul_right (K^5*P^3*H^2) h,
        Nat.mul_le_mul_right (K^4*P^2*b) hff,
        Nat.mul_le_mul_right (V^2*b^5) (Nat.pow_le_pow_left hi 2)]
    · right;left
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b^3 by positivity)
      linarith only [Nat.mul_le_mul_right (K^5*P^3*H^2) h,
        Nat.mul_le_mul_right (K^4*P^2*b^3) hh,
        Nat.mul_le_mul_right (V^2*b^5) (Nat.pow_le_pow_left hi 2),
        Nat.zero_le (V^4*b^5*E^2)]
    · right;right;left
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
      linarith only [Nat.mul_le_mul_right (K^5*P^3*H) h,Nat.mul_le_mul_right (K^6*P^3*b^2) hl,
        Nat.mul_le_mul_right (V*b^2) (Nat.pow_le_pow_left hi 3)]
  rw [min_eq_right hpk] at hmax
  right;right;right
  rcases hmax with h|h|h|h
  · left
    apply Nat.le_of_mul_le_mul_left _ hK
    linarith only [h,Nat.mul_le_mul_left K hi]
  · right;left
    apply Nat.le_of_mul_le_mul_left _ (show 0 < V*K*b^3 by positivity)
    linarith only [Nat.mul_le_mul_right (K^2*P*H^2) h,Nat.mul_le_mul_right (K*b) hff,
      Nat.mul_le_mul_right (K*b^3*H^2) hi']
  · right;left
    apply Nat.le_of_mul_le_mul_left _ (show 0 < V*b^3 by positivity)
    linarith only [Nat.mul_le_mul_right (K*P*H^2) h,Nat.mul_le_mul_right (b^3) hh,
      Nat.mul_le_mul_right (b^3*H^2) hi',Nat.zero_le (V^2*b^5)]
  · right;right
    apply Nat.le_of_mul_le_mul_left _ (show 0 < K*b^2 by positivity)
    linarith only [Nat.mul_le_mul_right H h,Nat.mul_le_mul_right (K*b^2) hl]

lemma shift {b R K L M j : ℕ} (hB : row b = R*M)
    (hd : b ∣ K*R^j+L) : b ∣ K+L*M^j := by
  obtain ⟨t,ht⟩ := hill_expand b j
  rw [hB,mul_pow] at ht
  have h := dvd_mul_of_dvd_left hd (M^j)
  rw [show (K*R^j+L)*M^j = b*(K*(b*t+j))+(K+L*M^j) by
    linarith only [congrArg (fun x => K*x) ht]] at h
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h

lemma tier {b K P F M q k p : ℕ} (hb : 7 ≤ b)
    (hK : 0 < K) (hP : 0 < P) (hM : 0 < M) (hF : 0 < F)
    (hB : row b = K*P*M) (hd : b ∣ K+F) (hk : K=q^k) (hp : P=q^p) :
    K ≤ 32*F^2*M ∧ (b ≤ 2*K ∨ b ≤ 2*F) ∧ (b^2 ≤ 16*K ∨ K ≤ 16*F^2) ∧
    (K ≤ 32*F ∨ P ≤ 32*F) ∧
    (F ≤ K → ∀ L, F = L*M → K ≤ P ∨
      min (P*P) K * b^3 ≤ 128*max (max (K^3*P) (K*F^2*b*P)) (max (L*F*b^3) (L*K*b^2))) := by
  obtain ⟨z,hz⟩ := hd
  have hpow : K ∣ P ∨ P ∣ K := by
    rw [hk,hp];exact (le_total k p).imp (pow_dvd_pow q) (pow_dvd_pow q)
  obtain ⟨s,hs,hs'⟩ := digits hK hB hz.symm
  obtain ⟨u,v,w⟩ := basic hb hK hM hF hB hz.symm hs hs' hpow
  refine ⟨reverse hb hP hM hF hB hz.symm,u,v,w,?_⟩
  intro hFK L hL
  rcases le_total k p with h|h
  · left;exact Nat.le_of_dvd hP (by rw [hk,hp];exact pow_dvd_pow _ h)
  let Q := q^(k-p)
  have hQ : K=P*Q := by rw [hk,hp];unfold Q;rw [← pow_add,Nat.add_sub_of_le h]
  have hd' : Q ∣ P ∨ P ∣ Q := by
    rw [hp];exact (le_total (k-p) p).imp (pow_dvd_pow q) (pow_dvd_pow q)
  have hu := second hb hK hP hF hFK hz.symm hs hs' hL hQ hd'
  right
  have hmin : min (P*P) K = min P Q * P := by
    rw [hQ]
    rcases le_total P Q with ht|ht
    · rw [min_eq_left ht,min_eq_left (Nat.mul_le_mul_left P ht)]
    · rw [min_eq_right ht,min_eq_right (Nat.mul_le_mul_left P ht),mul_comm Q]
  rw [hmin]
  linarith only [hu]

set_option maxHeartbeats 900000 in
lemma translate {b R K P F M T N H E V : ℕ}
    (hb : 0 < b) (hv : 0 < V)
    (hR : R = K*P) (hm : R*M ≤ 2*b^2)
    (hf : F*T*H ≤ V*b*N) (hi : K*T ≤ V*E) (hi' : V*E ≤ 2*(K*T))
    (h1 : K ≤ 32*F^2*M) (h2 : b ≤ 2*K ∨ b ≤ 2*F)
    (h3 : b^2 ≤ 16*K ∨ K ≤ 16*F^2) (h4 : K ≤ 32*F ∨ P ≤ 32*F) :
    T*R*H^2*E ≤ 128*V*b^4*N^2 ∧
    (b*T ≤ 2*V*E ∨ T*H ≤ 2*V*N) ∧
    (b^2*T ≤ 16*V*E ∨ T*H^2*E ≤ 32*V*b^2*N^2) ∧
    (H*E ≤ 64*b*N ∨ R*T^2*H ≤ 32*V^2*b*N*E) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hv
    linarith only [Nat.mul_le_mul_right (T*R*H^2) hi',
      Nat.mul_le_mul_right (T^2*R*H^2) h1,Nat.mul_le_mul (Nat.pow_le_pow_left hf 2) hm]
  · rcases h2 with h|h
    · left;linarith only [Nat.mul_le_mul_right T h,hi]
    · right
      apply Nat.le_of_mul_le_mul_left _ hb
      linarith only [Nat.mul_le_mul_right (T*H) h,hf]
  · rcases h3 with h|h
    · left;linarith only [Nat.mul_le_mul_right T h,hi]
    · right
      apply Nat.le_of_mul_le_mul_left _ hv
      linarith only [Nat.mul_le_mul_right (T*H^2) hi',
        Nat.mul_le_mul_right (T^2*H^2) h,Nat.pow_le_pow_left hf 2]
  · rcases h4 with h|h
    · left
      apply Nat.le_of_mul_le_mul_left _ hv
      linarith only [Nat.mul_le_mul_right H hi',Nat.mul_le_mul_right (T*H) h,hf]
    · right
      rw [hR]
      linarith only [Nat.mul_le_mul_right (K*T^2*H) h,Nat.mul_le_mul hf hi]

def First (b R H E V : ℕ) : Prop :=
  V*E ≤ R^2*2 ∧ R^2*H^2*E ≤ V*b^6*2^9 ∧
    (b*R ≤ V*E*2 ∨ R*H ≤ V*b*2^2) ∧
    (b^2*R ≤ V*E*2^4 ∨ R*H^2*E ≤ V*b^4*2^7) ∧
    (H*E ≤ b^2*2^7 ∨ R^3*H ≤ V^2*b^2*E*2^6) ∧ Sharp b R H E V

def Second (b R H E V : ℕ) : Prop :=
  R^2 ≤ V*E ∧ R^3*H^2*E ≤ V*b^10*2^11 ∧
    (b*R^2 ≤ V*E*2 ∨ R^2*H ≤ V*b^3*2^3) ∧
    (H*E ≤ b^4*2^8 ∨ R^5*H ≤ V^2*b^4*E*2^7)

set_option maxHeartbeats 1500000 in
lemma ranges {b R H E V I L q β i : ℕ} (hb : 7 ≤ b) (hq : 0 < q)
    (hr : R = q^β) (hi : I = q^i) (hβ : β ≤ i)
    (hB : R ∣ row b) (hL : 0 < L) (hl : L*H ≤ V) (hv : 0 < V)
    (hib : b ∣ I+L) (hu : I ≤ V*E) (hw : V*E ≤ 2*I) :
    First b R H E V ∨ Second b R H E V ∨ R^3 ≤ V*E := by
  have hR : 0 < R := hr.symm ▸ pow_pos hq β
  obtain ⟨M,hm⟩ := hB
  have hM : 0 < M := by
    by_contra! h
    rw [show M=0 by omega,mul_zero] at hm
    unfold row at hm;omega
  have hm2 : R*M ≤ 2*b^2 := hm.symm.trans_le (row_bound (by omega)).le
  by_cases h : i ≤ 2*β
  · left
    let K := q^(i-β)
    let P := q^(2*β-i)
    have hK : 0 < K := pow_pos hq _
    have hP : 0 < P := pow_pos hq _
    have hRK : R = K*P := by unfold K P;rw [hr,← pow_add];congr 1;omega
    have hI : I = K*R := by unfold K;rw [hi,hr,← pow_add,Nat.sub_add_cancel hβ]
    have hT : b ∣ K+L*M := by
      have h' := shift (j:=1) (K:=K) hm (L:=L) (by rwa [pow_one,← hI])
      rwa [pow_one] at h'
    have hB' : row b = K*P*M := by rw [← hRK,hm]
    obtain ⟨h1,h2,h3,h4,h5⟩ := tier hb hK hP hM (Nat.mul_pos hL hM) hB' hT
      (show K=q^(i-β) by rfl) (show P=q^(2*β-i) by rfl)
    have hf : L*M*R*H ≤ V*b*(2*b) := by linarith only [Nat.mul_le_mul hl hm2]
    rw [hI] at hu hw
    obtain ⟨c1,c2,c3,c4⟩ := translate (show 0 < b by omega) hv hRK hm2 hf hu hw h1 h2 h3 h4
    have hI2 : I ≤ R^2 := by
      rw [hi,hr,← pow_mul,mul_comm β]
      exact Nat.pow_le_pow_right hq h
    unfold First
    refine ⟨by linarith only [hw,hI,hI2],by linarith only [c1],?_,?_,?_,?_⟩
    · rcases c2 with t|t
      · left;linarith only [t]
      · right;linarith only [t]
    · rcases c3 with t|t
      · left;linarith only [t]
      · right;linarith only [t]
    · rcases c4 with t|t
      · left;linarith only [t]
      · right;linarith only [t]
    rw [hRK] at hu hw hf ⊢
    apply sharpen (show 0 < b by omega) hK hP hv hl (show L*M*(K*P)*H ≤ 2*V*b^2 by linarith only [hf]) hu hw
    rcases le_total K (L*M) with t|t
    · exact Or.inr (Or.inl t)
    exact (h5 t L rfl).imp_right Or.inr
  right
  by_cases h' : i ≤ 3*β
  · left
    let K := q^(i-2*β)
    let P := q^(3*β-i)
    have hK : 0 < K := pow_pos hq _
    have hP : 0 < P := pow_pos hq _
    have hRK : R = K*P := by unfold K P;rw [hr,← pow_add];congr 1;omega
    have hI : I = K*R^2 := by unfold K;rw [hi,hr,← pow_mul,← pow_add];congr 1;omega
    have hT : b ∣ K+L*M^2 := shift (j:=2) hm (by rwa [← hI])
    have hB' : row b = K*P*M := by rw [← hRK,hm]
    obtain ⟨h1,h2,h3,h4,_⟩ := tier hb hK hP hM (Nat.mul_pos hL (pow_pos hM 2)) hB' hT
      (show K=q^(i-2*β) by rfl) (show P=q^(3*β-i) by rfl)
    have hf : L*M^2*R^2*H ≤ V*b*(4*b^3) := by
      linarith only [Nat.mul_le_mul hl (Nat.pow_le_pow_left hm2 2)]
    have hI2 : R^2 ≤ I := by
      rw [hi,hr,← pow_mul];exact Nat.pow_le_pow_right hq (by omega)
    have hlow := hI2.trans hu
    rw [hI] at hu hw
    obtain ⟨c1,c2,_,c4⟩ := translate (show 0 < b by omega) hv hRK hm2 hf hu hw h1 h2 h3 h4
    unfold Second
    refine ⟨hlow,by linarith only [c1],?_,?_⟩
    · rcases c2 with t|t
      · left;linarith only [t]
      · right;linarith only [t]
    · rcases c4 with t|t
      · left;linarith only [t]
      · right;linarith only [t]
  right
  apply le_trans _ hu
  rw [hi,hr,← pow_mul];exact Nat.pow_le_pow_right hq (by omega)

end SourceTiers

lemma tail_norm {a D V n : ℕ}
    (hv : 1 ≤ V) (h : V = D*a ∨ V = D*a^2) (ha : n ∣ row a) (hn : n ∣ V-1) :
    n ∣ row D := by
  unfold row at ha ⊢
  zify [hv] at ha hn ⊢
  rw [show (D:ℤ)^2+D+1 = ((a:ℤ)^2+a+1)+((D:ℤ)-a)*((D:ℤ)+a+1) by ring]
  apply dvd_add ha
  rcases h with h|h
  · apply dvd_mul_of_dvd_right
    rw [h] at hn
    push_cast at hn
    rw [show (D:ℤ)+a+1 = D*((a:ℤ)^2+a+1)-((a:ℤ)+1)*((D:ℤ)*a-1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hn _)
  · apply dvd_mul_of_dvd_left
    rw [h] at hn
    push_cast at hn
    rw [show (D:ℤ)-a = a*((D:ℤ)*(a:ℤ)^2-1)-((a:ℤ)-1)*((a:ℤ)^2+a+1)*D by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma tail_c_ss1_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨2,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨2,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨2,0,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v10 : cmp u ⟨2,0,0,0,1,0,1,0⟩ ⟨0,0,0,2,0,0,0,1⟩)
    (v11 : cmp u ⟨0,0,0,2,0,2,1,0⟩ ⟨2,6,0,0,1,0,0,9⟩)
    (c0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c3 : cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,1,0,1,0,0⟩ ⟨2,1,0,0,1,0,0,2⟩)
    (c4 : cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,4⟩ ∨
      cmp u ⟨0,0,0,1,0,2,1,0⟩ ⟨2,4,0,0,1,0,0,7⟩)
    (c5 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,1,0,0⟩ ⟨4,2,0,0,2,0,1,6⟩)
    (c6 : cmp u ⟨4,0,0,0,2,0,2,0⟩ ⟨0,0,0,3,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,3,0,5,0,0,0,0⟩ ⟨8,0,0,0,4,0,4,7⟩ ∨
      cmp u ⟨0,0,0,5,0,2,0,0⟩ ⟨8,2,0,0,4,0,2,9⟩ ∨
      cmp u ⟨0,0,0,5,0,2,0,0⟩ ⟨8,2,0,0,4,0,2,8⟩ ∨
      cmp u ⟨0,1,0,5,0,1,0,0⟩ ⟨8,0,0,0,4,0,3,7⟩ ∨
      cmp u ⟨0,3,0,0,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,7⟩ ∨
      cmp u ⟨0,0,0,0,0,2,1,0⟩ ⟨2,2,0,0,1,0,0,10⟩ ∨
      cmp u ⟨0,0,0,0,0,2,1,0⟩ ⟨2,2,0,0,1,0,0,9⟩ ∨
      cmp u ⟨0,1,0,0,0,1,0,0⟩ ⟨2,0,0,0,1,0,0,7⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨16,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t12|t12
  · rcases c3 with t13|t13
    · rcases c5 with t14|t14
      · exact finish 1 ⟨0,0,0,0,0,0,0,15⟩ hu
            (mul (mul v1 (raise 6 v5)) (mul t13 (raise 5 t14))) (by decide) rfl
      · rcases c0 with t15|t15
        · rcases c2 with t16|t16
          · exact finish 6 ⟨0,0,0,0,0,0,0,104⟩ hu
                (mul (mul (raise 21 v1) (mul (raise 10 v2) (raise 10 v4))) (mul (mul (raise 2 v5) (raise 15 t12)) (mul (raise 30 t15) (raise 4 t16)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,38⟩ hu
                (mul (mul v1 (raise 5 v3)) (mul (raise 6 v5) (mul (raise 4 v10) (raise 9 t16)))) (by decide) rfl
        · rcases c4 with t16|t16
          · exact finish 22 ⟨0,0,0,0,0,0,0,288⟩ hu
                (mul (mul (raise 35 v1) (mul (raise 10 v4) (raise 36 v5))) (mul (mul (raise 40 v11) (raise 15 t12)) (mul (raise 34 t15) (raise 38 t16)))) (by decide) rfl
          · rcases c6 with t17|t17|t17|t17|t17|t17|t17|t17|t17|t17
            · exact finish 6 ⟨0,0,0,0,0,0,0,70⟩ hu
                  (mul (mul (raise 9 v1) (mul (raise 2 v4) (raise 18 v5))) (mul (mul (raise 3 t12) (raise 24 t14)) (mul (raise 6 t15) (raise 16 t17)))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,40⟩ hu
                  (mul (mul v1 (raise 6 v5)) (mul t13 (raise 5 t17))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,58⟩ hu
                  (mul (mul (raise 3 v1) (mul (raise 2 v4) (raise 3 t12))) (mul (mul (raise 4 t14) (raise 18 t15)) (mul (raise 10 t16) (raise 4 t17)))) (by decide) rfl
            · exact finish 22 ⟨0,0,0,0,0,0,0,330⟩ hu
                  (mul (mul (raise 9 v1) (mul (raise 6 v4) (raise 12 v5))) (mul (mul (raise 9 t12) (raise 62 t15)) (mul (raise 22 t16) (raise 24 t17)))) (by decide) rfl
            · exact finish 22 ⟨0,0,0,0,0,0,0,354⟩ hu
                  (mul (mul (raise 9 v1) (mul (raise 6 v4) (raise 12 v5))) (mul (mul (raise 9 t12) (raise 62 t15)) (mul (raise 22 t16) (raise 24 t17)))) (by decide) rfl
            · exact finish 10 ⟨0,0,0,0,0,0,0,158⟩ hu
                  (mul (mul (raise 3 v1) (mul (raise 2 v4) (raise 12 v5))) (mul (mul (raise 3 t12) (raise 26 t15)) (mul (raise 18 t16) (raise 8 t17)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,38⟩ hu
                  (mul (mul (raise 3 v1) (mul (raise 2 v4) (raise 3 t12))) (mul (mul (raise 12 t14) (raise 18 t15)) (mul (raise 6 t16) (raise 4 t17)))) (by decide) rfl
            · exact finish 14 ⟨0,0,0,0,0,0,0,138⟩ hu
                  (mul (mul (raise 13 v1) (mul (raise 6 v4) (raise 9 t12))) (mul (mul (raise 32 t14) (raise 38 t15)) (mul (raise 2 t16) (raise 8 t17)))) (by decide) rfl
            · exact finish 14 ⟨0,0,0,0,0,0,0,146⟩ hu
                  (mul (mul (raise 13 v1) (mul (raise 6 v4) (raise 9 t12))) (mul (mul (raise 32 t14) (raise 38 t15)) (mul (raise 2 t16) (raise 8 t17)))) (by decide) rfl
            · exact finish 20 ⟨0,0,0,0,0,0,0,238⟩ hu
                  (mul (mul (raise 2 v4) (mul (raise 33 v5) (raise 3 t12))) (mul (mul (raise 28 t14) (raise 52 t15)) (mul (raise 23 t16) (raise 20 t17)))) (by decide) rfl
    · rcases c2 with t14|t14
      · exact finish 1 ⟨0,0,0,0,0,0,0,29⟩ hu
            (mul (mul v1 (raise 2 v5)) (mul (raise 5 t13) (raise 4 t14))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,38⟩ hu
            (mul (mul v1 (raise 5 v3)) (mul (raise 6 v5) (mul (raise 4 v10) (raise 9 t14)))) (by decide) rfl
  · rcases c5 with t13|t13
    · rcases c3 with t14|t14
      · exact finish 1 ⟨0,0,0,0,0,0,0,15⟩ hu
            (mul (mul v1 (raise 6 v5)) (mul (raise 5 t13) t14)) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,21⟩ hu
            (mul (mul v1 (raise 6 v5)) (mul (raise 4 t13) t14)) (by decide) rfl
    · rcases c0 with t14|t14
      · rcases c2 with t15|t15
        · exact finish 6 ⟨0,0,0,0,0,0,0,109⟩ hu
              (mul (mul (raise 21 v1) (mul (raise 5 v2) (raise 5 v4))) (mul (mul (raise 7 v5) (raise 15 t12)) (mul (raise 30 t14) (raise 14 t15)))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,38⟩ hu
              (mul (mul v1 (raise 5 v3)) (mul (raise 6 v5) (mul (raise 4 v10) (raise 9 t15)))) (by decide) rfl
      · rcases c4 with t15|t15
        · exact finish 8 ⟨0,0,0,0,0,0,0,111⟩ hu
              (mul (mul (raise 13 v1) (mul (raise 2 v4) (raise 15 v5))) (mul (mul (raise 14 v11) (raise 6 t12)) (mul (raise 14 t14) (raise 13 t15)))) (by decide) rfl
        · rcases c6 with t16|t16|t16|t16|t16|t16|t16|t16|t16|t16
          · exact finish 16 ⟨0,0,0,0,0,0,0,202⟩ hu
                (mul (mul (raise 24 v1) (mul (raise 5 v4) (raise 15 t12))) (mul (mul (raise 36 t13) (raise 44 t14)) (mul (raise 7 t15) t16))) (by decide) rfl
          · exact finish 17 ⟨0,0,0,0,0,0,0,631⟩ hu
                (mul (mul (raise 21 v1) (mul (raise 7 v3) (raise 98 v5))) (mul v6 (mul (raise 7 t13) (raise 91 t16)))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,0,0,85⟩ hu
                (mul (mul (raise 9 v1) (mul (raise 2 v4) (raise 6 t12))) (mul (mul (raise 13 t13) (raise 20 t14)) (mul (raise 5 t15) t16))) (by decide) rfl
          · exact finish 20 ⟨0,0,0,0,0,0,0,309⟩ hu
                (mul (mul (raise 9 v1) (mul (raise 3 v4) (raise 15 v5))) (mul (mul (raise 9 t12) (raise 58 t14)) (mul (raise 20 t15) (raise 21 t16)))) (by decide) rfl
          · exact finish 20 ⟨0,0,0,0,0,0,0,330⟩ hu
                (mul (mul (raise 9 v1) (mul (raise 3 v4) (raise 15 v5))) (mul (mul (raise 9 t12) (raise 58 t14)) (mul (raise 20 t15) (raise 21 t16)))) (by decide) rfl
          · exact finish 9 ⟨0,0,0,0,0,0,0,145⟩ hu
                (mul (mul (raise 3 v1) (mul v4 (raise 12 v5))) (mul (mul (raise 3 t12) (raise 24 t14)) (mul (raise 16 t15) (raise 7 t16)))) (by decide) rfl
          · exact finish 7 ⟨0,0,0,0,0,0,0,80⟩ hu
                (mul (mul (raise 9 v1) (mul (raise 2 v4) (raise 6 t12))) (mul (mul (raise 15 t13) (raise 20 t14)) (mul (raise 4 t15) t16))) (by decide) rfl
          · exact finish 10 ⟨0,0,0,0,0,0,0,123⟩ hu
                (mul (mul (raise 14 v1) (mul (raise 3 v4) (raise 9 t12))) (mul (mul (raise 22 t13) (raise 28 t14)) (mul (raise 4 t15) t16))) (by decide) rfl
          · exact finish 10 ⟨0,0,0,0,0,0,0,124⟩ hu
                (mul (mul (raise 14 v1) (mul (raise 3 v4) (raise 9 t12))) (mul (mul (raise 22 t13) (raise 28 t14)) (mul (raise 4 t15) t16))) (by decide) rfl
          · exact finish 23 ⟨0,0,0,0,0,0,0,290⟩ hu
                (mul (mul (raise 33 v1) (mul (raise 7 v4) (raise 21 t12))) (mul (mul (raise 50 t13) (raise 64 t14)) (mul (raise 11 t15) t16))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_ss1 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ a^2*D)
    (v4 : H^3 ≤ a^2*D*E)
    (v5 : X*R*2^2 ≤ a^2*D*E)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v10 : a^2*D*E ≤ R^2*2)
    (v11 : R^2*H^2*E ≤ a^2*b^6*D*2^9)
    (c0 : R ≤ a*b*2^3 ∨
      X^2 ≤ a*b*2^3)
    (c1 : X ≤ D^2*2 ∨
      H ≤ D^2*2)
    (c2 : X ≤ b*2 ∨
      R ≤ b*2)
    (c3 : b*R ≤ a^2*D*E*2 ∨
      R*H ≤ a^2*b*D*2^2)
    (c4 : b^2*R ≤ a^2*D*E*2^4 ∨
      R*H^2*E ≤ a^2*b^4*D*2^7)
    (c5 : H*E ≤ b^2*2^7 ∨
      R^3*H ≤ a^4*b^2*D^2*E*2^6)
    (c6 : a^4*D^2*E^2 ≤ R^3*2^2 ∨
      H*E ≤ b^2*2^2 ∨
      b^3*R^5 ≤ a^8*D^4*E^4*2^7 ∨
      R^5*H^2 ≤ a^8*b^2*D^4*E^2*2^9 ∨
      R^5*H^2 ≤ a^8*b^2*D^4*E^2*2^8 ∨
      b*R^5*H ≤ a^8*D^4*E^3*2^7 ∨
      b^3 ≤ a^2*D*E*2^7 ∨
      H^2*E ≤ a^2*b^2*D*2^10 ∨
      H^2*E ≤ a^2*b^2*D*2^9 ∨
      b*H ≤ a^2*D*2^7) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a^2)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_ss1_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v1 v2 v3 v4 v5 v6 v10 v11 c0 c1 c2 c3 c4 c5 c6
  rw [show 2^40*a^2*b^9*E^2*(D*a^2)^7 = 2^40*a^16*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_ss2_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨2,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨2,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨2,0,0,0,1,0,1,0⟩)
    (v9 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,0⟩)
    (v11 : cmp u ⟨0,0,0,3,0,2,1,0⟩ ⟨2,10,0,0,1,0,0,11⟩)
    (c0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    (c3 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,2,0,1,0,0⟩ ⟨2,3,0,0,1,0,0,3⟩)
    (c5 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,4,0,0,0,0,0,8⟩ ∨
      cmp u ⟨0,0,0,5,0,1,0,0⟩ ⟨4,4,0,0,2,0,1,7⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨16,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t12|t12
  · rcases c3 with t13|t13
    · rcases c5 with t14|t14
      · rcases c2 with t15|t15
        · exact finish 3 ⟨0,0,0,0,0,0,0,63⟩ hu
              (mul (mul (raise 3 v1) (mul (raise 11 v3) v11)) (mul (raise 9 t13) (mul (raise 2 t14) (raise 18 t15)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,94⟩ hu
              (mul (mul (raise 10 v0) (mul (raise 14 v1) (raise 9 v3))) (mul (mul (raise 2 v4) (raise 4 v5)) (mul (raise 3 t12) (raise 17 t15)))) (by decide) rfl
      · rcases c2 with t15|t15
        · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
              (mul (mul v1 (raise 4 v3)) (mul t13 (mul t14 (raise 6 t15)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,0,0,0,94⟩ hu
              (mul (mul (raise 10 v0) (mul (raise 14 v1) (raise 9 v3))) (mul (mul (raise 2 v4) (raise 4 v5)) (mul (raise 3 t12) (raise 17 t15)))) (by decide) rfl
    · rcases c2 with t14|t14
      · rcases c0 with t15|t15
        · exact finish 2 ⟨0,0,0,0,0,0,0,48⟩ hu
              (mul (mul (raise 7 v1) (mul (raise 2 v4) (raise 2 v9))) (mul (mul (raise 3 t12) (raise 4 t13)) (mul (raise 4 t14) (raise 2 t15)))) (by decide) rfl
        · exact finish 45 ⟨0,0,0,0,0,0,0,1161⟩ hu
              (mul (mul (raise 112 v3) (mul (raise 8 v4) (raise 27 v5))) (mul (mul (raise 55 v9) (raise 12 t12)) (mul (raise 89 t13) (raise 138 t15)))) (by decide) rfl
      · exact finish 3 ⟨0,0,0,0,0,0,0,94⟩ hu
            (mul (mul (raise 10 v0) (mul (raise 14 v1) (raise 9 v3))) (mul (mul (raise 2 v4) (raise 4 v5)) (mul (raise 3 t12) (raise 17 t14)))) (by decide) rfl
  · rcases c2 with t13|t13
    · rcases c3 with t14|t14
      · exact finish 4 ⟨0,0,0,0,0,0,0,93⟩ hu
            (mul (mul (raise 22 v1) (mul (raise 13 v2) (raise 3 v4))) (mul (mul v11 (raise 9 t12)) (mul (raise 6 t13) (raise 6 t14)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,51⟩ hu
            (mul (mul (raise 8 v1) (mul v4 (raise 3 v9))) (mul (raise 3 t12) (mul (raise 6 t13) (raise 4 t14)))) (by decide) rfl
    · exact finish 9 ⟨0,0,0,0,0,0,0,278⟩ hu
          (mul (mul (raise 32 v0) (mul (raise 49 v1) (raise 21 v3))) (mul (mul (raise 4 v4) (raise 14 v5)) (mul (raise 12 t12) (raise 49 t13)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_ss2 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ a^2*D)
    (v4 : H^3 ≤ a^2*D*E)
    (v5 : X*R*2^2 ≤ a^2*D*E)
    (v9 : R^2 ≤ a^2*D*E)
    (v11 : R^3*H^2*E ≤ a^2*b^10*D*2^11)
    (c0 : R ≤ a*b*2^3 ∨
      X^2 ≤ a*b*2^3)
    (c1 : X ≤ D^2*2 ∨
      H ≤ D^2*2)
    (c2 : X ≤ b*2 ∨
      R ≤ b*2)
    (c3 : b*R^2 ≤ a^2*D*E*2 ∨
      R^2*H ≤ a^2*b^3*D*2^3)
    (c5 : H*E ≤ b^4*2^8 ∨
      R^5*H ≤ a^4*b^4*D^2*E*2^7) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a^2)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_ss2_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v5 v9 v11 c0 c1 c2 c3 c5
  rw [show 2^40*a^2*b^9*E^2*(D*a^2)^7 = 2^40*a^16*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_ss3_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨2,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨2,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨2,0,0,0,1,0,1,0⟩)
    (v9 : cmp u ⟨0,0,0,3,0,0,0,0⟩ ⟨2,0,0,0,1,0,1,0⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩ ∨
      cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,1⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨16,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t10|t10
  · rcases c2 with t11|t11
    · exact finish 3 ⟨0,0,0,0,0,0,0,97⟩ hu
          (mul (mul (raise 3 v1) (mul (raise 5 v2) (raise 15 v3))) (mul v5 (mul (raise 5 v9) (raise 17 t11)))) (by decide) rfl
    · exact finish 3 ⟨0,0,0,0,0,0,0,94⟩ hu
          (mul (mul (raise 10 v0) (mul (raise 14 v1) (raise 9 v3))) (mul (mul (raise 2 v4) (raise 4 v5)) (mul (raise 3 t10) (raise 17 t11)))) (by decide) rfl
  · exact finish 6 ⟨0,0,0,0,0,0,0,162⟩ hu
        (mul (mul (raise 12 v0) (mul (raise 42 v1) (raise 21 v2))) (mul (raise 5 v4) (mul (raise 7 v9) (raise 15 t10)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_ss3 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : R ≤ b^2*2)
    (v3 : H ≤ a^2*D)
    (v4 : H^3 ≤ a^2*D*E)
    (v5 : X*R*2^2 ≤ a^2*D*E)
    (v9 : R^3 ≤ a^2*D*E)
    (c1 : X ≤ D^2*2 ∨
      H ≤ D^2*2)
    (c2 : X ≤ b*2 ∨
      R ≤ b*2) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a^2)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_ss3_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v5 v9 c1 c2
  rw [show 2^40*a^2*b^9*E^2*(D*a^2)^7 = 2^40*a^16*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

set_option maxHeartbeats 1700000 in
lemma Data.tail_tiers (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) (hbC : b ∣ (c+1)/2)
    {V : ℕ} (hv : 2 ≤ V) (hz : q^(e+1) = 1+c*V) :
    let X := q^(row a).factorization q
    let R := q^(row b).factorization q
    let H := q^(c+1).factorization q
    let E := (c+1)/H
    2 ≤ E ∧ H ∣ V-1 ∧ H ≤ V ∧ H^3 ≤ V*E ∧ X*R*2^2 ≤ V*E ∧
      a^8*b^43 ≤ H^20*E^20 ∧ b*V*E ≤ 4*q*s*X*R ∧
      (R ≤ a*b*2^3 ∨ X^2 ≤ a*b*2^3) ∧ (X ≤ b*2 ∨ R ≤ b*2) ∧
      (SourceTiers.First b R H E V ∨ SourceTiers.Second b R H E V ∨ R^3 ≤ V*E) := by
  have hq := d.large_q bad
  have hab := d.ab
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
  obtain ⟨he,hh,hhv,_⟩ := d.geo_inputs hv hz (show γ ≤ e by omega)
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
  have hh3 : H^3 ≤ V*E := by
    apply Nat.le_of_mul_le_mul_left _ hp
    have h4 : H^4 ≤ q^(e+1) := by
      unfold H
      rw [← pow_mul,mul_comm γ]
      exact Nat.pow_le_pow_right d.pq.pos (by omega)
    linarith only [h4,hY,Nat.mul_le_mul_left H hy.1]
  have hbt := ((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans hab).ne').pow_right
    ((sig s).factorization q)
  have htq : b*tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
    (hbt.mul_dvd_of_dvd_of_dvd ht (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hst : b*V*E ≤ 4*q*s*X*R := by
    have hu := Nat.mul_le_mul_left b hy.2
    unfold Y at hu
    linarith only [hu,Nat.mul_le_mul_right (2*q*X*R) htq]
  have hxR : X ≤ 2*b ∨ R ≤ 2*b := by
    let n := min α β
    have h1 := (pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans hxa
    have h2 := (pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hrb
    have hl := common_row_sum hab d.pq hq h1 h2
    unfold X R
    rcases (show n=α ∨ n=β by unfold n;omega) with h|h <;> rw [h] at hl <;> omega
  have hxr : X*R*2^2 ≤ V*E := by
    have hq' : 4 ≤ q * tailQ q s :=
      le_trans (by omega : 4 ≤ q) (Nat.le_mul_of_pos_right _ (pow_pos d.pq.pos _))
    apply le_trans _ hy.1
    unfold Y
    linarith only [Nat.mul_le_mul_right (X*R) hq']
  have hfloor : a^8*b^43 ≤ H^20*E^20 := by
    rw [← mul_pow,← hE]
    exact d.b_load_floor bad hc ht
  have hcross := pair_cross_lift d.pq hq d.pa.pos hab hxa hrb
  refine ⟨he,hh,hhv,hh3,hxr,hfloor,hst,?_,?_,?_⟩
  · rcases min_le_iff.mp hcross with t|t
    · left;change R ≤ a*b*2^3;change R ≤ 8*a*b at t;linarith only [t]
    · right;change X^2 ≤ a*b*2^3;change X^2 ≤ 8*a*b at t;linarith only [t]
  · simpa only [mul_comm] using hxR
  have hh' : H ∣ V-1 := hh
  obtain ⟨L,hL⟩ := hh'
  have hL0 : 0 < L := by by_contra! h;rw [show L=0 by omega,mul_zero] at hL;omega
  have hve : Y+L = V*E := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have h1 : H*(V*E) = (c+1)*V := by rw [← mul_assoc,mul_comm H V,mul_assoc,← hE,mul_comm]
    have h2 := hY.symm.trans hz
    rw [h1,mul_add,h2]
    linarith only [show V = 1+H*L by omega]
  have hbc : b ∣ c+1 := by
    have h2 : 2*((c+1)/2) = c+1 := by obtain ⟨t,ht'⟩ := d.oc;omega
    rw [← h2]
    exact dvd_mul_of_dvd_right hbC _
  rw [hE] at hbc
  have hbe : b ∣ E := (((Nat.coprime_primes d.pb d.pq).mpr
    (d.qa.trans hab).ne').pow_right γ).dvd_of_dvd_mul_left hbc
  let i := 1+(sig s).factorization q+α+β
  have hi : Y = q^i := by
    unfold i Y X R tailQ
    rw [pow_add,pow_add,pow_add,pow_one]
  exact SourceTiers.ranges (H:=H) (V:=V) (E:=E) d.b7 d.pq.pos (show R=q^β by rfl) hi (by unfold i;omega) hrb
    hL0 (by rw [mul_comm,← hL];omega) (by omega) (by rw [hve];exact dvd_mul_of_dvd_right hbe _)
    hy.1 hy.2

set_option maxHeartbeats 1600000 in
lemma SourceTiers.square_cost {a b X R D H E V : ℕ} (ha : 0 < a) (hab : a < b)
    (hx : 0 < X) (hr : 0 < R) (hd : 0 < D) (hp : 0 < H) (he : 0 < E)
    (hx2 : X ≤ 2*a^2) (hr2 : R ≤ 2*b^2) (hV : V = D*a^2)
    (hh : H ≤ V) (h3 : H^3 ≤ V*E) (hxr : X*R*2^2 ≤ V*E)
    (hfl : a^8*b^43 ≤ H^20*E^20)
    (h0 : R ≤ a*b*2^3 ∨ X^2 ≤ a*b*2^3) (h1 : X ≤ D^2*2 ∨ H ≤ D^2*2)
    (h2 : X ≤ b*2 ∨ R ≤ b*2)
    (hc : SourceTiers.First b R H E V ∨ SourceTiers.Second b R H E V ∨ R^3 ≤ V*E) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*V^7 := by
  subst V
  have hb : 0 < b := by omega
  rw [mul_comm 2] at hx2 hr2
  rw [mul_comm D] at hh h3 hxr
  rcases hc with hc|hc|hc
  · obtain ⟨u,v,w,x,y,z⟩ := hc
    apply PairBudget.tail_c_ss1 ha hb hx hr hd hp he hx2 hr2 hh h3 hxr hfl
      (by linarith only [u]) (by linarith only [v]) h0 h1 h2
    · exact w.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · exact x.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · exact y.imp_right (fun h => by linarith only [h])
    · rcases z with h|h|h|h|h|h|h|h
      · left;linarith only [h]
      · right;left;exact h
      · right;right;left;linarith only [h]
      · right;right;right;left;linarith only [h]
      · iterate 5 right
        left;linarith only [h]
      · iterate 6 right
        left;linarith only [h]
      · iterate 7 right
        left;linarith only [h]
      · iterate 9 right
        linarith only [h]
  · obtain ⟨u,v,w,x⟩ := hc
    apply PairBudget.tail_c_ss2 ha hb hx hr hd hp he hab.le hx2 hr2 hh h3 hxr
      (by linarith only [u]) (by linarith only [v]) h0 h1 h2
    · exact w.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · exact x.imp_right (fun h => by linarith only [h])
  · exact PairBudget.tail_c_ss3 ha hb hx hr hd hp he hab.le hx2 hr2 hh h3 hxr
      (by linarith only [hc]) h1 h2

/-- When b is in the tail, both copies of a cannot come from the high row. -/
theorem Data.tail_square (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) :
    ¬ a^2 ∣ sig (q^e) := by
  intro haS
  have hbC : b ∣ (c+1)/2 := (d.b_return bad hc).resolve_left
    (fun h => ((d.cross_tail bad hc ht).2 h).2 haS)
  have hq := d.large_q bad
  have hca := ((Nat.coprime_primes d.pc d.pa).mpr (d.ab.trans d.bc).ne').pow_right 2
  obtain ⟨v,hS⟩ := hca.mul_dvd_of_dvd_of_dvd hc haS
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let D := (q-1)*v
  let V := D*a^2
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let H := q^γ
  let E := (c+1)/H
  let X := q^α
  let R := q^β
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hp : 0 < H := pow_pos d.pq.pos _
  have hx : 0 < X := pow_pos d.pq.pos _
  have hr : 0 < R := pow_pos d.pq.pos _
  have hxa : q^α ∣ row a := Nat.ordProj_dvd _ _
  have hrb : q^β ∣ row b := Nat.ordProj_dvd _ _
  have ha := d.qa
  have hab := d.ab
  have hx2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row a) hxa).trans (row_bound (by omega)).le
  have hr2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row b) hrb).trans (row_bound (by omega)).le
  have hd : 6 ≤ D := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ D) (Nat.le_mul_of_pos_right _ (pow_pos d.pa.pos _))
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V D;ring
  obtain ⟨he,hh,hhv,h3,hxr,hfl,hst,h0,h2,htier⟩ := d.tail_tiers bad hc ht hbC hv hz
  change 2 ≤ E at he
  change q^γ ∣ V-1 at hh
  have h1 : X ≤ D^2*2 ∨ H ≤ D^2*2 := by
    have hnd := tail_norm (show 1 ≤ V by omega) (Or.inr (show V=D*a^2 by rfl))
      ((pow_dvd_pow q (min_le_left α γ)).trans hxa) ((pow_dvd_pow q (min_le_right α γ)).trans hh)
    have hlim := (Nat.le_of_dvd (by unfold row;omega : 0 < row D) hnd).trans (row_bound (by omega)).le
    rw [mul_comm 2] at hlim
    rcases le_total α γ with t|t
    · left;rwa [min_eq_left t] at hlim
    · right;rwa [min_eq_right t] at hlim
  apply bad
  apply split_absorb hq d.pb.pos hp (show 0 < V by omega) (by omega) hE hst
  exact SourceTiers.square_cost d.pa.pos hab hx hr (show 0 < D by omega) hp (by omega) hx2 hr2
    (show V = D*a^2 by rfl) hhv h3 hxr hfl h0 h1 h2 htier

lemma tail_ab_xh {a q α γ D : ℕ} (_pq : q.Prime)
    (ha : 11 ≤ a) (hd : 6 ≤ D) (hA : q^α ∣ row a) (hH : q^γ ∣ D*a-1) :
    q^(min α γ) ∣ a+D+1 ∧
      (q^α ≤ a*2^2 ∨ q^α ≤ D*2^2 ∨ q^γ ≤ a*2^2 ∨ q^γ ≤ D*2^2) := by
  have hnA := (pow_dvd_pow q (min_le_left α γ)).trans hA
  have hnH := (pow_dvd_pow q (min_le_right α γ)).trans hH
  have hp : 1 ≤ D*a := by exact Nat.mul_pos (by omega) (by omega)
  have hi : D*row a=(D*a-1)*(a+1)+(a+D+1) := by
    unfold row
    linarith only [congrArg (fun z => z*(a+1)) (Nat.sub_add_cancel hp)]
  have hx := dvd_mul_of_dvd_right hnA D
  rw [hi] at hx
  have h := (Nat.dvd_add_right (dvd_mul_of_dvd_left hnH (a+1))).mp hx
  refine ⟨h,?_⟩
  have hl := Nat.le_of_dvd (show 0 < a+D+1 by omega) h
  rcases le_total α γ with h1|h1
  · rw [min_eq_left h1] at hl
    omega
  · rw [min_eq_right h1] at hl
    omega

private lemma tail_sb_bound {a b N w : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hA : N ∣ row a) (hB : a ∣ row b)
    (hw : w=b-a ∨ w=a+b+1) (hn : N ∣ w) :
    N^2 ≤ a^3*2^4 ∨ a*N^2 ≤ b^2*2^4 := by
  have hpos : 0 < row a := by unfold row;positivity
  obtain ⟨Y,hy,haY,hnY,hmax⟩ : ∃ Y : ℕ, 0 < Y ∧ a ∣ Y ∧ N^2 ∣ Y ∧
      Y ≤ w^2+w*row a+(row a)^2 := by
    rcases hw with hp|hm
    · refine ⟨w^2+w*row a+(row a)^2,by positivity,?_,?_,le_rfl⟩
      · have hb : b=a+w := by omega
        rw [hb,show row (a+w)=a*(a+2*w+1)+row w by unfold row;ring] at hB
        have hd := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hB
        rw [show w^2+w*row a+(row a)^2 =
          a*((a+1)*(w+row a+1))+row w by unfold row;ring]
        exact dvd_add (dvd_mul_right _ _) hd
      · exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hn 2)
          (by rw [sq N];exact mul_dvd_mul hn hA)) (pow_dvd_pow_of_dvd hA 2)
    · have hi : w*row a < w^2+(row a)^2 := by
        rcases le_total w (row a) with h|h
        · have hp : 0 < w := by omega
          linarith only [Nat.mul_le_mul_right (row a) h,pow_pos hp 2]
        · linarith only [Nat.mul_le_mul_left w h,pow_pos hpos 2]
      refine ⟨w^2+(row a)^2-w*row a,Nat.sub_pos_of_lt hi,?_,?_,by omega⟩
      · have h1 : a ∣ row (a+b) := by
          rw [show row (a+b)=a*(a+2*b+1)+row b by unfold row;ring]
          exact dvd_add (dvd_mul_right _ _) hB
        apply (Nat.dvd_add_left (dvd_mul_right a ((a+1)*w))).mp
        rw [show w^2+(row a)^2-w*row a+a*((a+1)*w) =
          row (a+b)+a*((a+1)*(row a+1)) by
            have he := Nat.sub_add_cancel hi.le
            rw [hm] at he ⊢
            unfold row at he ⊢
            linarith only [he]]
        exact dvd_add h1 (dvd_mul_right _ _)
      · exact Nat.dvd_sub
          (dvd_add (pow_dvd_pow_of_dvd hn 2) (pow_dvd_pow_of_dvd hA 2))
          (by rw [sq N];exact mul_dvd_mul hn hA)
  have hxy : a*N^2 ∣ Y := by
    have hs := mul_dvd_mul haY (pow_dvd_pow_of_dvd hA 2)
    rw [show Y*(row a)^2=(a*((a+1)*(row a+1)))*Y+Y by unfold row;ring] at hs
    exact (Nat.dvd_add_right (mul_dvd_mul (dvd_mul_right _ _) hnY)).mp hs
  have hs := (Nat.le_of_dvd hy hxy).trans hmax
  have hw' : w ≤ 2*b := by rcases hw with h|h <;> omega
  have ha' := (row_bound (show 3 ≤ a by omega)).le
  have hu : ∀ L : ℕ, w ≤ 2*L → row a ≤ 2*L → a*N^2 ≤ L^2*2^4 := by
    intro L h1 h2
    linarith only [hs,Nat.pow_le_pow_left h1 2,Nat.pow_le_pow_left h2 2,
      Nat.mul_le_mul h1 h2,Nat.zero_le (L^2)]
  rcases le_total (a^2) b with h|h
  · exact .inr (hu b hw' (by omega))
  · left
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
    linarith only [hu (a^2) (by omega) ha']

lemma tail_ab_sb {a b q α β : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (hab : a < b)
    (hA : q^α ∣ row a) (hB : q^β ∣ row b) (ha : 11 ≤ a) (haB : a ∣ row b) :
    (q^α)^2 ≤ a^3*2^4 ∨ a*(q^α)^2 ≤ b^2*2^4 ∨
      (q^β)^2 ≤ a^3*2^4 ∨ a*(q^β)^2 ≤ b^2*2^4 := by
  have hnA := (pow_dvd_pow q (min_le_left α β)).trans hA
  have hnB := (pow_dvd_pow q (min_le_right α β)).trans hB
  have ht : (q^(min α β))^2 ≤ a^3*2^4 ∨ a*(q^(min α β))^2 ≤ b^2*2^4 := by
    rcases pair_cross_roots pq hq hab hnA hnB with hp|hm
    · exact tail_sb_bound ha hab hnA haB (.inl rfl) hp
    · exact tail_sb_bound ha hab hnA haB (.inr rfl) hm
  rcases le_total α β with h|h
  · rw [min_eq_left h] at ht
    exact ht.elim Or.inl (fun z => .inr (.inl z))
  · rw [min_eq_right h] at ht
    exact .inr (.inr ht)

lemma tail_ab_ck {a b q α β κ F : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hab : a < b) (hA : q^α ∣ row a) (hB : q^β ∣ row b)
    (hK : q^κ ∣ q^β) (hf : ¬ a ∣ F) (hb : b ∣ q^κ+F) :
    b*q^α ≤ 4*a*q^κ ∨ q^α ≤ 4*F ∨ b ≤ 4*a ∨ q^κ ≤ 4*F := by
  have hp := pow_pos pq.pos κ
  have hF : 0 < F := by
    by_contra! h
    exact hf (by rw [show F=0 by omega];exact dvd_zero _)
  by_cases ha : a=0
  · subst a
    have := Nat.le_of_dvd (show 0 < row 0 by unfold row;decide) hA
    norm_num [row] at this
    omega
  have hpa : 1 ≤ a := by omega
  let N := q^(min α κ)
  have hn : N ∣ q^κ := pow_dvd_pow q (min_le_right α κ)
  have hnA : N ∣ row a := (pow_dvd_pow _ (min_le_left α κ)).trans hA
  have hnB := hn.trans (hK.trans hB)
  obtain ⟨z,hz⟩ := hb
  have ht : b*N ≤ 4*a*q^κ ∨ N ≤ 4*F := by
    rcases pair_cross_roots pq hq hab hnA hnB with hp'|hm'
    · have he : (b-a)*z+a*z=q^κ+F := by
        linarith only [hz,congrArg (fun v => v*z) (Nat.sub_add_cancel hab.le)]
      have he' : a*z ≠ F := by
        intro h
        exact hf ⟨z,h.symm⟩
      rcases lt_or_gt_of_ne he' with h|h
      · have hd : N ∣ F-a*z := by
          rw [show F-a*z=(b-a)*z-q^κ by omega]
          exact Nat.dvd_sub (dvd_mul_of_dvd_left hp' z) hn
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
        right;omega
      · have hd : N ∣ a*z-F := by
          rw [show a*z-F=q^κ-(b-a)*z by omega]
          exact Nat.dvd_sub hn (dvd_mul_of_dvd_left hp' z)
        have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
        have h2 : N+F ≤ a*z := by omega
        left
        linarith only [Nat.mul_le_mul_left b h2,congrArg (fun v => a*v) hz,
          Nat.mul_le_mul_right F hab.le,Nat.zero_le (a*q^κ)]
    · have hd : N ∣ (a+1)*z+F := by
        have he : (a+b+1)*z=q^κ+((a+1)*z+F) := by linarith only [hz]
        have hh := dvd_mul_of_dvd_left hm' z
        rw [he] at hh
        exact (Nat.dvd_add_right hn).mp hh
      have hl := Nat.le_of_dvd (show 0 < (a+1)*z+F by omega) hd
      have h : b*N ≤ 2*a*q^κ+2*b*F := by
        linarith only [Nat.mul_le_mul_left b hl,congrArg (fun v => (a+1)*v) hz,
          Nat.mul_le_mul_right F (show a+1 ≤ b by omega),
          Nat.mul_le_mul_right (q^κ) hpa]
      by_cases h1 : b*N ≤ 4*a*q^κ
      · exact .inl h1
      right
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
      linarith only [h,h1]
  unfold N at ht
  rcases le_total α κ with h|h
  · rw [min_eq_left h] at ht
    exact ht.elim Or.inl (fun z => .inr (.inl z))
  · rw [min_eq_right h] at ht
    rcases ht with ht|ht
    · exact .inr (.inr (.inl (Nat.le_of_mul_le_mul_right ht hp)))
    · exact .inr (.inr (.inr ht))

namespace PairBudget

variable {u : Exp}

set_option maxHeartbeats 4000000 in
private lemma tail_c_sb1_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v10 : cmp u ⟨1,0,0,0,1,0,1,0⟩ ⟨0,0,0,2,0,0,0,1⟩)
    (c0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩)
    (c3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩)
    (c4 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩)
    (c5 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    (c6 : cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,1⟩ ∨
      cmp u ⟨0,0,0,1,0,1,0,0⟩ ⟨1,1,0,0,1,0,0,2⟩)
    (c7 : cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,4⟩ ∨
      cmp u ⟨0,0,0,1,0,2,1,0⟩ ⟨1,4,0,0,1,0,0,7⟩)
    (c8 : cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,7⟩ ∨
      cmp u ⟨0,0,0,3,0,1,0,0⟩ ⟨2,2,0,0,2,0,1,6⟩)
    (c9 : cmp u ⟨2,0,0,0,2,0,2,0⟩ ⟨0,0,0,3,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,1,0⟩ ⟨0,2,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,3,0,5,0,0,0,0⟩ ⟨4,0,0,0,4,0,4,7⟩ ∨
      cmp u ⟨0,0,0,5,0,2,0,0⟩ ⟨4,2,0,0,4,0,2,9⟩ ∨
      cmp u ⟨0,0,0,5,0,2,0,0⟩ ⟨4,2,0,0,4,0,2,8⟩ ∨
      cmp u ⟨0,1,0,5,0,1,0,0⟩ ⟨4,0,0,0,4,0,3,7⟩ ∨
      cmp u ⟨0,3,0,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,7⟩ ∨
      cmp u ⟨0,0,0,0,0,2,1,0⟩ ⟨1,2,0,0,1,0,0,10⟩ ∨
      cmp u ⟨0,0,0,0,0,2,1,0⟩ ⟨1,2,0,0,1,0,0,9⟩ ∨
      cmp u ⟨0,1,0,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,7⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t12|t12
  · rcases c2 with t13|t13|t13|t13
    · rcases c6 with t14|t14
      · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
            (mul (mul v1 (mul (raise 5 v2) (raise 5 v3))) (mul v5 (mul (raise 5 t13) t14))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,29⟩ hu
            (mul (mul v1 (mul (raise 4 v2) (raise 4 v3))) (mul (raise 2 v5) (mul (raise 4 t13) t14))) (by decide) rfl
    · rcases c6 with t14|t14
      · rcases c8 with t15|t15
        · exact finish 1 ⟨0,0,0,0,0,0,0,15⟩ hu
              (mul (mul v1 (raise 6 v5)) (mul t14 (raise 5 t15))) (by decide) rfl
        · rcases c7 with t16|t16
          · exact finish 6 ⟨0,0,0,0,0,0,0,127⟩ hu
                (mul (mul (raise 29 v1) (mul (raise 34 v2) (raise 18 v3))) (mul (mul (raise 4 v4) v5) (mul (raise 12 t13) (raise 7 t16)))) (by decide) rfl
          · rcases c9 with t17|t17|t17|t17|t17|t17|t17|t17|t17|t17
            · exact finish 1 ⟨0,0,0,0,0,0,0,12⟩ hu
                  (mul (mul (raise 4 v1) (mul (raise 3 v2) v4)) (mul (mul (raise 3 t13) t14) (mul (raise 2 t15) t17))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,40⟩ hu
                  (mul (mul v1 (raise 6 v5)) (mul t14 (raise 5 t17))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,0,0,0,66⟩ hu
                    (mul (mul (raise 6 v1) (mul (raise 6 v2) (raise 3 v4))) (mul (mul (raise 9 t13) (raise 13 t16)) (mul (raise 6 t17) (raise 17 t18)))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 13 ⟨0,0,0,0,0,0,0,204⟩ hu
                    (mul (mul (raise 30 v1) (mul (raise 24 v2) (raise 9 v4))) (mul (mul (raise 27 t13) (raise 7 t16)) (mul (raise 12 t17) (raise 17 t18)))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 13 ⟨0,0,0,0,0,0,0,216⟩ hu
                    (mul (mul (raise 30 v1) (mul (raise 24 v2) (raise 9 v4))) (mul (mul (raise 27 t13) (raise 7 t16)) (mul (raise 12 t17) (raise 17 t18)))) (by decide) rfl
            · exact finish 24 ⟨0,0,0,0,0,0,0,425⟩ hu
                  (mul (mul (raise 99 v1) (mul (raise 81 v2) (raise 3 v3))) (mul (mul (raise 23 v4) (raise 69 t13)) (mul (raise 17 t16) (raise 14 t17)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,26⟩ hu
                  (mul (mul (raise 27 v1) (mul (raise 27 v2) (raise 5 v4))) (mul (mul (raise 15 t13) (raise 3 t15)) (mul (raise 6 t16) (raise 10 t17)))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,54⟩ hu
                    (mul (mul (raise 5 v1) (mul (raise 3 v2) (raise 3 v4))) (mul (mul (raise 9 t13) (raise 13 t15)) (mul (raise 4 t17) (raise 14 t18)))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,58⟩ hu
                    (mul (mul (raise 5 v1) (mul (raise 3 v2) (raise 3 v4))) (mul (mul (raise 9 t13) (raise 13 t15)) (mul (raise 4 t17) (raise 14 t18)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,153⟩ hu
                  (mul (mul (raise 34 v1) (mul (raise 43 v2) (raise 17 v3))) (mul (mul (raise 3 v4) (raise 13 v5)) (mul (raise 9 t13) (raise 14 t17)))) (by decide) rfl
      · exact finish 7 ⟨0,0,0,0,0,0,0,191⟩ hu
            (mul (mul (raise 23 v1) (mul (raise 20 v2) (raise 4 v4))) (mul (mul (raise 14 v5) (raise 4 v10)) (mul (raise 12 t13) (raise 23 t14)))) (by decide) rfl
    · rcases c6 with t14|t14
      · exact finish 2 ⟨0,0,0,0,0,0,0,40⟩ hu
            (mul (mul (raise 7 v1) (mul (raise 10 v2) (raise 2 v5))) (mul (raise 5 t12) (mul (raise 10 t13) (raise 2 t14)))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
            (mul (mul (raise 3 v1) (mul (raise 4 v2) (raise 2 v5))) (mul (raise 2 t12) (mul (raise 4 t13) t14))) (by decide) rfl
    · rcases c6 with t14|t14
      · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
            (mul (mul (raise 6 v1) (raise 5 v2)) (mul v5 (mul (raise 5 t13) t14))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
            (mul (mul (raise 5 v1) (raise 4 v2)) (mul (raise 2 v5) (mul (raise 4 t13) t14))) (by decide) rfl
  · rcases c2 with t13|t13|t13|t13
    · rcases c6 with t14|t14
      · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
            (mul (mul v1 (mul (raise 5 v2) (raise 5 v3))) (mul v5 (mul (raise 5 t13) t14))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,29⟩ hu
            (mul (mul v1 (mul (raise 4 v2) (raise 4 v3))) (mul (raise 2 v5) (mul (raise 4 t13) t14))) (by decide) rfl
    · rcases c6 with t14|t14
      · rcases c8 with t15|t15
        · exact finish 1 ⟨0,0,0,0,0,0,0,15⟩ hu
              (mul (mul v1 (raise 6 v5)) (mul t14 (raise 5 t15))) (by decide) rfl
        · rcases c7 with t16|t16
          · exact finish 6 ⟨0,0,0,0,0,0,0,127⟩ hu
                (mul (mul (raise 29 v1) (mul (raise 34 v2) (raise 18 v3))) (mul (mul (raise 4 v4) v5) (mul (raise 12 t13) (raise 7 t16)))) (by decide) rfl
          · rcases c9 with t17|t17|t17|t17|t17|t17|t17|t17|t17|t17
            · exact finish 1 ⟨0,0,0,0,0,0,0,12⟩ hu
                  (mul (mul (raise 4 v1) (mul (raise 3 v2) v4)) (mul (mul (raise 3 t13) t14) (mul (raise 2 t15) t17))) (by decide) rfl
            · exact finish 1 ⟨0,0,0,0,0,0,0,40⟩ hu
                  (mul (mul v1 (raise 6 v5)) (mul t14 (raise 5 t17))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 7 ⟨0,0,0,0,0,0,0,66⟩ hu
                    (mul (mul (raise 6 v1) (mul (raise 6 v2) (raise 3 v4))) (mul (mul (raise 9 t13) (raise 13 t16)) (mul (raise 6 t17) (raise 17 t18)))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 13 ⟨0,0,0,0,0,0,0,204⟩ hu
                    (mul (mul (raise 30 v1) (mul (raise 24 v2) (raise 9 v4))) (mul (mul (raise 27 t13) (raise 7 t16)) (mul (raise 12 t17) (raise 17 t18)))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 13 ⟨0,0,0,0,0,0,0,216⟩ hu
                    (mul (mul (raise 30 v1) (mul (raise 24 v2) (raise 9 v4))) (mul (mul (raise 27 t13) (raise 7 t16)) (mul (raise 12 t17) (raise 17 t18)))) (by decide) rfl
            · exact finish 24 ⟨0,0,0,0,0,0,0,425⟩ hu
                  (mul (mul (raise 99 v1) (mul (raise 81 v2) (raise 3 v3))) (mul (mul (raise 23 v4) (raise 69 t13)) (mul (raise 17 t16) (raise 14 t17)))) (by decide) rfl
            · exact finish 6 ⟨0,0,0,0,0,0,0,26⟩ hu
                  (mul (mul (raise 27 v1) (mul (raise 27 v2) (raise 5 v4))) (mul (mul (raise 15 t13) (raise 3 t15)) (mul (raise 6 t16) (raise 10 t17)))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,54⟩ hu
                    (mul (mul (raise 5 v1) (mul (raise 3 v2) (raise 3 v4))) (mul (mul (raise 9 t13) (raise 13 t15)) (mul (raise 4 t17) (raise 14 t18)))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 4 ⟨0,0,0,0,0,0,0,73⟩ hu
                    (mul (mul (raise 10 v1) (mul (raise 11 v2) (raise 5 v3))) (mul (mul (raise 5 v4) (raise 3 v5)) (mul (raise 15 t13) (raise 14 t18)))) (by decide) rfl
              · exact finish 6 ⟨0,0,0,0,0,0,0,58⟩ hu
                    (mul (mul (raise 5 v1) (mul (raise 3 v2) (raise 3 v4))) (mul (mul (raise 9 t13) (raise 13 t15)) (mul (raise 4 t17) (raise 14 t18)))) (by decide) rfl
            · exact finish 8 ⟨0,0,0,0,0,0,0,153⟩ hu
                  (mul (mul (raise 34 v1) (mul (raise 43 v2) (raise 17 v3))) (mul (mul (raise 3 v4) (raise 13 v5)) (mul (raise 9 t13) (raise 14 t17)))) (by decide) rfl
      · exact finish 7 ⟨0,0,0,0,0,0,0,191⟩ hu
            (mul (mul (raise 23 v1) (mul (raise 20 v2) (raise 4 v4))) (mul (mul (raise 14 v5) (raise 4 v10)) (mul (raise 12 t13) (raise 23 t14)))) (by decide) rfl
    · rcases c5 with t14|t14|t14|t14
      · rcases c6 with t15|t15
        · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
              (mul (mul (raise 5 v2) (mul v3 v5)) (mul (mul (raise 2 t12) (raise 2 t13)) (mul (raise 3 t14) t15))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
              (mul (mul (raise 3 v2) (mul (raise 3 v5) v10)) (mul (mul t12 t13) (mul (raise 2 t14) (raise 3 t15)))) (by decide) rfl
      · rcases c3 with t15|t15|t15|t15
        · rcases c6 with t16|t16
          · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
                (mul (mul (raise 7 v1) (mul (raise 10 v2) (raise 2 v5))) (mul (raise 10 t13) (mul (raise 5 t15) (raise 2 t16)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
                (mul (mul (raise 2 v1) (mul v2 (raise 3 v5))) (mul v10 (mul t14 (raise 5 t16)))) (by decide) rfl
        · rcases c6 with t16|t16
          · exact finish 1 ⟨0,0,0,0,0,0,0,10⟩ hu
                (mul (mul v1 (mul (raise 5 v2) v5)) (mul (raise 5 t13) (mul (raise 5 t15) t16))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
                (mul (mul (raise 2 v1) (mul v2 (raise 3 v5))) (mul v10 (mul t14 (raise 5 t16)))) (by decide) rfl
        · rcases c6 with t16|t16
          · exact finish 2 ⟨0,0,0,0,0,0,0,45⟩ hu
                (mul (mul (raise 12 v1) (raise 10 v2)) (mul (raise 2 v5) (mul (raise 5 t15) (raise 2 t16)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
                (mul (mul (raise 2 v1) (mul v2 (raise 3 v5))) (mul v10 (mul t14 (raise 5 t16)))) (by decide) rfl
        · rcases c6 with t16|t16
          · rcases c4 with t17|t17|t17|t17
            · rcases c0 with t18|t18
              · exact finish 3 ⟨0,0,0,0,0,0,0,46⟩ hu
                    (mul (mul (raise 5 v1) (mul (raise 2 v2) (raise 6 v5))) (mul (mul (raise 5 t12) (raise 5 t14)) (mul (raise 5 t15) (raise 13 t18)))) (by decide) rfl
              · rcases c9 with t19|t19|t19|t19|t19|t19|t19|t19|t19|t19
                · exact finish 3 ⟨0,0,0,0,0,0,0,45⟩ hu
                      (mul (mul (raise 15 v1) (mul (raise 17 v2) (raise 5 t12))) (mul (mul (raise 5 t15) (raise 10 t16)) (mul (raise 3 t18) (raise 2 t19)))) (by decide) rfl
                · exact finish 1 ⟨0,0,0,0,0,0,0,40⟩ hu
                      (mul (mul v1 (raise 6 v5)) (mul t16 (raise 5 t19))) (by decide) rfl
                · exact finish 9 ⟨0,0,0,0,0,0,0,163⟩ hu
                      (mul (mul (raise 39 v1) (mul (raise 41 v2) (raise 2 v5))) (mul (mul (raise 15 t12) (raise 15 t15)) (mul (raise 11 t18) (raise 4 t19)))) (by decide) rfl
                · exact finish 11 ⟨0,0,0,0,0,0,0,205⟩ hu
                      (mul (mul (raise 29 v1) (mul (raise 31 v2) (raise 6 v5))) (mul (mul (raise 13 t12) (raise 13 t15)) (mul (raise 21 t18) (raise 8 t19)))) (by decide) rfl
                · exact finish 11 ⟨0,0,0,0,0,0,0,213⟩ hu
                      (mul (mul (raise 29 v1) (mul (raise 31 v2) (raise 6 v5))) (mul (mul (raise 13 t12) (raise 13 t15)) (mul (raise 21 t18) (raise 8 t19)))) (by decide) rfl
                · exact finish 19 ⟨0,0,0,0,0,0,0,397⟩ hu
                      (mul (mul (raise 77 v1) (mul (raise 79 v2) (raise 14 v5))) (mul (mul (raise 29 t12) (raise 29 t15)) (mul (raise 21 t18) (raise 8 t19)))) (by decide) rfl
                · exact finish 8 ⟨0,0,0,0,0,0,0,111⟩ hu
                      (mul (mul (raise 35 v1) (mul (raise 42 v2) (raise 20 t15))) (mul (mul (raise 14 t16) (raise 5 t17)) (mul (raise 8 t18) (raise 2 t19)))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,24⟩ hu
                      (mul (mul (raise 7 v1) (mul (raise 9 v2) (raise 4 t15))) (mul (mul (raise 5 t16) t17) (mul (raise 3 t18) t19))) (by decide) rfl
                · exact finish 2 ⟨0,0,0,0,0,0,0,25⟩ hu
                      (mul (mul (raise 7 v1) (mul (raise 9 v2) (raise 4 t15))) (mul (mul (raise 5 t16) t17) (mul (raise 3 t18) t19))) (by decide) rfl
                · exact finish 7 ⟨0,0,0,0,0,0,0,145⟩ hu
                      (mul (mul (raise 33 v1) (mul (raise 35 v2) (raise 14 v5))) (mul (mul (raise 9 t12) (raise 9 t15)) (mul t18 (raise 8 t19)))) (by decide) rfl
            · exact finish 2 ⟨0,0,0,0,0,0,0,30⟩ hu
                  (mul (mul (raise 7 v1) (mul (raise 10 v2) (raise 2 v5))) (mul (raise 5 t15) (mul (raise 2 t16) (raise 5 t17)))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 1 ⟨0,0,0,0,0,0,0,19⟩ hu
                    (mul (mul (raise 3 v1) (mul (raise 2 v2) (raise 2 v5))) (mul (mul t14 t15) (mul t17 (raise 3 t18)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,18⟩ hu
                    (mul (mul (raise 5 v1) (mul (raise 5 v2) t15)) (mul (raise 2 t16) (mul t17 t18))) (by decide) rfl
            · rcases c0 with t18|t18
              · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
                    (mul (mul (raise 3 v1) (mul (raise 2 v2) (raise 2 v5))) (mul (mul (raise 2 t12) t14) (mul t17 (raise 3 t18)))) (by decide) rfl
              · exact finish 1 ⟨0,0,0,0,0,0,0,19⟩ hu
                    (mul (mul (raise 5 v1) (mul (raise 5 v2) (raise 2 t12))) (mul (raise 2 t16) (mul t17 t18))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,0,0,0,28⟩ hu
                (mul (mul (raise 2 v1) (mul v2 (raise 3 v5))) (mul v10 (mul t14 (raise 5 t16)))) (by decide) rfl
      · exact finish 12 ⟨0,0,0,0,0,0,0,346⟩ hu
            (mul (mul (raise 54 v2) (mul (raise 18 v3) (raise 7 v4))) (mul (mul (raise 84 v5) (raise 67 v10)) (mul (raise 21 t12) (raise 40 t14)))) (by decide) rfl
      · exact finish 4 ⟨0,0,0,0,0,0,0,125⟩ hu
            (mul (mul (raise 13 v1) (mul (raise 9 v2) (raise 20 v3))) (mul (raise 15 v5) (mul (raise 7 v10) (raise 9 t14)))) (by decide) rfl
    · rcases c6 with t14|t14
      · exact finish 1 ⟨0,0,0,0,0,0,0,20⟩ hu
            (mul (mul (raise 6 v1) (raise 5 v2)) (mul v5 (mul (raise 5 t13) t14))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,25⟩ hu
            (mul (mul (raise 5 v1) (raise 4 v2)) (mul (raise 2 v5) (mul (raise 4 t13) t14))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_sb1 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v1 : X ≤ a^2*2)
    (v2 : a*R ≤ b^2*2)
    (v3 : H ≤ a*D)
    (v4 : H^3 ≤ a*D*E)
    (v5 : X*R*2^2 ≤ a*D*E)
    (v10 : a*D*E ≤ R^2*2)
    (c0 : R ≤ a*b*2^3 ∨
      X^2 ≤ a*b*2^3)
    (c1 : X ≤ D^2*2 ∨
      H ≤ D^2*2)
    (c2 : X ≤ a*2^2 ∨
      X ≤ D*2^2 ∨
      H ≤ a*2^2 ∨
      H ≤ D*2^2)
    (c3 : X ≤ D^2*2^3 ∨
      X ≤ a*D*2^3 ∨
      H^2 ≤ D^2*2^3 ∨
      H^2 ≤ a*D*2^3)
    (c4 : X ≤ D^4*2^4 ∨
      X ≤ a*D*2^4 ∨
      H^3 ≤ D^4*2^4 ∨
      H^3 ≤ a*D*2^4)
    (c5 : X^2 ≤ a^3*2^4 ∨
      a*X^2 ≤ b^2*2^4 ∨
      R^2 ≤ a^3*2^4 ∨
      a*R^2 ≤ b^2*2^4)
    (c6 : b*R ≤ a*D*E*2 ∨
      R*H ≤ a*b*D*2^2)
    (c7 : b^2*R ≤ a*D*E*2^4 ∨
      R*H^2*E ≤ a*b^4*D*2^7)
    (c8 : H*E ≤ b^2*2^7 ∨
      R^3*H ≤ a^2*b^2*D^2*E*2^6)
    (c9 : a^2*D^2*E^2 ≤ R^3*2^2 ∨
      H*E ≤ b^2*2^2 ∨
      b^3*R^5 ≤ a^4*D^4*E^4*2^7 ∨
      R^5*H^2 ≤ a^4*b^2*D^4*E^2*2^9 ∨
      R^5*H^2 ≤ a^4*b^2*D^4*E^2*2^8 ∨
      b*R^5*H ≤ a^4*D^4*E^3*2^7 ∨
      b^3 ≤ a*D*E*2^7 ∨
      H^2*E ≤ a*b^2*D*2^10 ∨
      H^2*E ≤ a*b^2*D*2^9 ∨
      b*H ≤ a*D*2^7) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_sb1_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v1 v2 v3 v4 v5 v10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  rw [show 2^40*a^2*b^9*E^2*(D*a)^7 = 2^40*a^9*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

set_option maxHeartbeats 4000000 in
private lemma tail_c_sb2_coeff (hu : ∀ r, 0 < val u r)
    (v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩)
    (v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,1⟩)
    (v3 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,1,0,0,0⟩)
    (v4 : cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v5 : cmp u ⟨0,0,1,1,0,0,0,2⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (v6 : cmp u ⟨8,43,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,20,20,0⟩)
    (v9 : cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨1,0,0,0,1,0,1,0⟩)
    (c0 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩ ∨
      cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,0,3⟩)
    (c1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,2,0,0,1⟩)
    (c2 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨1,0,0,0,0,0,0,2⟩ ∨
      cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0,0,2⟩)
    (c3 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨0,0,0,0,2,0,0,3⟩ ∨
      cmp u ⟨0,0,0,0,0,2,0,0⟩ ⟨1,0,0,0,1,0,0,3⟩)
    (c4 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨0,0,0,0,4,0,0,4⟩ ∨
      cmp u ⟨0,0,0,0,0,3,0,0⟩ ⟨1,0,0,0,1,0,0,4⟩)
    (c5 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨1,0,2,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩ ∨
      cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,4⟩ ∨
      cmp u ⟨1,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,0,0,4⟩)
    : cmp u ⟨0,0,7,7,0,5,0,0⟩ ⟨9,9,0,0,7,0,2,40⟩ := by
  rcases c1 with t10|t10
  · rcases c2 with t11|t11|t11|t11
    · exact finish 2 ⟨0,0,0,0,0,0,0,57⟩ hu
          (mul (mul (raise 2 v1) (mul (raise 9 v2) (raise 10 v3))) (mul (raise 3 v5) (mul v9 (raise 9 t11)))) (by decide) rfl
    · rcases c0 with t12|t12
      · exact finish 1 ⟨0,0,0,0,0,0,0,23⟩ hu
            (mul (mul (raise 4 v1) (mul (raise 4 v2) (raise 2 v3))) (mul (mul v4 v9) (mul (raise 3 t11) t12))) (by decide) rfl
      · exact finish 1 ⟨0,0,0,0,0,0,0,27⟩ hu
            (mul (mul v1 (raise 3 v2)) (mul (raise 5 v3) (mul (raise 2 v9) (raise 3 t12)))) (by decide) rfl
    · exact finish 4 ⟨0,0,0,0,0,0,0,96⟩ hu
          (mul (mul (raise 13 v1) (mul (raise 18 v2) (raise 2 v3))) (mul (mul (raise 6 v5) (raise 2 v9)) (mul (raise 9 t10) (raise 18 t11)))) (by decide) rfl
    · exact finish 2 ⟨0,0,0,0,0,0,0,48⟩ hu
          (mul (mul (raise 11 v1) (mul (raise 9 v2) v3)) (mul (raise 3 v5) (mul v9 (raise 9 t11)))) (by decide) rfl
  · rcases c5 with t11|t11|t11|t11
    · exact finish 12 ⟨0,0,0,0,0,0,0,253⟩ hu
          (mul (mul (raise 54 v2) (mul (raise 18 v3) (raise 7 v4))) (mul (mul (raise 4 v5) (raise 13 v9)) (mul (raise 21 t10) (raise 40 t11)))) (by decide) rfl
    · rcases c2 with t12|t12|t12|t12
      · exact finish 2 ⟨0,0,0,0,0,0,0,57⟩ hu
            (mul (mul (raise 2 v1) (mul (raise 9 v2) (raise 10 v3))) (mul (raise 3 v5) (mul v9 (raise 9 t12)))) (by decide) rfl
      · rcases c0 with t13|t13
        · exact finish 1 ⟨0,0,0,0,0,0,0,23⟩ hu
              (mul (mul (raise 4 v1) (mul (raise 4 v2) (raise 2 v3))) (mul (mul v4 v9) (mul (raise 3 t12) t13))) (by decide) rfl
        · exact finish 1 ⟨0,0,0,0,0,0,0,27⟩ hu
              (mul (mul v1 (raise 3 v2)) (mul (raise 5 v3) (mul (raise 2 v9) (raise 3 t13)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,45⟩ hu
            (mul (mul (raise 8 v1) (mul (raise 6 v2) (raise 4 v3))) (mul (mul (raise 4 v9) (raise 3 t10)) (mul (raise 3 t11) (raise 3 t12)))) (by decide) rfl
      · exact finish 2 ⟨0,0,0,0,0,0,0,48⟩ hu
            (mul (mul (raise 8 v1) (mul (raise 6 v2) (raise 7 v3))) (mul (raise 4 v9) (mul (raise 3 t11) (raise 3 t12)))) (by decide) rfl
    · rcases c3 with t12|t12|t12|t12
      · exact finish 202 ⟨0,0,0,0,0,0,0,3810⟩ hu
            (mul (mul (raise 875 v1) (mul (raise 952 v2) (raise 350 v4))) (mul (mul (raise 14 v5) (raise 2 v6)) (mul (raise 224 t11) (raise 525 t12)))) (by decide) rfl
      · exact finish 101 ⟨0,0,0,0,0,0,0,1380⟩ hu
            (mul (mul (raise 175 v1) (mul (raise 476 v2) (raise 175 v4))) (mul (mul (raise 7 v5) v6) (mul (raise 112 t11) (raise 525 t12)))) (by decide) rfl
      · exact finish 8 ⟨0,0,0,0,0,0,0,217⟩ hu
            (mul (mul (raise 40 v1) (mul (raise 36 v2) (raise 6 v3))) (mul (raise 16 v5) (mul (raise 2 t11) (raise 17 t12)))) (by decide) rfl
      · rcases c4 with t13|t13|t13|t13
        · exact finish 216 ⟨0,0,0,0,0,0,0,3355⟩ hu
              (mul (mul (raise 1225 v1) (mul (raise 1316 v2) (raise 112 v5))) (mul (mul (raise 16 v6) (raise 42 t11)) (mul (raise 700 t12) (raise 175 t13)))) (by decide) rfl
        · exact finish 8 ⟨0,0,0,0,0,0,0,178⟩ hu
              (mul (mul (raise 29 v1) (mul (raise 36 v2) (raise 16 v5))) (mul (mul (raise 6 t10) (raise 2 t11)) (mul (raise 17 t12) (raise 11 t13)))) (by decide) rfl
        · exact finish 31 ⟨0,0,0,0,0,0,0,715⟩ hu
              (mul (mul (raise 175 v1) (mul (raise 161 v2) (raise 42 v5))) (mul (mul v6 (raise 7 t11)) (mul (raise 35 t12) (raise 35 t13)))) (by decide) rfl
        · exact finish 31 ⟨0,0,0,0,0,0,0,750⟩ hu
              (mul (mul (raise 175 v1) (mul (raise 161 v2) (raise 42 v5))) (mul (mul v6 (raise 70 t10)) (mul (raise 7 t11) (raise 35 t13)))) (by decide) rfl
    · exact finish 7 ⟨0,0,0,0,0,0,0,179⟩ hu
          (mul (mul (raise 25 v0) (mul (raise 38 v1) (raise 17 v3))) (mul (mul (raise 3 v4) (raise 11 v5)) (mul (raise 9 t10) (raise 19 t11)))) (by decide) rfl

set_option maxHeartbeats 1800000 in
lemma tail_c_sb2 {a b X R D H E : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < X) (hr : 0 < R)
    (hd : 0 < D) (hh : 0 < H) (he : 0 < E)
    (v0 : a ≤ b)
    (v1 : X ≤ a^2*2)
    (v2 : a*R ≤ b^2*2)
    (v3 : H ≤ a*D)
    (v4 : H^3 ≤ a*D*E)
    (v5 : X*R*2^2 ≤ a*D*E)
    (v6 : a^8*b^43 ≤ H^20*E^20)
    (v9 : R^2 ≤ a*D*E)
    (c0 : R ≤ a*b*2^3 ∨
      X^2 ≤ a*b*2^3)
    (c1 : X ≤ D^2*2 ∨
      H ≤ D^2*2)
    (c2 : X ≤ a*2^2 ∨
      X ≤ D*2^2 ∨
      H ≤ a*2^2 ∨
      H ≤ D*2^2)
    (c3 : X ≤ D^2*2^3 ∨
      X ≤ a*D*2^3 ∨
      H^2 ≤ D^2*2^3 ∨
      H^2 ≤ a*D*2^3)
    (c4 : X ≤ D^4*2^4 ∨
      X ≤ a*D*2^4 ∨
      H^3 ≤ D^4*2^4 ∨
      H^3 ≤ a*D*2^4)
    (c5 : X^2 ≤ a^3*2^4 ∨
      a*X^2 ≤ b^2*2^4 ∨
      R^2 ≤ a^3*2^4 ∨
      a*R^2 ≤ b^2*2^4) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*(D*a)^7 := by
  have hu : ∀ t, 0 < val ⟨a,b,X,R,D,H,E,2⟩ t := by
    intro t
    simp only [val]
    positivity
  have hf := tail_c_sb2_coeff hu
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul] at hf
  have hc := hf v0 v1 v2 v3 v4 v5 v6 v9 c0 c1 c2 c3 c4 c5
  rw [show 2^40*a^2*b^9*E^2*(D*a)^7 = 2^40*a^9*b^9*E^2*D^7 by ring]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

set_option maxHeartbeats 1000000 in
private lemma tail_sc_quotient {a D Z W : ℕ} (hZ : 0 < Z)
    (hAD : Z ∣ a+D+1) (hA : row a=(2*D+1)*(Z*W)) :
    ∃ C : ℕ, Z^2 ≤ C ∧ (2*D+1)*C=3*(a+D+1)^2+4*(row D)^2 ∧
      D^2*Z^3 ≤ C^2+3*(a+D+1)^4 := by
  have hi : row a+(2*D+1)*(a+D+1)=(a+D+1)^2+row D := by unfold row;ring
  have hd : Z ∣ row D := by
    apply (Nat.dvd_add_right (hAD.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp
    rw [← hi,hA]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right hAD _)
  obtain ⟨n,hn⟩ := hAD
  obtain ⟨z,hz⟩ := hd
  have hzp : 0 < z := by
    by_contra! h
    rw [show z=0 by omega,mul_zero] at hz
    unfold row at hz
    omega
  have hp : 0 < 2*D+1 := by omega
  have hs : Z*n^2+z=(2*D+1)*(W+n) := by
    apply Nat.eq_of_mul_eq_mul_left hZ
    rw [hA,hn,hz] at hi
    linarith only [hi]
  have he : (2*D+1)^2+3=4*Z*z := by
    unfold row at hz
    linarith only [hz]
  have hm : (2*D+1)*(4*z*(W+n))=(2*D+1)*((2*D+1)*n^2)+(3*n^2+4*z^2) := by
    linarith only [congrArg (fun v => 4*z*v) hs,congrArg (fun v => v*n^2) he]
  have hd : 2*D+1 ∣ 3*n^2+4*z^2 := by
    apply (Nat.dvd_add_right (dvd_mul_right (2*D+1) ((2*D+1)*n^2))).mp
    rw [← hm]
    exact dvd_mul_right _ _
  obtain ⟨t,ht⟩ := hd
  have htp : 0 < t := by
    by_contra! h
    rw [show t=0 by omega,mul_zero] at ht
    have := pow_pos hzp 2
    omega
  have hz1 : z ∣ (2*D+1)*n^2+t := by
    refine ⟨4*(W+n),?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp
    linarith only [hm,ht]
  have hz2 : z ∣ t^2+3*n^4 := by
    have hx : z ∣ ((2*D+1)^2+3)*n^4 := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hy := dvd_add (dvd_mul_of_dvd_left hz1 t) hx
    rw [show ((2*D+1)*n^2+t)*t+((2*D+1)^2+3)*n^4 =
      ((2*D+1)*n^2+t)*((2*D+1)*n^2)+(t^2+3*n^4) by ring] at hy
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hz1 _)).mp hy
  refine ⟨Z^2*t,Nat.le_mul_of_pos_right _ htp,?_,?_⟩
  · rw [hn,hz]
    linarith only [congrArg (fun v => Z^2*v) ht]
  · have hl := Nat.le_of_dvd (show 0 < t^2+3*n^4 by positivity) hz2
    have hv : D^2 ≤ Z*z := by rw [← hz];unfold row;omega
    rw [hn]
    linarith only [Nat.mul_le_mul_left (Z^4) hl,Nat.mul_le_mul_right (Z^3) hv]

set_option maxHeartbeats 1000000 in
private lemma tail_sc_eq {a D Z W : ℕ} (ha : 11 ≤ a) (hd : 6 ≤ D) (hZ : 0 < Z)
    (hAD : Z ∣ a+D+1) (hA : row a=(2*D+1)*(Z*W)) :
    (Z^2 ≤ D^3*2^5 ∨ Z^2*D ≤ a^2*2^5) ∧
    (Z^3 ≤ D^4*2^11 ∨ D^2*Z^3 ≤ a^4*2^11) := by
  obtain ⟨C,hc,hp,hq⟩ := tail_sc_quotient hZ hAD hA
  have hd0 : 0 < D := by omega
  have hD := (row_bound (show 3 ≤ D by omega)).le
  have hb : ∀ L : ℕ, a^2 ≤ L → D^2 ≤ L → (a+D+1)^2 ≤ 9*L := by
    intro L h1 h2
    rcases le_total a D with h|h
    · linarith only [Nat.pow_le_pow_left (show a+D+1 ≤ 3*D by omega) 2,h2]
    · linarith only [Nat.pow_le_pow_left (show a+D+1 ≤ 3*a by omega) 2,h1]
  have h1 : ∀ L : ℕ, a^2 ≤ L → D^4 ≤ L → D*C ≤ 32*L := by
    intro L h1 h2
    have h3 := hb L h1 ((Nat.pow_le_pow_right hd0 (by decide : 2 ≤ 4)).trans h2)
    linarith only [hp,h3,Nat.pow_le_pow_left hD 2,h2,Nat.zero_le C,Nat.zero_le L]
  have h2 : D*C ≤ 32*D^4 ∨ D*C ≤ 32*a^2 := by
    rcases le_total (a^2) (D^4) with h|h
    · exact .inl (h1 _ h le_rfl)
    · exact .inr (h1 _ le_rfl h)
  have h3 : ∀ L : ℕ, a^2 ≤ L → D^3 ≤ L → D^2*Z^3 ≤ 2048*L^2 := by
    intro L hLa hLd
    have hcl : C ≤ 32*L := by
      rcases h2 with h|h
      · apply Nat.le_of_mul_le_mul_left _ hd0
        linarith only [h,Nat.mul_le_mul_left D hLd]
      · linarith only [h,Nat.le_mul_of_pos_left C hd0,hLa]
    have hl := hb L hLa ((Nat.pow_le_pow_right hd0 (by decide : 2 ≤ 3)).trans hLd)
    linarith only [hq,Nat.pow_le_pow_left hcl 2,Nat.pow_le_pow_left hl 2,Nat.zero_le (L^2)]
  constructor
  · rcases h2 with h|h
    · left
      apply Nat.le_of_mul_le_mul_left _ hd0
      linarith only [h,Nat.mul_le_mul_left D hc]
    · right
      linarith only [h,Nat.mul_le_mul_left D hc]
  · rcases le_total (a^2) (D^3) with h|h
    · left
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hd0 2)
      linarith only [h3 _ h le_rfl]
    · right
      linarith only [h3 _ le_rfl h]

private lemma tail_sc_short {a b D X T : ℕ} (ha : 11 ≤ a) (hab : a < b)
    (hd : 6 ≤ D) (hAD : T ∣ a+D+1) (hR : X*T ∣ row b)
    (hT : T ∣ X) (hr : X ∣ b-a ∨ X ∣ a+b+1) :
    X*T ≤ a^2*2^3 ∨ X*T ≤ b*D*2^3 ∨
      (X ∣ b-a ∧ row a=(2*D+1)*(b-a)) := by
  have hu : ∀ w : ℕ, w ≤ 2*b →
      (X*T ≤ row a+(2*D+1)*w → X*T ≤ a^2*2^3 ∨ X*T ≤ b*D*2^3) := by
    intro w hw hx
    have hh := Nat.mul_le_mul (show 2*D+1 ≤ 3*D by omega) hw
    have h := row_bound (show 3 ≤ a by omega)
    rcases le_total (a^2) (b*D) with hv|hv
    · right;linarith only [hx,hh,h,hv]
    · left;linarith only [hx,hh,h,hv]
  have hdiv : ∀ w : ℕ, X ∣ w → X*T ∣ 2*(a+D+1)*w ∧ X*T ∣ w^2 := by
    intro w hw
    constructor
    · rw [mul_comm (2*(a+D+1))]
      exact mul_dvd_mul hw (dvd_mul_of_dvd_right hAD 2)
    · rw [sq]
      exact mul_dvd_mul hw (hT.trans hw)
  rcases hr with hr|hr
  · obtain ⟨h1,h2⟩ := hdiv _ hr
    have he : row b+(2*D+1)*(b-a)=row a+(2*(a+D+1)*(b-a)+(b-a)^2) := by
      unfold row
      linarith only [congrArg (fun v => v^2) (Nat.sub_add_cancel hab.le),
        Nat.sub_add_cancel hab.le]
    by_cases ht : row a=(2*D+1)*(b-a)
    · exact .inr (.inr ⟨hr,ht⟩)
    have hz : X*T ≤ row a+(2*D+1)*(b-a) := by
      rcases lt_or_gt_of_ne ht with h|h
      · have hs := Nat.dvd_sub (dvd_add h1 h2) hR
        rw [show 2*(a+D+1)*(b-a)+(b-a)^2-row b=(2*D+1)*(b-a)-row a by omega] at hs
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hs
        omega
      · have hs := Nat.dvd_sub hR (dvd_add h1 h2)
        rw [show row b-(2*(a+D+1)*(b-a)+(b-a)^2)=row a-(2*D+1)*(b-a) by omega] at hs
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hs
        omega
    exact (hu (b-a) (by omega) hz).elim Or.inl (fun h => .inr (.inl h))
  · obtain ⟨h1,h2⟩ := hdiv _ hr
    have h3 := dvd_add hR h1
    rw [show row b+2*(a+D+1)*(a+b+1) =
      (a+b+1)^2+(row a+(2*D+1)*(a+b+1)) by unfold row;ring] at h3
    have hz := Nat.le_of_dvd (show 0 < row a+(2*D+1)*(a+b+1) by unfold row;positivity)
      ((Nat.dvd_add_right h2).mp h3)
    exact (hu (a+b+1) (by omega) hz).elim Or.inl (fun h => .inr (.inl h))

private lemma tail_sc_ext {a b q α β j D w : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hab : a < b) (hj : j ≤ α) (hj' : α+j ≤ β)
    (hB : q^β ∣ row b) (hQ : ¬ q^(α+1) ∣ row a)
    (hw : b-a=q^α*w) (he : row a=(2*D+1)*(b-a)) :
    q^j ∣ a+D+1 := by
  have hnw : ¬ q ∣ w := by
    intro h
    apply hQ
    rw [he,hw,pow_succ]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) h) _
  have hR : q^α*q^j ∣ row b := by
    rw [← pow_add]
    exact (pow_dvd_pow q hj').trans hB
  have hs : q^α*q^j ∣ (b-a)^2 := by
    have hx : q^α ∣ b-a := ⟨w,hw⟩
    rw [sq]
    exact mul_dvd_mul hx ((pow_dvd_pow _ hj).trans hx)
  have hi : row b=(b-a)^2+2*(a+D+1)*(b-a) := by
    unfold row at he ⊢
    linarith only [he,congrArg (fun v => v^2) (Nat.sub_add_cancel hab.le),
      Nat.sub_add_cancel hab.le]
  rw [hi] at hR
  have hh := (Nat.dvd_add_right hs).mp hR
  rw [hw,show 2*(a+D+1)*(q^α*w)=q^α*(2*w*(a+D+1)) by ring] at hh
  have hz := (Nat.mul_dvd_mul_iff_left (pow_pos pq.pos α)).mp hh
  have h2 : ¬ q ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  exact (((pq.coprime_iff_not_dvd.mpr h2).mul_right
    (pq.coprime_iff_not_dvd.mpr hnw)).pow_left j).dvd_of_dvd_mul_left hz

set_option maxHeartbeats 1400000 in
private lemma tail_sc_all {a b q α β γ D : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (ha : 11 ≤ a) (hab : a < b) (hd : 6 ≤ D) (hA : q^α ∣ row a)
    (hB : q^β ∣ row b) (hH : q^(min α γ) ∣ a+D+1) (hQ : ¬ q^(α+1) ∣ row a) :
    ((q^α)^2 ≤ a^2*2^3 ∨ (q^α)^2 ≤ b*D*2^3 ∨
      q^α*q^γ ≤ a^2*2^3 ∨ q^α*q^γ ≤ b*D*2^3 ∨
      q^β ≤ a^2*2^3 ∨ q^β ≤ b*D*2^3) ∨
    (q^α*D ≤ a^2 ∧
    ((q^α)^3 ≤ D^4*2^11 ∨ (q^α)^3*D^2 ≤ a^4*2^11 ∨
      (q^γ)^3 ≤ D^4*2^11 ∨ D^2*(q^γ)^3 ≤ a^4*2^11) ∧
    ((q^α)^2 ≤ D^3*2^5 ∨ (q^α)^2*D ≤ a^2*2^5 ∨
      (q^β)^2 ≤ (q^α)^2*D^3*2^5 ∨ (q^β)^2*D ≤ a^2*(q^α)^2*2^5)) := by
  rcases le_total β α with hba|hab'
  · left
    have hr := (pow_dvd_pow q hba).trans hA
    have h := (Nat.le_of_dvd (show 0 < row a by unfold row;positivity) hr).trans
      (row_bound (show 3 ≤ a by omega)).le
    omega
  let j := min α (β-α)
  let k := min j γ
  have hj : j ≤ α := min_le_left _ _
  have hj' : α+j ≤ β := by unfold j;omega
  have hk : k ≤ j := min_le_left _ _
  have ht : q^k ∣ a+D+1 :=
    (pow_dvd_pow q (show k ≤ min α γ by unfold k;omega)).trans hH
  have hr : q^α*q^k ∣ row b := by
    rw [← pow_add]
    exact (pow_dvd_pow q (show α+k ≤ β by omega)).trans hB
  have hu := pair_cross_roots pq hq hab hA ((pow_dvd_pow q hab').trans hB)
  have hw : q^α*q^k=(q^α)^2 ∨ q^α*q^k=q^α*q^γ ∨ q^α*q^k=q^β := by
    rcases (show k=α ∨ k=γ ∨ k=β-α by unfold k j;omega) with h|h|h
    · left;rw [h,sq]
    · right;left;rw [h]
    · right;right;rw [h,← pow_add,Nat.add_sub_of_le hab']
  rcases tail_sc_short ha hab hd ht hr (pow_dvd_pow q (hk.trans hj)) hu with h|h|⟨hx,he⟩
  · left;omega
  · left;omega
  right
  have hz : q^j ∣ a+D+1 := by
    obtain ⟨w,hw'⟩ := hx
    exact tail_sc_ext pq hq hab hj hj' hB hQ hw' he
  have hf : ∀ i : ℕ, i ≤ α → q^i ∣ a+D+1 →
      ((q^i)^2 ≤ D^3*2^5 ∨ (q^i)^2*D ≤ a^2*2^5) ∧
      ((q^i)^3 ≤ D^4*2^11 ∨ D^2*(q^i)^3 ≤ a^4*2^11) := by
    intro i h1 h2
    obtain ⟨W,hW⟩ := (pow_dvd_pow q h1).trans hx
    exact tail_sc_eq (W := W) ha hd (pow_pos pq.pos i) h2 (he.trans (by rw [hW]))
  refine ⟨?_,?_,?_⟩
  · have hi := Nat.mul_le_mul_left (2*D+1) (Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hx)
    rw [← he] at hi
    linarith only [hi,row_bound (show 3 ≤ a by omega),Nat.zero_le (q^α)]
  · have hi := (hf _ (min_le_left α γ) hH).2
    rcases le_total α γ with h|h
    · rw [min_eq_left h,mul_comm (D^2)] at hi
      exact hi.elim Or.inl (fun z => .inr (.inl z))
    · rw [min_eq_right h] at hi
      exact .inr (.inr hi)
  · have hi := (hf j hj hz).1
    rcases le_total α (β-α) with h|h
    · rw [show j=α from min_eq_left h] at hi
      exact hi.elim Or.inl (fun z => .inr (.inl z))
    · have hR : q^β=q^α*q^j := by
        rw [show j=β-α from min_eq_right h,← pow_add,Nat.add_sub_of_le hab']
      right;right
      rw [hR]
      rcases hi with hl|hl
      · left;linarith only [Nat.mul_le_mul_left ((q^α)^2) hl]
      · right;linarith only [Nat.mul_le_mul_left ((q^α)^2) hl]

lemma tail_ab_sc {a b q α β γ D : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (ha : 11 ≤ a) (hab : a < b) (hd : 6 ≤ D) (hA : q^α ∣ row a)
    (hB : q^β ∣ row b) (hH : q^(min α γ) ∣ a+D+1) (hQ : ¬ q^(α+1) ∣ row a) :
    ((q^α)^2 ≤ a^2*2^3 ∨ (q^α)^2 ≤ b*D*2^3 ∨
      q^α*q^γ ≤ a^2*2^3 ∨ q^α*q^γ ≤ b*D*2^3 ∨
      q^β ≤ a^2*2^3 ∨ q^β ≤ b*D*2^3 ∨ q^α*D ≤ a^2) ∧
    ((q^α)^2 ≤ a^2*2^3 ∨ (q^α)^2 ≤ b*D*2^3 ∨
      q^α*q^γ ≤ a^2*2^3 ∨ q^α*q^γ ≤ b*D*2^3 ∨
      q^β ≤ a^2*2^3 ∨ q^β ≤ b*D*2^3 ∨
      (q^α)^3 ≤ D^4*2^11 ∨ (q^α)^3*D^2 ≤ a^4*2^11 ∨
      (q^γ)^3 ≤ D^4*2^11 ∨ D^2*(q^γ)^3 ≤ a^4*2^11) ∧
    ((q^α)^2 ≤ a^2*2^3 ∨ (q^α)^2 ≤ b*D*2^3 ∨
      q^α*q^γ ≤ a^2*2^3 ∨ q^α*q^γ ≤ b*D*2^3 ∨
      q^β ≤ a^2*2^3 ∨ q^β ≤ b*D*2^3 ∨
      (q^α)^2 ≤ D^3*2^5 ∨ (q^α)^2*D ≤ a^2*2^5 ∨
      (q^β)^2 ≤ (q^α)^2*D^3*2^5 ∨ (q^β)^2*D ≤ a^2*(q^α)^2*2^5) := by
  have h := tail_sc_all pq hq ha hab hd hA hB hH hQ
  simpa only [or_assoc] using And.intro (h.imp_right And.left)
    (And.intro (h.imp_right (fun z => z.2.1)) (h.imp_right (fun z => z.2.2)))

set_option maxHeartbeats 2000000 in
lemma SourceTiers.middle_cost {a b X R D H E V q α β γ : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (ha : 11 ≤ a) (hab : a < b)
    (hd : 6 ≤ D) (h3D : 3 ∣ D) (he : 2 ≤ E)
    (hX : X=q^α) (hR : R=q^β) (hH : H=q^γ)
    (hxa : q^α ∣ row a) (hrb : q^β ∣ row b)
    (haB : a ∣ row b) (hRa : a*R ≤ 2*b^2)
    (hV : V = D*a) (hHv : H ∣ V-1) (hh : H ≤ V)
    (h3 : H^3 ≤ V*E) (hxr : X*R*2^2 ≤ V*E)
    (hfl : a^8*b^43 ≤ H^20*E^20) (h0 : R ≤ a*b*2^3 ∨ X^2 ≤ a*b*2^3)
    (hc : SourceTiers.First b R H E V ∨ SourceTiers.Second b R H E V ∨ R^3 ≤ V*E) :
    H^5*X^7*R^7 ≤ 2^40*a^2*b^9*E^2*V^7 := by
  subst X R H V
  have hx : 0 < q^α := pow_pos pq.pos _
  have hr : 0 < q^β := pow_pos pq.pos _
  have hp : 0 < q^γ := pow_pos pq.pos _
  have he0 : 0 < E := by omega
  have hd0 : 0 < D := by omega
  have ha0 : 0 < a := by omega
  have hb : 0 < b := by omega
  have hx2 := (Nat.le_of_dvd (by unfold row;omega : 0 < row a) hxa).trans (row_bound (by omega)).le
  rw [mul_comm 2] at hx2 hRa
  rw [mul_comm D] at hh h3 hxr
  have hnd := tail_norm (show 1 ≤ D*a by exact Nat.mul_pos hd0 ha0) (Or.inl rfl)
    ((pow_dvd_pow q (min_le_left α γ)).trans hxa) ((pow_dvd_pow q (min_le_right α γ)).trans hHv)
  have h1 : q^α ≤ D^2*2 ∨ q^γ ≤ D^2*2 := by
    have hlim := (Nat.le_of_dvd (by unfold row;omega : 0 < row D) hnd).trans (row_bound (by omega)).le
    rw [mul_comm 2] at hlim
    rcases le_total α γ with t|t
    · left;rwa [min_eq_left t] at hlim
    · right;rwa [min_eq_right t] at hlim
  have h2 := (tail_ab_xh pq ha hd hxa hHv).2
  have h3' : q^α ≤ D^2*2^3 ∨ q^α ≤ a*D*2^3 ∨ (q^γ)^2 ≤ D^2*2^3 ∨ (q^γ)^2 ≤ a*D*2^3 := by
    have hx' : q^α ≤ (q^α)^2 := Nat.le_self_pow (by decide) _
    rcases pair_lift5 pq hq hd ha hxa hnd with t|t|t|t|t|t
    · left;linarith only [t]
    · left;linarith only [t,hx']
    · right;right;left;linarith only [t]
    · right;left;linarith only [t]
    · right;left;linarith only [t,hx']
    · right;right;right;linarith only [t]
  have h4 : q^α ≤ D^4*2^4 ∨ q^α ≤ a*D*2^4 ∨ (q^γ)^3 ≤ D^4*2^4 ∨ (q^γ)^3 ≤ a*D*2^4 := by
    have hx' : q^α ≤ (q^α)^3 := Nat.le_self_pow (by decide) _
    rcases pair_lift6 pq hq hd h3D ha hxa hnd with t|t|t|t|t|t
    · left;linarith only [t]
    · left;linarith only [t,hx']
    · right;right;left;linarith only [t]
    · right;left;linarith only [t]
    · right;left;linarith only [t,hx']
    · right;right;right;linarith only [t]
  have h5 := tail_ab_sb pq hq hab hxa hrb ha haB
  rcases hc with hc|hc
  · obtain ⟨u,_,w,x,y,z⟩ := hc
    apply PairBudget.tail_c_sb1 ha0 hb hx hr hd0 hp he0 hx2 hRa hh h3 hxr
      (by linarith only [u]) h0 h1 h2 h3' h4 h5
    · exact w.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · exact x.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · exact y.imp_right (fun h => by linarith only [h])
    · rcases z with h|h|h|h|h|h|h|h
      · left;linarith only [h]
      · right;left;exact h
      · right;right;left;linarith only [h]
      · right;right;right;left;linarith only [h]
      · iterate 5 right
        left;linarith only [h]
      · iterate 6 right
        left;linarith only [h]
      · iterate 7 right
        left;linarith only [h]
      · iterate 9 right
        linarith only [h]
  · have h9 : (q^β)^2 ≤ a*D*E := by
      rcases hc with hc|hc
      · linarith only [hc.1]
      · linarith only [hc,Nat.pow_le_pow_right hr (show 2 ≤ 3 by decide)]
    exact PairBudget.tail_c_sb2 ha0 hb hx hr hd0 hp he0 hab.le hx2 hRa hh h3 hxr hfl
      h9 h0 h1 h2 h3' h4 h5

theorem Data.tail_middle (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) (haS : a ∣ sig (q^e)) : ¬ a ∣ row b := by
  intro haB
  have hbC : b ∣ (c+1)/2 := (d.b_return bad hc).resolve_left
    (fun h => ((d.cross_tail bad hc ht).2 h).1 haB)
  have hq := d.large_q bad
  have hca := (Nat.coprime_primes d.pc d.pa).mpr (d.ab.trans d.bc).ne'
  obtain ⟨v,hS⟩ := hca.mul_dvd_of_dvd_of_dvd hc haS
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
  let D := (q-1)*v
  let V := D*a
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let H := q^γ
  let E := (c+1)/H
  let X := q^α
  let R := q^β
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hp : 0 < H := pow_pos d.pq.pos _
  have hxa : q^α ∣ row a := Nat.ordProj_dvd _ _
  have hrb : q^β ∣ row b := Nat.ordProj_dvd _ _
  have hab := d.ab
  have ha11 : 11 ≤ a := by
    have := odd_lt_add_two d.oq d.oa d.qa
    have hn : a ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
    obtain ⟨i,hi⟩ := d.oa
    omega
  have hRa : a*R ≤ 2*b^2 := by
    have h := (((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow_right β).mul_dvd_of_dvd_of_dvd haB hrb
    exact (Nat.le_of_dvd (by unfold row;omega : 0 < row b) h).trans (row_bound (by omega)).le
  have hd : 6 ≤ D := le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ hv0)
  have h3D : 3 ∣ D := dvd_mul_of_dvd_left (d.q_mod_three bad) _
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ D) (Nat.le_mul_of_pos_right _ d.pa.pos)
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS];unfold V D;ring
  obtain ⟨he,hh,hhv,h3,hxr,hfl,hst,h0,_,htier⟩ := d.tail_tiers bad hc ht hbC hv hz
  change 2 ≤ E at he
  apply bad
  apply split_absorb hq d.pb.pos hp (show 0 < V by omega) (by omega) hE hst
  exact SourceTiers.middle_cost d.pq hq ha11 hab hd h3D he
    (show X=q^α by rfl) (show R=q^β by rfl) (show H=q^γ by rfl) hxa hrb haB
    hRa (show V=D*a by rfl) hh hhv h3 hxr hfl h0 htier

end RedBOneOutsideHighValuationAux
