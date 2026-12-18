import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CCSource

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

namespace AtBC

set_option maxHeartbeats 1400000 in
private lemma digit {a b X R Y U M T L : ℕ}
    (ha : 11 ≤ a) (hb : 13 ≤ b) (hab : a < b)
    (hA : row a=X*U) (hB : row b=a*R*M)
    (hI : Y*(X*R)+L=b^2*T) (hl : L ≤ T) (hy : 0 < Y) :
    ∃ s r : ℕ, s+Y*a=r*b ∧ 0 < s ∧ a*s ≤ 9*Y*b ∧ a*r ≤ 2*Y*b := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hM : 0 < M := by
    by_contra! h
    rw [show M=0 by omega,mul_zero] at hB
    unfold row at hB;omega
  have he : b^2*(U*T*M)=b^2*(Y*(a+1))+(Y*(a+1)*(b+1)+Y*(R*M)+U*M*L) := by
    unfold row at hA hB
    linarith only [congrArg (fun v => U*M*v) hI,congrArg (fun v => Y*(R*M)*v) hA,
      congrArg (fun v => Y*(a+1)*v) hB]
  have hlow : Y*(a+1) ≤ U*T*M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    linarith only [he,Nat.zero_le (Y*(a+1)*(b+1)+Y*(R*M)+U*M*L)]
  obtain ⟨r,hr'⟩ := Nat.exists_eq_add_of_le hlow
  rw [hr'] at he
  have hlow' : Y*a ≤ r*b := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    linarith only [he,Nat.zero_le (Y*(a+b+1)+Y*(R*M)+U*M*L)]
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hlow'
  have hs' : s*b=Y*(a+b+1)+Y*(R*M)+U*M*L := by
    linarith only [he,congrArg (fun v => v*b) hs]
  have hsp : 0 < s := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at hs'
    have : 0 < Y*(a+b+1)+Y*(R*M)+U*M*L := by positivity
    omega
  have hA' : 8*(X*U) ≤ 9*a^2 := by rw [← hA];unfold row;nlinarith
  have hB' : 8*(a*R*M) ≤ 9*b^2 := by rw [← hB];unfold row;nlinarith
  have hi : b^2*T ≤ 2*Y*X*R := by
    linarith only [hI,hl,Nat.mul_le_mul_right T (by nlinarith : 2 ≤ b^2)]
  have hu : U*T*M ≤ 4*Y*a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a*b^2 by positivity)
    linarith only [Nat.mul_le_mul_right (a*U*M) hi,
      Nat.mul_le_mul_right Y (Nat.mul_le_mul hA' hB'),Nat.zero_le (Y*a^2*b^2)]
  have hs1 : a*s ≤ 9*Y*b := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    have h1 : a*(a+b+1) ≤ 3*b^2 := by nlinarith
    linarith only [congrArg (fun x => a*x) hs',Nat.mul_le_mul_left Y h1,
      Nat.mul_le_mul_left Y hB',Nat.mul_le_mul_left (a*U*M) hl,
      Nat.mul_le_mul_left a hu,Nat.mul_le_mul_left Y (Nat.pow_le_pow_left hab.le 2),
      Nat.zero_le (Y*b^2)]
  have hr1 : a*r ≤ 2*Y*b := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    have h2 : a^2+9*b ≤ 2*b^2 := by nlinarith
    linarith only [congrArg (fun x => a*x) hs,hs1,Nat.mul_le_mul_left Y h2]
  exact ⟨s,r,by omega,hsp,hs1,hr1⟩

private lemma digit_norm {a b Y R M H s r : ℕ}
    (hB : row b=a*R*M) (hd : H ∣ Y) (hr : H ∣ R)
    (hs : s+Y*a=r*b) (hp : 0 < s)
    (hs1 : a*s ≤ 9*Y*b) (hr1 : a*r ≤ 2*Y*b) :
    a^3*H ≤ 2^7*Y^2*b^2 := by
  have hB' : a*H ∣ row b := by
    rw [hB]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) hr) _
  have hy : a*H ∣ Y*a := by rw [mul_comm Y];exact mul_dvd_mul (dvd_refl _) hd
  have hh : a*H ∣ s^2+s*r+r^2 := by
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hy (2*s+Y*a+r))).mp
    rw [show s^2+s*r+r^2+Y*a*(2*s+Y*a+r)=row b*r^2 by
      unfold row
      linarith only [congrArg (fun v => v^2) hs,congrArg (fun v => v*r) hs]]
    exact dvd_mul_of_dvd_left hB' _
  have hu := Nat.le_of_dvd (show 0 < s^2+s*r+r^2 by positivity) hh
  linarith only [Nat.mul_le_mul_left (a^2) hu,Nat.pow_le_pow_left hs1 2,
    Nat.mul_le_mul hs1 hr1,Nat.pow_le_pow_left hr1 2,Nat.zero_le (Y^2*b^2)]

structure Base (a b q α β i T L : ℕ) : Prop where
  d : Interpolation.Setup a b q α β i T L 0 2
  hq : 7 ≤ q
  ha : 11 ≤ a
  hb : 13 ≤ b
  h1 : a % 3 = 1
  hbA : a ∣ row b
  hl : 4 ≤ L
  ht : L ≤ T
  h3 : q^α*q^β*2^2 ≤ q^i
  h7 : a^9*2^33 ≤ (q^α)^7

namespace Base

variable {a b q α β i T L : ℕ}

lemma equality (d : Base a b q α β i T L) : q^i+L=b^2*T := by
  simpa only [pow_zero,one_mul] using d.d.he

lemma interp (d : Base a b q α β i T L) : AtCC.Interp b T (q^i) (q^β) L :=
  ⟨d.hb,d.d.hb3,d.d.ht3,d.d.hl3,d.d.hB,d.equality,pow_pos d.d.pq.pos _,d.ht⟩

lemma index (d : Base a b q α β i T L) : α+β ≤ i := by
  apply (Nat.pow_le_pow_iff_right d.d.pq.one_lt).mp
  rw [pow_add]
  linarith only [d.h3,Nat.zero_le (q^α*q^β)]

lemma size (d : Base a b q α β i T L) : b^2*T ≤ q^i*2 := by
  linarith only [d.interp.approx,Nat.zero_le (q^i)]

lemma bigA (d : Base a b q α β i T L) : q^α*2 ≤ a^2 := by
  have ha := d.ha
  have hq := d.hq
  have h3 : 3 ∣ row a := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold row
    push_cast
    rw [Interpolation.mod_one d.h1]
    decide
  have hq3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h;omega
  have h := ((d.d.pq.coprime_iff_not_dvd.mpr hq3).pow_left α).mul_dvd_of_dvd_of_dvd
    d.d.hA h3
  have hb := Nat.le_of_dvd (by unfold row;positivity) h
  unfold row at hb
  nlinarith

lemma factorB (d : Base a b q α β i T L) : ∃ M, row b=a*q^β*M :=
  (((Nat.coprime_primes d.d.pa d.d.pq).mpr d.d.hqa.ne').pow_right β).mul_dvd_of_dvd_of_dvd
    d.hbA d.d.hB

lemma bigB (d : Base a b q α β i T L) : a*q^β ≤ b^2*2 := by
  have h : a*q^β ∣ row b := d.factorB
  rw [mul_comm (b^2)]
  exact (Nat.le_of_dvd (by unfold row;positivity) h).trans (row_bound (by have := d.hb;omega)).le

lemma small (d : Base a b q α β i T L) :
    a^3*q^α*q^β ≤ b^2*q^i*2^7 ∨ a^3*(q^α)^2*(q^β)^3 ≤ b^2*(q^i)^2*2^7 := by
  let Y := q^(i-(α+β))
  have hy : 0 < Y := pow_pos d.d.pq.pos _
  have hI : q^i=Y*(q^α*q^β) := by
    unfold Y
    rw [← pow_add,← pow_add,Nat.sub_add_cancel d.index]
  obtain ⟨U,hU⟩ := d.d.hA
  obtain ⟨M,hM⟩ := d.factorB
  have he := d.equality
  rw [hI] at he
  obtain ⟨s,r,hs,hp,hs1,hr1⟩ := digit d.ha d.hb d.d.hab hU hM he d.ht hy
  rw [hI]
  rcases le_total (i-(α+β)) β with h|h
  · have hv := digit_norm hM (dvd_refl Y) (pow_dvd_pow q h) hs hp hs1 hr1
    left
    have h1 : a^3 ≤ 2^7*Y*b^2 := by
      apply Nat.le_of_mul_le_mul_right _ hy
      linarith only [hv]
    linarith only [Nat.mul_le_mul_right (q^α*q^β) h1]
  · have hv := digit_norm hM (pow_dvd_pow q h) (dvd_refl (q^β)) hs hp hs1 hr1
    right
    change a^3*q^β ≤ 2^7*Y^2*b^2 at hv
    linarith only [Nat.mul_le_mul_right ((q^α)^2*(q^β)^2) hv]

lemma v8 (d : Base a b q α β i T L) : (q^β)^7 ≤ b^2*(q^i)^2*L^5*2^25 := by
  have hi := d.index
  have h : q^i=q^(i-β)*q^β := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have hb := d.hb
  have he : b*L ≤ q^(i-β)*q^β := by
    rw [← h]
    linarith only [d.size,Nat.mul_le_mul_left (b^2) d.ht,
      Nat.mul_le_mul_right (b*L) (show 2 ≤ b by omega)]
  have hd : b^2 ∣ q^(i-β)*q^β+L := by rw [← h,d.equality];exact dvd_mul_right _ _
  have hv := power_estimate (by omega) d.d.pq (lt_of_lt_of_le (by decide) d.hl)
    he d.d.hB hd ⟨β,rfl⟩ ⟨i-β,rfl⟩
  rw [h]
  linarith only [Nat.mul_le_mul_right ((q^β)^2) hv,
    Nat.zero_le (b^2*(q^(i-β))^2*L^5*(q^β)^2)]

lemma v12 (d : Base a b q α β i T L) : b^4*q^β ≤ (q^i)^2*2^4 := by
  have hp : q^β ∣ T^2+T*L+L^2 := by
    have hb := d.d.hB
    unfold row at hb
    have hd : q^β ∣ q^i := pow_dvd_pow _ (by have := d.index;omega)
    have h0 : b^2*T=L+q^i := by rw [← d.equality,add_comm]
    have h2 : (q:ℤ)^β ∣ (b:ℤ)^2+b+1 := by exact_mod_cast hb
    have h3 : (q:ℤ)^β ∣ (b:ℤ)^2*T-L := by
      have hz : (b:ℤ)^2*T=(L:ℤ)+(q:ℤ)^i := by exact_mod_cast h0
      rw [hz,add_sub_cancel_left]
      exact_mod_cast hd
    have h4 : (q:ℤ)^β ∣ (T:ℤ)-b*L := by
      convert dvd_sub (dvd_mul_of_dvd_left h3 (b:ℤ))
        (dvd_mul_of_dvd_left h2 (((b:ℤ)-1)*T)) using 1
      ring
    have h5 : (q:ℤ)^β ∣ (T:ℤ)^2+T*L+L^2 := by
      convert dvd_add (dvd_mul_of_dvd_left h4 ((T:ℤ)+(b+1)*L))
        (dvd_mul_of_dvd_left h2 ((L:ℤ)^2)) using 1
      ring
    exact_mod_cast h5
  have hl : 0 < L := lt_of_lt_of_le (by decide) d.hl
  have h := Nat.le_of_dvd (show 0 < T^2+T*L+L^2 by positivity) hp
  have h1 : q^β ≤ 3*T^2 := by
    linarith only [h,Nat.mul_le_mul_left T d.ht,Nat.pow_le_pow_left d.ht 2]
  linarith only [Nat.mul_le_mul_left (b^4) h1,Nat.pow_le_pow_left d.size 2,
    Nat.zero_le ((q^i)^2)]

lemma common (d : Base a b q α β i T L) : q^(min α β) ≤ b*2 := by
  have hab := d.d.hab
  have hh := common_row_sum hab d.d.pq d.hq
    ((pow_dvd_pow q (min_le_left α β)).trans d.d.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans d.d.hB)
  omega

lemma hu (d : Base a b q α β i T L) :
    ∀ t, 0 < PairBudget.val ⟨a,b,q^α,q^β,q^i,L,T,2⟩ t := by
  intro t
  have ha : 0 < a := d.d.pa.pos
  have hb : 0 < b := ha.trans d.d.hab
  have hq := d.d.pq.pos
  have hl : 0 < L := lt_of_lt_of_le (by decide) d.hl
  have ht : 0 < T := hl.trans_le d.ht
  simp only [PairBudget.val]
  positivity

end Base
end AtBC

end RedBOneOutsideHighValuationAux
