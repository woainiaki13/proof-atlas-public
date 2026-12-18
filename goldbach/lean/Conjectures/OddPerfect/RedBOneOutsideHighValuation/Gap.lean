import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Base

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

lemma cross_input {a b z m : ℕ} (ha : a.Prime)
    (hA : row a = b*z) (hd : a ∣ row b + m) :
    ∃ f : ℕ, 0 < f ∧ a*f = 1+z+(1+m)*z^2 ∧ z ∣ row f := by
  have h1 := dvd_mul_of_dvd_left hd (z^2)
  have he : (row b+m)*z^2 =
      a*((a+1)*(row a+1)+(a+1)*z)+(1+z+(1+m)*z^2) := by
    calc
      _ = (row a)^2 + row a*z + (1+m)*z^2 := by rw [hA]; unfold row;ring
      _ = _ := by unfold row; ring
  rw [he] at h1
  obtain ⟨f,hf⟩ := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
  have hf0 : 0 < f := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hf; omega)
  have hcop : a.Coprime z := ha.coprime_iff_not_dvd.mpr (fun h =>
    not_dvd_sq_add_self_add_one ha (show a ∣ row a by rw [hA]; exact dvd_mul_of_dvd_right h _))
  refine ⟨f,hf0,hf.symm,?_⟩
  apply (hcop.symm.pow_right 2).dvd_of_dvd_mul_left
  have hh : a*f = 1+z*(1+(1+m)*z) := by rw [← hf]; ring
  have he' : a^2*row f = b*z+z*((1+(1+m)*z)*(a*f+1+a)) := by
    calc
      _ = (a*f)^2+a*(a*f)+a^2 := by unfold row;ring
      _ = _ := by rw [← hA,hh];unfold row;ring
  rw [he']
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)

lemma Data.no_cross (d : Data a b c q e s) (hq : 7 ≤ q) (hb : b ∣ row a)
    (hc : c ∣ row b) (h : a ∣ row b ∨ a^2 ∣ (c+1)/2) :
    Bound a b c q s := by
  obtain ⟨z,hz⟩ := hb
  obtain ⟨m,hm⟩ := hc
  have hz0 : 0 < z := Nat.pos_of_ne_zero (fun h => by unfold row at hz; rw [h,mul_zero] at hz; omega)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by unfold row at hm; rw [h,mul_zero] at hm; omega)
  have ha := d.a5
  have hb7 := d.b7
  have hh : a^2 ≤ 17*m*z^2 := by
    rcases h with h|h
    · have ham : a ∣ m := (d.pa.dvd_mul.mp (show a ∣ c*m by rwa [← hm])).resolve_left
        (fun hd => (d.ab.trans d.bc).ne ((Nat.prime_dvd_prime_iff_eq d.pa d.pc).mp hd))
      obtain ⟨f,hf,hf',_⟩ := cross_input d.pa hz (m := 0) (by simpa using h)
      have h1 : a ≤ 3*z^2 := by nlinarith [Nat.le_mul_of_pos_right a hf]
      linarith only [Nat.mul_le_mul h1 (Nat.le_of_dvd hm0 ham),Nat.zero_le (m*z^2)]
    · have hC : 2*((c+1)/2) = c+1 := by obtain ⟨i,hi⟩ := d.oc; omega
      have hdiv : a^2 ∣ (row b+m)*z^2 := by
        rw [hm,show c*m+m = 2*((c+1)/2)*m by rw [hC];ring]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _
      have he : (row b+m)*z^2 =
          a^2*(a^2+2*a+3+z)+(a*(2+z)+1+z+(1+m)*z^2) := by
        calc
          _ = (row a)^2+row a*z+(1+m)*z^2 := by rw [hz];unfold row;ring
          _ = _ := by unfold row;ring
      rw [he] at hdiv
      have h1 := Nat.le_of_dvd (by positivity) ((Nat.dvd_add_right (dvd_mul_right _ _)).mp hdiv)
      nlinarith [Nat.le_mul_of_pos_left (z^2) hm0, sq_nonneg (a-3*(z:ℤ)),
        Nat.le_mul_of_pos_right a hz0]
  have h2 : b^2 ≤ 68*a^2*m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
    have h1 : b*z ≤ 2*a^2 := hz.symm.trans_le (row_bound (by omega)).le
    linarith only [Nat.pow_le_pow_left h1 2,Nat.mul_le_mul_left (4*a^2) hh]
  have hu : c*m < 2*b^2 := hm.symm.trans_lt (row_bound (by omega))
  have hcost : 32*68^4*20^6 ≤ 128*q^22*s*m := le_trans (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 22)) d.ps) hm0)
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
  linarith only [Nat.pow_lt_pow_left hu (by decide : 5 ≠ 0),
    Nat.mul_le_mul_left (32*b^2) (Nat.pow_le_pow_left h2 4),
    Nat.mul_le_mul_left (32*68^4*b^2*m^4*a^2) (Nat.pow_le_pow_left d.size_a_all.le 6),
    Nat.mul_le_mul_left (a^2*b^2*q^6*s^6*m^4) hcost]

lemma single_power {b X H E V m : ℕ}
    (hb : 7 ≤ b) (hx : 0 < X) (hm : 0 < m) (hv : 0 < V)
    (hpow : X*H = 1+b*V) (hrow : b^2+b+1+m = H*E)
    (hchain : X ∣ H ∨ H ∣ X) (hne : E ≠ X*(1+m)) :
    b^2 ≤ 16*X^3*m^3 ∧ (X ≤ V → b ≤ 2*X*m) := by
  let R := X*(1+m)
  have hr : R ≤ 2*X*m := by unfold R; nlinarith
  have heq : E + b*(E*V) = R + b*(X*(b+1)) := by
    unfold R
    linarith only [congrArg (fun u => u*E) hpow,congrArg (fun u => u*X) hrow]
  rcases lt_or_gt_of_ne hne with h|h
  · change E < R at h
    have hd : b ∣ R-E := by
      apply (Nat.dvd_add_left (dvd_mul_right b (X*(b+1)))).mp
      exact ⟨E*V, by linarith [Nat.sub_add_cancel h.le]⟩
    have hl := ((Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans (Nat.sub_le _ _)).trans hr
    refine ⟨?_,fun _ => hl⟩
    linarith only [Nat.pow_le_pow_left hl 2, Nat.mul_le_mul
      (Nat.pow_le_pow_right hx (show 2 ≤ 3 by decide)) (Nat.pow_le_pow_right hm (show 2 ≤ 3 by decide)),
      Nat.zero_le (X^3*m^3)]
  change R < E at h
  have hd : b ∣ E-R := by
    apply (Nat.dvd_add_left (dvd_mul_right b (E*V))).mp
    exact ⟨X*(b+1), by linarith [Nat.sub_add_cancel h.le]⟩
  obtain ⟨k,hk⟩ := hd
  have hk' : E = R+b*k := by omega
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h0 => by rw [h0,mul_zero] at hk; omega)
  have h1 : k+E*V = X*(b+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
    linarith only [heq,congrArg (fun t => t) hk']
  rw [hk'] at h1
  have hvx : k*V < X := by
    by_contra! hge
    have hl : X ≤ R := Nat.le_mul_of_pos_right X (by omega)
    linarith only [Nat.mul_le_mul hl (show 1 ≤ V by omega),Nat.mul_le_mul_left b hge,h1,hk0]
  have hv' := (Nat.le_mul_of_pos_left V hk0).trans_lt hvx
  refine ⟨?_,fun h => False.elim (hv'.not_ge h)⟩
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hvx.le
  have hD0 : 0 < D := by omega
  have hdv : b*D ≤ 2*X*m*V := by
    linarith only [h1,congrArg (fun t => t*b) hD,
      (Nat.le_mul_of_pos_right k hv).trans hvx.le,Nat.mul_le_mul_right V hr]
  have hlu := (Nat.le_mul_of_pos_right _ hD0).trans hdv
  rcases hchain with hchain|hchain
  · have hp : X ≤ k^2+k*D+(1+m)*D^2 := by
      have hd1 : X ∣ b*D-k := by
        rw [show b*D-k = b*X-k*(X*H) by
          rw [hpow]; have he : b*D+k*(1+b*V)=b*X+k := by linarith only [congrArg (fun t => b*t) hD]
          omega]
        exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      have hle : k ≤ b*D := by
        have h2 : X ≤ R := Nat.le_mul_of_pos_right _ (by omega)
        linarith only [h1,congrArg (fun t => t*b) hD,Nat.mul_le_mul h2 hv]
      have hd2 : X ∣ (b^2+b+1+m)*D^2 := by
        rw [hrow]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hchain _) _
      have hd3 : X ∣ k^2+k*D+(1+m)*D^2 := by
        rw [show (b^2+b+1+m)*D^2 =
            (b*D-k)*(b*D+k+D)+(k^2+k*D+(1+m)*D^2) by
          linarith only [congrArg (fun t => t*(b*D+k+D)) (Nat.sub_add_cancel hle)]] at hd2
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd1 _)).mp hd2
      exact Nat.le_of_dvd (by positivity) hd3
    have hdk : b*k ≤ 2*X^2*m := by
      linarith only [Nat.mul_le_mul_right k hlu,Nat.mul_le_mul_left (2*X*m) hvx.le]
    have hdd : b*D ≤ 2*X^2*m := by
      linarith only [hdv,Nat.mul_le_mul_left (2*X*m) hv'.le]
    apply Nat.le_of_mul_le_mul_left _ hx
    linarith only [Nat.mul_le_mul_left (b^2) hp,Nat.pow_le_pow_left hdk 2,Nat.mul_le_mul hdk hdd,
      Nat.mul_le_mul (show 1+m ≤ 2*m by omega) (Nat.pow_le_pow_left hdd 2),
      Nat.mul_le_mul_left (X^4*m^2) hm]
  · have hh : H ≤ X := Nat.le_of_dvd hx hchain
    have hu : b*V ≤ X^2 := by linarith only [hpow,Nat.mul_le_mul_left X hh]
    apply Nat.le_of_mul_le_mul_right _ hv
    linarith only [Nat.mul_le_mul hlu hu,Nat.mul_le_mul_left (X^3*V)
      (Nat.pow_le_pow_right hm (show 1 ≤ 3 by decide)), Nat.zero_le (X^3*m^3*V)]

lemma Data.single_low (d : Data a b c q e s) {m : ℕ} (hm : row b = c*m)
    (hS : b ∣ sig (q^e)) :
    let X := q^((sig s*row a).factorization q + 1)
    b^2 ≤ 16*X^3*m^3 ∧ (a ∣ sig (q^e) → X ≤ a → b ≤ 2*X*m) := by
  have hb := d.b7
  have hq := d.q3
  have hc := d.bc
  have hm0 := (row_odd d.ob).of_dvd_nat (show m ∣ row b from ⟨_,hm.trans (mul_comm _ _)⟩)
  let F := (sig s * row a).factorization q
  let H := q^(e-F)
  let Y := q^(min e F + 1)
  have hmul : Y*H = q^(e+1) := by
    unfold Y H
    rw [← pow_add, show min e F + 1 + (e-F) = e+1 by omega]
  have hcop : Nat.Coprime q (sig (q^e)) := by
    apply d.pq.coprime_iff_not_dvd.mpr
    intro h
    have h1 : q ∣ sig (q^e)*(q-1)+1 := by rw [d.geom]; exact dvd_pow_self _ (by omega)
    exact d.pq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h (q-1))).mp h1)
  have hD : H ∣ row b * ((c+1)/2) := by
    have hdiv : q^e ∣ sig (q^e) * ((sig s * row a) * (row b * ((c+1)/2))) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, d.bal]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
    have hd := (hcop.pow_left e).dvd_of_dvd_mul_left hdiv
    have ha0 := Nat.mul_pos (sig_pos d.ps) (show 0 < row a by unfold row; omega)
    have hb0 := Nat.mul_pos (show 0 < row b by unfold row; omega)
      (show 0 < (c+1)/2 by omega)
    have hle := (d.pq.pow_dvd_iff_le_factorization (Nat.mul_pos ha0 hb0).ne').mp hd
    rw [Nat.factorization_mul ha0.ne' hb0.ne', Finsupp.add_apply] at hle
    exact (d.pq.pow_dvd_iff_le_factorization hb0.ne').mpr (by unfold F; omega)
  have hd : H ∣ b^2+b+1+m := by
    rw [hm, mul_assoc] at hD
    have h1 := (((Nat.coprime_primes d.pq d.pc).mpr ((d.qa.trans d.ab).trans d.bc).ne).pow_left
      (e-F)).dvd_of_dvd_mul_left hD
    have hC : 2*((c+1)/2) = c+1 := by obtain ⟨i,hi⟩ := d.oc; omega
    unfold row at hm
    rw [show b^2+b+1+m = 2*(m*((c+1)/2)) by
      rw [hm, mul_left_comm 2, hC]; ring]
    exact dvd_mul_of_dvd_right h1 _
  obtain ⟨E,hE⟩ := hd
  obtain ⟨v,hv⟩ := hS
  have hvp : 1 ≤ v := by
    have := sig_pos (pow_pos d.pq.pos e)
    by_contra! h'
    rw [show v = 0 by omega,mul_zero] at hv
    omega
  have he : Y*H = 1+b*(v*(q-1)) := by rw [hmul, ← d.geom,hv]; ring
  have hv2 : 2 ≤ v*(q-1) :=
    le_trans (by decide) (Nat.mul_le_mul hvp (show 2 ≤ q-1 by omega))
  have hchain : Y ∣ H ∨ H ∣ Y :=
    (le_total (min e F + 1) (e-F)).imp (pow_dvd_pow q) (pow_dvd_pow q)
  have hne : E ≠ Y*(1+m) := by
    intro h
    have h1 : row b+m = q^(e+1)*(1+m) := by
      change b^2+b+1+m = _
      rw [hE,h,← hmul];ring
    have hC : 2*((c+1)/2) = c+1 := by obtain ⟨i,hi⟩ := d.oc; omega
    have h2 : 2*((1+m)/2) = 1+m := by obtain ⟨i,hi⟩ := hm0; omega
    apply d.not_high
    refine ⟨c*((1+m)/2),?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hm] at h1 ⊢
    linarith only [congrArg (fun u => u*c) h1,congrArg (fun u => u*(c*m)) hC,
      congrArg (fun u => u*(q^(e+1)*c)) h2]
  obtain ⟨h1,h3⟩ := single_power hb (show 0 < Y from pow_pos d.pq.pos _) hm0.pos
    (by omega : 0 < v*(q-1)) he hE hchain hne
  have h2 : Y ≤ q^(F+1) := Nat.pow_le_pow_right d.pq.pos (by omega)
  refine ⟨h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 3))), ?_⟩
  intro ha hl
  have hav := ((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).dvd_of_dvd_mul_left
    (show a ∣ b*v by rwa [← hv])
  have hv' := (Nat.le_of_dvd hvp hav).trans (Nat.le_mul_of_pos_right v (show 0 < q-1 by omega))
  exact (h3 (h2.trans (hl.trans hv'))).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2))

lemma Data.tail_a (d : Data a b c q e s) (hS : b ∣ sig (q^e)) (hT : a ∣ sig s) :
    a^5 ≤ 2*80^4*q^4*s^4 := by
  obtain ⟨p,hp,hd⟩ := small_source d.pa d.ps hT
  have pp := Nat.prime_of_mem_primeFactors hp
  have h3 := odd_prime_ge_three pp (d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨hpa,hk4⟩ := d.small p hp
  have hX := (hpa.trans d.ab).trans ((Nat.le_of_dvd
    (sig_pos (pow_pos d.pq.pos e)) hS).trans_lt d.size_S)
  have hbound := d.small_prime_gap hp hX
  let k := s.factorization p
  let r := s/p^k
  have hk : 0 < k := (pp.pow_dvd_iff_le_factorization d.ps.ne').mp
    (show p^1 ∣ s by simpa using Nat.dvd_of_mem_primeFactors hp)
  have hs : r*p^k = s := Nat.div_mul_cancel (Nat.ordProj_dvd s p)
  have ha' : a ≤ 2*p^k := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    have hu := (sig_pp_bounds pp h3 hk).2
    linarith [Nat.mul_le_mul_left p (Nat.le_of_dvd (sig_pos (pow_pos pp.pos k)) hd),
      Nat.mul_le_mul_right (p^k) (show p+2 ≤ 2*p by omega)]
  have hap : a*p ≤ 80*q*s := by
    change p ≤ 40*q*r at hbound
    linarith only [Nat.mul_le_mul ha' hbound,congrArg (fun t => 80*q*t) hs]
  have ha4 : a ≤ 2*p^4 := ha'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hk4))
  linarith only [Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hap 4),Nat.mul_le_mul_left (a^4) ha4]

lemma Data.charge (d : Data a b c q e s) (hT : a ∣ sig s) (hb : b ∣ row a) :
    q^((sig s*row a).factorization q+1)*b ≤ 4*q*s*a := by
  have ht := sig_pos d.ps
  have ha := d.a5
  have hA : 0 < row a := by unfold row; omega
  have hw : a*q^(sig s).factorization q ≤ 2*s :=
    (Nat.le_of_dvd ht (((Nat.coprime_primes d.pa d.pq).mpr
      d.qa.ne').pow_right _ |>.mul_dvd_of_dvd_of_dvd hT (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hx : b*q^(row a).factorization q ≤ 2*a^2 :=
    (Nat.le_of_dvd hA (((Nat.coprime_primes d.pb d.pq).mpr
      (d.qa.trans d.ab).ne').pow_right _ |>.mul_dvd_of_dvd_of_dvd hb
      (Nat.ordProj_dvd _ _))).trans (row_bound (by omega)).le
  rw [Nat.factorization_mul ht.ne' hA.ne',Finsupp.add_apply,pow_succ,pow_add]
  apply Nat.le_of_mul_le_mul_left _ d.pa.pos
  linarith only [Nat.mul_le_mul_left q (Nat.mul_le_mul hw hx)]

lemma Data.cross_C (d : Data a b c q e s) {m : ℕ} (hm : row b = c*m)
    (hb : b ∣ row a) (hC : a ∣ (c+1)/2) :
    b^3 ≤ 384*a^4*m^2 := by
  obtain ⟨z,hz⟩ := hb
  have hz0 : 0 < z := Nat.pos_of_ne_zero (fun h => by unfold row at hz; rw [h,mul_zero] at hz; omega)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by unfold row at hm; rw [h,mul_zero] at hm; omega)
  have ha := d.a5
  have h2 : 2*((c+1)/2) = c+1 := by obtain ⟨i,hi⟩ := d.oc; omega
  have hd : a ∣ row b+m := by
    rw [hm,show c*m+m = 2*((c+1)/2)*m by rw [h2];ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hC _) _
  obtain ⟨f,hf,hf',hd'⟩ := cross_input d.pa hz hd
  have hzf : z ≤ 3*f^2 := by
    have h := Nat.le_of_dvd (show 0 < row f by unfold row; omega) hd'
    unfold row at h
    nlinarith
  have hu : a*f ≤ 4*m*z^2 := by
    rw [hf']
    nlinarith [Nat.le_mul_of_pos_left (z^2) hm0]
  have h3 : a^2 ≤ 48*m^2*z^3 := by
    apply Nat.le_of_mul_le_mul_right _ hz0
    linarith only [Nat.mul_le_mul_left (a^2) hzf,Nat.pow_le_pow_left hu 2]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < z^3 by positivity)
  have h1 : b*z ≤ 2*a^2 := hz.symm.trans_le (row_bound (by omega)).le
  linarith only [Nat.pow_le_pow_left h1 3,Nat.mul_le_mul_left (8*a^4) h3]

lemma Data.a_input (d : Data a b c q e s) (hB : ¬a ∣ row b) :
    a^2 ∣ sig (q^e)*sig s*((c+1)/2) := by
  have ha : ¬ a ∣ row a := not_dvd_sq_add_self_add_one d.pa
  apply (((d.pa.coprime_iff_not_dvd.mpr ha).mul_right
    (d.pa.coprime_iff_not_dvd.mpr hB)).pow_left 2).dvd_of_dvd_mul_right
  rw [show sig (q^e)*sig s*((c+1)/2)*(row a*row b) =
      sig (q^e)*sig s*row a*row b*((c+1)/2) by ring, d.bal]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

lemma Data.single_tail (d : Data a b c q e s) (hq : 7 ≤ q) (hB : c ∣ row b)
    (hA : b ∣ row a) (hS : b ∣ sig (q^e)) (hT : a ∣ sig s) : Bound a b c q s := by
  have hb := d.b7
  have ha := d.a5
  have hs := d.ps
  by_cases hab : a ∣ row b
  · exact d.no_cross hq hA hB (.inl hab)
  obtain ⟨m,hm⟩ := hB
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by unfold row at hm; rw [h,mul_zero] at hm; omega)
  let X := q^((sig s*row a).factorization q+1)
  have hx : X*b ≤ 4*q*s*a := d.charge hT hA
  obtain ⟨h1,h2⟩ := d.single_low hm hS
  change b^2 ≤ 16*X^3*m^3 at h1
  have hu : c*m < 2*b^2 := hm.symm.trans_lt (row_bound (by omega))
  have hb' : b ≤ 2*a^2 :=
    (Nat.le_of_dvd (show 0 < row a by unfold row; omega) hA).trans (row_bound (by omega)).le
  suffices b^8 ≤ 4*a^2*q^28*s^7*m^5 by
    unfold Bound
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
    linarith only [Nat.pow_lt_pow_left hu (by decide : 5 ≠ 0),Nat.mul_le_mul_left (32*b^2) this]
  by_cases hC : a ∣ (c+1)/2
  · have hb5 : b^5 ≤ 16*4^3*q^3*s^3*a^3*m^3 := by
      linarith only [Nat.mul_le_mul_right (b^3) h1,
        Nat.mul_le_mul_right (16*m^3) (Nat.pow_le_pow_left hx 3)]
    have hc : 16*4^3*384*2*80^4 ≤ 4*q^21 := le_trans (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21))
    linarith only [Nat.mul_le_mul hb5 (d.cross_C hm hA hC),
      Nat.mul_le_mul_left (16*4^3*384*q^3*s^3*a^2*m^5) (d.tail_a hS hT),
      Nat.mul_le_mul_left (a^2*q^7*s^7*m^5) hc]
  have small : b ≤ 4*q*s → b^8 ≤ 4*a^2*q^28*s^7*m^5 := by
    intro hh
    have hc : 2*4^7 ≤ 4*q^21*m^5 := le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21)) (one_le_pow₀ hm0))
    linarith only [Nat.mul_le_mul hb' (Nat.pow_le_pow_left hh 7),
      Nat.mul_le_mul_left (a^2*q^7*s^7) hc]
  by_cases hax : a ≤ X
  · apply small
    apply Nat.le_of_mul_le_mul_left _ d.pa.pos
    linarith only [hx,Nat.mul_le_mul_right b hax]
  by_cases has : a ∣ sig (q^e)
  · have hh : b^2 ≤ 8*q*s*a*m := by
      have h3 : b ≤ 2*X*m := h2 has (le_of_not_ge hax)
      linarith only [Nat.mul_le_mul_right b h3,Nat.mul_le_mul_right (2*m) hx]
    have hc : 8^4*20^2 ≤ 4*q^22*s*m := le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 22)) hs) hm0)
    linarith only [Nat.pow_le_pow_left hh 4,
      Nat.mul_le_mul_left (8^4*q^4*s^4*a^2*m^4) (Nat.pow_le_pow_left d.size_a_all.le 2),
      Nat.mul_le_mul_left (a^2*q^6*s^6*m^4) hc]
  have ht : a^2 ∣ sig s := by
    apply ((d.pa.coprime_iff_not_dvd.mpr has).pow_left 2).dvd_of_dvd_mul_left
    exact ((d.pa.coprime_iff_not_dvd.mpr hC).pow_left 2).dvd_of_dvd_mul_right (d.a_input hab)
  have hh := (Nat.le_of_dvd (sig_pos hs) ht).trans d.size_sig.le
  exact small (by linarith only [hh,hb',Nat.le_mul_of_pos_left s d.pq.pos])

theorem Data.chain (d : Data a b c q e s) (bad : ¬Bound a b c q s)
    (hA : b ∣ row a) (hB : c ∣ row b) (hS : b ∣ sig (q^e)) :
    ¬ a ∣ sig s ∧ ¬ a ∣ row b ∧ ¬ a^2 ∣ (c+1)/2 ∧ a ∣ sig (q^e) ∧
      a^2 ∣ sig (q^e)*((c+1)/2) := by
  have hq := d.large_q bad
  have ht : ¬ a ∣ sig s := fun h => bad (d.single_tail hq hB hA hS h)
  have hh : ¬ a ∣ row b := fun h => bad (d.no_cross hq hA hB (.inl h))
  have hc : ¬ a^2 ∣ (c+1)/2 := fun h => bad (d.no_cross hq hA hB (.inr h))
  have hd : a^2 ∣ sig (q^e)*((c+1)/2) := by
    apply ((d.pa.coprime_iff_not_dvd.mpr ht).pow_left 2).dvd_of_dvd_mul_right
    rw [mul_right_comm]
    exact d.a_input hh
  exact ⟨ht,hh,hc,by
    by_contra h
    exact hc (((d.pa.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hd),hd⟩

abbrev tailQ (q s : ℕ) := q^(sig s).factorization q
abbrev weight (q s : ℕ) := q * tailQ q s

theorem Data.double_square (d : Data a b c q e s) {m : ℕ} (hm : row b = c*m)
    (hS : b^2 ∣ sig (q^e)) (haS : a^2 ∣ sig (q^e)) (bad : ¬ Bound a b c q s) :
    b^2 ≤ 28*q^((sig s * row a).factorization q+1)*m^2 := by
  let F := (sig s*row a).factorization q
  let H := q^(e-F)
  let Y := q^(F+1)
  let V := sig (q^e) / b^2 * (q-1)
  let W := weight q s
  let x := q^(row a).factorization q
  have hq := d.q3
  have ha := d.a5
  have hb := d.b7
  have hx : 0 < x := pow_pos d.pq.pos _
  have hxd : x ∣ row a := Nat.ordProj_dvd _ _
  have hr : 0 < row a := by unfold row;omega
  have hx2 : x ≤ 2*a^2 := (Nat.le_of_dvd hr hxd).trans (row_bound (by omega)).le
  have hw : W ≤ 2*q*s := by
    have h1 : tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps) (Nat.ordProj_dvd _ _)).trans
      d.size_sig.le
    unfold W weight
    linarith only [Nat.mul_le_mul_left q h1]
  have hY : Y = W*x := by
    unfold Y F W weight tailQ x
    rw [Nat.factorization_mul (sig_pos d.ps).ne' hr.ne', Finsupp.add_apply,
      pow_succ',pow_add,mul_assoc]
  have hv : a^2 ∣ V := by
    have hcop := ((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).pow 2 2
    exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_left
      (show a^2 ∣ b^2*(sig (q^e)/b^2) by rw [Nat.mul_div_cancel' hS];exact haS)) _
  obtain ⟨U,hU⟩ := hv
  obtain ⟨Y',E,hyle,hm0,hm',hv2,he,hE,_⟩ := d.load_pair hm hS
  change 2 ≤ V at hv2
  have hu : 0 < U := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hU;omega)
  obtain ⟨_,hf,hpair⟩ := pair_residue hm0 hm' hv2 he hE
  by_contra! hh
  change 28*Y*m^2 < b^2 at hh
  change Y' ≤ Y at hyle
  have hsmall : 8*Y'*m^2 < b^2 := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hyle)) hh
  have hlin : b*V < 2*Y :=
    (hpair.resolve_right hsmall.not_gt).trans_le (Nat.mul_le_mul_left 2 hyle)
  have hxH : x ∣ H := by
    apply pow_dvd_pow
    by_contra! h
    have hle : H ≤ x := Nat.pow_le_pow_right d.pq.pos h.le
    have h1 : x ≤ 2*V := by
      rw [hU]
      linarith only [hx2,Nat.le_mul_of_pos_right (a^2) hu]
    have h2 : 2*Y' < b^2 := lt_of_le_of_lt
      (by linarith only [Nat.le_mul_of_pos_right (8*Y') (pow_pos hm0 2),Nat.zero_le Y']) hsmall
    change Y'*H = 1+b^2*V at he
    linarith only [he,Nat.mul_le_mul_left Y' (hle.trans h1),
      Nat.mul_le_mul_right V h2.le]
  change H ∣ (V*(1+m)-1)^2+V at hf
  rw [hU] at hf
  have hn := pair_norm hm0 hu d.pa.pos hxd (hxH.trans hf)
  have h3 : b^3 ≤ 8*Y^2*m := (d.load_sharp hm hS).resolve_right (fun h => hh.not_ge h.1)
  rw [hY,hU] at hlin
  rw [hY] at h3
  exact bad (double_square_cost d.pa.pos hu hx hq hw hx2 hn hlin h3
    (hm.symm.trans_lt (row_bound (by omega))))

lemma Data.weight_pos (d : Data a b c q e s) : 0 < weight q s :=
  Nat.mul_pos d.pq.pos (pow_pos d.pq.pos _)

lemma Data.gap_eq_floor (d : Data a b c q e s) (hta : ¬ a ∣ sig s)
    (htb : ¬ b ∣ sig s) (htc : ¬ c ∣ sig s) (hx : a < q^(e+1)) :
    ∃ j : ℕ, 0 < j ∧ Odd j ∧ ¬ q ∣ j ∧ q-2 ≤ j ∧
      weight q s * (row a * row b * (c+1)) * q^(e+1) =
        (weight q s+j)*(a^2*b^2*c)*q^(e+1)+weight q s*(row a*row b*(c+1)) := by
  let G := sig s / tailQ q s
  let W := weight q s
  let P := row a * row b * (c+1)
  let M := a^2*b^2*c
  let Z := q^(e+1)
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hc := d.pc.pos
  have hq := d.pq.pos
  have ht := sig_pos d.ps
  have hw : 0 < W := d.weight_pos
  have hM : 0 < M := by unfold M; positivity
  have hz : 0 < Z := pow_pos hq _
  have hg : G ∣ sig s := Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _)
  have hg0 := Nat.pos_of_dvd_of_pos hg ht
  have hgs : G ∣ s := by
    have tmp : G ∣ q^e*s*a^2*b^2*c := by
      rw [← d.bal]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hg _) _) _) _
    have h1 := (d.pa.coprime_iff_not_dvd.mpr (fun h => hta (h.trans hg))).symm
    have h2 := (d.pb.coprime_iff_not_dvd.mpr (fun h => htb (h.trans hg))).symm
    have h3 := (d.pc.coprime_iff_not_dvd.mpr (fun h => htc (h.trans hg))).symm
    have h4 : G.Coprime q := coprime_div_pow_factorization d.pq ht.ne'
    exact (h4.pow_right e).dvd_of_dvd_mul_left ((h1.pow_right 2).dvd_of_dvd_mul_right
      ((h2.pow_right 2).dvd_of_dvd_mul_right (h3.dvd_of_dvd_mul_right tmp)))
  obtain ⟨r,hr⟩ := hgs
  let U := 2*(q-1)*r
  have heq : W*P*Z = U*M*Z + W*P := by
    have hgT : G*W = q*sig s := by
      unfold W weight
      rw [mul_left_comm,show G*tailQ q s = sig s from Nat.div_mul_cancel (Nat.ordProj_dvd _ _)]
    apply Nat.eq_of_mul_eq_mul_left hg0
    have h := d.full
    change sig (q^e)*sig s*P = 2*q^e*s*M at h
    calc
      _ = (G*W)*P*Z := by ring
      _ = (q*(q-1))*(sig (q^e)*sig s*P)+q*sig s*P := by
        rw [hgT,show Z = _ from d.geom.symm]; ring
      _ = _ := by
        rw [h,← hgT,hr]
        unfold U Z
        rw [pow_succ]
        linarith only [congrArg (fun x => x*P) hgT]
  have hlt : W < U := by
    have hl : (a+1)*M < a*P := d.top.1
    have hMP : M ≤ P := by by_contra! h; nlinarith
    have h1 : Z*M+P < Z*P := by
      change a < Z at hx
      linarith only [hl,Nat.mul_le_mul_left (Z-(a+1)) hMP,
        congrArg (fun u => u*M) (Nat.sub_add_cancel hx),
        congrArg (fun u => u*P) (Nat.sub_add_cancel hx)]
    have h2 : W*M*Z < U*M*Z := by
      linarith only [heq,Nat.mul_lt_mul_of_pos_left h1 hw]
    exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right h2 hz.le) hM.le
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hlt.le
  have hjq : q-2 ≤ j := by
    have hdiv : q-1 ∣ W-1 := by
      have hW : W = q^((sig s).factorization q + 1) := by rw [pow_succ']
      have hpow : (∑ i ∈ Finset.range ((sig s).factorization q + 1), q^i)*(q-1)+1 = W := by
        rw [hW]
        simpa only [Nat.sub_add_cancel (show 1 ≤ q from hq)] using
          geom_sum_mul_add (q-1) ((sig s).factorization q+1)
      rw [← hpow,Nat.add_sub_cancel]
      exact dvd_mul_left _ _
    have hdiv' : q-1 ∣ (W-1)+(j+1) := by
      rw [show W-1+(j+1) = U by omega]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have := Nat.le_of_dvd (show 0 < j+1 by omega) ((Nat.dvd_add_right hdiv).mp hdiv')
    omega
  refine ⟨j, by omega, ?_, ?_, hjq, by rw [← hj]; exact heq⟩
  · have hwodd : Odd W := d.oq.mul d.oq.pow
    have hu : Even U := by unfold U; rw [mul_assoc]; exact even_two_mul _
    rw [hj] at hu
    obtain ⟨i,hi⟩ := hwodd
    obtain ⟨l,hl⟩ := hu
    exact ⟨l-i-1,by omega⟩
  · intro hd
    have hU : q ∣ 2*(q-1)*r := by
      change q ∣ U
      rw [hj]
      exact dvd_add (dvd_mul_right q _) hd
    have h3 := d.q3
    have hn : ¬q ∣ 2*(q-1) := by
      intro hh
      rcases d.pq.dvd_mul.mp hh with h|h
      · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
      · have := Nat.le_of_dvd (show 0 < q-1 by omega) h; omega
    exact (d.pq.coprime_iff_not_dvd.mp d.cop.symm)
      (show q ∣ s by rw [hr]; exact dvd_mul_of_dvd_right ((d.pq.dvd_mul.mp hU).resolve_left hn) _)

lemma Data.gap_strong_floor (d : Data a b c q e s) (hat : ¬a ∣ sig s)
    (hbt : ¬ b ∣ sig s) (hct : ¬ c ∣ sig s) (hx : a < q^(e+1))
    (h10 : 10 ≤ a) (h5 : 5*a ≤ b) :
    ∃ j : ℕ, 0 < j ∧ Odd j ∧ ¬q ∣ j ∧ q-2 ≤ j ∧ a*j ≤ 2*weight q s ∧
      weight q s * (row a * row b * (c+1)) * q^(e+1) =
        (weight q s+j)*(a^2*b^2*c)*q^(e+1)+weight q s*(row a*row b*(c+1)) := by
  have hbc := d.bc
  have hcp := d.pc.pos
  have hb := d.b7
  let W := weight q s
  obtain ⟨j,hj,ho,hn,hqj,he⟩ := d.gap_eq_floor hat hbt hct hx
  change W * (row a * row b * (c+1)) * q^(e+1) =
    (W+j)*(a^2*b^2*c)*q^(e+1)+W*(row a*row b*(c+1)) at he
  have ha : a*j ≤ 2*W := by
    have h1 : 10*a*row a ≤ (10*a+11)*a^2 := by unfold row; nlinarith
    have h2 : 100*a*row b ≤ (100*a+21)*b^2 := by
      unfold row
      nlinarith [Nat.mul_le_mul_right (b+1) h5]
    have ht := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
      (show 100*a*(c+1) ≤ (100*a+21)*c by nlinarith)
    have hz : (10*a+11)*(100*a+21)^2 ≤ 100000*a^2*(a+2) := by nlinarith
    have hp : a*(row a*row b*(c+1)) ≤ (a+2)*(a^2*b^2*c) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 100000*a^2 by positivity)
      linarith only [Nat.mul_le_mul_right (a^2*b^2*c) hz,ht]
    have hu : (W+j)*(a^2*b^2*c) ≤ W*(row a*row b*(c+1)) := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos d.pq.pos (e+1))
      linarith only [he,Nat.zero_le (W*(row a*row b*(c+1)))]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2*b^2*c by positivity)
    linarith only [Nat.mul_le_mul_left W hp,Nat.mul_le_mul_left a hu]
  exact ⟨j,hj,ho,hn,hqj,ha,he⟩

/-- The difference of two multiples of z² is positive and small. -/
lemma norm_difference {z j f d x v : ℕ} (hf : 0 < f) (hj : 0 < j) (hx : 0 < x)
    (h10 : 10*d ≤ j) (hv : j^2+d^2 = v+j*d)
    (hzv : z ∣ x*v) (hzf : z ∣ row f) (hz : z ∣ x*(j*(f+1)-d)) :
    z^2 ≤ x^2*(f*j^2+f^2*j*d) := by
  let L := j*(f+1)-d
  have hL : L+d = j*(f+1) := Nat.sub_add_cancel (by nlinarith)
  have he : L^2+(f+1)*j*d+(f^2+f)*d^2 = v*row f+f*j^2+f^2*j*d := by
    unfold row
    linarith only [congrArg (fun t => t^2) hL,congrArg (fun t => t*d) hL,
      congrArg (fun t => t*(f^2+f+1)) hv]
  have ht : v*row f < L^2 := by
    have h0 : 0 < f*j^2 := by positivity
    have h1 := Nat.mul_le_mul (show f+1 ≤ 2*f by omega) h10
    have h2 := Nat.mul_le_mul (show f^2+f ≤ 2*f^2 by nlinarith) h10
    linarith only [he,h0,Nat.mul_le_mul_right j h1,Nat.mul_le_mul_right d h2,
      Nat.zero_le (f^2*j*d)]
  have hdv : z^2 ∣ x^2*(L^2-v*row f) := by
    rw [Nat.mul_sub_left_distrib,← mul_pow,show x^2*(v*row f) = (x*v)*(x*row f) by ring]
    exact Nat.dvd_sub (pow_dvd_pow_of_dvd hz 2)
      (by rw [sq]; exact Nat.mul_dvd_mul hzv (dvd_mul_of_dvd_right hzf _))
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos hx _) (Nat.sub_pos_of_lt ht)) hdv).trans
    (Nat.mul_le_mul_left _ (by omega))

lemma norm_estimate {z j f d x v r m : ℕ} (hf : 0 < f) (hj : 0 < j) (hx : 0 < x)
    (hz : 0 < z) (hm : 3 ≤ m) (hd : 0 < d)
    (hd1 : r*d ≤ 5*z) (hf1 : r*j*f ≤ 2*m*z)
    (hneq : j*(f+1) ≠ d) (hv : j^2+d^2 = v+j*d)
    (hzv : z ∣ x*v) (hzf : z ∣ row f)
    (hz1 : z ∣ x*(j*(f+1)-d)) (hz2 : z ∣ x*(d-j*(f+1))) :
    r^7 ≤ 10^9*x^6*m^5*z := by
  have hrz : r ≤ 5*z := (Nat.le_mul_of_pos_right r hd).trans hd1
  have hz0 : z ≤ x*(j*(f+1)+d) := by
    rcases lt_or_gt_of_ne hneq with h|h
    · exact (Nat.le_of_dvd (Nat.mul_pos hx (Nat.sub_pos_of_lt h)) hz2).trans
        (Nat.mul_le_mul_left _ (by omega))
    exact (Nat.le_of_dvd (Nat.mul_pos hx (Nat.sub_pos_of_lt h)) hz1).trans
      (Nat.mul_le_mul_left _ (by omega))
  have hrm : r ≤ 6*x*m := by
    apply Nat.le_of_mul_le_mul_right _ hz
    linarith only [Nat.mul_le_mul_left r hz0,Nat.mul_le_mul_left (r*j*x)
      (show f+1 ≤ 2*f by omega),Nat.mul_le_mul_left x hf1,
      Nat.mul_le_mul_left x hd1,Nat.mul_le_mul_right (x*z) (show 5 ≤ 2*m by omega)]
  by_contra! hbad
  have hr2 : 20000*x*z < r^2 := by
    by_contra! h
    linarith only [hbad,Nat.mul_le_mul (Nat.pow_le_pow_left hrm 5) h,Nat.zero_le (x^6*m^5*z)]
  have hv0 : 0 < v := by
    rcases le_total j d with h|h <;> nlinarith
  have hz3 := Nat.le_of_dvd (Nat.mul_pos hx hv0) hzv
  have hzd : 200*x*d^2 < z := by
    apply lt_of_mul_lt_mul_left _ hz.le
    linarith only [Nat.mul_lt_mul_of_pos_right hr2 (show 0 < d^2 by positivity),
      Nat.pow_le_pow_left hd1 2,Nat.zero_le (x*z*d^2)]
  have h10 : 10*d ≤ j := by
    by_contra! h
    have hv1 : v ≤ 101*d^2 := by
      linarith only [hv,Nat.pow_le_pow_left h.le 2,Nat.zero_le (j*d)]
    linarith only [hzd,hz3,Nat.mul_le_mul_left x hv1,Nat.zero_le (x*d^2)]
  have hzj : z ≤ x*j^2 := hz3.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have ht := norm_difference hf hj hx h10 hv hzv hzf hz1
  rcases (show z^2 ≤ 2*x^2*f*j^2 ∨ z^2 ≤ 2*x^2*f^2*j*d by
    by_contra! h; linarith only [h.1,h.2,ht]) with h|h
  · have h1 : z*r ≤ 4*x^2*m*j := by
      apply Nat.le_of_mul_le_mul_left _ hz
      linarith only [Nat.mul_le_mul_right r h,Nat.mul_le_mul_left (2*x^2*j) hf1]
    have hf2 : z ≤ 3*f^2 :=
      (Nat.le_of_dvd (show 0 < row f by unfold row; omega) hzf).trans (by unfold row; nlinarith)
    have h2 : r^2*j^2 ≤ 12*m^2*z := by
      apply Nat.le_of_mul_le_mul_right _ hz
      linarith only [Nat.mul_le_mul_left (r^2*j^2) hf2,Nat.pow_le_pow_left hf1 2]
    have h3 : z*r^4 ≤ 192*x^4*m^4 := by
      apply Nat.le_of_mul_le_mul_right _ hz
      linarith only [Nat.mul_le_mul_left (r^2) (Nat.pow_le_pow_left h1 2),
        Nat.mul_le_mul_left (16*x^4*m^2) h2]
    have h4 : r^5 ≤ 960*x^4*m^4 := by
      linarith only [h3,Nat.mul_le_mul_right (r^4) hrz]
    linarith only [hbad,Nat.mul_le_mul h4 (Nat.mul_le_mul hrz hrm),
      Nat.mul_le_mul_right (m^5*z) (Nat.pow_le_pow_right hx (show 5 ≤ 6 by decide)),
      Nat.zero_le (x^6*m^5*z)]
  · have h1 : r^2*j ≤ 8*x^2*m^2*d := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
      linarith only [Nat.mul_le_mul_left (r^2*j) h,
        Nat.mul_le_mul_left (2*x^2*d) (Nat.pow_le_pow_left hf1 2)]
    have h2 : r^3*j ≤ 40*x^2*m^2*z := by
      linarith only [Nat.mul_le_mul_left r h1,Nat.mul_le_mul_left (8*x^2*m^2) hd1]
    have h3 : r^6 ≤ 1600*x^5*m^4*z := by
      apply Nat.le_of_mul_le_mul_right _ hz
      linarith only [Nat.mul_le_mul_left x (Nat.pow_le_pow_left h2 2),
        Nat.mul_le_mul_left (r^6) hzj]
    linarith only [hbad,Nat.mul_le_mul h3 hrm,Nat.zero_le (x^6*m^5*z)]

lemma norm_congruences {a z j f d x : ℕ} (ha : a.Coprime z) (hA : z ∣ row a)
    (haf : z ∣ a*f-1) (hap : 0 < a*f) (hxd : z ∣ x*(d+a*j)) :
    ∃ v, j^2+d^2 = v+j*d ∧ z ∣ x*v ∧
      z ∣ x*(j*(f+1)-d) ∧ z ∣ x*(d-j*(f+1)) := by
  have h1 : z ∣ a+f+1 := by
    apply ha.symm.dvd_of_dvd_mul_left
    rw [show a*(a+f+1) = row a+(a*f-1) by
      unfold row; linarith only [Nat.sub_add_cancel hap]]
    exact dvd_add hA haf
  have h2 : z ∣ x*(j*(f+1)+a*j) := by
    rw [show x*(j*(f+1)+a*j) = x*j*(a+f+1) by ring]
    exact dvd_mul_of_dvd_right h1 _
  have hv : j*d ≤ j^2+d^2 := by rcases le_total j d with h|h <;> nlinarith
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hv
  refine ⟨v,by omega,?_,?_,?_⟩
  · have he : x*(d+a*j)*d+x*row a*j^2 = x*v+x*(d+a*j)*((a+1)*j) := by
      unfold row
      linarith only [congrArg (fun t => x*t) hv]
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hxd ((a+1)*j))).mp
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_left hxd _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA _) _)
  · have := Nat.dvd_sub h2 hxd
    rwa [← Nat.mul_sub_left_distrib,Nat.add_sub_add_right] at this
  · have := Nat.dvd_sub hxd h2
    rwa [← Nat.mul_sub_left_distrib,Nat.add_sub_add_right] at this

lemma norm_gap {a b z m j W Z : ℕ} (hb : 7 ≤ b) (hm : 3 ≤ m) (hm' : m ≤ b)
    (hz : 0 < z) (hza : z < a) (hZ : 2*a*b ≤ Z)
    (hA : row a = b*z)
    (he : W*z*(row b+m)*Z = (W+j)*a^2*b*Z+W*z*(row b+m)) :
    W ≤ a*j ∧
    a^2*(W+(1+z)*j) ≤ a^2*(a*j)+5*W*z^2 ∧
    (W+(1+z)*j < a*j → a^2 ≤ 2*j*z^2*m) := by
  have hz1 : z+1 ≤ a := hza
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hz1
  have ha : 0 < a := by omega
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have h1 : a^2*b*Z*j+W*z*(row b+m) =
      W*b*(a+1+z)*Z+W*z*(1+m)*Z := by
    unfold row at he hA ⊢
    linarith only [he,congrArg (fun x => x*(W*b*Z)) hA]
  have h2 : a^2*(W+(1+z)*j)*b*Z + u*W*z*(1+m)*Z =
      a^2*(a*j)*b*Z+W*(1+z)^2*b*Z+u*W*z*(row b+m) := by
    have hu' : u*(a+1+z)+(1+z)^2 = a^2 := by rw [hu];ring
    linarith only [congrArg (fun x => x*u) h1,
      congrArg (fun x => x*(W*b*Z)) hu',congrArg (fun x => x*(a^2*b*Z*j)) hu]
  have h3 : a*(row b+m) ≤ b*Z := by
    have hr : row b+m ≤ 2*b^2 := by unfold row; nlinarith
    linarith only [Nat.mul_le_mul_left a hr,Nat.mul_le_mul_left b hZ]
  have hw : W ≤ a*j := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a*b*Z by positivity)
    linarith only [h1,Nat.mul_le_mul_left W (Nat.mul_le_mul_right (row b+m) hza.le),
      Nat.mul_le_mul_left W h3,Nat.zero_le (W*b*z*Z),Nat.zero_le (W*z*(1+m)*Z)]
  refine ⟨hw,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < b*Z by positivity)
    linarith only [h2,Nat.mul_le_mul_left (W*z) (Nat.mul_le_mul_right (row b+m)
      (show u ≤ a by omega)),Nat.mul_le_mul_left (W*z) h3,
      Nat.mul_le_mul_left (W*b*Z) (show (1+z)^2+z ≤ 5*z^2 by nlinarith),
      Nat.zero_le (u*W*z*(1+m)*Z)]
  · intro hl
    have h4 : a^2*b ≤ 2*a^2*j*z*m := by
      apply Nat.le_of_mul_le_mul_right _ hZ0
      have hl1 : W+(1+z)*j+1 ≤ a*j := hl
      have h5 := Nat.mul_le_mul (Nat.mul_le_mul (show u ≤ a by omega) hw)
        (show 1+m ≤ 2*m by omega)
      linarith only [h2,Nat.mul_le_mul_right (z*Z) h5,
        Nat.mul_le_mul_left (a^2*b*Z) hl1,Nat.zero_le (W*(1+z)^2*b*Z),
        Nat.zero_le (u*W*z*(row b+m))]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    have hle : a^2 ≤ b*z := by rw [← hA];unfold row;omega
    linarith only [Nat.mul_le_mul_right z h4,Nat.mul_le_mul_left (a^2) hle]

lemma norm_scaling {a b z m j W L : ℕ} (ha10 : 10 ≤ a) (hz : 0 < z) (hm : 3 ≤ m)
    (hL : 10^6 ≤ L) (hA : row a = b*z) (hj : 0 < j) (haj : a*j ≤ 2*W)
    (h : ∀ r : ℕ, 0 < r → r*(j*z) ≤ a → r^7 ≤ L*m^5*z) :
    b^7 ≤ 3^7*L*W^7*m^5*z := by
  have hwb : 5*(b*z) ≤ 6*a^2 := by rw [← hA];unfold row;nlinarith only [ha10]
  let r := a / (j*z)
  have hr : r*(j*z) ≤ a := Nat.div_mul_le_self _ _
  have hru : a < j*z*(r+1) := Nat.lt_mul_div_succ a (Nat.mul_pos hj hz)
  have hb1 : 5*b ≤ 12*W*(r+1) := by
    apply Nat.le_of_mul_le_mul_right _ hz
    linarith only [hwb,Nat.mul_le_mul_left a hru.le,Nat.mul_le_mul_right (z*(r+1)) haj]
  by_cases hr0 : r < 4
  · have h2 : b ≤ 10*W := by linarith only [hb1,Nat.zero_le W,Nat.mul_le_mul_left W (show r+1 ≤ 4 by omega)]
    have h3 : 10^7 ≤ 3^7*L*m^5*z :=
      le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hL) (Nat.pow_le_pow_left hm 5)) hz)
    linarith only [Nat.pow_le_pow_left h2 7,Nat.mul_le_mul_right (W^7) h3]
  have hrpos : 0 < r := by omega
  have hbr : b ≤ 3*r*W := by
    linarith only [hb1,Nat.mul_le_mul_left W (show 4 ≤ r by omega)]
  linarith only [Nat.pow_le_pow_left hbr 7,Nat.mul_le_mul_left (3^7*W^7) (h r hrpos hr)]

lemma scaling_bound {a b c m z q s W L : ℕ} (h10 : 10 ≤ a) (hab : a < b)
    (hz : row a = b*z) (hm : row b = c*m) (hw : W ≤ 2*q*s)
    (h1 : b^7 ≤ 3^7*L*W^7*m^5*z) :
    c^5*5*10^5 < 128*6*11^5*3^7*L*a^2*b^2*q^7*s^7 := by
  have h2 : 5*(b*z) ≤ 6*a^2 := by rw [← hz];unfold row;nlinarith only [h10]
  have hu : 10*(c*m) < 11*b^2 := by
    have hb : 11 ≤ b := by omega
    rw [← hm];unfold row;nlinarith only [hb]
  change c^5*5*10^5 < 128*6*11^5*3^7*L*a^2*b^2*q^7*s^7
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
  linarith only [Nat.pow_lt_pow_left hu (by decide : 5 ≠ 0),
    Nat.mul_le_mul_left (5*11^5*b^3) h1,
    Nat.mul_le_mul_left (11^5*3^7*L*b^2*W^7*m^5) h2,
    Nat.mul_le_mul_left (6*11^5*3^7*L*b^2*a^2*m^5) (Nat.pow_le_pow_left hw 7)]

lemma norm_growth {a b z m j W Z x f : ℕ}
    (ha10 : 10 ≤ a) (hb : 7 ≤ b) (hm : 3 ≤ m) (hm' : m ≤ b) (hz : 0 < z) (hza : z < a)
    (hZ : 2*a*b ≤ Z) (hA : row a = b*z) (hcop : a.Coprime z)
    (he : W*z*(row b+m)*Z = (W+j)*a^2*b*Z+W*z*(row b+m))
    (hx : 0 < x) (hxz : z ∣ x*(W+j)) (hj : 0 < j) (haj : a*j ≤ 2*W)
    (hn : ¬j ∣ W) (hf : 0 < f) (haf : a*f = 1+z+(1+m)*z^2) (hzf : z ∣ row f) :
    b^7 ≤ 3^7*10^9*W^7*x^6*m^5*z := by
  have ha : 0 < a := by omega
  have hL : 10^6 ≤ 10^9*x^6 := le_trans (by decide) (Nat.le_mul_of_pos_right (10^9) (pow_pos hx 6))
  rw [show 3^7*10^9*W^7*x^6*m^5*z = 3^7*(10^9*x^6)*W^7*m^5*z by ring]
  apply norm_scaling ha10 hz hm hL hA hj haj
  intro r hrpos hr
  obtain ⟨hw,hu,hl⟩ := norm_gap hb hm hm' hz hza hZ hA he
  rcases lt_or_ge (W+(1+z)*j) (a*j) with h|h
  · have h1 : r^2 ≤ 2*m := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < j*z^2 by positivity)
      linarith only [hl h,Nat.pow_le_pow_left hr 2,Nat.mul_le_mul_left (r^2*z^2)
        (show j ≤ j^2 by nlinarith only [hj])]
    have h2 : 16*m^4 ≤ 10^9*x^6*m^5*z := by
      have h3 : 16 ≤ 10^9*x^6*m*z :=
        le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 6)) hm) hz)
      linarith only [Nat.mul_le_mul_right (m^4) h3]
    linarith only [h2,Nat.pow_le_pow_left h1 4,Nat.pow_le_pow_right hrpos
      (show 7 ≤ 8 by decide)]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  have hnd : ¬ j ∣ d := by
    intro h
    exact hn ((Nat.dvd_add_left (dvd_mul_left j (1+z))).mp
      (hd.symm ▸ dvd_add (dvd_mul_left j a) h))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hnd (by rw [h];exact dvd_zero _))
  have hne : j*(f+1) ≠ d := fun h => hnd ⟨_,h.symm⟩
  have hxd : z ∣ x*(d+a*j) := by
    rw [show x*(d+a*j) = x*(W+j)+z*(x*j) by linarith only [congrArg (fun t => x*t) hd]]
    exact dvd_add hxz (dvd_mul_right _ _)
  have hd1 : r*d ≤ 5*z := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a*j*z by positivity)
    rw [hd] at hu
    linarith only [hu,Nat.mul_le_mul_left (a*d) hr,Nat.mul_le_mul_left (z^2) hw]
  have hf1 : r*j*f ≤ 2*m*z := by
    apply Nat.le_of_mul_le_mul_right _ hz
    have h1 : 1+z+(1+m)*z^2 ≤ 2*m*z^2 := by nlinarith only [hz,Nat.mul_le_mul_right (z^2) hm]
    linarith only [h1,haf,Nat.mul_le_mul_right f hr]
  have haf' : z ∣ a*f-1 := by
    refine ⟨1+(1+m)*z,?_⟩
    rw [haf,show 1+z+(1+m)*z^2 = z*(1+(1+m)*z)+1 by ring,Nat.add_sub_cancel]
  obtain ⟨v,hv,hzv,hz1,hz2⟩ := norm_congruences hcop (show z ∣ row a from ⟨b,hA.trans
    (mul_comm _ _)⟩) haf' (Nat.mul_pos ha hf) hxd
  exact norm_estimate hf hj hx hz hm hd0 hd1 hf1 hne hv hzv hzf hz1 hz2

lemma norm_charge (d : Data a b c q e s) {m z W j : ℕ}
    (h10 : 10 ≤ a) (hm3 : 3 ≤ m) (hm' : m ≤ b) (hz0 : 0 < z) (hza : z < a)
    (hZ : 2*a*b ≤ q^(e+1)) (hz : row a = b*z) (hm : row b = c*m)
    (he : W*z*(row b+m)*q^(e+1) = (W+j)*a^2*b*q^(e+1)+W*z*(row b+m))
    (hC : a ∣ (c+1)/2) (hj : 0 < j) (haj : a*j ≤ 2*W)
    (hn : ¬ j ∣ W) (hw : W ≤ 2*q*s) :
    c^5*5*10^5 < 128*6*11^5*3^7*10^9*a^2*b^2*q^7*s^7*(q^(row a).factorization q)^6 := by
  let x := q^(row a).factorization q
  have hcop := d.pa.coprime_iff_not_dvd.mpr (fun h => hza.not_ge (Nat.le_of_dvd hz0 h))
  have hbcop := d.pb.coprime_iff_not_dvd.mpr
    (fun h => (hza.trans d.ab).not_ge (Nat.le_of_dvd hz0 h))
  have hdiv : z ∣ (W+j)*q^(e+1) := by
    have h := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left z W) (row b+m))).mp
      (show z ∣ (W+j)*a^2*b*q^(e+1)+W*z*(row b+m) by
        rw [← he]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left z W) _) _)
    apply ((hcop.symm.pow_right 2).mul_right hbcop.symm).dvd_of_dvd_mul_right
    convert h using 1
    ring
  have hxz : z ∣ x*(W+j) := by
    let M := row a / x
    have ha0 := Nat.mul_pos d.pb.pos hz0
    rw [← hz] at ha0
    have hmq : M.Coprime q := coprime_div_pow_factorization d.pq ha0.ne'
    have hma : M*x = row a := Nat.div_mul_cancel (Nat.ordProj_dvd _ _)
    have hm1 : M ∣ b*(W+j) := by
      apply (hmq.pow_right (e+1)).dvd_of_dvd_mul_right
      apply dvd_trans (show M ∣ row a from ⟨x,hma.symm⟩)
      rw [hz,mul_assoc]
      exact Nat.mul_dvd_mul_left _ hdiv
    apply Nat.dvd_of_mul_dvd_mul_left d.pb.pos
    rw [← hz,← hma,show b*(x*(W+j)) = b*(W+j)*x by ring]
    exact Nat.mul_dvd_mul_right hm1 _
  have hdc : a ∣ row b+m := by
    have h2 : 2*((c+1)/2) = c+1 := by obtain ⟨k,h⟩ := d.oc;omega
    rw [hm,show c*m+m = 2*((c+1)/2)*m by rw [h2];ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hC _) _
  obtain ⟨f,hf,haf,hzf⟩ := cross_input d.pa hz hdc
  have h1 := norm_growth h10 d.b7 hm3 hm' hz0 hza hZ hz hcop he
    (show 0 < x from pow_pos d.pq.pos _) hxz hj haj hn hf haf hzf
  have hl := scaling_bound (L := 10^9*x^6) h10 d.ab hz hm hw (by
    linarith only [h1])
  change c^5*5*10^5 < 128*6*11^5*3^7*10^9*a^2*b^2*q^7*s^7*x^6
  linarith only [hl]

lemma norm_force {a b c q s x : ℕ} (hq : 7 ≤ q) (pq : q.Prime) (bad : ¬ Bound a b c q s)
    (h : c^5*5*10^5 < 128*6*11^5*3^7*10^9*a^2*b^2*q^7*s^7*(q^x)^6) :
    2 ≤ x ∧ (31 ≤ q → 3 ≤ x) := by
  have hlt : 5*10^5*q^21 < 6*11^5*3^7*10^9*(q^x)^6 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 128*a^2*b^2*q^7*s^7 by omega)
    unfold Bound at bad
    linarith only [h,le_of_not_gt bad]
  constructor
  · by_contra! h
    have ht := Nat.pow_le_pow_right pq.pos (show x ≤ 1 by omega)
    have h1 : 6*11^5*3^7*10^9 ≤ 5*10^5*q^15 :=
      le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 15))
    linarith only [hlt,Nat.mul_le_mul h1 (Nat.pow_le_pow_left ht 6)]
  intro hq1
  by_contra! h
  have ht := Nat.pow_le_pow_right pq.pos (show x ≤ 2 by omega)
  have h1 : 6*11^5*3^7*10^9 ≤ 5*10^5*q^9 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1 9))
  linarith only [hlt,Nat.mul_le_mul h1 (Nat.pow_le_pow_left ht 6)]

lemma gap_cost {a b z m j W Z : ℕ} (ha : 10 ≤ a) (hb : 7 ≤ b)
    (hm : 3 ≤ m) (hm' : m ≤ b) (hz : 0 < z) (hza : z < a)
    (oa : Odd a) (oz : Odd z) (oj : Odd j) (ow : Odd W)
    (hZ : 2*a*b ≤ Z) (hA : row a = b*z)
    (he : W*z*(row b+m)*Z = (W+j)*a^2*b*Z+W*z*(row b+m))
    (hn : ¬ j ∣ W) (haj : a*j ≤ 2*W) : 6*a^2 ≤ 5*W*z^2*m := by
  obtain ⟨_,hu,hl⟩ := norm_gap hb hm hm' hz hza hZ hA he
  have hlodd : Odd (W+(1+z)*j) := ow.add_even ((odd_one.add_odd oz).mul_right _)
  have hrodd : Odd (a*j) := oa.mul oj
  have hne : W+(1+z)*j ≠ a*j := by
    intro h
    exact hn ((Nat.dvd_add_left (dvd_mul_left j (1+z))).mp (by rw [h]; exact dvd_mul_left _ _))
  obtain ⟨i,hi⟩ := hlodd
  obtain ⟨i',hi'⟩ := hrodd
  rcases lt_or_gt_of_ne hne with h|h
  · have h1 : 5*j ≤ W := by linarith only [haj,Nat.mul_le_mul_right j ha]
    linarith only [hl h,Nat.mul_le_mul_right (z^2*m) h1,Nat.zero_le (W*z^2*m)]
  linarith only [hu, Nat.mul_le_mul_left (a^2) (show a*j+2 ≤ W+(1+z)*j by omega),
    Nat.mul_le_mul_left (W*z^2) hm]

lemma scaled_residue {a b z j W Z V m : ℕ} (ha : 10 ≤ a) (hb : 7 ≤ b)
    (hz : 0 < z) (hza : z < a) (hm : 3 ≤ m) (hV : 0 < V) (hW : 0 < W)
    (hj : 0 < j) (haj : a*j ≤ 2*W) (hA : row a = b*z) (hZ : Z = 1+a^2*b*V)
    (hWZ : W^2 ∣ Z) (hEdiv : ∃ E : ℕ, Z*E = W*(row b+m) ∧ m ∣ E)
    (he : W*z*(row b+m)*Z = (W+j)*a^2*b*Z+W*z*(row b+m)) :
    ∃ E k : ℕ, 0 < E ∧ 0 < k ∧ m ≤ E ∧ W+j = z*V*E ∧ W*(1+m) = b*k+E ∧
      W ∣ E^2+(1+m)*k^2-E*k ∧ W*(a+1+z)+k*z = a^2*j := by
  have h1 : z*V*(W*(row b+m)) = (W+j)*Z := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos (hz.trans hza) 2) (show 0 < b by omega))
    linarith only [he,congrArg (fun x => W*z*(row b+m)*x) hZ]
  obtain ⟨E,hZE,hmE⟩ := hEdiv
  have hsum : W+j = z*V*E := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Z by omega)
    linarith only [h1,congrArg (fun t => z*V*t) hZE]
  have hE0 : 0 < E := by
    by_contra! h
    rw [show E=0 by omega,mul_zero] at hsum
    omega
  have hmE := Nat.le_of_dvd hE0 hmE
  have hlt : E < W*(1+m) := by
    have hle := (Nat.le_mul_of_pos_left E (Nat.mul_pos hz hV)).trans_eq hsum.symm
    nlinarith only [hle,haj,Nat.mul_le_mul_right j ha,Nat.mul_le_mul_left W hm,hj]
  have hbE : b ∣ W*(1+m)-E := by
    have h3 : W*(b+1)*b+(W*(1+m)-E) = a^2*V*E*b := by
      rw [hZ] at hZE
      unfold row at hZE
      linarith only [hZE,Nat.sub_add_cancel hlt.le]
    apply (Nat.dvd_add_right (dvd_mul_left b (W*(b+1)))).mp
    rw [h3]
    exact dvd_mul_left _ _
  obtain ⟨k,hk⟩ := hbE
  have hk0 : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  have hkE : W*(1+m) = b*k+E := by omega
  have haux : W*(b+1)+k = a^2*V*E := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
    rw [hZ] at hZE
    unfold row at hZE
    linarith only [hZE,hkE]
  have hgap : W*(a+1+z)+k*z = a^2*j := by
    unfold row at hA
    linarith only [congrArg (fun x => x*z) haux,congrArg (fun x => W*x) hA,
      congrArg (fun x => a^2*x) hsum]
  refine ⟨E,k,hE0,hk0,hmE,hsum,hkE,?_,hgap⟩
  have hd1 : W ∣ row b+m := by
    apply Nat.dvd_of_mul_dvd_mul_left hW
    rw [← pow_two,← hZE]
    exact dvd_mul_of_dvd_left hWZ _
  have hd2 : W ∣ b*k+E := by rw [← hkE];exact dvd_mul_right _ _
  have he1 : E*k ≤ E^2+(1+m)*k^2 := by
    nlinarith [Nat.zero_le (m*k^2)]
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_right hd2 (b*k+k))).mp
  rw [show E^2+(1+m)*k^2-E*k+(b*k+k)*(b*k+E) =
      k^2*(row b+m)+E*(b*k+E) by
    unfold row
    linarith only [Nat.sub_add_cancel he1]]
  exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)

lemma single_round {a b z j W V m E k : ℕ}
    (ha : 10 ≤ a) (hz : 0 < z) (hza : z < a) (hm : 3 ≤ m)
    (hV : 0 < V) (hj : 0 < j) (hk : 0 < k) (hA : row a = b*z)
    (hjW : W+j = z*V*E) (hE : W*(1+m) = b*k+E)
    (hgap : W*(a+1+z)+k*z = a^2*j) (hja : 4*j ≤ a) :
    a^2 ≤ 12*k*V*z*(a+m*z) := by
  have he : W*(V*z*(1+m)) = (a^2+a+1)*k*V+W+j := by
    unfold row at hA
    linarith only [hjW,congrArg (fun x => x*(z*V)) hE,congrArg (fun x => x*(k*V)) hA]
  let P := j*(V*z*(1+m))
  let Q := k*V*(a+z+2)+j
  let R := k*V*((z+2)*a+z+1)+k*z*(V*z*(1+m))+j*(a+1+z)
  have hi : a^2*P+k*z = a^2*Q+R := by
    unfold P Q R
    linarith only [congrArg (fun x => x*(a+1+z)) he,
      congrArg (fun x => x*(V*z*(1+m))) hgap,hgap]
  have hr : k*z < R := by
    have hv : 1 ≤ V*z*(1+m) := Nat.succ_le_of_lt (by positivity)
    unfold R
    linarith only [Nat.le_mul_of_pos_right (k*z) hv, Nat.zero_le (k*V*((z+2)*a+z+1)),
      show 0 < j*(a+1+z) by positivity]
  have hstep : Q+1 ≤ P := by
    by_contra! h
    linarith only [hi,hr,Nat.mul_le_mul_left (a^2) (show P ≤ Q by omega)]
  have ha1 : (z+2)*a+z+1 ≤ 4*z*a := by nlinarith
  have ha2 : 2*j*(a+1+z) ≤ a^2 := by
    linarith only [Nat.mul_le_mul_right a hja,
      Nat.mul_le_mul_left (2*j) (show a+1+z ≤ 2*a by omega)]
  have hu : 2*R ≤ 12*k*V*z*(a+m*z)+a^2 := by
    unfold R
    linarith only [ha2,Nat.mul_le_mul_left (k*V) ha1,
      Nat.mul_le_mul_left (k*V*z^2) (show 1+m ≤ 2*m by omega),
      Nat.zero_le (k*V*z*a),Nat.zero_le (k*V*z^2*m)]
  linarith only [hi,hu,Nat.mul_le_mul_left (a^2) hstep,(Nat.mul_pos hk hz).le]

/-- An integer residual from reducing modulo W forces the parameter r
to be too small for the single edge b ∣ A to violate the cap. -/
lemma scaled_cost {a z r j m W V E k : ℕ}
    (ha : 0 < a) (hz : 0 < z) (hr : 0 < r) (hj : 0 < j) (hW : 0 < W)
    (hk : 0 < k) (hm : 3 ≤ m) (hmE : m ≤ E)
    (hWj : W+j = z*V*E) (hw : W ≤ a*j) (hjW : j ≤ W)
    (hd : W ∣ E^2+(1+m)*k^2-E*k) (hk1 : r*k ≤ 2*m)
    (hr1 : r*(j*z) ≤ a) (hrz : r ≤ 5*z) (hrm : 4*m ≤ r^2)
    (he : a^2 ≤ 12*k*V*z*(a+m*z)) : r^7 ≤ 10^6*m^5*z := by
  have hr2 : r ≤ 2*m := (Nat.le_mul_of_pos_right r hk).trans hk1
  have hk2 : k^2 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith only [Nat.pow_le_pow_left hk1 2,Nat.mul_le_mul_right m hrm]
  have hkE : k ≤ E := (show k ≤ m by nlinarith only [hk2,hk]).trans hmE
  have hwe : W ≤ 3*E^2 := by
    have hp : E*k < E^2+(1+m)*k^2 := by
      have h1 : 0 < (1+m)*k^2 := by positivity
      linarith only [Nat.mul_le_mul_left E hkE,h1]
    have h := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd).trans (Nat.sub_le _ _)
    linarith only [h,Nat.mul_le_mul (show 1+m ≤ 2*E by omega) (hk2.trans hmE)]
  have hV : z^2*V^2 ≤ 12*a*j := by
    apply Nat.le_of_mul_le_mul_right _ hW
    linarith only [Nat.mul_le_mul_left (z^2*V^2) hwe,Nat.pow_le_pow_left
      (show z*V*E ≤ 2*W by omega) 2,Nat.mul_le_mul_right W hw]
  have hm1 : r*(a+m*z) ≤ 3*m*a := by
    have hr3 : r*z ≤ a := by
      linarith only [hr1,Nat.mul_le_mul_left (r*z) (show 1 ≤ j from hj)]
    linarith only [Nat.mul_le_mul_left a hr2,Nat.mul_le_mul_left m hr3]
  have h1 : r^2*a^2 ≤ 72*m^2*a*V*z := by
    linarith only [Nat.mul_le_mul_left (r^2) he,Nat.mul_le_mul_left (12*V*z) (Nat.mul_le_mul hk1 hm1)]
  have h2 : r^4*a ≤ 62208*m^4*j := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a^3 by positivity)
    linarith only [Nat.pow_le_pow_left h1 2,Nat.mul_le_mul_left (72^2*m^4*a^2) hV]
  have h3 : r^5*z ≤ 62208*m^4 := by
    apply Nat.le_of_mul_le_mul_right _ hj
    linarith only [h2,Nat.mul_le_mul_left (r^4) hr1]
  apply Nat.le_of_mul_le_mul_right _ hz
  linarith only [Nat.mul_le_mul h3 (Nat.mul_le_mul hrz hr2),
    Nat.mul_le_mul_left (m^5*z) (show 1 ≤ z from hz),Nat.zero_le (m^5*z)]

lemma scaled_inputs {a b z j m W Z r : ℕ}
    (ha : 10 ≤ a) (hb : 7 ≤ b) (hz : 0 < z) (hza : z < a) (hm : 3 ≤ m) (hm' : m ≤ b)
    (hZ : 2*a*b ≤ Z) (hA : row a = b*z)
    (he : W*z*(row b+m)*Z = (W+j)*a^2*b*Z+W*z*(row b+m))
    (hj : 0 < j) (haj : a*j ≤ 2*W) (hn : ¬ j ∣ W)
    (hr : r*(j*z) ≤ a) (hbad : 10^6*m^5*z < r^7) :
    4 ≤ r ∧ 4*j ≤ a ∧ 4*m ≤ r^2 ∧ r ≤ 5*z ∧ j ≤ W ∧ W ≤ a*j := by
  have h4 : 4*m ≤ r^2 := by
    by_contra! h
    have hr1 : 1 ≤ r := by by_contra! h1; rw [show r=0 by omega] at hbad; simp at hbad
    linarith only [hbad,Nat.pow_le_pow_left h.le 4,
      Nat.pow_le_pow_right hr1 (show 7 ≤ 8 by decide),
      Nat.mul_le_mul_left (m^4) (Nat.mul_le_mul hm hz),Nat.zero_le (m^4)]
  have hr4 : 4 ≤ r := by nlinarith only [hm,h4]
  have hja : 4*j ≤ a := by
    linarith only [hr,Nat.mul_le_mul_right j (Nat.mul_le_mul hr4 hz)]
  obtain ⟨hw,hu,hl⟩ := norm_gap hb hm hm' hz hza hZ hA he
  have hjW : j ≤ W := by linarith only [haj,Nat.mul_le_mul_right j ha,Nat.zero_le j]
  refine ⟨hr4,hja,h4,?_,hjW,hw⟩
  rcases lt_or_ge (W+(1+z)*j) (a*j) with h|h
  · have h1 : r^2 ≤ 2*m := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < j*z^2 by positivity)
      linarith only [hl h,Nat.pow_le_pow_left hr 2,Nat.mul_le_mul_left (r^2*z^2)
        (show j ≤ j^2 by nlinarith only [hj])]
    omega
  have hne : W+(1+z)*j ≠ a*j := by
    intro heq
    exact hn ((Nat.dvd_add_left (dvd_mul_left j (1+z))).mp (by rw [heq];exact dvd_mul_left _ _))
  have h1 : a*j+1 ≤ W+(1+z)*j := lt_of_le_of_ne h hne.symm
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a*j*z by positivity)
  linarith only [hu,Nat.mul_le_mul_left (a^2) h1,
    Nat.mul_le_mul_left a hr,Nat.mul_le_mul_left (z^2) hw]

lemma scaled_growth {a b z m j W Z V : ℕ}
    (h10 : 10 ≤ a) (hb7 : 7 ≤ b) (hm3 : 3 ≤ m) (hm' : m ≤ b)
    (hz0 : 0 < z) (hza : z < a) (hZ : 2*a*b ≤ Z) (hz : row a = b*z)
    (he : W*z*(row b+m)*Z = (W+j)*a^2*b*Z+W*z*(row b+m))
    (hZV : Z = 1+a^2*b*V) (hV : 0 < V) (hw0 : 0 < W)
    (hj : 0 < j) (haj : a*j ≤ 2*W) (hn : ¬ j ∣ W)
    (hpow : W^2 ≤ Z → W^2 ∣ Z) (hE : ∃ E : ℕ, Z*E = W*(row b+m) ∧ m ∣ E) :
    b^7 ≤ 3^7*10^6*W^7*m^5*z := by
  apply norm_scaling h10 hz0 hm3 le_rfl hz hj haj
  intro r hr0 hr
  by_contra! hbad
  obtain ⟨hr4,hja,h4,hrz,hjW,hwj⟩ := scaled_inputs h10 hb7 hz0 hza hm3 hm'
    hZ hz he hj haj hn hr hbad
  have hWZ : W^2 ∣ Z := by
    have hjz : j*z ≤ a := (Nat.le_mul_of_pos_left _ hr0).trans hr
    have hb : j^2 ≤ b := by
      apply Nat.le_of_mul_le_mul_right _ hz0
      have h1 : a^2 ≤ b*z := by rw [← hz];unfold row;omega
      linarith only [h1,Nat.pow_le_pow_left hjz 2,Nat.mul_le_mul_left (j^2)
        (show z ≤ z^2 by nlinarith only [hz0])]
    have hle : W^2 ≤ Z := by
      linarith only [hZV,Nat.pow_le_pow_left hwj 2,Nat.mul_le_mul_left (a^2) hb,
        Nat.le_mul_of_pos_right (a^2*b) hV]
    exact hpow hle
  obtain ⟨E,k,_,hk,hmE,hWj,hE,hd,hgap⟩ := scaled_residue h10 hb7 hz0 hza hm3 hV
    hw0 hj haj hz hZV hWZ hE he
  have hround := single_round h10 hz0 hza hm3 hV hj hk hz hWj hE hgap hja
  have hk1 : r*k ≤ 2*m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a*j*z by positivity)
    have h1 : a^2 ≤ b*z := by rw [← hz];unfold row;omega
    linarith only [Nat.mul_le_mul_right (a*k) hr,Nat.mul_le_mul_right k h1,
      Nat.mul_le_mul_right z (show b*k ≤ W*(1+m) by omega),
      Nat.mul_le_mul_right z (Nat.mul_le_mul hwj (show 1+m ≤ 2*m by omega))]
  exact hbad.not_ge (scaled_cost (show 0 < a by omega) hz0 hr0 hj hw0 hk hm3 hmE hWj hwj hjW
    hd hk1 hr hrz h4 hround)

lemma scaled_force {a b c q s x : ℕ} (hq : 7 ≤ q) (pq : q.Prime) (bad : ¬ Bound a b c q s)
    (h : c^5*5*10^5 < 128*6*11^5*3^7*10^6*a^2*b^2*q^7*s^7*(q^x)^7) :
    2 ≤ x ∧ (31 ≤ q → 3 ≤ x) := by
  have hlt : 5*10^5*q^21 < 6*11^5*3^7*10^6*(q^x)^7 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 128*a^2*b^2*q^7*s^7 by omega)
    unfold Bound at bad
    linarith only [h,le_of_not_gt bad]
  constructor
  · by_contra! h
    have ht := Nat.pow_le_pow_right pq.pos (show x ≤ 1 by omega)
    have h1 : 6*11^5*3^7*10^6 ≤ 5*10^5*q^14 :=
      le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 14))
    linarith only [hlt,Nat.mul_le_mul h1 (Nat.pow_le_pow_left ht 7)]
  intro hq1
  by_contra! h
  have ht := Nat.pow_le_pow_right pq.pos (show x ≤ 2 by omega)
  have h1 : 6*11^5*3^7*10^6 ≤ 5*10^5*q^7 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1 7))
  linarith only [hlt,Nat.mul_le_mul h1 (Nat.pow_le_pow_left ht 7)]

lemma Data.scaled_charge (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    {m z j : ℕ} (h10 : 10 ≤ a) (hm3 : 3 ≤ m) (hm' : m ≤ b)
    (hz0 : 0 < z) (hza : z < a) (hZ : 2*a*b ≤ q^(e+1)) (hz : row a = b*z)
    (hm : row b = c*m)
    (he : weight q s*z*(row b+m)*q^(e+1) =
      (weight q s+j)*a^2*b*q^(e+1)+weight q s*z*(row b+m))
    (hS : b ∣ sig (q^e)) (haS : a^2 ∣ sig (q^e))
    (hj : 0 < j) (haj : a*j ≤ 2*weight q s) (hn : ¬ j ∣ weight q s)
    (hw : weight q s ≤ 2*q*s) :
    q^2 ∣ row a*row b ∧ (31 ≤ q → q^3 ∣ row a*row b) := by
  let W := weight q s
  have hw0 : 0 < W := d.weight_pos
  have hq := d.large_q bad
  have hs := (((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).pow_left 2).mul_dvd_of_dvd_of_dvd haS hS
  obtain ⟨v,hv⟩ := hs
  let V := v*(q-1)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h
    have := sig_pos (pow_pos d.pq.pos e)
    rw [h,mul_zero] at hv
    omega)
  have hV : 0 < V := Nat.mul_pos hv0 (by omega)
  have hZV : q^(e+1) = 1+a^2*b*V := by
    rw [← d.geom,hv]
    unfold V
    ring
  let Z := q^(e+1)
  let D := q^(z*m).factorization q
  have hD : 0 < D := pow_pos d.pq.pos _
  have hdz : Z ∣ z*m*(W*(c+1)) := by
    have h : Z ∣ W*z*(row b+m) := by
      apply (Nat.dvd_add_right (dvd_mul_left Z ((W+j)*a^2*b))).mp
      rw [← he]
      exact dvd_mul_left _ _
    rw [hm] at h
    convert h using 1
    ring
  have hdz' : Z ∣ D*(W*(c+1)) := by
    let M := z*m / D
    have hM : M.Coprime q :=
      coprime_div_pow_factorization d.pq (Nat.mul_pos hz0 (by omega : 0 < m)).ne'
    apply (hM.symm.pow_left (e+1)).dvd_of_dvd_mul_left
    rw [← mul_assoc,show M*D=z*m from Nat.div_mul_cancel (Nat.ordProj_dvd _ _)]
    exact hdz
  have hE : ∃ E : ℕ, Z*E = (D*W)*(row b+m) ∧ m ∣ E := by
    obtain ⟨t,ht⟩ := hdz'
    refine ⟨t*m,?_,dvd_mul_left _ _⟩
    rw [← mul_assoc,← ht,hm]
    ring
  have hpow : (D*W)^2 ≤ Z → (D*W)^2 ∣ Z := by
    unfold D W weight tailQ Z
    rw [← pow_succ',← pow_add,← pow_mul]
    exact fun h => pow_dvd_pow q ((Nat.pow_le_pow_iff_right d.pq.one_lt).mp h)
  have hgr : b^7 ≤ 3^7*10^6*(D*W)^7*m^5*z := by
    apply scaled_growth h10 d.b7 hm3 hm' hz0 hza hZ hz (j := D*j) _ hZV hV
      (Nat.mul_pos hD hw0) (Nat.mul_pos hD hj) _ _ hpow hE
    · unfold W
      linarith only [congrArg (fun t => D*t) he]
    · unfold W
      linarith only [Nat.mul_le_mul_left D haj]
    · exact fun h => hn (Nat.dvd_of_mul_dvd_mul_left hD h)
  have hbound := scaling_bound (L := 10^6*D^7) h10 d.ab hz hm hw (by
    change b^7 ≤ 3^7*(10^6*D^7)*W^7*m^5*z
    linarith only [hgr])
  have hlim := scaled_force (x := (z*m).factorization q) hq d.pq bad (by
    unfold D at hbound
    linarith only [hbound])
  have hd : z*m ∣ row a*row b := by
    rw [hz,hm]
    exact Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)
  have h0 : z*m ≠ 0 := (Nat.mul_pos hz0 (by omega : 0 < m)).ne'
  exact ⟨((d.pq.pow_dvd_iff_le_factorization h0).mpr hlim.1).trans hd,
    fun hq => ((d.pq.pow_dvd_iff_le_factorization h0).mpr (hlim.2 hq)).trans hd⟩

lemma Data.full_chain (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hA : b ∣ row a) (hB : c ∣ row b) (hS : b ∣ sig (q^e)) :
    q^18*s^7 < (tailQ q s)^10 ∧
      (a ∣ (c+1)/2 → q^2 ∣ row a ∧ (31 ≤ q → q^3 ∣ row a)) ∧
      (q^2 ∣ row a*row b ∧ (31 ≤ q → q^3 ∣ row a*row b)) := by
  have hq := d.large_q bad
  have h10 : 10 ≤ a := by
    by_contra hh
    exact bad (d.from_A_to_B hA hB hS (fun h => (hh h).elim))
  have h5 : 5*a ≤ b := by
    by_contra hh
    exact bad (d.from_A_to_B hA hB hS (fun _ h => (hh h).elim))
  obtain ⟨hat,_,_,has,haSC⟩ := d.chain bad hA hB hS
  have hbt : ¬ b ∣ sig s := fun ht => bad (d.from_Tb hB hS ht)
  have hct : ¬ c ∣ sig s := fun ht => bad (d.from_s ht)
  have hZ : 2*a*b ≤ q^(e+1) := by
    have h1 := Nat.le_of_dvd (sig_pos (pow_pos d.pq.pos e))
      (((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).mul_dvd_of_dvd_of_dvd has hS)
    linarith only [Nat.mul_le_mul h1 (show 2 ≤ q-1 by omega),d.geom]
  have hab := d.ab
  have hbc := d.bc
  have hb := d.b7
  have hx : a < q^(e+1) := by nlinarith
  let W := weight q s
  have hw : 0 < W := d.weight_pos
  obtain ⟨j,hj,ho,hn,hj0,haj,he⟩ := d.gap_strong_floor hat hbt hct hx h10 h5
  have ha : a ≤ 2*W := (Nat.le_mul_of_pos_right a hj).trans haj
  change W * (row a * row b * (c+1)) * q^(e+1) =
    (W+j)*(a^2*b^2*c)*q^(e+1)+W*(row a*row b*(c+1)) at he
  have h3 : 3 ∣ b - 1 := by
    have hrow : sig (a^2) = row a := by
      rw [sig_pp d.pa]
      simp [Finset.sum_range_succ, row]
      ring
    rw [← hrow] at hA
    exact (prime_index d.pa d.pb (by decide) hA).resolve_left (by omega)
  have h3B : 3 ∣ row b := by
    obtain ⟨k,hk⟩ := h3
    have h' : b = 3*k+1 := by omega
    exact ⟨3*k^2+3*k+1, by unfold row; rw [h']; ring⟩
  obtain ⟨m,hm⟩ := hB
  have h3m : 3 ≤ m := by
    rw [hm] at h3B
    have hc := d.bc
    have hn : ¬ 3 ∣ c := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pc).mp h
      omega
    have hdiv := ((show Nat.Prime 3 by decide).dvd_mul.mp h3B).resolve_left hn
    exact Nat.le_of_dvd ((row_odd d.ob).of_dvd_nat (show m ∣ row b from
      ⟨_,hm.trans (mul_comm _ _)⟩)).pos hdiv
  obtain ⟨z,hz⟩ := hA
  have hoz : Odd z := (row_odd d.oa).of_dvd_nat ⟨_,hz.trans (mul_comm _ _)⟩
  have hza : z < a := by
    unfold row at hz
    by_contra! h
    nlinarith [Nat.mul_le_mul h5 h]
  have hm' : m ≤ b := by
    unfold row at hm
    by_contra! h'
    nlinarith [Nat.mul_le_mul (show b+1 ≤ c by omega) (show b+1 ≤ m by omega)]
  have he' : W*z*(row b+m)*q^(e+1) = (W+j)*a^2*b*q^(e+1)+W*z*(row b+m) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos d.pb.pos d.pc.pos)
    rw [hz,hm] at he
    rw [hm]
    linarith only [he]
  have hnd : ¬j ∣ W := by
    intro h
    have hcop := (d.pq.coprime_iff_not_dvd.mpr hn).symm
    have h1 : j = 1 := Nat.dvd_one.mp
      (((hcop.mul_right (hcop.pow_right ((sig s).factorization q))).dvd_of_dvd_mul_left)
        (show j ∣ W*1 by simpa))
    omega
  constructor
  case right =>
    have hw1 : W ≤ 2*q*s := by
      have hl : tailQ q s ≤ 2*s :=
        (Nat.le_of_dvd (sig_pos d.ps) (Nat.ordProj_dvd _ _)).trans d.size_sig.le
      unfold W weight
      linarith only [Nat.mul_le_mul_left q hl]
    have hreturn : a ∣ (c+1)/2 → q^2 ∣ row a ∧ (31 ≤ q → q^3 ∣ row a) := by
      intro hC
      have h := norm_charge d h10 h3m hm' hoz.pos hza hZ hz hm he' hC hj haj hnd hw1
      have hA0 : 0 < row a := by unfold row;omega
      obtain ⟨h2,h3⟩ := norm_force hq d.pq bad h
      exact ⟨(d.pq.pow_dvd_iff_le_factorization hA0.ne').mpr h2,
        fun hq1 => (d.pq.pow_dvd_iff_le_factorization hA0.ne').mpr (h3 hq1)⟩
    refine ⟨hreturn,?_⟩
    by_cases hC : a ∣ (c+1)/2
    · exact ⟨dvd_mul_of_dvd_left (hreturn hC).1 _,
        fun hq1 => dvd_mul_of_dvd_left ((hreturn hC).2 hq1) _⟩
    have hAS := ((d.pa.coprime_iff_not_dvd.mpr hC).pow_left 2).dvd_of_dvd_mul_right haSC
    exact d.scaled_charge bad h10 h3m hm' hoz.pos hza hZ hz hm he' hS hAS hj haj hnd hw1
  have hc := gap_cost h10 hb h3m hm' hoz.pos hza d.oa hoz ho (d.oq.mul d.oq.pow)
    hZ hz he' hnd haj
  change 6*a^2 ≤ 5*W*z^2*m at hc
  clear he he'
  have h1 : 5*b^2 ≤ 6*W*m*a^2 := by
    have h2 : 5*(b*z) ≤ 6*a^2 := by rw [← hz];unfold row;nlinarith only [h10]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < z^2 by have := hoz.pos; positivity)
    linarith only [Nat.pow_le_pow_left h2 2, Nat.mul_le_mul_left (6*a^2) hc]
  have hu : 10*(c*m) ≤ 11*b^2 := by
    have hb5 : 50 ≤ b := by omega
    rw [← hm];unfold row;nlinarith only [hb5]
  have hcap : c^5 < 128*a^2*b^2*W^10 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 10^5*5^4*m^5 by omega)
    have ht : 11^5*6^4*2^6 < 128*10^5*5^4*m := by omega
    linarith only [Nat.pow_le_pow_left hu 5,
      Nat.mul_le_mul_left (11^5*b^2) (Nat.pow_le_pow_left h1 4),
      Nat.mul_le_mul_left (11^5*6^4*W^4*m^4*a^2*b^2) (Nat.pow_le_pow_left ha 6),
      Nat.mul_lt_mul_of_pos_left ht (show 0 < a^2*b^2*W^10*m^4 by positivity)]
  by_contra! hm'
  apply bad
  unfold Bound
  unfold W weight at hcap
  linarith only [hcap,Nat.mul_le_mul_left (128*a^2*b^2*q^10) hm']

theorem Data.top_power (d : Data a b c q e s) (bad : ¬ Bound a b c q s) :
    q^2 ∣ row a*row b ∧ (31 ≤ q → q^3 ∣ row a*row b) := by
  have hsuff : q^3 ∣ row a*row b → q^2 ∣ row a*row b ∧ (31 ≤ q → q^3 ∣ row a*row b) :=
    fun h => ⟨(pow_dvd_pow q (by decide : 2 ≤ 3)).trans h, fun _ => h⟩
  rcases d.necessary bad with ⟨_,_,h6,_⟩|⟨hB,hS,_,_,_,_,hA,_⟩
  · have hh : 0 < row a*row b := by unfold row; positivity
    exact hsuff ((d.pq.pow_dvd_iff_le_factorization hh.ne').mpr (by omega))
  by_cases hb : b^2 ∣ sig (q^e)
  · exact hsuff (dvd_mul_of_dvd_left ((d.obstruction bad).2.2.2.2.2.2 hB hb) _)
  exact (d.full_chain bad (hA hb).1 hB hS).2.2

/-- For every counterexample the unique large-exponent prime has
order-three roots. This also treats the chain b ∣ A, c ∣ B. -/
theorem Data.q_mod_three (d : Data a b c q e s) (bad : ¬Bound a b c q s) :
    3 ∣ q-1 := by
  have hq := d.large_q bad
  have hi : ∀ p : ℕ, p.Prime → q ∣ row p → 3 ∣ q-1 := by
    intro p pp h
    have he : sig (p^2) = row p := by
      rw [sig_pp pp]
      simp [Finset.sum_range_succ,row]
      ring
    rw [← he] at h
    exact (prime_index pp d.pq (by decide) h).resolve_left (by omega)
  have hpair := d.pq.dvd_mul.mp ((dvd_pow_self q (by decide : 2 ≠ 0)).trans (d.top_power bad).1)
  exact hpair.elim (hi a d.pa) (hi b d.pb)

lemma gap_square_aux {a b m W j Z : ℕ} (ha : 10 ≤ a) (hab : 5*a ≤ b)
    (hm : 0 < m) (hmb : m < b) (hZ : b^2 < Z)
    (he : W*row a*(row b+m)*Z = (W+j)*a^2*b^2*Z+W*row a*(row b+m)) :
    ∃ R : ℕ, a^2*j = W*(a+1)+R ∧ R*b ≤ 2*W*row a := by
  have hb : 50 ≤ b := by omega
  have hz : 0 < Z := by omega
  have h1 : (row b+m) ≤ (b+1+m)*Z := by
    unfold row
    nlinarith [Nat.mul_le_mul (show 2 ≤ b+1+m by omega) hZ.le]
  have h2 : W*(a+1) ≤ a^2*j := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2*Z by positivity)
    have h3 := Nat.mul_le_mul_left (W*row a) h1
    unfold row at h3 he
    linarith only [he,h3]
  obtain ⟨R,hR⟩ := Nat.exists_eq_add_of_le h2
  refine ⟨R,hR,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b*Z by positivity)
  have h4 : W*row a*(b+1+m) ≤ W*row a*(2*b) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : 0 ≤ W*row a*(row b+m) := by omega
  unfold row at he h4 h5 ⊢
  linarith only [he,Nat.mul_le_mul_right Z h4,h5,congrArg (fun t => t*(b^2*Z)) hR]

lemma gap_square_norm {a b j W R G : ℕ} (ha : 10 ≤ a) (hj : 0 < j)
    (haj : a*j ≤ 2*W) (hR : a^2*j = W*(a+1)+R) (hr : R*b ≤ 2*W*row a)
    (h1 : G ∣ W) (h2 : G ∣ row a) :
    (b ≤ 4*a^2 → G*b^2 ≤ 169*W^2*a^2) ∧
    (a^2 ≤ b → G*a^2 ≤ 28*W^2) := by
  have ht0 : W ≤ a*j := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
    linarith only [hR,Nat.zero_le W,Nat.zero_le R]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ht0
  have ht' : a*t = W+R := by linarith only [hR,congrArg (fun u => a*u) ht]
  have hn : G ≤ t^2+t*j+j^2 := by
    have hd := dvd_mul_of_dvd_right h2 (j^2)
    rw [show j^2*row a = W*(W+2*t+j)+(t^2+t*j+j^2) by
      unfold row;linarith only [congrArg (fun u => u^2) ht,congrArg (fun u => u*j) ht]] at hd
    exact Nat.le_of_dvd (by positivity) ((Nat.dvd_add_right (dvd_mul_of_dvd_left h1 _)).mp hd)
  have h3 : R*b ≤ 3*W*a^2 := by
    have h4 : 2*row a ≤ 3*a^2 := by unfold row; nlinarith
    linarith only [hr,Nat.mul_le_mul_left W h4]
  constructor
  · intro h
    have htb : t*b ≤ 7*W*a := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
      linarith only [congrArg (fun u => u*b) ht',Nat.mul_le_mul_left W h,h3]
    have hjb : j*b ≤ 8*W*a := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
      linarith only [Nat.mul_le_mul haj h]
    linarith only [Nat.mul_le_mul_right (b^2) hn,Nat.pow_le_pow_left htb 2,
      Nat.mul_le_mul htb hjb,Nat.pow_le_pow_left hjb 2]
  · intro h
    have ht4 : a*t ≤ 4*W := by
      have hr' : R ≤ 3*W := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
        exact (Nat.mul_le_mul_left R h).trans h3
      omega
    linarith only [Nat.mul_le_mul_left (a^2) hn,Nat.pow_le_pow_left ht4 2,
      Nat.mul_le_mul ht4 haj,Nat.pow_le_pow_left haj 2]

lemma gap_square_div {a b j W R x : ℕ} (ha : 10 ≤ a)
    (hw : 0 < W) (hx : 0 < x)
    (hR : a^2*j = W*(a+1)+R) (hr : R*b ≤ 2*W*row a) (hd : x ∣ row a) :
    (W ∣ x → b ≤ 4*a^2) ∧ (x ∣ W → a*x ≤ 12*W ∨ b*x ≤ 4*W*a^2) := by
  have up : 5*row a ≤ 6*a^2 := by unfold row; nlinarith
  have hs : 4*(2*a+1) ≤ a^2 := by nlinarith
  have aux : ∀ g, 0 < g → g ∣ W → g ∣ row a →
      (2*a+1)*W*4 ≤ a^2*g → b*g ≤ 4*W*a^2 := by
    intro g hg hd1 hd2 hc
    obtain ⟨i,hi⟩ := hd1
    obtain ⟨r,hra⟩ := hd2
    have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hi;omega)
    have he : a^2 ∣ i*(2*a+1)+r*R := by
      have h0 : a^2 ∣ i*row a*(a+1)+r*R := by
        rw [show i*row a*(a+1)+r*R = r*(a^2*j) by rw [hra,hR,hi];ring]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      rw [show i*row a*(a+1)+r*R = a^2*(i*(a+2))+(i*(2*a+1)+r*R) by
        unfold row;ring] at h0
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h0
    have hl := Nat.le_of_dvd (by positivity) he
    have h1 : a^2*g*b ≤ (2*a+1)*W*b+row a*(R*b) := by
      rw [hi,hra]
      linarith only [Nat.mul_le_mul_right (g*b) hl]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    linarith only [h1,Nat.mul_le_mul_right b hc,Nat.mul_le_mul_left (row a) hr,
      Nat.mul_le_mul_left W (Nat.pow_le_pow_left up 2),Nat.zero_le (W*a^4)]
  constructor
  · intro h
    have h1 := aux W hw (dvd_refl _) (h.trans hd)
      (by linarith only [Nat.mul_le_mul_right W hs])
    apply Nat.le_of_mul_le_mul_right _ hw
    linarith only [h1]
  · intro h
    by_cases h1 : a*x ≤ 12*W
    · exact Or.inl h1
    right
    apply aux x hx h hd
    linarith only [Nat.mul_le_mul_left a (le_of_not_ge h1),
      Nat.mul_le_mul_right W (show 4 ≤ 4*a by omega)]

lemma gap_square_budget {a b W j R x m : ℕ} (ha : 10 ≤ a)
    (hw : 0 < W) (hj : 0 < j) (hm : 0 < m) (hx : 0 < x)
    (haj : a*j ≤ 2*W) (hR : a^2*j = W*(a+1)+R) (hr : R*b ≤ 2*W*row a)
    (hd : x ∣ row a) (hchain : W ∣ x ∨ x ∣ W) (hl : b^4 ≤ 252*(W*x)^3*m^2) :
    b^8 ≤ 4*7^12*a^2*W^10*m^4 := by
  have haw : a ≤ 2*W := (Nat.le_mul_of_pos_right a hj).trans haj
  have hdv := gap_square_div ha hw hx hR hr hd
  rcases hchain with h|h
  · have h1 := (gap_square_norm ha hj haj hR hr (dvd_refl W) (h.trans hd)).1 (hdv.1 h)
    have h2 : b^2 ≤ 169*W*a^2 := by
      apply Nat.le_of_mul_le_mul_left _ hw
      linarith only [h1]
    have h3 : 169^4*2^6 ≤ 4*7^12*m^4 :=
      le_trans (by decide) (Nat.mul_le_mul_left (4*7^12) (one_le_pow₀ hm))
    linarith only [Nat.pow_le_pow_left h2 4,
      Nat.mul_le_mul_left (169^4*W^4*a^2) (Nat.pow_le_pow_left haw 6),
      Nat.mul_le_mul_left (a^2*W^10) h3]
  have hn := gap_square_norm ha hj haj hR hr h hd
  have hxw := Nat.le_of_dvd hw h
  rcases hdv.2 h with hax|hbx
  · have hx2 := (Nat.le_of_dvd (show 0 < row a by unfold row;omega) hd).trans
      (row_bound (by omega)).le
    have hx3 : x^3 ≤ 288*W^2 := by
      linarith only [Nat.mul_le_mul_left (x^2) hx2,Nat.pow_le_pow_left hax 2]
    have h1 : b^4 ≤ 252*288*W^5*m^2 := by
      linarith only [hl,Nat.mul_le_mul_left (252*W^3*m^2) hx3]
    have h2 : (252*288)^2 ≤ 4*7^12*a^2 :=
      le_trans (by decide) (Nat.mul_le_mul_left (4*7^12) (one_le_pow₀ (show 1 ≤ a by omega)))
    linarith only [Nat.pow_le_pow_left h1 2,Nat.mul_le_mul_right (W^10*m^4) h2]
  rcases le_total b (a^2) with hba|hab
  · have h1 := hn.1 (by omega)
    have h2 : 252*169^2*2^2*m^2 ≤ 4*7^12*m^4 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hm (by decide))
    linarith only [Nat.mul_le_mul_right (b^4) hl,
      Nat.mul_le_mul_left (252*W^3*x*m^2) (Nat.pow_le_pow_left h1 2),
      Nat.mul_le_mul_left (252*169^2*W^7*a^4*m^2) hxw,
      Nat.mul_le_mul_left (252*169^2*W^8*a^2*m^2) (Nat.pow_le_pow_left haw 2),
      Nat.mul_le_mul_left (a^2*W^10) h2]
  have h1 := hn.2 hab
  have h2 : 252^3*4^4*28^2*m^6 ≤ (4*7^12)^2*m^8 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hm (by decide))
  have h3 : b^16 ≤ 252^3*4^4*W^13*a^8*x^5*m^6 := by
    linarith only [Nat.mul_le_mul_right (b^4) (Nat.pow_le_pow_left hl 3),
      Nat.mul_le_mul_left (252^3*W^9*x^5*m^6) (Nat.pow_le_pow_left hbx 4)]
  by_contra! hb
  linarith only [h3, Nat.mul_le_mul_left (252^3*4^4*W^13*a^4*x^3*m^6)
    (Nat.pow_le_pow_left h1 2), Nat.mul_le_mul_left (252^3*4^4*28^2*W^17*a^4*m^6)
    (Nat.pow_le_pow_left hxw 3), Nat.mul_le_mul_left (a^4*W^20) h2,
    Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)]

lemma Data.bsq_size (d : Data a b c q e s) (bad : ¬Bound a b c q s)
    (hB : c ∣ row b) : 10 ≤ a ∧ 5*a ≤ b := by
  have hq := d.large_q bad
  have hqa := odd_lt_add_two d.oq d.oa d.qa
  have hne : a ≠ 9 := by
    intro h
    exact (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
  refine ⟨by omega,?_⟩
  by_contra! h
  have hb := d.b7
  have hu := (Nat.le_of_dvd (show 0 < row b by unfold row; omega) hB).trans_lt
    (row_bound (by omega))
  have hc : 32*5^8*20^6 ≤ 2^7*q^22*s :=
    le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 22)) d.ps)
  apply bad
  calc
    c^5 < (2*b^2)^5 := Nat.pow_lt_pow_left hu (by decide)
    _ = 32*b^2*b^8 := by ring
    _ ≤ 32*b^2*(5*a)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _)
    _ = 32*b^2*5^8*a^2*a^6 := by ring
    _ ≤ 32*b^2*5^8*a^2*(20*q*s)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d.size_a_all.le _)
    _ = (32*5^8*20^6)*(b^2*a^2*q^6*s^6) := by ring
    _ ≤ (2^7*q^22*s)*(b^2*a^2*q^6*s^6) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

lemma Data.bsq_gap_input (d : Data a b c q e s) (bad : ¬Bound a b c q s)
    {m : ℕ} (hm : row b = c*m) (hb2 : b^2 ∣ sig (q^e)) (hat : ¬a ∣ sig s) :
    let W := weight q s
    let x := q^(row a).factorization q
    10 ≤ a ∧ 0 < m ∧ m < b ∧ (W ∣ x ∨ x ∣ W) ∧
      ∃ j R : ℕ, 0 < j ∧ a*j ≤ 2*W ∧ a^2*j = W*(a+1)+R ∧ R*b ≤ 2*W*row a := by
  have hB : c ∣ row b := ⟨m,hm⟩
  obtain ⟨h10,h5⟩ := d.bsq_size bad hB
  have hb := d.b7
  have hbc := odd_lt_add_two d.ob d.oc d.bc
  have hS := (dvd_pow_self b (by decide : 2 ≠ 0)).trans hb2
  have hz := (Nat.le_of_dvd (sig_pos (pow_pos d.pq.pos e)) hb2).trans_lt d.size_S
  have hx := d.ab.trans ((Nat.le_of_dvd (sig_pos (pow_pos d.pq.pos e)) hS).trans_lt d.size_S)
  have hbt : ¬ b ∣ sig s := fun ht => bad (d.from_Tb hB hS ht)
  have hct : ¬ c ∣ sig s := fun ht => bad (d.from_s ht)
  obtain ⟨j,hj,_,_,_,haj,he⟩ := d.gap_strong_floor hat hbt hct hx h10 h5
  have hm0 := (row_odd d.ob).of_dvd_nat (show m ∣ row b from ⟨_,hm.trans (mul_comm _ _)⟩)
  have hmb : m < b := by
    unfold row at hm
    by_contra! h'
    nlinarith [Nat.mul_le_mul hbc h']
  let W := weight q s
  let x := q^(row a).factorization q
  have he' : W*row a*(row b+m)*q^(e+1) =
      (W+j)*a^2*b^2*q^(e+1)+W*row a*(row b+m) := by
    apply Nat.eq_of_mul_eq_mul_left d.pc.pos
    change W * (row a * row b * (c+1)) * q^(e+1) =
      (W+j)*(a^2*b^2*c)*q^(e+1)+W*(row a*row b*(c+1)) at he
    rw [hm] at he ⊢
    linarith only [he]
  obtain ⟨R,hR,hr⟩ := gap_square_aux h10 h5 hm0.pos hmb hz he'
  have hchain : W ∣ x ∨ x ∣ W := by
    unfold W weight tailQ x
    rw [← pow_succ']
    exact (le_total _ _).imp (pow_dvd_pow q) (pow_dvd_pow q)
  exact ⟨h10,hm0.pos,hmb,hchain,j,R,hj,haj,hR,hr⟩

lemma Data.gap_bsq_precise (d : Data a b c q e s) (bad : ¬Bound a b c q s)
    (hB : c ∣ row b) (hb2 : b^2 ∣ sig (q^e)) (hat : ¬a ∣ sig s) :
    q^18*s^7 < 7^12*(tailQ q s)^10 := by
  obtain ⟨m,hm⟩ := hB
  obtain ⟨h10,hm0,_,hchain,j,R,hj,haj,hR,hr⟩ := d.bsq_gap_input bad hm hb2 hat
  have hb := d.b7
  let W := weight q s
  let x := q^(row a).factorization q
  have hl : b^4 ≤ 252*(W*x)^3*m^2 := by
    unfold W weight tailQ x
    have h := d.load_low hm hb2
    have hA : 0 < row a := by unfold row; omega
    rw [Nat.factorization_mul (sig_pos d.ps).ne' hA.ne', Finsupp.add_apply,
      pow_succ' q,pow_add q,← mul_assoc q] at h
    exact h
  have hu : c*m < 2*b^2 := hm.symm.trans_lt (row_bound (by omega))
  have h1 := gap_square_budget h10 d.weight_pos hj hm0 (pow_pos d.pq.pos _) haj hR hr
    (Nat.ordProj_dvd (row a) q) hchain hl
  change b^8 ≤ 4*7^12*a^2*W^10*m^4 at h1
  by_contra! hlim
  apply bad
  have h2 : 7^12*W^10 ≤ q^28*s^7 := by
    unfold W weight
    linarith only [Nat.mul_le_mul_left (q^10) hlim]
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
  linarith only [Nat.pow_lt_pow_left hu (by decide : 5 ≠ 0),
    Nat.mul_le_mul_left (32*b^2) h1, Nat.mul_le_mul_left (128*a^2*b^2*m^4) h2,
    Nat.mul_le_mul_left (128*a^2*b^2*q^28*s^7) (Nat.pow_le_pow_right hm0 (by decide : 4 ≤ 5))]

lemma tail_residual {a b m w U Z : ℕ} (ha : 10 ≤ a) (hab : 5*a ≤ b)
    (hm : 0 < m) (hmb : m < b) (hZ : b^2 < Z)
    (he : w*row a*(row b+m)*Z = U*a*b^2*Z+w*row a*(row b+m)) :
    ∃ t R : ℕ, a*t = w+R ∧ R*b ≤ 3*w*a^2 := by
  have hb : 50 ≤ b := by omega
  have hz : 0 < Z := by omega
  have h1 : (row b+m) ≤ (b+1+m)*Z := by
    unfold row
    nlinarith [Nat.mul_le_mul (show 2 ≤ b+1+m by omega) hZ.le]
  have h2 : w*row a ≤ U*a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2*Z by positivity)
    have h3 := Nat.mul_le_mul_left (w*row a) h1
    unfold row at h3 he ⊢
    linarith only [he,h3]
  obtain ⟨R,hR⟩ := Nat.exists_eq_add_of_le h2
  have ht : w*(a+1) ≤ U := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
    unfold row at hR
    linarith only [hR,Nat.zero_le R,Nat.zero_le w]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨t,R,?_,?_⟩
  · unfold row at hR
    linarith only [hR,congrArg (fun u => u*a) ht]
  have h4 : w*row a*(b+1+m) ≤ w*row a*(2*b) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : R*b ≤ 2*w*row a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b*Z by positivity)
    have h6 := Nat.zero_le (w*row a*(row b+m))
    unfold row at he h4 h6 hR ⊢
    linarith only [he,Nat.mul_le_mul_right Z h4,h6,congrArg (fun v => v*(b^2*Z)) hR]
  have h6 : 2*row a ≤ 3*a^2 := by unfold row; nlinarith
  linarith only [h5, Nat.mul_le_mul_left w h6]

lemma tail_residual_norm {a b w W R t : ℕ} (ha : 10 ≤ a) (hw : 0 < w)
    (hwW : W ∣ w) (hd : W ∣ row a) (ht : a*t = w+R)
    (hr : R*b ≤ 3*w*a^2) (hlarge : 12*w^2 ≤ W*a^2) :
    W*b^2 ≤ 90*w^2*a^4 := by
  have t0 : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,mul_zero] at ht
    omega
  have hn : W ≤ R^2+R*t+t^2 := by
    have h := dvd_mul_of_dvd_right hd (t^2)
    rw [show t^2*row a = w*(w+2*R+t)+(R^2+R*t+t^2) by
      unfold row; linarith only [congrArg (fun u => u^2) ht,congrArg (fun u => u*t) ht]] at h
    exact Nat.le_of_dvd (by positivity) ((Nat.dvd_add_right (dvd_mul_of_dvd_left hwW _)).mp h)
  have h1 : W ≤ 2*R^2+2*t^2 := by
    rcases le_total R t with h|h
    · linarith only [hn,Nat.mul_le_mul_right t h,Nat.zero_le (R^2)]
    · linarith only [hn,Nat.mul_le_mul_left R h,Nat.zero_le (t^2)]
  have h2 : (a*t)^2 ≤ 2*w^2+2*R^2 := by
    rw [ht]
    rcases le_total R w with h|h
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk]; nlinarith
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk]; nlinarith
  have h3 : W ≤ 10*R^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    linarith only [Nat.mul_le_mul_left (a^2) h1,h2,hlarge,Nat.zero_le (a^2*R^2),
      Nat.mul_le_mul_right (R^2) (one_le_pow₀ (show 1 ≤ a by omega) : 1 ≤ a^2)]
  linarith only [Nat.mul_le_mul_right (b^2) h3,Nat.pow_le_pow_left hr 2]

lemma tail_power_budget {a b W w x m : ℕ} (ha : 10 ≤ a) (hw : 0 < w)
    (hW : 0 < W) (hww : W ∣ w) (hm : 0 < m)
    (hd : x ∣ row a) (hc : x ∣ W ∨ W ∣ x)
    (hres : ∃ t R : ℕ, a*t = w+R ∧ R*b ≤ 3*w*a^2)
    (hl : b^3 ≤ 8*(W*x)^2*m ∨ (b^2 ≤ 28*(W*x)*m^2 ∧ b ≤ 3*(W*x))) :
    b^8 ≤ 10^10*w^7*a^9*m^5 := by
  obtain ⟨t,R,ht,hr⟩ := hres
  have h1 : W ≤ w := Nat.le_of_dvd hw hww
  have h2 : x ≤ 2*a^2 :=
    (Nat.le_of_dvd (show 0 < row a by unfold row; omega) hd).trans (row_bound (by omega)).le
  have h3 : W*x ≤ 2*w*a^2 := by linarith only [Nat.mul_le_mul h1 h2]
  by_cases h : 2*w ≤ a
  · have t0 : 0 < t := by
      by_contra! ht0
      rw [show t = 0 by omega,mul_zero] at ht
      omega
    have hb : b ≤ 6*w*a := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
      have ha' := Nat.le_mul_of_pos_right a t0
      linarith only [Nat.mul_le_mul_left b (show a ≤ 2*R by omega),hr]
    have hl' : 6^8*w ≤ 10^10*a*m^5 :=
      le_trans (Nat.mul_le_mul (by decide : 6^8 ≤ 10^10) (by omega : w ≤ a))
        (Nat.le_mul_of_pos_right _ (pow_pos hm _))
    linarith only [Nat.pow_le_pow_left hb 8,Nat.mul_le_mul_left (w^7*a^8) hl']
  have haw : a ≤ 2*w := by omega
  rcases hl with h|⟨h,hb⟩
  · have hc' : 8^8*2^21*m^8 ≤ (10^10)^3*m^15 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hm (by decide))
    by_contra! hbad
    linarith only [Nat.pow_le_pow_left h 8, Nat.mul_le_mul_left (8^8*m^8)
      (Nat.pow_le_pow_left h3 16),Nat.mul_le_mul_left (8^8*2^16*m^8*w^16*a^27)
      (Nat.pow_le_pow_left haw 5),Nat.mul_le_mul_left (w^21*a^27) hc',
      Nat.pow_lt_pow_left hbad (by decide : 3 ≠ 0)]
  have hcost : 28^5*(W*x)^5*b^6 ≤ (10^10)^2*w^14*a^18 := by
    by_cases hy : W*x ≤ 24*w^2
    · have hc' : 28^5*3^6*2^9*24^2 ≤ (10^10)^2*w :=
        le_trans (by decide) (Nat.le_mul_of_pos_right _ hw)
      linarith only [Nat.mul_le_mul_left (28^5*(W*x)^5) (Nat.pow_le_pow_left hb 6),
        Nat.mul_le_mul_left (28^5*3^6) (Nat.mul_le_mul (Nat.pow_le_pow_left h3 9)
          (Nat.pow_le_pow_left hy 2)),Nat.mul_le_mul_left (w^13*a^18) hc']
    have hdW : W ∣ row a := by
      rcases hc with hx|hx
      · have hw' := Nat.le_of_dvd hW hx
        exfalso
        linarith only [hy,Nat.mul_le_mul h1 (hw'.trans h1),Nat.zero_le (w^2)]
      exact hx.trans hd
    have hlarge : 12*w^2 ≤ W*a^2 := by linarith only [hy,Nat.mul_le_mul_left W h2]
    have hnorm := tail_residual_norm ha hw hww hdW ht hr hlarge
    have hc' : 28^5*90^3*2^9 ≤ (10^10)^2*w^2 :=
      le_trans (by decide) (Nat.le_mul_of_pos_right _ (pow_pos hw _))
    linarith only [Nat.mul_le_mul_left (28^5*W^2)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hnorm 3) (Nat.pow_le_pow_left h2 5)),
      Nat.mul_le_mul_left (28^5*90^3*2^5*w^6*a^18)
        (Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_left haw 4)),
      Nat.mul_le_mul_left (w^12*a^18) hc']
  by_contra! hbad
  linarith only [Nat.mul_le_mul_right (b^6) (Nat.pow_le_pow_left h 5),
    Nat.mul_le_mul_right (m^10) hcost, Nat.pow_lt_pow_left hbad (by decide : 2 ≠ 0)]

theorem Data.bsq_tail (d : Data a b c q e s) (hB : c ∣ row b)
    (hb2 : b^2 ∣ sig (q^e)) (hat : a ∣ sig s) : Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  obtain ⟨h10,h5⟩ := d.bsq_size bad hB
  have hb := d.b7
  have hbc := odd_lt_add_two d.ob d.oc d.bc
  have hz := (Nat.le_of_dvd (sig_pos (pow_pos d.pq.pos e)) hb2).trans_lt d.size_S
  obtain ⟨m,hm⟩ := hB
  have hm0 := (row_odd d.ob).of_dvd_nat (show m ∣ row b from ⟨_,hm.trans (mul_comm _ _)⟩)
  have hmb : m < b := by
    unfold row at hm
    by_contra! h'
    nlinarith [Nat.mul_le_mul hbc h']
  let W := weight q s
  let x := q^(row a).factorization q
  let U := 2*(q-1)*s
  obtain ⟨r,hr⟩ := hat
  let w := q*r
  have hw : w*a = q*sig s := by unfold w;rw [hr];ring
  have hsig := sig_pos d.ps
  have hwp : 0 < w := Nat.pos_of_ne_zero (fun h => by
    have hq0 := d.pq.pos
    rw [h,zero_mul] at hw
    exact (Nat.mul_pos hq0 hsig).ne' hw.symm)
  have hww : W ∣ w := by
    have hqT : tailQ q s ∣ a*r := by rw [← hr]; exact Nat.ordProj_dvd _ _
    have hcop := ((Nat.coprime_primes d.pq d.pa).mpr d.qa.ne).pow_left ((sig s).factorization q)
    exact mul_dvd_mul_left q (hcop.dvd_of_dvd_mul_left hqT)
  have he : w*row a*(row b+m)*q^(e+1) =
      U*a*b^2*q^(e+1)+w*row a*(row b+m) := by
    have hf : sig (q^e) * sig s * (row a * (row b+m)) = 2*q^e*s*(a^2*b^2) := by
      apply Nat.eq_of_mul_eq_mul_right d.pc.pos
      have h := d.full
      rw [hm] at h ⊢
      linarith only [h]
    apply Nat.eq_of_mul_eq_mul_left d.pa.pos
    have h1 : w*a*sig (q^e)*row a*(row b+m) = 2*q^(e+1)*s*(a^2*b^2) := by
      rw [hw,pow_succ q]
      linarith only [congrArg (fun z => q*z) hf]
    have h2 := congrArg (fun z => a*w*row a*(row b+m)*z) d.geom
    unfold U
    linarith only [h2,congrArg (fun z => z*(q-1)) h1]
  have hres := tail_residual h10 h5 hm0.pos hmb hz he
  have hchain : x ∣ W ∨ W ∣ x := by
    unfold W weight tailQ x
    rw [← pow_succ']
    exact (le_total _ _).imp (pow_dvd_pow q) (pow_dvd_pow q)
  have hl : b^3 ≤ 8*(W*x)^2*m ∨ (b^2 ≤ 28*(W*x)*m^2 ∧ b ≤ 3*(W*x)) := by
    have hA : 0 < row a := by unfold row; omega
    have hY : q^((sig s*row a).factorization q+1) = W*x := by
      unfold W weight tailQ x
      rw [Nat.factorization_mul hsig.ne' hA.ne', Finsupp.add_apply,
        pow_succ' q,pow_add q,← mul_assoc q]
    have h := d.load_sharp hm hb2
    dsimp only at h
    rw [hY] at h
    exact h
  have h1 := tail_power_budget h10 hwp d.weight_pos hww hm0.pos
    (Nat.ordProj_dvd (row a) q) hchain hres hl
  have h2 : w*a ≤ 2*q*s := by rw [hw];linarith only [Nat.mul_le_mul_left q d.size_sig.le]
  have h3 : 10^10*2^7 ≤ 4*q^21 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21))
  have hu : c*m < 2*b^2 := hm.symm.trans_lt (row_bound (by omega))
  apply bad
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
  linarith only [Nat.pow_lt_pow_left hu (by decide : 5 ≠ 0),
    Nat.mul_le_mul_left (32*b^2) h1, Nat.mul_le_mul_left (32*10^10*a^2*b^2*m^5)
      (Nat.pow_le_pow_left h2 7), Nat.mul_le_mul_right (32*a^2*b^2*m^5*q^7*s^7) h3]

/-- If c divides the b row, no factor a can be supplied by the tail.
The tail must also pass a uniform lower bound on its q-part. -/
theorem Data.row_precise (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hB : c ∣ row b) :
    ¬ a ∣ sig s ∧ ¬ b ∣ sig s ∧ b ∣ sig (q^e) ∧ q^18*s^7 < 7^12*(tailQ q s)^10 := by
  have hS : b ∣ sig (q^e) := by
    by_contra h
    exact bad (d.b_from_tail hB h)
  have hT : ¬ b ∣ sig s := fun ht => bad (d.from_Tb hB hS ht)
  by_cases hb : b^2 ∣ sig (q^e)
  · have ha : ¬ a ∣ sig s := fun h => bad (d.bsq_tail hB hb h)
    exact ⟨ha,hT,hS,d.gap_bsq_precise bad hB hb ha⟩
  have hA : b ∣ row a := by
    by_contra ht
    have hd := d.b_input hB
    rw [mul_assoc] at hd
    exact hb ((((d.pb.coprime_iff_not_dvd.mpr hT).mul_right
      (d.pb.coprime_iff_not_dvd.mpr ht)).pow_left 2).dvd_of_dvd_mul_right hd)
  exact ⟨(d.chain bad hA hB hS).1,hT,hS,
    lt_of_lt_of_le (d.full_chain bad hA hB hS).1
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 7^12))⟩

lemma upper_power_impossible {b m H Y F E k K q : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hy : 0 < Y) (hk0 : 0 < K) (hqF : q ∣ F) (hf : H = Y*F)
    (hc : ¬q ∣ m → m.Coprime H) (hd : m ∣ H*E)
    (h1 : b*K = Y+k) (h2 : Y*(1+m) = E+b*k)
    (h3 : H*E*K = Y*(b+(1+m)+1)) (h4 : E = k+(1+m)*K) : False := by
  let M := 1+m
  have h5 : F*E*K = b+M+1 := by
    apply Nat.eq_of_mul_eq_mul_left hy
    rw [hf] at h3
    unfold M
    linarith only [h3]
  have h6 : F*E*k+M = b*M := by
    apply Nat.eq_of_mul_eq_mul_left hk0
    unfold M at h5 ⊢
    linarith only [h2,h4,congrArg (fun t => t*k) h5,congrArg (fun t => t*(1+m)) h1]
  have h7 : F*E ∣ M*(M+2) := by
    apply (Nat.dvd_add_right (dvd_mul_right (F*E) k)).mp
    rw [show F*E*k+M*(M+2) = F*E*(K*M) by
      linarith only [h6,congrArg (fun t => t*M) h5]]
    exact dvd_mul_right _ _
  have hdq : q ∣ M*(M+2) := (dvd_mul_of_dvd_left hqF E).trans h7
  have h0 : M*(M+2) = m*(m+4)+3 := by unfold M;ring
  have hn : ¬q ∣ m := by
    intro hqm
    rw [h0] at hdq
    have := Nat.le_of_dvd (by decide : 0 < 3)
      ((Nat.dvd_add_right (dvd_mul_of_dvd_left hqm (m+4))).mp hdq)
    omega
  have hd' : m ∣ M*(M+2) :=
    (dvd_mul_of_dvd_right ((hc hn).dvd_of_dvd_mul_left hd) F).trans h7
  rw [h0] at hd'
  have hm3 := (Nat.dvd_add_right (dvd_mul_right m (m+4))).mp hd'
  have hm := (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd m hm3
  have h8 : q ∣ 24 := by
    rcases hm with h|h
    · change q ∣ (1+m)*((1+m)+2) at hdq
      rw [h] at hdq
      exact dvd_trans hdq (by decide)
    · change q ∣ (1+m)*((1+m)+2) at hdq
      rw [h] at hdq
      exact hdq
  have h9 : q ∣ 2^3*3 := h8
  rcases pq.dvd_mul.mp h9 with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) (pq.dvd_of_dvd_pow h)
    omega
  have := Nat.le_of_dvd (by decide : 0 < 3) h
  omega

lemma lower_power_cost {b m H Y V E k K q : ℕ} (pq : q.Prime)
    (hb : 7 ≤ b) (hmb : m ≤ b) (hy : 0 < Y) (hyq : q ∣ Y)
    (hHY : H*q ∣ Y) (hnE : ¬ q ∣ E) (hpow : Y*H = 1+b^2*V)
    (hrow : b^2+b+1+m = H*E) (hVE : V*E = Y+K)
    (h3 : H*E*K+E = Y*(b+(1+m)+1)+(k+(1+m)*K))
    (h4 : b*(k+(1+m)*K) ≤ 8*Y*m) :
    b*V < 2*Y ∨ b^3*V ≤ 8*m*Y^2 := by
  have hh : 0 < H := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hpow;omega)
  have hd := (dvd_mul_right H q).trans hHY
  have hne : E ≠ k+(1+m)*K := by
    intro he
    have h5 : H*E*K = Y*(b+(1+m)+1) := by omega
    have h6 : H*q ∣ H*(E*K) := by rw [← mul_assoc,h5]; exact dvd_mul_of_dvd_left hHY _
    have hqk := (pq.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hh h6)).resolve_left hnE
    have hqv := (pq.dvd_mul.mp (show q ∣ V*E by rw [hVE];exact dvd_add hyq hqk)).resolve_right hnE
    exact pq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hqv (b^2))).mp
      (show q ∣ 1+b^2*V by rw [← hpow];exact dvd_mul_of_dvd_left hyq _))
  obtain ⟨z,hz⟩ := hd
  rw [hz,show H*z*(b+(1+m)+1) = H*(z*(b+(1+m)+1)) by ring,
    mul_assoc H E K] at h3
  rcases lt_or_gt_of_ne hne with h|h
  · right
    have h1 : z*(b+(1+m)+1) < E*K := by
      by_contra! h'
      have := Nat.mul_le_mul_left H h'
      omega
    have h2 := Nat.mul_le_mul_left H (Nat.succ_le_of_lt h1)
    rw [Nat.mul_succ] at h2
    have hH : H ≤ k+(1+m)*K := by omega
    linarith only [Nat.mul_le_mul_left b hpow.ge,
      Nat.mul_le_mul_left Y ((Nat.mul_le_mul_left b hH).trans h4),Nat.zero_le b]
  left
  have h1 : E*K < z*(b+(1+m)+1) := by
    by_contra! h'
    have := Nat.mul_le_mul_left H h'
    omega
  have h2 := Nat.mul_le_mul_left H (Nat.succ_le_of_lt h1)
  rw [Nat.mul_succ] at h2
  have hH : H ≤ E := by omega
  have hsq : H < 2*b := by
    by_contra! h'
    have hbd := Nat.mul_le_mul h' (h'.trans hH)
    nlinarith only [hbd,hrow,hmb,hb]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ b by omega)
  linarith only [hpow,Nat.mul_lt_mul_of_pos_left hsq hy]

lemma strong_pair {b m V E q i j : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hb : 7 ≤ b) (hm : 0 < m) (hmb : 8*m < b) (hv : 2 ≤ V)
    (hpow : q^(i+1)*q^j = 1+b^2*V) (hrow : b^2+b+1+m = q^j*E)
    (hmE : m ∣ q^j*E) (hnE : ¬ q ∣ E) (hne : i+1 ≠ j) :
    j < i+1 ∧ (b*V < 2*q^(i+1) ∨ b^3*V ≤ 8*m*(q^(i+1))^2) := by
  let Y := q^(i+1)
  let H := q^j
  have hy : 0 < Y := pow_pos pq.pos _
  obtain ⟨K,k,hK,hEy,hbk,hyk,hkb,hKb,hVE⟩ := pair_digits hb hm (by omega) hv hpow hrow
  change E < Y at hEy
  change b*K = Y+k at hbk
  change Y*(1+m) = E+b*k at hyk
  have h3 : H*E*K+E = Y*(b+(1+m)+1)+(k+(1+m)*K) := by
    change b^2+b+1+m = H*E at hrow
    rw [← hrow]
    linarith only [hyk,hbk,congrArg (fun t => t*b) hbk]
  have h4 : b*(k+(1+m)*K) ≤ 8*Y*m := by
    unfold Y
    linarith only [hkb,Nat.mul_le_mul (show 1+m ≤ 2*m by omega) hKb]
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : k+(1+m)*K < Y := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ b by omega)
      linarith only [h4,Nat.mul_lt_mul_of_pos_right hmb hy]
    let F := q^(j-(i+1))
    have hf : H = Y*F := by unfold H Y F; rw [← pow_add,Nat.add_sub_of_le h.le]
    have h5 : E = k+(1+m)*K := by
      have heq : E+Y*(F*E*K) = k+(1+m)*K+Y*(b+(1+m)+1) := by
        rw [hf] at h3
        linarith only [h3]
      have := congrArg (fun t => t % Y) heq
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hEy,Nat.mod_eq_of_lt hh] using this
    exfalso
    exact upper_power_impossible pq hq hy hK (dvd_pow_self q (show j-(i+1) ≠ 0 by omega))
      hf (fun hn => (pq.coprime_iff_not_dvd.mpr hn).symm.pow_right j)
      hmE hbk hyk (by omega) h5
  have hHY : H*q ∣ Y := by unfold H Y; rw [← pow_succ];exact pow_dvd_pow q h
  exact ⟨h,lower_power_cost pq hb (by omega) hy (dvd_pow_self q (by omega : i+1 ≠ 0)) hHY
    hnE hpow hrow hVE h3 h4⟩

lemma short_complement_cost {a b c q s m Y : ℕ}
    (hq : 7 ≤ q) (hmb : b ≤ 8*m)
    (hb : b ≤ 3*Y) (hy : Y ≤ 4*q*s*a^2) (has : a < 20*q*s) (hc : c*m < 2*b^2) :
    Bound a b c q s := by
  have h1 : c < 16*b := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ m by omega)
    linarith only [hc,Nat.mul_le_mul_left b hmb]
  have h2 : b ≤ 12*q*s*a^2 := by linarith only [hb,hy]
  have h3 : 16^5*12^3*20^4 ≤ 128*q^21 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21))
  unfold Bound
  linarith only [Nat.pow_lt_pow_left h1 (by decide : 5 ≠ 0),
    Nat.mul_le_mul_left (16^5*b^2) (Nat.pow_le_pow_left h2 3),
    Nat.mul_le_mul_left (16^5*12^3*b^2*q^3*s^3*a^2) (Nat.pow_le_pow_left has.le 4),
    Nat.mul_le_mul_right (b^2*q^7*s^7*a^2) h3]

lemma backward_cost {a b c q s m W x U : ℕ} (ha : 0 < a) (hm : 0 < m) (hu : 6 ≤ U)
    (hq : 7 ≤ q) (hw : W ≤ 2*q*s) (hx : x ≤ 2*a^2)
    (h1 : b*(a^2*U) < 2*(W*x)) (h2 : b^2 ≤ 28*(W*x)*m^2)
    (hc : c*m < 2*b^2) : Bound a b c q s := by
  have h3 : b ≤ 4*W := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
    linarith only [h1,Nat.mul_le_mul_left W hx,
      Nat.le_mul_of_pos_right (b*a^2) (by omega : 0 < U)]
  have h8 : b^8 ≤ 56*4^6*W^7*a^2*m^5 := by
    linarith only [Nat.mul_le_mul h2 (Nat.pow_le_pow_left h3 6),
      Nat.mul_le_mul_left (28*4^6*W^7*m^2) hx,
      Nat.mul_le_mul_left (56*4^6*W^7*a^2) (Nat.pow_le_pow_right hm (by decide : 2 ≤ 5))]
  have hconst : 32*56*4^6*2^7 ≤ 128*q^21 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21))
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
  linarith only [Nat.pow_lt_pow_left hc (by decide : 5 ≠ 0),
    Nat.mul_le_mul_left (32*b^2) h8,
    Nat.mul_le_mul_left (32*56*4^6*b^2*a^2*m^5) (Nat.pow_le_pow_left hw 7),
    Nat.mul_le_mul_right (a^2*b^2*m^5*q^7*s^7) hconst]

lemma Data.pair_exact {a b c q e s m E : ℕ} (d : Data a b c q e s)
    (hm : row b = c*m)
    (hE : b^2+b+1+m = q^(e-(sig s * row a).factorization q)*E) :
    (sig s * row a).factorization q ≤ e ∧ ¬q ∣ E := by
  have hn : ¬ q ∣ 2*s*a^2*b^2*c := by
    have hq := d.q3
    have h1 := d.pq.coprime_iff_not_dvd.mp d.cop.symm
    have h2 : ¬ q ∣ 2 := fun h => (show 2 < q by omega).not_ge (Nat.le_of_dvd (by decide) h)
    have ha := (Nat.coprime_primes d.pq d.pa).mpr d.qa.ne
    have hb := (Nat.coprime_primes d.pq d.pb).mpr (d.qa.trans d.ab).ne
    have hc := (Nat.coprime_primes d.pq d.pc).mpr ((d.qa.trans d.ab).trans d.bc).ne
    exact d.pq.coprime_iff_not_dvd.mp
      ((((d.pq.coprime_iff_not_dvd.mpr h2).mul_right (d.pq.coprime_iff_not_dvd.mpr h1)).mul_right
        (ha.pow_right 2) |>.mul_right (hb.pow_right 2)).mul_right hc)
  have hC : 2*((c+1)/2) = c+1 := by obtain ⟨i,hi⟩ := d.oc;omega
  have hmul : c*(row b+m) = 2*row b*((c+1)/2) := by
    rw [hm]
    linarith only [congrArg (fun x => c*m*x) hC]
  have he : sig (q^e)*c*((sig s*row a)*(row b+m)) = q^e*(2*s*a^2*b^2*c) := by
    linarith only [congrArg (fun x => sig (q^e)*(sig s*row a)*x) hmul,d.bal]
  have hbad : ¬ q^(e+1) ∣ (sig s*row a)*(row b+m) := by
    intro hd
    have hh := dvd_mul_of_dvd_right hd (sig (q^e)*c)
    rw [he,pow_succ] at hh
    obtain ⟨t,ht⟩ := hh
    apply hn
    refine ⟨t,Nat.eq_of_mul_eq_mul_left (pow_pos d.pq.pos e) ?_⟩
    rw [ht,mul_assoc]
  let F := (sig s*row a).factorization q
  have hf : q^F ∣ sig s*row a := Nat.ordProj_dvd _ _
  have hle : F ≤ e := by
    by_contra! h
    exact hbad (dvd_mul_of_dvd_left ((pow_dvd_pow q h).trans hf) _)
  refine ⟨hle,?_⟩
  intro hd
  apply hbad
  change row b+m = q^(e-F)*E at hE
  rw [hE,show e+1=F+(e-F+1) by omega,pow_add q F,pow_succ]
  exact Nat.mul_dvd_mul hf (Nat.mul_dvd_mul_left _ hd)

lemma short_linear_norm {a m U T : ℕ} (pa : a.Prime) (hm : 0 < m) (hu : 6 ≤ U)
    (htA : T ∣ row a) (htP : T ∣ (a^2*U*(1+m)-1)^2+a^2*U) :
    T ≤ 4*a*U*m ∨ T ≤ 4*U^2*m^2 := by
  let N := U*(1+m)
  let L := U*(1+2*m)+1
  have ha := pa.pos
  have hN : 1 < N := by unfold N;nlinarith
  have hL : N+1 < L := by unfold N L;nlinarith
  have hL' : L < 2*(N-1) := by
    have h : L+2 < 2*N := by unfold N L;linarith
    omega
  have hne : N^2 ≠ a*L+1 := by
    intro h
    have h1 : (N-1)*(N+1) = a*L := by
      linarith only [h,congrArg (fun x => x*(N+1)) (Nat.sub_add_cancel hN.le)]
    have h2 : a < N-1 := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ N+1 by omega)
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_left hL ha
    have h3 : N+1 < 2*a := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ N-1 by omega)
      linarith only [h1,Nat.mul_lt_mul_of_pos_left hL' ha]
    have hd : a ∣ (N-1)*(N+1) := by rw [h1]; exact dvd_mul_right _ _
    have aux : ∀ d : ℕ, a < d → d < 2*a → ¬ a ∣ d := by
      rintro d hlow hhigh ⟨i,hi⟩
      have hi2 : 2 ≤ i := by
        by_contra! h
        rcases (show i = 0 ∨ i = 1 by omega) with h|h <;> rw [h] at hi <;> simp at hi <;> omega
      have := Nat.mul_le_mul_left a hi2
      omega
    exact (pa.dvd_mul.mp hd).elim (aux _ h2 (by omega)) (aux _ (by omega) h3)
  let X := (a+1)*((a^2*U*(1+m)-1)^2+a^2*U)+row a*(a*(U*(1+2*m)+N^2))
  let Y := row a*((a^3+1)*N^2)
  have hx : T ∣ X := dvd_add (dvd_mul_of_dvd_right htP _) (dvd_mul_of_dvd_left htA _)
  have hy : T ∣ Y := dvd_mul_of_dvd_left htA _
  have hid : X+N^2 = Y+(a*L+1) := by
    have h1 := Nat.sub_add_cancel (show 1 ≤ a^2*U*(1+m) by
      exact Nat.succ_le_of_lt (by positivity))
    have h2 : (a^2*U*(1+m)-1)^2+2*(a^2*U*(1+m)) = (a^2*U*(1+m))^2+1 := by
      linarith only [h1,congrArg (fun x => x^2) h1]
    unfold X Y N L row
    linarith only [congrArg (fun x => (a+1)*x) h2]
  rcases lt_or_gt_of_ne hne with h|h
  · left
    have hd : T ∣ a*L+1-N^2 := by
      apply (Nat.dvd_add_right hy).mp
      rw [show Y+(a*L+1-N^2) = X by omega]
      exact hx
    have h4 : L ≤ 4*U*m := by unfold L;nlinarith
    have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    have h5 : a*L ≤ 4*a*U*m := by linarith only [Nat.mul_le_mul_left a h4]
    have h6 : 0 < N^2 := pow_pos (by omega) _
    omega
  · right
    have hd : T ∣ N^2-(a*L+1) := by
      apply (Nat.dvd_add_right hx).mp
      rw [show X+(N^2-(a*L+1)) = Y by omega]
      exact hy
    have h4 : N ≤ 2*U*m := by unfold N;nlinarith
    have h5 : N^2 ≤ 4*U^2*m^2 := by linarith only [Nat.pow_le_pow_left h4 2]
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans ((Nat.sub_le _ _).trans h5)

lemma forward_cost {a b c q s W x H m U : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hmb : m ≤ b) (hu : 6 ≤ U) (hq : 7 ≤ q)
    (hw : W ≤ 2*q*s) (haw : a ≤ 2*W) (hx : x ≤ 2*a^2)
    (he : W*x*H = 1+b^2*(a^2*U)) (hp : b^3*(a^2*U) ≤ 8*m*(W*x)^2)
    (ht : min H x ≤ 4*a*U*m ∨ min H x ≤ 4*U^2*m^2)
    (hc : c*m < 2*b^2) : Bound a b c q s := by
  have hW : 0 < W := by omega
  have hU : 0 < U := by omega
  have hsplit : b^3 ≤ 64*W^2*a*m^2 ∨ b^2 ≤ 8*W*a*m := by
    by_cases h : a ≤ U*m
    · left
      apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2*U by positivity)
      linarith only [hp,Nat.mul_le_mul_left (8*m*W^2) (Nat.pow_le_pow_left hx 2),
        Nat.mul_le_mul_left (32*m*W^2*a^3) h,Nat.zero_le (m^2*W^2*a^3*U)]
    have hmin : min H x ≤ 4*a*U*m := by
      rcases ht with ht|ht
      · exact ht
      linarith only [ht,Nat.mul_le_mul_left (4*U*m) (le_of_not_ge h)]
    rcases min_le_iff.mp hmin with hH|hx'
    · right
      apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2*U by positivity)
      linarith only [he,Nat.mul_le_mul_left W (Nat.mul_le_mul hx hH)]
    · left
      apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2*U by positivity)
      linarith only [hp,Nat.mul_le_mul_left (8*m*W^2) (Nat.mul_le_mul hx hx')]
  have h8 : b^8 ≤ 2*64^3*W^7*a^2*m^5 := by
    rcases hsplit with h|h
    · apply Nat.le_of_mul_le_mul_right _ hb
      linarith only [Nat.pow_le_pow_left h 3,
        Nat.mul_le_mul_left (64^3*W^6*a^2*m^5) (Nat.mul_le_mul haw hmb)]
    · have h1 : 4*8^4 ≤ 2*64^3*W*m := by
        exact (show 4*8^4 ≤ 2*64^3*1*1 by decide).trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hW) hm)
      linarith only [Nat.pow_le_pow_left h 4,
        Nat.mul_le_mul_left (8^4*W^4*a^2*m^4) (Nat.pow_le_pow_left haw 2),
        Nat.mul_le_mul_right (W^6*a^2*m^4) h1]
  have hconst : 32*2*64^3*2^7 ≤ 2^7*q^21 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21))
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
  linarith only [Nat.pow_lt_pow_left hc (by decide : 5 ≠ 0),Nat.mul_le_mul_left (32*b^2) h8,
    Nat.mul_le_mul_left (32*b^2*2*64^3*a^2*m^5) (Nat.pow_le_pow_left hw 7),
    Nat.mul_le_mul_right (a^2*b^2*m^5*q^7*s^7) hconst]

/-- If b receives two copies from the high row, the q-part on the
b and c rows is shorter than the q-part on the other rows times q. -/
theorem Data.tight_pair (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    {m : ℕ} (hm : row b = c*m) (hS : b^2 ∣ sig (q^e)) :
    let F := (sig s*row a).factorization q
    let Y := q^(F+1)
    let V := sig (q^e)/b^2*(q-1)
    e-F < F+1 ∧ Y*q^(e-F) = 1+b^2*V ∧ (b*V < 2*Y ∨ b^3*V ≤ 8*m*Y^2) := by
  let F := (sig s*row a).factorization q
  let Y := q^(F+1)
  let V := sig (q^e)/b^2*(q-1)
  have hq := d.large_q bad
  obtain ⟨Y',E,hyle,hm0,hm',hv,he,hE,_⟩ := d.load_pair hm hS
  obtain ⟨hF,hnE⟩ := d.pair_exact hm hE
  change F ≤ e at hF
  change 2 ≤ V at hv
  have hpow : q^(F+1)*q^(e-F) = 1+b^2*V := by
    rw [← pow_add,show F+1+(e-F) = e+1 by omega,← d.geom]
    unfold V
    rw [← mul_assoc, Nat.mul_div_cancel' hS,add_comm]
  have hmb : 8*m < b := by
    by_contra! hn
    obtain ⟨K,_,hk,_,_,_,_,hKb,_⟩ := pair_digits d.b7 hm0 hm' hv he hE
    have hb : b ≤ 3*Y := by
      change Y' ≤ Y at hyle
      linarith only [hKb,hyle,Nat.le_mul_of_pos_left b hk]
    have hA : 0 < row a := by unfold row;omega
    have hy : Y ≤ 4*q*s*a^2 := by
      have h1 : q^F ≤ sig s*row a := Nat.le_of_dvd (Nat.mul_pos (sig_pos d.ps) hA)
        (Nat.ordProj_dvd _ _)
      unfold Y
      rw [pow_succ']
      have ha := d.a5
      linarith only [Nat.mul_le_mul_left q h1,Nat.mul_le_mul_left q
        (Nat.mul_le_mul d.size_sig.le (row_bound (show 3 ≤ a by omega)).le)]
    exact bad (short_complement_cost hq hn hb hy d.size_a_all
      (hm.symm.trans_lt (row_bound (by have := d.b7;omega))))
  have hmE : m ∣ q^(e-F)*E := by
    change row b+m = q^(e-F)*E at hE
    rw [← hE,hm]
    exact dvd_add (dvd_mul_left _ _) (dvd_refl _)
  have hne : F+1 ≠ e-F := by obtain ⟨k,hk⟩ := d.even;omega
  obtain ⟨h1,h2⟩ := strong_pair d.pq hq d.b7 hm0 hmb hv hpow hE hmE hnE hne
  exact ⟨h1,hpow,h2⟩

/-- A simultaneous double contribution to a and b from the high row
is impossible in the b-to-c branch of a counterexample. -/
theorem Data.double_source (d : Data a b c q e s)
    (hB : c ∣ row b) (hS : b^2 ∣ sig (q^e)) (haS : a^2 ∣ sig (q^e)) :
    Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  have haw : a ≤ 2*weight q s := by
    obtain ⟨hat,hbt,hs,_⟩ := d.row_precise bad hB
    have hct : ¬ c ∣ sig s := fun ht => bad (d.from_s ht)
    have haZ := d.ab.trans ((Nat.le_of_dvd (sig_pos (pow_pos d.pq.pos e)) hs).trans_lt d.size_S)
    obtain ⟨h10,h5⟩ := d.bsq_size bad hB
    obtain ⟨j,hj,_,_,_,haj,_⟩ := d.gap_strong_floor hat hbt hct haZ h10 h5
    exact (Nat.le_mul_of_pos_right a hj).trans haj
  obtain ⟨m,hm⟩ := hB
  have hm0 := ((row_odd d.ob).of_dvd_nat (show m ∣ row b from ⟨_,hm.trans (mul_comm _ _)⟩)).pos
  let F := (sig s*row a).factorization q
  let H := q^(e-F)
  let Y := q^(F+1)
  let V := sig (q^e) / b^2 * (q-1)
  let W := weight q s
  let x := q^(row a).factorization q
  have ha := d.a5
  have hb := d.b7
  have hxd : x ∣ row a := Nat.ordProj_dvd _ _
  have hr : 0 < row a := by unfold row;omega
  have hx2 : x ≤ 2*a^2 := (Nat.le_of_dvd hr hxd).trans (row_bound (by omega)).le
  have hw : W ≤ 2*q*s := by
    have h1 : tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps) (Nat.ordProj_dvd _ _)).trans
      d.size_sig.le
    unfold W weight
    linarith only [Nat.mul_le_mul_left q h1]
  have hY : Y = W*x := by
    unfold Y F W weight tailQ x
    rw [Nat.factorization_mul (sig_pos d.ps).ne' hr.ne', Finsupp.add_apply,
      pow_succ',pow_add,mul_assoc]
  have hv : a^2 ∣ sig (q^e)/b^2 := by
    have hcop := ((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).pow 2 2
    exact hcop.dvd_of_dvd_mul_left
      (show a^2 ∣ b^2*(sig (q^e)/b^2) by rw [Nat.mul_div_cancel' hS];exact haS)
  obtain ⟨v,hv⟩ := hv
  let U := v*(q-1)
  have hU : V = a^2*U := by unfold V U;rw [hv,mul_assoc]
  have hu : 6 ≤ U := by
    have hp : 0 < v := Nat.pos_of_ne_zero (by
      intro h
      have h1 := Nat.mul_div_cancel' hS
      rw [hv,h,mul_zero,mul_zero] at h1
      exact (sig_pos (pow_pos d.pq.pos e)).ne' h1.symm)
    unfold U
    exact le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_left _ hp)
  obtain ⟨_,he,hp⟩ := d.tight_pair bad hm hS
  change Y*H = 1+b^2*V at he
  change b*V < 2*Y ∨ b^3*V ≤ 8*m*Y^2 at hp
  rw [hY,hU] at he hp
  have hc : c*m < 2*b^2 := hm.symm.trans_lt (row_bound (by omega))
  rcases hp with h|h
  · have hl : b^2 ≤ 28*Y*m^2 := d.double_square hm hS haS bad
    rw [hY] at hl
    exact bad (backward_cost d.pa.pos hm0 hu hq hw hx2 h hl hc)
  have hmin : min H x ∣ H ∧ min H x ∣ x := by
    rcases le_total (e-F) ((row a).factorization q) with h|h
    · have hle : H ≤ x := Nat.pow_le_pow_right d.pq.pos h
      rw [min_eq_left hle]
      exact ⟨dvd_refl _,pow_dvd_pow q h⟩
    have hle : x ≤ H := Nat.pow_le_pow_right d.pq.pos h
    rw [min_eq_right hle]
    exact ⟨pow_dvd_pow q h,dvd_refl _⟩
  have hf : H ∣ (V*(1+m)-1)^2+V := (d.bsq_residue hm hS).2.1
  rw [hU] at hf
  have ht := short_linear_norm d.pa hm0 hu (hmin.2.trans hxd) (hmin.1.trans hf)
  have hmb : m ≤ b := by
    have hh := d.bc
    unfold row at hm
    by_contra! h'
    nlinarith only [hm,Nat.mul_le_mul (show b+1 ≤ c by omega) (show b+1 ≤ m by omega),hb]
  exact bad (forward_cost d.pa.pos d.pb.pos hm0 hmb hu hq hw haw hx2 he h ht hc)

theorem Data.other_source (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hB : c ∣ row b) (hS : b^2 ∣ sig (q^e)) :
    ¬ a^2 ∣ sig (q^e) ∧ (a ∣ row b ∨ a ∣ (c+1)/2) ∧
      e ≤ 2*(sig s*row a).factorization q := by
  have hn := fun ha => bad (d.double_source hB hS ha)
  refine ⟨hn,?_,?_⟩
  · by_cases ha : a ∣ row b
    · exact .inl ha
    right
    by_contra hc
    have ht := (d.row_precise bad hB).1
    have hd := d.a_input ha
    rw [mul_assoc] at hd
    exact hn ((((d.pa.coprime_iff_not_dvd.mpr ht).mul_right
      (d.pa.coprime_iff_not_dvd.mpr hc)).pow_left 2).dvd_of_dvd_mul_right hd)
  obtain ⟨m,hm⟩ := hB
  have hh := (d.tight_pair bad hm hS).1
  omega

lemma big_m_cost {a b m W x : ℕ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < W)
    (hm : a^2 ≤ m) (haw : a ≤ 2*W) (hx : x ≤ 2*a^2)
    (h3 : b^3 ≤ 8*(W*x)^2*m)
    (hcase : b^2 ≤ 169*W*a^2 ∨ a*x ≤ 12*W ∨ b*x ≤ 4*W*a^2) :
    b^8 ≤ 10^11*W^7*a^2*m^5 := by
  have hm0 : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega,mul_zero] at h3
    exact (pow_pos hb 3).not_ge h3
  rcases hcase with h|h|h
  · have h6 : a^6 ≤ 4*W^2*m^2 := by
      linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left haw 2) (Nat.pow_le_pow_left hm 2)]
    have hc : 169^4*4*W^6*m^2 ≤ (10:ℕ)^11*W^7*m^5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hw (by decide)))
        (Nat.pow_le_pow_right hm0 (by decide))
    linarith only [Nat.pow_le_pow_left h 4, Nat.mul_le_mul_left (169^4*W^4*a^2) h6,
      Nat.mul_le_mul_right (a^2) hc]
  · have h16 : a^5*x^16 ≤ 12^5*2^11*W^5*a^22 := by
      linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h 5) (Nat.pow_le_pow_left hx 11)]
    have ha11 : a^11 ≤ m^7 := by
      linarith only [Nat.pow_le_pow_right ha (by decide : 11 ≤ 14),Nat.pow_le_pow_left hm 7]
    have hc : 8^8*12^5*2^11*a^11 ≤ ((10:ℕ)^11)^3*m^7 :=
      Nat.mul_le_mul (by decide) ha11
    by_contra! hbad
    linarith only [Nat.mul_le_mul_right (a^5) (Nat.pow_le_pow_left h3 8),
      Nat.mul_le_mul_left (8^8*W^16*m^8) h16,Nat.mul_le_mul_right (W^21*a^11*m^8) hc,
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hbad (by decide : 3 ≠ 0))
        (pow_pos ha 5)]
  · have h5 : b^5 ≤ 128*W^4*a^4*m := by
      linarith only [Nat.mul_le_mul_left (b^2) h3,
        Nat.mul_le_mul_left (8*W^2*m) (Nat.pow_le_pow_left h 2)]
    have ha22 : a^22 ≤ m^17 := by
      linarith only [Nat.pow_le_pow_left hm 11,Nat.pow_le_pow_right hm0 (by decide : 11 ≤ 17)]
    have hc : 128^8*W^32*a^22 ≤ ((10:ℕ)^11)^5*W^35*m^17 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hw (by decide))) ha22
    by_contra! hbad
    linarith only [Nat.pow_le_pow_left h5 8,Nat.mul_le_mul_right (a^10*m^8) hc,
      Nat.pow_lt_pow_left hbad (by decide : 5 ≠ 0)]

theorem Data.large_complement (d : Data a b c q e s)
    {m : ℕ} (hm : row b = c*m) (hS : b^2 ∣ sig (q^e)) (hm2 : a^2 ≤ m) :
    Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  have hB : c ∣ row b := ⟨m,hm⟩
  obtain ⟨h10,hm0,hmb,hchain,j,R,hj,haj,hR,hr⟩ :=
    d.bsq_gap_input bad hm hS (d.row_precise bad hB).1
  let W := weight q s
  let x := q^(row a).factorization q
  have hw : 0 < W := d.weight_pos
  have hx : 0 < x := pow_pos d.pq.pos _
  have hxA : x ∣ row a := Nat.ordProj_dvd _ _
  have hcase : b^2 ≤ 169*W*a^2 ∨ a*x ≤ 12*W ∨ b*x ≤ 4*W*a^2 := by
    have h := gap_square_div h10 hw hx hR hr hxA
    rcases hchain with h1|h1
    · have hh := (gap_square_norm h10 hj haj hR hr (dvd_refl W) (h1.trans hxA)).1 (h.1 h1)
      change W*b^2 ≤ 169*W^2*a^2 at hh
      left
      apply Nat.le_of_mul_le_mul_left _ hw
      linarith only [hh]
    exact .inr (h.2 h1)
  have hA : 0 < row a := by unfold row;omega
  have hx2 : x ≤ 2*a^2 := (Nat.le_of_dvd hA hxA).trans (row_bound (by omega)).le
  have h3 : b^3 ≤ 8*(W*x)^2*m := by
    obtain ⟨_,E,_,_,_,hv,_,hE,_⟩ := d.load_pair hm hS
    obtain ⟨hlt,he,_⟩ := d.tight_pair bad hm hS
    have h3 := power_cube d.b7 hm0 hmb.le hv he hE (pow_dvd_pow q hlt.le)
    unfold W weight tailQ x
    rw [Nat.factorization_mul (sig_pos d.ps).ne' hA.ne', Finsupp.add_apply,
      pow_succ' q,pow_add q,← mul_assoc q] at h3
    exact h3
  have h8 := big_m_cost d.pa.pos d.pb.pos hw hm2
    ((Nat.le_mul_of_pos_right a hj).trans haj) hx2 h3 hcase
  have hcost : 32*10^11*2^7 ≤ 128*q^21 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21))
  have hw2 : W ≤ 2*q*s := by
    have h1 : tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
      (Nat.ordProj_dvd _ _)).trans d.size_sig.le
    unfold W weight
    linarith only [Nat.mul_le_mul_left q h1]
  have hu : c*m < 2*b^2 := hm.symm.trans_lt (row_bound (by have := d.b7;omega))
  apply bad
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
  linarith only [Nat.pow_lt_pow_left hu (by decide : 5 ≠ 0),
    Nat.mul_le_mul_left (32*b^2) h8,
    Nat.mul_le_mul_left (32*10^11*b^2*a^2*m^5) (Nat.pow_le_pow_left hw2 7),
    Nat.mul_le_mul_right (a^2*b^2*m^5*q^7*s^7) hcost]

end RedBOneOutsideHighValuationAux
