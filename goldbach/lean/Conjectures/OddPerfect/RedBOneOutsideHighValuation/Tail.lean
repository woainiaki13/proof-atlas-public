import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Gap

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

lemma common_row_sum {a b q i : ℕ} (hab : a < b) (pq : q.Prime) (hq : 7 ≤ q)
    (ha : q^i ∣ row a) (hb : q^i ∣ row b) : q^i ≤ a+b+1 := by
  have he : (b-a)*(a+b+1) = row b-row a := by
    have h : row b = row a+(b-a)*(a+b+1) := by
      unfold row
      linarith only [congrArg (fun t => t*(a+b+1)) (Nat.sub_add_cancel hab.le)]
    omega
  have hd : q^i ∣ (b-a)*(a+b+1) := by rw [he];exact Nat.dvd_sub hb ha
  by_cases h : q ∣ b-a
  · by_cases hi : i = 0
    · rw [hi,pow_zero];omega
    have hnot : ¬ q ∣ a+b+1 := by
      intro h'
      have h0 : q ∣ 2*a+1 := by
        rw [show 2*a+1 = a+b+1-(b-a) by omega]
        exact Nat.dvd_sub h' h
      have h1 := (dvd_pow_self q hi).trans ha
      have heq : 4*row a = (2*a+1)^2+3 := by unfold row; ring
      have h2 := dvd_mul_of_dvd_right h1 4
      rw [heq] at h2
      have := Nat.le_of_dvd (by decide : 0 < 3)
        ((Nat.dvd_add_right (h0.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp h2)
      omega
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hab)
      (((pq.coprime_iff_not_dvd.mpr hnot).pow_left i).dvd_of_dvd_mul_right hd)
    omega
  have hle := Nat.le_of_dvd (by omega : 0 < a+b+1)
    (((pq.coprime_iff_not_dvd.mpr h).pow_left i).dvd_of_dvd_mul_left hd)
  omega

lemma common_row_bound {a b q i : ℕ} (hab : a < b) (pq : q.Prime) (hq : 7 ≤ q)
    (ha : q^i ∣ row a) (hb : q^i ∣ row b) : q^i ≤ 3*b := by
  have := common_row_sum hab pq hq ha hb
  omega

lemma return_single {b c Y H L G : ℕ} (hb : 7 ≤ b) (hy : 0 < Y)
    (hc : c*L ≤ Y*H) (hd : b ∣ Y*H+L) (hB : H ∣ row b)
    (hg : G ∣ Y) (hg' : G ∣ H) :
    G*c^2 ≤ 19*Y^2*b^4 ∨ G*b^2 ≤ 19*Y^2 := by
  obtain ⟨E,hE⟩ := hB
  let R := E*L
  have hR : R*c ≤ 2*Y*b^2 := by
    have hu := hE.symm.trans_le (row_bound (show 3 ≤ b by omega)).le
    unfold R
    linarith only [Nat.mul_le_mul_right E hc,Nat.mul_le_mul_left Y hu]
  have hd' : b ∣ Y+R := by
    have h := dvd_mul_of_dvd_left hd E
    rw [show (Y*H+L)*E = b*(Y*(b+1))+(Y+R) by
      unfold row at hE
      unfold R
      linarith only [congrArg (fun t => Y*t) hE]] at h
    exact (Nat.dvd_add_right (dvd_mul_right b _)).mp h
  obtain ⟨u,hu⟩ := hd'
  have hp : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hu; omega)
  have hn : G ≤ R^2+R*u+u^2 := by
    have h := dvd_mul_of_dvd_right (hg'.trans (show H ∣ row b from ⟨_,hE⟩)) (u^2)
    rw [show u^2*row b = Y*(Y+2*R+u)+(R^2+R*u+u^2) by
      unfold row;linarith only [congrArg (fun t => t^2) hu,congrArg (fun t => t*u) hu]] at h
    exact Nat.le_of_dvd (by positivity) ((Nat.dvd_add_right (dvd_mul_of_dvd_left hg _)).mp h)
  rcases le_total c (b^3) with h|h
  · have h1 : u*c ≤ 3*Y*b^2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
      have h2 : 2*Y*b^2 ≤ 2*Y*b^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
      linarith only [hR,congrArg (fun t => t*c) hu,Nat.mul_le_mul_left Y h,h2]
    left
    linarith only [Nat.mul_le_mul_right (c^2) hn,Nat.pow_le_pow_left hR 2,
      Nat.mul_le_mul hR h1,Nat.pow_le_pow_left h1 2]
  have h1 : R*b ≤ 2*Y := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    linarith only [hR,Nat.mul_le_mul_left R h]
  have h2 : u*b ≤ 3*Y := by
    have hr := (Nat.le_mul_of_pos_right R (show 0 < b by omega)).trans h1
    linarith only [hu,hr]
  right
  linarith only [Nat.mul_le_mul_right (b^2) hn,Nat.pow_le_pow_left h1 2,
    Nat.mul_le_mul h1 h2,Nat.pow_le_pow_left h2 2]

lemma both_small {a b c q s : ℕ} (ha : 5 ≤ a) (hab : a < b) (hq : 7 ≤ q)
    (hs : 0 < s) (ht : a*b ≤ 2*s) (h : c ≤ 12*q*s*a) : Bound a b c q s := by
  have hb : 0 < b := by omega
  have h1 : a^3 ≤ 2*b^2*s^2 := by
    have h2 := (Nat.le_mul_of_pos_right a (show 0 < b by omega)).trans ht
    have h3 : a ≤ 2*s^2 := h2.trans (Nat.mul_le_mul_left 2 (by nlinarith))
    linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left hab.le 2) h3]
  have h2 : 12^5*2 < 128*q^23 :=
    lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 23))
  unfold Bound
  linarith only [Nat.pow_le_pow_left h 5,Nat.mul_le_mul_left (12^5*q^5*s^5*a^2) h1,
    Nat.mul_lt_mul_of_pos_right h2 (show 0 < q^5*s^7*a^2*b^2 by positivity)]

lemma both_low {a b c q s Y H : ℕ} (ha : 5 ≤ a) (hab : a < b) (hq : 7 ≤ q)
    (hs : 0 < s) (ht : a*b ≤ 2*s) (hy : Y*b ≤ 4*q*s*a)
    (hb5 : b^5 ≤ 2*80^4*q^4*s^4) (hc : c ≤ Y*H)
    (h : Y*c^2 ≤ 19*Y^2*b^4 ∨ H*c^2 ≤ 19*Y^2*b^4) (hY : 0 < Y) :
    Bound a b c q s := by
  have hb : 0 < b := by omega
  unfold Bound
  rcases h with h|h
  · have h1 : c^2 ≤ 76*q*s*a*b^3 := by
      apply Nat.le_of_mul_le_mul_left _ hY
      linarith only [h,Nat.mul_le_mul_left (19*Y*b^3) hy]
    have h2 : a*b^11 ≤ 8*80^8*q^8*s^9 := by
      linarith only [Nat.mul_le_mul ht (Nat.pow_le_pow_left hb5 2)]
    have h3 : 76^5*8*80^8 < 128^2*q^43 :=
      lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 43))
    by_contra! bad
    linarith only [Nat.pow_le_pow_left h1 5,Nat.mul_le_mul_left (76^5*q^5*s^5*a^4*b^4) h2,
      Nat.mul_lt_mul_of_pos_right h3 (show 0 < q^13*s^14*a^4*b^4 by positivity),
      Nat.pow_le_pow_left bad 2]
  have h1 : c^3 ≤ 19*4^3*q^3*s^3*a^3*b := by
    linarith only [Nat.mul_le_mul_right (c^2) hc,Nat.mul_le_mul_left Y h,
      Nat.mul_le_mul_right (19*b) (Nat.pow_le_pow_left hy 3)]
  have ha2 : a^2 ≤ 2*s := by linarith only [ht,Nat.mul_le_mul_left a hab.le]
  have h2 : a^9 ≤ 16*s^6*b := by
    linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left ha2 4) hab.le,
      Nat.mul_le_mul_right (16*b) (Nat.pow_le_pow_right hs (by decide : 4 ≤ 6))]
  have h3 : (19*4^3)^5*16 < 128^3*q^69 :=
    lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 69))
  by_contra! bad
  linarith only [Nat.pow_le_pow_left h1 5,
    Nat.mul_le_mul_left ((19*4^3)^5*q^15*s^15*a^6*b^5) h2,
    Nat.mul_lt_mul_of_pos_right h3 (show 0 < q^15*s^21*a^6*b^6 by positivity),
    Nat.pow_le_pow_left bad 3]

lemma both_high {a b c q s Y H : ℕ} (ha : 5 ≤ a) (hb : 7 ≤ b) (hq : 7 ≤ q)
    (hs : 0 < s) (hy : Y*b ≤ 4*q*s*a) (hz : Y*a ≤ 6*q*s) (hH : H ≤ 2*b^2)
    (hc : c ≤ Y*H) (h : Y*b^2 ≤ 19*Y^2 ∨ H*b^2 ≤ 19*Y^2) (hY : 0 < Y) :
    Bound a b c q s := by
  unfold Bound
  rcases h with h|h
  · have h1 : b^2 ≤ 19*Y := by
      apply Nat.le_of_mul_le_mul_left _ hY
      linarith only [h]
    have h2 : Y^2*b ≤ 24*q^2*s^2 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
      linarith only [Nat.mul_le_mul hy hz]
    have h3 : b^5 ≤ 19^2*24*q^2*s^2 := by
      linarith only [Nat.mul_le_mul_right b (Nat.pow_le_pow_left h1 2),
        Nat.mul_le_mul_left (19^2) h2]
    have h4 : c ≤ 2*Y*b^2 := by linarith only [hc,Nat.mul_le_mul_left Y hH]
    have h5 : 32*24^2*4*19^2*24 < 128*q^21*a :=
      lt_of_lt_of_le (by decide)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21)) ha)
    linarith only [Nat.pow_le_pow_left h4 5,Nat.mul_le_mul_left (32*b^2)
      (Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) (Nat.mul_le_mul hy h3)),
      Nat.mul_lt_mul_of_pos_right h5 (show 0 < q^7*s^7*a*b^2 by positivity)]
  have h1 : H^5 ≤ 19*16*Y^2*b^6 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    linarith only [Nat.mul_le_mul h (Nat.pow_le_pow_left hH 4)]
  have h2 : 19*16*4^4*6^3 < 128*q^21*a :=
    lt_of_lt_of_le (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21)) ha)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ a^3 by omega)
  linarith only [Nat.mul_le_mul_right (a^3) (Nat.pow_le_pow_left hc 5),
    Nat.mul_le_mul_left (Y^5*a^3) h1,
    Nat.mul_le_mul_left (19*16*b^2) (Nat.mul_le_mul (Nat.pow_le_pow_left hy 4) (Nat.pow_le_pow_left hz 3)),
    Nat.mul_lt_mul_of_pos_right h2 (show 0 < q^7*s^7*a^4*b^2 by positivity)]

lemma Data.tail_source_fifth (d : Data a b c q e s) (hc : c ∣ sig (q^e)) {z : ℕ} (pz : z.Prime) (hT : z ∣ sig s) :
    z^5 ≤ 2*80^4*q^4*s^4 := by
  obtain ⟨p,hp,hd⟩ := small_source pz d.ps hT
  have pp := Nat.prime_of_mem_primeFactors hp
  have h3 := odd_prime_ge_three pp (d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨hpa,hk4⟩ := d.small p hp
  have hX := (hpa.trans d.ab).trans (d.bc.trans ((Nat.le_of_dvd
    (sig_pos (pow_pos d.pq.pos e)) hc).trans_lt d.size_S))
  have hbound := d.small_prime_gap hp hX
  let k := s.factorization p
  let r := s/p^k
  have hk : 0 < k := (pp.pow_dvd_iff_le_factorization d.ps.ne').mp
    (show p^1 ∣ s by simpa using Nat.dvd_of_mem_primeFactors hp)
  have hs : r*p^k = s := Nat.div_mul_cancel (Nat.ordProj_dvd s p)
  have hb' : z ≤ 2*p^k := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    have hu := (sig_pp_bounds pp h3 hk).2
    linarith [Nat.mul_le_mul_left p (Nat.le_of_dvd (sig_pos (pow_pos pp.pos k)) hd),
      Nat.mul_le_mul_right (p^k) (show p+2 ≤ 2*p by omega)]
  have hbp : z*p ≤ 80*q*s := by
    change p ≤ 40*q*r at hbound
    linarith only [Nat.mul_le_mul hb' hbound,congrArg (fun t => 80*q*t) hs]
  have hb4 : z ≤ 2*p^4 := hb'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hk4))
  linarith only [Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbp 4),Nat.mul_le_mul_left (z^4) hb4]

theorem Data.both_tail (d : Data a b c q e s) (hc : c ∣ sig (q^e))
    (haT : a ∣ sig s) (hbT : b ∣ sig s) : Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  have hab := d.ab
  have ha := d.a5
  have hb := d.b7
  have ht0 := sig_pos d.ps
  have hA : 0 < row a := by unfold row;omega
  have hB : 0 < row b := by unfold row;omega
  have hAB := (Nat.coprime_primes d.pa d.pb).mpr hab.ne
  have hqA := (Nat.coprime_primes d.pa d.pq).mpr d.qa.ne'
  have hqB := (Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne'
  have hdiv := hAB.mul_dvd_of_dvd_of_dvd haT hbT
  have ht := (Nat.le_of_dvd ht0 hdiv).trans d.size_sig.le
  let W := weight q s
  let x := q^(row a).factorization q
  let H := q^(row b).factorization q
  let Y := W*x
  have hw : 0 < W := d.weight_pos
  have hx : 0 < x := pow_pos d.pq.pos _
  have hy : 0 < Y := Nat.mul_pos hw hx
  have hxd : x ∣ row a := Nat.ordProj_dvd _ _
  have hHd : H ∣ row b := Nat.ordProj_dvd _ _
  have hx2 := (Nat.le_of_dvd hA hxd).trans (row_bound (by omega)).le
  have hH2 := (Nat.le_of_dvd hB hHd).trans (row_bound (by omega)).le
  have hw1 : a*b*W ≤ 2*q*s := by
    have h1 := (Nat.le_of_dvd ht0 (((hqA.mul_left hqB).pow_right _).mul_dvd_of_dvd_of_dvd
      hdiv (Nat.ordProj_dvd (sig s) q))).trans d.size_sig.le
    unfold W weight tailQ
    linarith only [Nat.mul_le_mul_left q h1]
  have hy1 : Y*b ≤ 4*q*s*a := by
    apply Nat.le_of_mul_le_mul_left _ d.pa.pos
    unfold Y
    linarith only [Nat.mul_le_mul hw1 hx2]
  have hload : q^(loadQ a b q s+1) = Y*H := d.load_mul
  have hc1 := d.c_load hc
  rw [hload] at hc1
  have hsmall : ¬ c ≤ 12*q*s*a := fun h => bad (both_small ha hab hq d.ps ht h)
  have hSC : b ∣ sig (q^e)*((c+1)/2) := by
    by_contra hh
    have hb' : b^2 ∣ sig s*row a := by
      apply ((d.pb.coprime_iff_not_dvd.mpr hh).pow_left 2).dvd_of_dvd_mul_left
      rw [show sig (q^e)*((c+1)/2)*(sig s*row a) =
          sig (q^e)*sig s*row a*((c+1)/2) by ring]
      exact d.bsq
    have hd := (hAB.pow_right 2).mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left haT (row a)) hb'
    have hd' : q^((sig s).factorization q+(row a).factorization q) ∣ sig s*row a := by
      rw [pow_add]
      exact mul_dvd_mul (Nat.ordProj_dvd _ _) hxd
    have ht' := Nat.le_of_dvd (Nat.mul_pos ht0 hA)
      (((hqA.mul_left (hqB.pow_left 2)).pow_right _).mul_dvd_of_dvd_of_dvd hd hd')
    have h1 : a*b^2*Y ≤ 4*q*s*a^2 := by
      rw [pow_add] at ht'
      unfold Y W weight tailQ x
      linarith only [Nat.mul_le_mul_left q ht',
        Nat.mul_le_mul_left q (Nat.mul_le_mul d.size_sig.le (row_bound (a := a) (by omega)).le)]
    apply hsmall
    apply Nat.le_of_mul_le_mul_left _ d.pa.pos
    linarith only [Nat.mul_le_mul_left a hc1, Nat.mul_le_mul_left (a*Y) hH2,h1,
      Nat.zero_le (q*s*a^2)]
  have hx' : x ≤ 3*b := by
    rcases le_total ((row a).factorization q) ((row b).factorization q) with h|h
    · exact common_row_bound hab d.pq hq hxd ((pow_dvd_pow q h).trans hHd)
    have hH := common_row_bound hab d.pq hq ((pow_dvd_pow q h).trans hxd) hHd
    change H ≤ 3*b at hH
    exfalso
    apply hsmall
    linarith only [hc1,Nat.mul_le_mul_left Y hH,hy1]
  have hz : Y*a ≤ 6*q*s := by
    apply Nat.le_of_mul_le_mul_right _ d.pb.pos
    unfold Y
    linarith only [Nat.mul_le_mul hw1 hx']
  obtain ⟨L,_,hl,hr⟩ := d.return_divisor hc
  rw [hload] at hl hr
  have hreturn := hr b (hqB.mul_right ((Nat.coprime_primes d.pb d.pc).mpr d.bc.ne)) hSC
  have hchain : Y ∣ H ∨ H ∣ Y := by
    have hY : Y = q^(((sig s).factorization q+1)+(row a).factorization q) := by
      rw [pow_add,pow_succ']
    rw [hY]
    unfold H
    exact (le_total _ _).imp (pow_dvd_pow q) (pow_dvd_pow q)
  apply bad
  rcases hchain with hd|hd
  · rcases return_single hb hy hl hreturn hHd (dvd_refl Y) hd with h|h
    · exact both_low ha hab hq d.ps ht hy1 (d.tail_source_fifth hc d.pb hbT) hc1 (.inl h) hy
    exact both_high ha hb hq d.ps hy1 hz hH2 hc1 (.inl h) hy
  rcases return_single hb hy hl hreturn hHd hd (dvd_refl H) with h|h
  · exact both_low ha hab hq d.ps ht hy1 (d.tail_source_fifth hc d.pb hbT) hc1 (.inr h) hy
  exact both_high ha hb hq d.ps hy1 hz hH2 hc1 (.inr h) hy

lemma Data.small_tail_cost (d : Data a b c q e s) (hq : 7 ≤ q)
    (hc : c ≤ 12*q*s*b) (hb : b^3 ≤ 32*a^2*s^2) : Bound a b c q s := by
  have hz : 12^5*32 < 128*q^23 :=
    lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 23))
  have ha0 := d.pa.pos
  have hb0 := d.pb.pos
  have hs := d.ps
  unfold Bound
  linarith only [Nat.pow_le_pow_left hc 5,Nat.mul_le_mul_left (12^5*q^5*s^5*b^2) hb,
    Nat.mul_lt_mul_of_pos_right hz (show 0 < q^5*s^7*a^2*b^2 by positivity)]

lemma Data.b2_from_tail (d : Data a b c q e s) (hc : c ∣ sig (q^e))
    (ht : b^2 ∣ sig s) : Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  have ha := d.a5
  have hb := d.b7
  have hab := d.ab
  have ht0 := sig_pos d.ps
  have hb1 := (Nat.le_of_dvd ht0 ht).trans d.size_sig.le
  have hb3 : b^3 ≤ 32*a^2*s^2 := by
    have h : 4 ≤ 32*a^2 := by nlinarith
    linarith only [Nat.pow_le_pow_right (show 0 < b by omega) (show 3 ≤ 4 by decide),
      Nat.pow_le_pow_left hb1 2,Nat.mul_le_mul_right (s^2) h]
  have hcop := (Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne'
  have hw := (Nat.le_of_dvd ht0 (((hcop.pow_left 2).pow_right _).mul_dvd_of_dvd_of_dvd ht
    (Nat.ordProj_dvd (sig s) q))).trans d.size_sig.le
  have hx := Nat.ordProj_dvd (row a) q
  have hy := Nat.ordProj_dvd (row b) q
  have hab2 : row a ≤ 2*b^2 := by unfold row; nlinarith
  have hxy : q^(row a).factorization q*q^(row b).factorization q ≤ 6*b^3 := by
    rcases le_total ((row a).factorization q) ((row b).factorization q) with h|h
    · have h1 := common_row_bound hab d.pq hq hx ((pow_dvd_pow q h).trans hy)
      have h2 := (Nat.le_of_dvd (show 0 < row b by unfold row;omega) hy).trans
        (row_bound (by omega)).le
      linarith only [Nat.mul_le_mul h1 h2]
    have h1 := common_row_bound hab d.pq hq ((pow_dvd_pow q h).trans hx) hy
    have h2 := (Nat.le_of_dvd (show 0 < row a by unfold row;omega) hx).trans hab2
    linarith only [Nat.mul_le_mul h2 h1]
  have hc1 := d.c_load hc
  rw [d.load_mul] at hc1
  apply bad
  apply d.small_tail_cost hq _ hb3
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
  linarith only [Nat.mul_le_mul_left (b^2) hc1,Nat.mul_le_mul_left q (Nat.mul_le_mul hw hxy)]

lemma Data.a2_from_tail (d : Data a b c q e s) (hc : c ∣ sig (q^e))
    (ht : a^2 ∣ sig s) : Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  have ha := d.a5
  have hb := d.b7
  have ht0 := sig_pos d.ps
  have ha1 := (Nat.le_of_dvd ht0 ht).trans d.size_sig.le
  have hcop := (Nat.coprime_primes d.pa d.pq).mpr d.qa.ne'
  have hw := (Nat.le_of_dvd ht0 (((hcop.pow_left 2).pow_right _).mul_dvd_of_dvd_of_dvd ht
    (Nat.ordProj_dvd (sig s) q))).trans d.size_sig.le
  let Y := weight q s * q^(row a).factorization q
  let H := q^(row b).factorization q
  have he : q^(loadQ a b q s+1) = Y*H := d.load_mul
  have hx := Nat.ordProj_dvd (row a) q
  have hA : 0 < row a := by unfold row;omega
  have hB : 0 < row b := by unfold row;omega
  have hu := (row_bound (a := a) (by omega)).le
  have hbt : ¬ b ∣ sig s := fun h => bad (d.both_tail hc
    ((dvd_pow_self a (by decide : 2 ≠ 0)).trans ht) h)
  by_cases hba : b ∣ row a
  · have hbx := (Nat.le_of_dvd hA (((Nat.coprime_primes d.pb d.pq).mpr
        (d.qa.trans d.ab).ne').pow_right _ |>.mul_dvd_of_dvd_of_dvd hba hx)).trans hu
    have hy : Y*b ≤ 4*q*s := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
      unfold Y weight tailQ
      linarith only [Nat.mul_le_mul_left q (Nat.mul_le_mul hw hbx)]
    have hH : H ≤ 2*b^2 := (Nat.le_of_dvd hB (Nat.ordProj_dvd _ _)).trans
      (row_bound (by omega)).le
    have hc1 := d.c_load hc
    rw [he] at hc1
    have hb1 := (Nat.le_of_dvd hA hba).trans hu
    have hb2 : b ≤ 4*s := by omega
    apply bad
    apply d.small_tail_cost hq
    · linarith only [hc1,Nat.mul_le_mul_left Y hH,Nat.mul_le_mul_left b hy,Nat.zero_le (q*s*b)]
    linarith only [Nat.mul_le_mul hb1 (Nat.pow_le_pow_left hb2 2)]
  have hy : Y ≤ 4*q*s := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    unfold Y weight tailQ
    linarith only [Nat.mul_le_mul_left q (Nat.mul_le_mul hw ((Nat.le_of_dvd hA hx).trans hu))]
  have hb2 : b^2 ∣ sig (q^e)*((c+1)/2) := by
    apply (((d.pb.coprime_iff_not_dvd.mpr hbt).mul_right
      (d.pb.coprime_iff_not_dvd.mpr hba)).pow_left 2).dvd_of_dvd_mul_right
    rw [show sig (q^e)*((c+1)/2)*(sig s*row a) =
      sig (q^e)*sig s*row a*((c+1)/2) by ring]
    exact d.bsq
  have hcop' := (((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne').mul_right
    ((Nat.coprime_primes d.pb d.pc).mpr d.bc.ne)).pow_left 2
  have hp : ∃ i, Y = q^i := by
    refine ⟨(sig s).factorization q + 1 + (row a).factorization q,?_⟩
    rw [pow_add,pow_succ']
  have hcost := d.return_cost hc hb d.bc.le hcop' hb2 (Nat.ordProj_dvd (row b) q) ⟨_,rfl⟩ hp he
  have hz : 33000000*4^7 < 128*a^2*q^21 := lt_of_lt_of_le (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)) (Nat.pow_le_pow_left hq 21))
  have hs := d.ps
  apply bad
  unfold Bound
  linarith only [hcost,Nat.mul_le_mul_left (33000000*b^2) (Nat.pow_le_pow_left hy 7),
    Nat.mul_lt_mul_of_pos_right hz (show 0 < q^7*s^7*b^2 by positivity)]

lemma Data.a_tail_bound (d : Data a b c q e s) (bad : ¬Bound a b c q s)
    (hc : c ∣ sig (q^e)) (hat : ¬ a ∣ sig s) (hbt : ¬ b ∣ sig s) :
    a ≤ 4*tailQ q s := by
  have hq := d.large_q bad
  have h10 : 10 ≤ a := by
    have hqa := odd_lt_add_two d.oq d.oa d.qa
    have hne : a ≠ 9 := by
      intro h
      exact (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
    omega
  have hct : ¬ c ∣ sig s := fun ht => bad (d.from_s ht)
  have hx := (d.ab.trans d.bc).trans ((Nat.le_of_dvd
    (sig_pos (pow_pos d.pq.pos e)) hc).trans_lt d.size_S)
  have hbig : 2*q^6*s < c := lt_of_not_ge (fun h => bad (d.small_c h))
  have hc1 : 100*a ≤ c := by
    have h : 2000 ≤ 2*q^5 := le_trans (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 5))
    linarith only [Nat.mul_le_mul_right (q*s) h,hbig,d.size_a_all]
  obtain ⟨j,_,_,_,hj,he⟩ := d.gap_eq_floor hat hbt hct hx
  let W := weight q s
  let P := row a * row b * (c+1)
  let M := a^2*b^2*c
  let Z := q^(e+1)
  have hab := d.ab
  have hM : 0 < M := by unfold M;have := d.pc.pos;have := d.pb.pos;positivity
  have h1 : ∀ x : ℕ, a ≤ x → 10*a*row x ≤ (10*a+11)*x^2 := by
    intro x h
    unfold row
    nlinarith [Nat.mul_le_mul_right (x+1) h]
  have ht := Nat.mul_le_mul (Nat.mul_le_mul (h1 a le_rfl) (h1 b hab.le))
    (show 100*a*(c+1) ≤ (100*a+1)*c by linarith only [hc1])
  have hz : 2*(10*a+11)^2*(100*a+1) ≤ (2*a+5)*10000*a^2 := by nlinarith
  have hp : 2*a*P ≤ (2*a+5)*M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10000*a^2 by positivity)
    unfold M P
    linarith only [Nat.mul_le_mul_right (a^2*b^2*c) hz,ht]
  have hu : (W+j)*M ≤ W*P := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Z from pow_pos d.pq.pos _)
    change W*P*Z = (W+j)*M*Z+W*P at he
    linarith only [he,Nat.zero_le (W*P)]
  have haj : 2*a*j ≤ 5*W := by
    apply Nat.le_of_mul_le_mul_right _ hM
    linarith only [Nat.mul_le_mul_left W hp,Nat.mul_le_mul_left (2*a) hu]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  unfold W weight at haj
  linarith only [haj,Nat.mul_le_mul_left a (show 5*q ≤ 8*j by omega)]

lemma Data.empty_tail_charge (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (hat : ¬ a ∣ sig s) (hbt : ¬ b ∣ sig s) :
    q^5*s^7 < (tailQ q s)^19 := by
  let Q := tailQ q s
  let Y := weight q s * q^(row a).factorization q
  let H := q^(row b).factorization q
  have hq := d.large_q bad
  have hb := d.b7
  have ha : a ≤ 4*Q := d.a_tail_bound bad hc hat hbt
  have h10 : 10 ≤ a := by
    have hqa := odd_lt_add_two d.oq d.oa d.qa
    have hne : a ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ d.pa)
    omega
  have hA : 0 < row a := by unfold row;omega
  have hB : 0 < row b := by unfold row;omega
  have he : q^(loadQ a b q s+1) = Y*H := d.load_mul
  have hcost : c^5 ≤ 128*q^23*a^2*b^2*Q^19 := by
    by_cases hba : b ∣ row a
    · have h1 := (Nat.le_of_dvd hA (((Nat.coprime_primes d.pb d.pq).mpr
          (d.qa.trans d.ab).ne').pow_right _ |>.mul_dvd_of_dvd_of_dvd hba
          (Nat.ordProj_dvd (row a) q))).trans (row_bound (by omega)).le
      have h2 : H ≤ 2*b^2 :=
        (Nat.le_of_dvd hB (Nat.ordProj_dvd _ _)).trans (row_bound (by omega)).le
      have h3 : c ≤ 4*q*Q*a^2*b := by
        apply Nat.le_of_mul_le_mul_left _ d.pb.pos
        have h := d.c_load hc
        rw [he] at h
        unfold Y weight at h
        unfold Q
        linarith only [Nat.mul_le_mul_left b h,
          Nat.mul_le_mul_left (q*tailQ q s) (Nat.mul_le_mul h1 h2)]
      have h4 := (Nat.le_of_dvd hA hba).trans (row_bound (by omega)).le
      have h5 : 4^5*8*4^14 ≤ 128*q^18 :=
        le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 18))
      linarith only [Nat.pow_le_pow_left h3 5,
        Nat.mul_le_mul_left (4^5*q^5*Q^5*a^10*b^2) (Nat.pow_le_pow_left h4 3),
        Nat.mul_le_mul_left (4^5*8*q^5*Q^5*a^2*b^2) (Nat.pow_le_pow_left ha 14),
        Nat.mul_le_mul_right (q^5*a^2*b^2*Q^19) h5]
    have hb2 : b^2 ∣ sig (q^e)*((c+1)/2) := by
      apply (((d.pb.coprime_iff_not_dvd.mpr hbt).mul_right
        (d.pb.coprime_iff_not_dvd.mpr hba)).pow_left 2).dvd_of_dvd_mul_right
      rw [show sig (q^e)*((c+1)/2)*(sig s*row a) =
        sig (q^e)*sig s*row a*((c+1)/2) by ring]
      exact d.bsq
    have hcop := (((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne').mul_right
      ((Nat.coprime_primes d.pb d.pc).mpr d.bc.ne)).pow_left 2
    have hp : ∃ i, Y = q^i := by
      refine ⟨(sig s).factorization q + 1 + (row a).factorization q,?_⟩
      rw [pow_add,pow_succ']
    have h1 := d.return_cost hc hb d.bc.le hcop hb2 (Nat.ordProj_dvd (row b) q) ⟨_,rfl⟩ hp he
    have h2 : 5*Y ≤ 6*q*Q*a^2 := by
      have h3 : 5*q^(row a).factorization q ≤ 6*a^2 :=
        (Nat.mul_le_mul_left _ (Nat.le_of_dvd hA (Nat.ordProj_dvd _ _))).trans
          (by unfold row; nlinarith)
      unfold Y weight Q
      linarith only [Nat.mul_le_mul_left (q*tailQ q s) h3]
    have h3 : 33000000*6^7*4^12 ≤ 128*5^7*q^16 :=
      le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 16))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 5^7 by decide)
    linarith only [Nat.mul_le_mul_left (5^7) h1,
      Nat.mul_le_mul_left (33000000*b^2) (Nat.pow_le_pow_left h2 7),
      Nat.mul_le_mul_left (33000000*6^7*b^2*q^7*Q^7*a^2) (Nat.pow_le_pow_left ha 12),
      Nat.mul_le_mul_right (q^7*a^2*b^2*Q^19) h3]
  by_contra! hlim
  change Q^19 ≤ q^5*s^7 at hlim
  have hlt : c^5 < 128*q^23*a^2*b^2*Q^19 ∨ c^5 = 128*q^23*a^2*b^2*Q^19 :=
    lt_or_eq_of_le hcost
  have hodd : Odd (c^5) := d.oc.pow
  have heven : Even (128*q^23*a^2*b^2*Q^19) :=
    ((((show Even 128 by decide).mul_right _).mul_right _).mul_right _).mul_right _
  have hstrict := hlt.resolve_right (fun h => (Nat.not_even_iff_odd.mpr hodd) (h.symm ▸ heven))
  apply bad
  unfold Bound
  linarith only [hstrict,Nat.mul_le_mul_left (128*q^23*a^2*b^2) hlim]

lemma cap_b_source {a b c q s Q x y : ℕ} (hq : 7 ≤ q) (hs : 0 < s) (ha : 0 < a)
    (hab : a < b) (hQ : 0 < Q) (hc : c ≤ q*Q*x*y) (ht : Q*b ≤ 2*s)
    (hx : x^10 ≤ q^5*a^11) (hy : y^10 ≤ q^5*b^11) :
    Bound a b c q s := by
  have hb := ha.trans hab
  have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left ht 50)
    (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left b hQ).trans ht) 20)
  have h2 : Q^50*a^35*b^35 ≤ 2^70*s^70 := by
    linarith only [h1,Nat.mul_le_mul_left (Q^50*b^35) (Nat.pow_le_pow_left hab.le 35)]
  have h3 : 2^70 < 128^10*q^180 :=
    lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 180))
  unfold Bound
  by_contra! hbad
  linarith only [Nat.pow_le_pow_left hc 50,Nat.mul_le_mul_left (q^50*Q^50)
    (Nat.pow_le_pow_left (Nat.mul_le_mul hx hy) 5),
    Nat.mul_le_mul_left (q^100*a^20*b^20) h2,
    Nat.mul_lt_mul_of_pos_right h3 (show 0 < q^100*a^20*b^20*s^70 by positivity),
    Nat.pow_le_pow_left hbad 10]

lemma simple_tail_powers {q s Q a : ℕ} (hq : 7 ≤ q) (hs : 0 < s) (hQ : 0 < Q)
    (ht : Q ≤ 2*s) (h : Q^20 ≤ q^11*s^11) (ha : Q*a ≤ 2*s ∨ a ≤ 4*Q) :
    Q^70*a^57 ≤ 4^57*q^70*s^70 ∧ Q^50*a^65 ≤ 4^65*q^70*s^70 := by
  have h7 : Q^7 ≤ q^4*s^4 := by
    by_contra! hbad
    have hz : 2 ≤ q := by omega
    linarith only [Nat.pow_lt_pow_left hbad (by decide : 3 ≠ 0),Nat.mul_le_mul h ht,
      Nat.mul_le_mul_right (q^11*s^12) hz]
  have h127 : Q^127 ≤ q^70*s^70 := by
    linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h 6) h7]
  rcases ha with h|h
  · constructor
    · have hc : 2^70 ≤ 4^57*q^70 :=
        le_trans (by decide) (Nat.le_mul_of_pos_right (4^57) (pow_pos (show 0 < q by omega) _))
      linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left ht 13) (Nat.pow_le_pow_left h 57),
        Nat.mul_le_mul_right (s^70) hc]
    · have hc : 2^65 ≤ 4^65*q^70 :=
        le_trans (by decide) (Nat.le_mul_of_pos_right (4^65) (pow_pos (show 0 < q by omega) _))
      have ha' := (Nat.le_mul_of_pos_left a hQ).trans h
      linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h 50) (Nat.pow_le_pow_left ha' 15),
        Nat.mul_le_mul hc (Nat.pow_le_pow_right hs (by decide : 65 ≤ 70))]
  constructor
  · linarith only [Nat.mul_le_mul_left (Q^70) (Nat.pow_le_pow_left h 57),
      Nat.mul_le_mul_left (4^57) h127]
  · have h115 := (Nat.pow_le_pow_right hQ (show 115 ≤ 127 by decide)).trans h127
    linarith only [Nat.mul_le_mul_left (Q^50) (Nat.pow_le_pow_left h 65),
      Nat.mul_le_mul_left (4^65) h115]

lemma simple_a_row {a b c q s Q x y : ℕ} (hq : 7 ≤ q) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hc : c ≤ q*Q*x*y)
    (haQ : Q^50*a^65 ≤ 4^65*q^140*s^70) (hx : b*x ≤ 2*a^2)
    (hy : y^10 ≤ q^5*b^11) : Bound a b c q s := by
  have h1 : c*b ≤ 2*q*Q*a^2*y := by
    linarith only [Nat.mul_le_mul_right b hc,Nat.mul_le_mul_left (q*Q*y) hx]
  have h2 : 2^50*4^65 < 128^10*q^65 :=
    lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 65))
  have h3 : 2^50*4^65*a^15 ≤ 2^50*4^65*b^15 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le 15)
  unfold Bound
  by_contra! hbad
  linarith only [Nat.pow_le_pow_left h1 50,
    Nat.mul_le_mul_left (2^50*q^50*Q^50*a^100) (Nat.pow_le_pow_left hy 5),
    Nat.mul_le_mul_left (2^50*q^75*a^35*b^55) haQ,
    Nat.mul_le_mul_right (q^215*a^20*b^55*s^70) h3,
    Nat.mul_lt_mul_of_pos_right h2 (show 0 < q^215*a^20*b^70*s^70 by positivity),
    Nat.mul_le_mul_right (b^50) (Nat.pow_le_pow_left hbad 10)]

lemma simple_return {a b c q s Q x t : ℕ} (hq : 7 ≤ q) (hs : 0 < s)
    (hb : 0 < b) (hc : c^5 ≤ 33000000*b^2*(q*Q*x)^7)
    (haQ : Q^70*a^57 ≤ 4^57*t^70*s^70)
    (hx : 33000000^10*4^57*t^70*x^70 < 128^10*q^210*a^77) :
    Bound a b c q s := by
  unfold Bound
  by_contra! hbad
  linarith only [Nat.mul_le_mul_right (a^57) (Nat.pow_le_pow_left hc 10),
    Nat.mul_le_mul_left (33000000^10*b^20*q^70*x^70) haQ,
    Nat.mul_lt_mul_of_pos_right hx (show 0 < q^70*b^20*s^70 by positivity),
    Nat.mul_le_mul_right (a^57) (Nat.pow_le_pow_left hbad 10)]

theorem Data.general_cap {t : ℕ} (d : Data a b c q e s)
    (ht7 : 7 ≤ t) (htq : t ≤ q^2) (htc : 7^24*t^11 ≤ q^36)
    (ht : (tailQ q s)^20 ≤ t^11*s^11)
    (hx1 : 33000000^10*4^57*t^70*(q^(row a).factorization q)^70 < 128^10*q^210*a^77)
    (hx : (q^(row a).factorization q)^10 ≤ q^5*a^11)
    (hy : b ∣ sig s ∨ b ∣ row a → (q^(row b).factorization q)^10 ≤ q^5*b^11) : Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  have hQ : 0 < tailQ q s := pow_pos d.pq.pos _
  have ht0 := sig_pos d.ps
  have h0 : tailQ q s ≤ 2*s := (Nat.le_of_dvd ht0 (Nat.ordProj_dvd _ _)).trans d.size_sig.le
  have hc : c ∣ sig (q^e) := by
    rcases d.necessary bad with h|h
    · exact h.1
    have hlim := (d.row_precise bad h.1).2.2.2
    exfalso
    linarith only [Nat.pow_lt_pow_left hlim (by decide : 2 ≠ 0),Nat.mul_le_mul_left (7^24) ht,
      Nat.mul_le_mul htc (Nat.pow_le_pow_right d.ps (show 11 ≤ 14 by decide))]
  have hc1 := d.c_load hc
  rw [d.load_mul] at hc1
  have ht1 : ∀ p : ℕ, p.Prime → q < p → p ∣ sig s → tailQ q s*p ≤ 2*s := by
    intro p hp hqp hpt
    have hcop := ((Nat.coprime_primes d.pq hp).mpr hqp.ne).pow_left ((sig s).factorization q)
    exact (Nat.le_of_dvd ht0 (hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd _ _) hpt)).trans
      d.size_sig.le
  by_cases hbt : b ∣ sig s
  · exact bad (cap_b_source hq d.ps d.pa.pos d.ab hQ hc1
      (ht1 b d.pb (d.qa.trans d.ab) hbt) hx (hy (.inl hbt)))
  have haQ : tailQ q s*a ≤ 2*s ∨ a ≤ 4*tailQ q s := by
    by_cases hat : a ∣ sig s
    · exact .inl (ht1 a d.pa d.qa hat)
    exact .inr (d.a_tail_bound bad hc hat hbt)
  obtain ⟨hcA,hcB⟩ := simple_tail_powers ht7 d.ps hQ h0 ht haQ
  have hcB' : (tailQ q s)^50*a^65 ≤ 4^65*q^140*s^70 := by
    linarith only [hcB,Nat.mul_le_mul_right (4^65*s^70) (Nat.pow_le_pow_left htq 70)]
  by_cases hba : b ∣ row a
  · have ha := d.a5
    have hbx := (Nat.le_of_dvd (show 0 < row a by unfold row;omega)
      (((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne').pow_right _
        |>.mul_dvd_of_dvd_of_dvd hba (Nat.ordProj_dvd (row a) q))).trans (row_bound (by omega)).le
    exact bad (simple_a_row hq d.ps d.pa.pos d.pb.pos d.ab hc1 hcB' hbx (hy (.inr hba)))
  have hb2 : b^2 ∣ sig (q^e)*((c+1)/2) := by
    apply (((d.pb.coprime_iff_not_dvd.mpr hbt).mul_right
      (d.pb.coprime_iff_not_dvd.mpr hba)).pow_left 2).dvd_of_dvd_mul_right
    rw [show sig (q^e)*((c+1)/2)*(sig s*row a) =
      sig (q^e)*sig s*row a*((c+1)/2) by ring]
    exact d.bsq
  have hcop := (((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne').mul_right
    ((Nat.coprime_primes d.pb d.pc).mpr d.bc.ne)).pow_left 2
  have hp : ∃ i, q*tailQ q s*q^(row a).factorization q = q^i := by
    refine ⟨(sig s).factorization q + 1 + (row a).factorization q,?_⟩
    rw [pow_add,pow_succ']
  have h1 := d.return_cost hc d.b7 d.bc.le hcop hb2 (Nat.ordProj_dvd (row b) q)
    ⟨_,rfl⟩ hp d.load_mul
  exact bad (simple_return hq d.ps d.pb.pos h1 hcA hx1)

theorem Data.two_cap (d : Data a b c q e s) (hq : 7 ≤ q)
    (ht : (tailQ q s)^20 ≤ q^11*s^11 ∨ (31 ≤ q ∧ (tailQ q s)^20 ≤ q^22*s^11))
    (hx : (q^(row a).factorization q)^10 ≤ a^11)
    (hy : b ∣ sig s ∨ b ∣ row a → (q^(row b).factorization q)^10 ≤ q^5*b^11) :
    Bound a b c q s := by
  have h2 : (q^(row a).factorization q)^10 ≤ q^5*a^11 :=
    hx.trans (Nat.le_mul_of_pos_left _ (pow_pos d.pq.pos _))
  have ha := d.pa.pos
  rcases ht with h|⟨hq1,h⟩
  · apply d.general_cap hq (by nlinarith) _ h _ h2 hy
    · have h1 : 7^24 ≤ q^25 := le_trans (by decide) (Nat.pow_le_pow_left hq 25)
      linarith only [Nat.mul_le_mul_right (q^11) h1]
    · have h1 : 33000000^10*4^57 < 128^10*q^140 :=
        lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 140))
      linarith only [Nat.mul_lt_mul_of_pos_right h1 (show 0 < q^70*a^77 by positivity),
        Nat.mul_le_mul_left (33000000^10*4^57*q^70) (Nat.pow_le_pow_left hx 7)]
  · apply d.general_cap (t := q^2) (by nlinarith) le_rfl _ _ _ h2 hy
    · have h1 : 7^24 ≤ q^14 := le_trans (by decide) (Nat.pow_le_pow_left hq1 14)
      linarith only [Nat.mul_le_mul_right (q^22) h1]
    · rw [← pow_mul q 2 11]; exact h
    · have h1 : 33000000^10*4^57 < 128^10*q^70 :=
        lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1 70))
      linarith only [Nat.mul_lt_mul_of_pos_right h1 (show 0 < q^140*a^77 by positivity),
        Nat.mul_le_mul_left (33000000^10*4^57*q^140) (Nat.pow_le_pow_left hx 7)]

theorem Data.q_cap (d : Data a b c q e s)
    (ht : (tailQ q s)^20 ≤ q^10*s^11)
    (hx : (q^(row a).factorization q)^10 ≤ q^5*a^11)
    (hy : b ∣ sig s ∨ b ∣ row a → (q^(row b).factorization q)^10 ≤ q^5*b^11) :
    Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  apply bad
  apply d.general_cap hq (by nlinarith) _ _ _ hx hy
  · have h1 : 7^24 ≤ q^25 := le_trans (by decide) (Nat.pow_le_pow_left hq 25)
    linarith only [Nat.mul_le_mul_right (q^11) h1]
  · exact ht.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right d.pq.pos (by decide)))
  · have ha := d.pa.pos
    have h1 : 33000000^10*4^57 < 128^10*q^105 :=
      lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 105))
    linarith only [Nat.mul_lt_mul_of_pos_right h1 (show 0 < q^105*a^77 by positivity),
      Nat.mul_le_mul_left (33000000^10*4^57*q^70) (Nat.pow_le_pow_left hx 7)]

def Heavy (a b q s : ℕ) : Prop :=
  q^10*s^11 < (tailQ q s)^20 ∨ q^5*a^11 < (q^(row a).factorization q)^10 ∨
    ((b ∣ sig s ∨ b ∣ row a) ∧ q^5*b^11 < (q^(row b).factorization q)^10)

lemma Data.heavy (d : Data a b c q e s) (bad : ¬ Bound a b c q s) : Heavy a b q s := by
  by_cases ht : q^10*s^11 < (tailQ q s)^20
  · exact .inl ht
  by_cases hx : q^5*a^11 < (q^(row a).factorization q)^10
  · exact .inr (.inl hx)
  right; right
  by_contra h
  exact bad (d.q_cap (le_of_not_gt ht) (le_of_not_gt hx)
    (fun hb => le_of_not_gt (fun hy => h ⟨hb,hy⟩)))

/-- An ordinary square or fourth power that supplies one copy of q. -/
lemma simple_one {p q k : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hk : 2 ≤ k)
    (hd : q ∣ sig (p^k)) : q^9 ≤ (p^k)^11 := by
  have h := Nat.le_of_dvd (sig_pos (pow_pos hp.pos k)) hd
  have he : sig (p^k)*(p-1)+1 = p^(k+1) := by
    rw [sig_pp hp]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp.pos)] using geom_sum_mul_add (p-1) (k+1)
  rw [pow_succ] at he
  have h1 : 2*q ≤ 3*p^k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt (show 1 < p by omega))
    linarith only [he,Nat.mul_le_mul_right (p-1) h,Nat.mul_le_mul_left (p^k)
      (show 2*p ≤ 3*(p-1) by omega)]
  have h2 : 9 ≤ p^k := (Nat.pow_le_pow_left h3 2).trans (Nat.pow_le_pow_right hp.pos hk)
  have h3 : 3^9 ≤ 2^9*(p^k)^2 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2))
  linarith only [Nat.pow_le_pow_left h1 9,Nat.mul_le_mul_left ((p^k)^9) h3]

lemma pair_complements {p r q : ℕ} (hp : p.Prime) (hr : r.Prime) (pq : q.Prime)
    (hpr : p < r) (hrq : r < q) (h : q ∣ sig (p^2)) (h' : q ∣ sig (r^2)) :
    p+r+1 = q := by
  have he : ∀ x : ℕ, x.Prime → sig (x^2) = row x := by
    intro x hx
    rw [sig_pp hx]
    simp [Finset.sum_range_succ,row]
    ring
  rw [he p hp] at h
  rw [he r hr] at h'
  have hd : q ∣ (r-p)*(p+r+1) := by
    have heq : row r = row p+(r-p)*(p+r+1) := by
      unfold row
      linarith only [congrArg (fun t => t*(p+r+1)) (Nat.sub_add_cancel hpr.le)]
    rw [heq] at h'
    exact (Nat.dvd_add_right h).mp h'
  have h1 := (pq.dvd_mul.mp hd).resolve_left
    (fun hh => (show r-p < q by omega).not_ge (Nat.le_of_dvd (by omega) hh))
  obtain ⟨m,hm⟩ := h1
  have : m = 1 := by
    by_contra hn
    rcases (show m=0 ∨ 2 ≤ m by omega) with h|h
    · simp [h] at hm
    · have := Nat.mul_le_mul_left q h
      omega
  simp [this] at hm
  exact hm

lemma pair_charge {p r q : ℕ} (h3 : 3 ≤ p) (ho : Odd p) (hr : r.Prime) (pq : q.Prime)
    (hq : 7 ≤ q) (hpr : p < r) (h : q ∣ row p) (he : p+r+1 = q) :
    q^29 ≤ (p*r)^22 := by
  have hq1 := Nat.le_of_dvd (show 0 < row p by unfold row; omega) h
  have hh : q^3 ≤ 3*(p*r)^2 ∧ 3^10 ≤ q*(p*r)^2 := by
    by_cases hp : p = 3
    · subst p
      have h13 := (Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime (row 3))).mp h
      change q = 13 at h13
      have hr1 : r = 9 := by omega
      exact False.elim ((by decide : ¬ Nat.Prime 9) (hr1 ▸ hr))
    have h5 : 5 ≤ p := by obtain ⟨i,hi⟩ := ho;omega
    have h7 : 7 ≤ r := by
      have hn : r ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hr)
      omega
    constructor
    · by_cases hle : p^2 ≤ r
      · have hq2 : 4*q ≤ 5*p^2 := by unfold row at hq1; nlinarith
        linarith only [Nat.pow_le_pow_left hq2 3,
          Nat.mul_le_mul_left (p^2) (Nat.pow_le_pow_left hle 2),Nat.zero_le (p^6)]
      have hs : 5*(p+1) ≤ 6*r := by omega
      have h1 : (p+r+1)^3 ≤ r^3+10*p*r^2 := by
        linarith only [Nat.mul_le_mul (show 5*(p+1) ≤ 6*p by omega)
          (Nat.pow_le_pow_left hs 2), Nat.mul_le_mul_right r
          (Nat.mul_le_mul (show 5*(p+1) ≤ 6*p by omega) hs),
          Nat.mul_le_mul_right (r^2) (show 5*(p+1) ≤ 6*p by omega),
          Nat.zero_le (p*r^2)]
      rw [← he]
      linarith only [h1,Nat.mul_le_mul_right (r^2) (show r+10*p ≤ 3*p^2 by nlinarith)]
    · by_cases hp' : p = 5
      · subst p
        have h31 := (Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime (row 5))).mp h
        change q = 31 at h31
        have hr1 : r = 25 := by omega
        exact False.elim ((by decide : ¬ Nat.Prime 25) (hr1 ▸ hr))
      have h7p : 7 ≤ p := by obtain ⟨i,hi⟩ := ho;omega
      have h9 : 9 ≤ r := by
        have hn : r ≠ 8 := fun h => (by decide : ¬ Nat.Prime 8) (h ▸ hr)
        omega
      exact (show 3^10 ≤ 17*(7*9)^2 by decide).trans
        (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.mul_le_mul h7p h9) 2))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
  linarith only [Nat.pow_le_pow_left hh.1 10,Nat.mul_le_mul_right ((p*r)^20)
    hh.2]

/-- Two distinct prime fifth roots cannot both lie below the square root of q. -/
lemma fifth_pair {p r q : ℕ} (hp : p.Prime) (hr : r.Prime) (pq : q.Prime)
    (hpr : p < r) (hrq : r^2 < q) (h : q ∣ sig (p^4)) (h' : q ∣ sig (r^4)) : False := by
  let _ : Fact q.Prime := ⟨pq⟩
  let a : ZMod q := p
  let b : ZMod q := r
  have zero : ∀ x : ℕ, x.Prime → q ∣ sig (x^4) →
      (x : ZMod q)^4+x^3+x^2+x+1 = 0 := by
    intro x hx hd
    rw [sig_pp hx] at hd
    have hd1 := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at hd1
    simp [Finset.sum_range_succ] at hd1
    rw [← hd1]
    ring
  have e1 : a^4+a^3+a^2+a+1 = 0 := zero p hp h
  have e2 : b^4+b^3+b^2+b+1 = 0 := zero r hr h'
  have he : (b-a)*(b-a^2)*(a*b-1)*(b^2-a) = 0 := by
    calc
      _ = (a*b+a^4)*(b^4+b^3+b^2+b+1)-(b^4+a*b)*(a^4+a^3+a^2+a+1) := by ring
      _ = 0 := by rw [e1,e2];ring
  have cast : ∀ x y : ℕ, x < q → y < q → (x : ZMod q) = y → x = y := by
    intro x y hx hy he
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using
      congrArg ZMod.val he
  have hp1 := hp.two_le
  have hr1 := hr.two_le
  have h1 : r < q := by nlinarith
  have h2 : p < q := by omega
  have h3 : p^2 < q := by nlinarith
  have h4 : p*r < q := by nlinarith
  simp only [mul_eq_zero,sub_eq_zero] at he
  rcases he with ((h|h)|h)|h
  · exact hpr.ne (cast r p h1 h2 h).symm
  · have h5 : r = p^2 := cast r (p^2) h1 h3 (by push_cast;exact h)
    have h6 : p ∣ r := h5.symm ▸ dvd_pow_self p (by decide : 2 ≠ 0)
    exact hpr.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h6)
  · have h5 : p*r = 1 := cast (p*r) 1 h4 (by omega) (by push_cast;exact h)
    nlinarith
  · have h5 : r^2 = p := cast (r^2) p hrq h2 (by push_cast;exact h)
    nlinarith

/-- Account for all first-power contributions of one fixed cyclotomic index.
A fourth-power row has at most one small root, and two small square
roots are complementary, so the product bound uses just one factor. -/
lemma root_budget {q k : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (hk : k=2 ∨ k=4)
    (D : Finset ℕ) (F G : ℕ → ℕ)
    (hd : ∀ p ∈ D, p.Prime ∧ Odd p ∧ q ∣ sig (p^k) ∧
      F p = q^20 ∧ (p^k)^11 ≤ G p ∧ G p < F p) :
    (∏ p ∈ D, F p) ≤ (if k+1 ∣ q-1 then q^11 else 1)*(∏ p ∈ D, G p) := by
  by_cases h : D.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp only [Finset.prod_empty,mul_one]
    split
    · exact Nat.succ_le_of_lt (pow_pos pq.pos 11)
    · exact le_rfl
  let p := D.min' h
  have hp : p ∈ D := D.min'_mem h
  obtain ⟨pp,op,dp,fp,gp,ltp⟩ := hd p hp
  have h3 := odd_prime_ge_three pp op
  have hidx : k+1 ∣ q-1 := (prime_index pp pq
    (show (k+1).Prime by rcases hk with rfl|rfl <;> decide) dp).resolve_left (by omega)
  rw [ite_eq_left hidx,← Finset.prod_erase_mul D F hp,← Finset.prod_erase_mul D G hp]
  by_cases h' : (D.erase p).Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h',Finset.prod_empty,Finset.prod_empty,
      one_mul,one_mul,fp]
    apply le_trans _ (Nat.mul_le_mul_left (q^11) gp)
    linarith only [Nat.mul_le_mul_left (q^11) (simple_one pp h3 (by omega : 2 ≤ k) dp)]
  obtain ⟨r,hr⟩ := h'
  have low : ∀ u ∈ D.erase p, p < u ∧ u ∈ D := by
    intro u hu
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
    exact ⟨lt_of_le_of_ne (D.min'_le u hu) hne.symm,hu⟩
  obtain ⟨hpr,hrD⟩ := low r hr
  obtain ⟨pr,_,dr,fr,gr,ltr⟩ := hd r hrD
  rcases hk with rfl|rfl
  · have cmp : ∀ u ∈ D.erase p, p+u+1 = q := by
      intro u hu
      obtain ⟨hpu,huD⟩ := low u hu
      obtain ⟨pu,_,du,fu,gu,ltu⟩ := hd u huD
      have huq : u < q := by
        by_contra! hge
        have ltu := gu.trans_lt ltu
        rw [fu] at ltu
        linarith only [ltu,Nat.pow_le_pow_left hge 20,
          Nat.pow_le_pow_right pu.pos (by decide : 20 ≤ 22)]
      exact pair_complements pp pu pq hpu huq dp du
    have he := cmp r hr
    have hD : D.erase p = {r} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hr,?_⟩
      intro u hu
      have := cmp u hu
      omega
    have hrow : sig (p^2) = row p := by
      rw [sig_pp pp]
      simp [Finset.sum_range_succ,row]
      ring
    rw [hrow] at dp
    rw [hD,Finset.prod_singleton,Finset.prod_singleton,fp,fr]
    apply le_trans _ (Nat.mul_le_mul_left (q^11) (Nat.mul_le_mul gr gp))
    linarith only [Nat.mul_le_mul_left (q^11) (pair_charge h3 op pr pq hq hpr dp he)]
  · have hrq : r^2 < q := by
      by_contra! hge
      have ltr := gr.trans_lt ltr
      rw [fr] at ltr
      linarith only [ltr,Nat.pow_le_pow_left hge 20,
        Nat.pow_le_pow_right pr.pos (by decide : 40 ≤ 44)]
    exact False.elim (fifth_pair pp pr pq hpr hrq dp dr)

/-- A row is exceptional only if its q-part exceeds the stated power
of its input and q divides its divisor sum with multiplicity at least two. -/
def Deep (q p k N : ℕ) : Prop :=
  2 ≤ (sig (p^k)).factorization q ∧ (p^k)^N < (q^(sig (p^k)).factorization q)^20

lemma Data.simple_tail {N : ℕ} (d : Data a b c q e s) (hq : 7 ≤ q) (hN : 11 ≤ N)
    (hn : ∀ p ∈ s.primeFactors, ¬ Deep q p (s.factorization p) N) :
    (tailQ q s)^20 ≤ q^11*s^N ∨ (31 ≤ q ∧ (tailQ q s)^20 ≤ q^22*s^N) := by
  let f := fun p : ℕ => sig (p^s.factorization p)
  let F := fun p : ℕ => (q^(f p).factorization q)^20
  let G := fun p : ℕ => (p^s.factorization p)^N
  let P := fun p : ℕ => G p < F p
  let D := s.primeFactors.filter P
  let E := fun p : ℕ => s.factorization p = 2
  have eqF : (tailQ q s)^20 = ∏ p ∈ s.primeFactors, F p := by
    have hh : sig s = ∏ p ∈ s.primeFactors, f p := by
      have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
        (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma d.ps.ne'
      rw [Nat.prod_factorization_eq_prod_primeFactors] at h
      simpa [sig, f, ArithmeticFunction.sigma_one_apply] using h
    have hf : ∀ p ∈ s.primeFactors, f p ≠ 0 := fun p hp =>
      (sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
    unfold F tailQ
    rw [hh, Nat.factorization_prod_apply hf,Finset.prod_pow,Finset.prod_pow_eq_pow_sum]
  have eqG : s^N = ∏ p ∈ s.primeFactors, G p := by
    unfold G
    rw [Finset.prod_pow,← Nat.prod_primeFactors_pow_factorization d.ps.ne']
  have data : ∀ p ∈ D, ∀ k : ℕ, s.factorization p = k →
      p.Prime ∧ Odd p ∧ q ∣ sig (p^k) ∧ F p = q^20 ∧ (p^k)^11 ≤ G p ∧ G p < F p := by
    intro p hp k hk
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hp
    change G p < F p at he
    have pp := Nat.prime_of_mem_primeFactors hs
    have h1 : (f p).factorization q = 1 := by
      have h2 : ¬ 2 ≤ (f p).factorization q := fun h => hn p hs ⟨h,he⟩
      have h0 : (f p).factorization q ≠ 0 := by
        intro hh
        unfold F at he
        rw [hh,pow_zero,one_pow] at he
        exact he.not_ge (Nat.succ_le_of_lt (pow_pos (pow_pos pp.pos _) _))
      omega
    refine ⟨pp,d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hs),?_,?_,?_,he⟩
    · rw [← hk]
      exact Nat.dvd_of_factorization_pos (show (f p).factorization q ≠ 0 by omega)
    · unfold F
      rw [h1,pow_one]
    · unfold G
      rw [hk]
      exact Nat.pow_le_pow_right (pow_pos pp.pos _) hN
  have hs2 := root_budget d.pq hq (.inl rfl : (2:ℕ)=2 ∨ 2=4)
    (D.filter E) F G (by
      intro p hp
      obtain ⟨hd,he⟩ := Finset.mem_filter.mp hp
      exact data p hd 2 he)
  have hs4 := root_budget d.pq hq (.inr rfl : (4:ℕ)=2 ∨ 4=4)
    (D.filter (fun p => ¬ E p)) F G (by
      intro p hp
      obtain ⟨hd,he⟩ := Finset.mem_filter.mp hp
      exact data p hd 4 ((d.tail_even (Finset.mem_filter.mp hd).1).resolve_left he))
  have hrest : (∏ p ∈ s.primeFactors with ¬P p, F p) ≤
      ∏ p ∈ s.primeFactors with ¬P p, G p :=
    Finset.prod_le_prod fun _ h => le_of_not_gt (Finset.mem_filter.mp h).2
  let L := (if 3 ∣ q-1 then q^11 else 1)*(if 5 ∣ q-1 then q^11 else 1)
  have hsum : (tailQ q s)^20 ≤ L*s^N := by
    rw [eqF,eqG,← Finset.prod_filter_mul_prod_filter_not s.primeFactors P F,
      ← Finset.prod_filter_mul_prod_filter_not s.primeFactors P G]
    change (∏ p ∈ D, F p)*_ ≤ L*((∏ p ∈ D, G p)*_)
    rw [← Finset.prod_filter_mul_prod_filter_not D E F,← Finset.prod_filter_mul_prod_filter_not D E G]
    unfold L
    have ht := Nat.mul_le_mul (Nat.mul_le_mul hs2 hs4) hrest
    simp only [show 2+1=3 by decide,show 4+1=5 by decide] at ht
    exact ht.trans_eq (by ring)
  by_cases h3 : 3 ∣ q-1
  · by_cases h5 : 5 ∣ q-1
    · have ho := d.oq
      obtain ⟨i,hi⟩ := ho
      refine .inr ⟨by omega,?_⟩
      unfold L at hsum
      rw [ite_eq_left h3,ite_eq_left h5,← pow_add] at hsum
      exact hsum
    · left
      simpa [L,h3,h5] using hsum
  · left
    by_cases h5 : 5 ∣ q-1
    · simpa [L,h3,h5] using hsum
    have hle : 1 ≤ q^11 := Nat.succ_le_of_lt (pow_pos d.pq.pos _)
    exact hsum.trans (Nat.mul_le_mul_right _ (by simpa [L,h3,h5] using hle))

theorem Data.row_witness (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hB : c ∣ row b) : ∃ p ∈ s.primeFactors, Deep q p (s.factorization p) 14 := by
  have hq := d.large_q bad
  have h := (d.row_precise bad hB).2.2.2
  have h2 := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  by_contra hn
  rcases d.simple_tail hq (by decide : 11 ≤ 14) (fun p hp h => hn ⟨p,hp,h⟩) with h|⟨hq1,h⟩
  · have h1 : 7^24 ≤ q^25 := le_trans (by decide) (Nat.pow_le_pow_left hq 25)
    linarith only [h2,Nat.mul_le_mul_left (7^24) h,Nat.mul_le_mul_right (q^11*s^14) h1]
  · have h1 : 7^24 ≤ q^14 := le_trans (by decide) (Nat.pow_le_pow_left hq1 14)
    linarith only [h2,Nat.mul_le_mul_left (7^24) h,Nat.mul_le_mul_right (q^22*s^14) h1]

lemma top_not_deep {q p : ℕ} (pp : p.Prime) (pq : q.Prime) (hqp : q < p)
    (hd : ¬ Deep q p 2 11) : (q^(row p).factorization q)^10 ≤ p^11 := by
  have he : sig (p^2) = row p := by
    rw [sig_pp pp]
    simp [Finset.sum_range_succ,row]
    ring
  by_contra! hh
  apply hd
  unfold Deep
  rw [he]
  constructor
  · by_contra! h
    have ht : q^(row p).factorization q ≤ p :=
      (Nat.pow_le_pow_right pq.pos (show (row p).factorization q ≤ 1 by omega)).trans
        (by simpa using hqp.le)
    exact hh.not_ge ((Nat.pow_le_pow_left ht 10).trans
      (Nat.pow_le_pow_right pp.pos (by decide)))
  · linarith only [Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)]

theorem Data.deep_witness (d : Data a b c q e s) (bad : ¬ Bound a b c q s) :
    (∃ p ∈ s.primeFactors, Deep q p (s.factorization p) 11) ∨
    Deep q a 2 11 ∨ ((b ∣ sig s ∨ b ∣ row a) ∧ Deep q b 2 11) := by
  have hq := d.large_q bad
  by_cases h : ∃ p ∈ s.primeFactors, Deep q p (s.factorization p) 11
  · exact .inl h
  right
  by_cases ha : Deep q a 2 11
  · exact .inl ha
  right
  by_contra hn
  apply bad
  apply d.two_cap hq (d.simple_tail hq le_rfl (fun p hp hh => h ⟨p,hp,hh⟩))
    (top_not_deep d.pa d.pq d.qa ha)
  intro hb
  have hl := top_not_deep d.pb d.pq (d.qa.trans d.ab) (fun hh => hn ⟨hb,hh⟩)
  exact hl.trans (Nat.le_mul_of_pos_left _ (pow_pos d.pq.pos _))

/-- The exceptional block forces a Wieferich congruence, including the
entire q-part of its divisor sum. -/
theorem Deep.lift {q p k N : ℕ} (hd : Deep q p k N) (pq : q.Prime) (pp : p.Prime)
    (hq : 7 ≤ q) (hk : k=2 ∨ k=4) :
    k+1 ∣ q-1 ∧ q^2 ∣ p^(q-1)-1 ∧ q^(sig (p^k)).factorization q ∣ p^(q-1)-1 := by
  have hp := pp.pos
  let j := (sig (p^k)).factorization q
  have hj : 2 ≤ j := hd.1
  have hd1 : q^j ∣ sig (p^k) := Nat.ordProj_dvd _ _
  have hi := (prime_index pp pq (show (k+1).Prime by rcases hk with rfl|rfl <;> decide)
    ((dvd_pow_self q (show j ≠ 0 by omega)).trans hd1)).resolve_left (by omega)
  have he : sig (p^k)*(p-1)+1 = p^(k+1) := by
    rw [sig_pp pp]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp)] using geom_sum_mul_add (p-1) (k+1)
  have hpow : q^j ∣ p^(q-1)-1 := by
    obtain ⟨m,hm⟩ := hi
    let u := sig (p^k)*(p-1)
    have hh := geom_sum_mul_add u m
    rw [hm,pow_mul,← he,← hh,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd1 _) _
  exact ⟨hi,(pow_dvd_pow q hj).trans hpow,hpow⟩

lemma Data.tail_exponent (d : Data a b c q e s) {n p : ℕ}
    (hn : q^e*s*a^2*b^2*c = n) (hp : p ∈ s.primeFactors) :
    p ∈ n.primeFactors ∧ n.factorization p = s.factorization p := by
  subst n
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpa := (d.small p hp).1
  have hpb := hpa.trans d.ab
  have hpc := hpb.trans d.bc
  have hpq : p ≠ q := by
    rintro rfl
    exact pp.coprime_iff_not_dvd.mp d.cop.symm (Nat.dvd_of_mem_primeFactors hp)
  let M := q^e*a^2*b^2*c
  have hM : 0 < M := by
    have := d.pq.pos
    have := d.pa.pos
    have := d.pb.pos
    have := d.pc.pos
    unfold M
    positivity
  have hm : ¬ p ∣ M := by
    intro h
    rcases pp.dvd_mul.mp h with h|h
    · rcases pp.dvd_mul.mp h with h|h
      · rcases pp.dvd_mul.mp h with h|h
        · exact hpq ((Nat.prime_dvd_prime_iff_eq pp d.pq).mp (pp.dvd_of_dvd_pow h))
        exact hpa.ne ((Nat.prime_dvd_prime_iff_eq pp d.pa).mp (pp.dvd_of_dvd_pow h))
      exact hpb.ne ((Nat.prime_dvd_prime_iff_eq pp d.pb).mp (pp.dvd_of_dvd_pow h))
    exact hpc.ne ((Nat.prime_dvd_prime_iff_eq pp d.pc).mp h)
  rw [show q^e*s*a^2*b^2*c = M*s by unfold M;ring]
  exact ⟨Nat.mem_primeFactors.mpr ⟨pp,dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _,
      (Nat.mul_pos hM d.ps).ne'⟩,by rw [Nat.factorization_mul hM.ne' d.ps.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hm,zero_add]⟩

/-- A counterexample requires a pair of primes in n with a strong
divisibility relation. Here the exponent k is the actual exponent in n. -/
theorem required_pair :
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      let t := n / (a^2*b^2*c)
      let u := ∏ q ∈ t.primeFactors, q^(min 4 (t.factorization q))
      (t.primeFactors.filter (fun q => 6 ≤ t.factorization q)).card = 1 →
      c^5 < 2^7*a^2*b^2*u^7 ∨
        ∃ q ∈ t.primeFactors, 7 ≤ q ∧ 10 ≤ t.factorization q ∧
          ∃ p ∈ n.primeFactors,
            let k := n.factorization p
            (k = 2 ∨ k = 4) ∧ k+1 ∣ q-1 ∧ q^2 ∣ p^(q-1)-1 ∧
            q^2 ∣ sig (p^k) ∧ (p^k)^11 < (q^(sig (p^k)).factorization q)^20 := by
  intro n a b c ho hp ha hb hc hab hbc hmax hfa hfb hfc t u hcard
  obtain ⟨q,e,s,d,hu,hq,he,hn⟩ := extract_data ho hp ha hb hc hab hbc hmax hfa hfb hfc hcard
  change c^5 < 2^7*a^2*b^2*(capped (n / (a^2*b^2*c)))^7 ∨ _
  rw [hu]
  by_cases h : Bound a b c q s
  · exact .inl h
  have h7 := d.large_q h
  have h10 := (d.obstruction h).2.2.1
  refine .inr ⟨q,hq,h7,he ▸ h10,?_⟩
  have wit : ∃ p ∈ n.primeFactors, (n.factorization p=2 ∨ n.factorization p=4) ∧
      Deep q p (n.factorization p) 11 := by
    rcases d.deep_witness h with ⟨p,hp,hd⟩|hd|⟨_,hd⟩
    · obtain ⟨hpn,hf⟩ := d.tail_exponent hn hp
      exact ⟨p,hpn,by rw [hf]; exact ⟨d.tail_even hp,hd⟩⟩
    · exact ⟨a,ha,by rw [hfa]; exact ⟨.inl rfl,hd⟩⟩
    · exact ⟨b,hb,by rw [hfb]; exact ⟨.inl rfl,hd⟩⟩
  obtain ⟨p,hp,hk,hd⟩ := wit
  have hl := hd.lift d.pq (Nat.prime_of_mem_primeFactors hp) h7 hk
  exact ⟨p,hp,hk,hl.1,hl.2.1,(pow_dvd_pow q hd.1).trans (Nat.ordProj_dvd _ _),hd.2⟩

/-- An extra factor in the square row constrains the quotient after
reducing modulo the square of the base. -/
lemma middle_return_norm {b H t U : ℕ} (hB : H ∣ row b)
    (ht : 3*b+1+H*U = b^2*t) : H ∣ t^2+4*t+7 := by
  have h₁ : H ∣ (t+3)*b+t+1 := by
    have he : row b*t = ((t+3)*b+t+1)+H*U := by
      unfold row
      linarith only [ht]
    exact (Nat.dvd_add_left (dvd_mul_right H U)).mp
      (he ▸ dvd_mul_of_dvd_left hB t : H ∣ ((t+3)*b+t+1)+H*U)
  have he : row b*(t+3)^2 =
      ((t+3)*b+t+1)*((t+3)*b+2)+(t^2+4*t+7) := by unfold row; ring
  have h₂ := dvd_mul_of_dvd_left hB ((t+3)^2)
  rw [he] at h₂
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h₁ _)).mp h₂

lemma middle_return_bound {b K H L Y : ℕ} (hb : 7 ≤ b) (hK : 0 < K)
    (hB : row b = K*H) (hd : b^2 ∣ K*(2*b+1)+L*Y^2) :
    K*b^2 ≤ 96*L^2*Y^4 ∧ b^3 ≤ 480*L^2*Y^4 := by
  have hb0 : 0 < b := by omega
  have hH : 0 < H := Nat.pos_of_ne_zero (fun h => by
    unfold row at hB; rw [h,mul_zero] at hB; omega)
  have hu : K*H ≤ 2*b^2 := hB.symm.trans_le (row_bound (by omega)).le
  have hdiv : b^2 ∣ 3*b+1+H*(L*Y^2) := by
    have he : (K*(2*b+1)+L*Y^2)*H = b^2*(2*b+3)+(3*b+1+H*(L*Y^2)) := by
      unfold row at hB
      linarith only [congrArg (fun u => u*(2*b+1)) hB]
    have h := dvd_mul_of_dvd_left hd H
    rw [he] at h
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
  obtain ⟨t,ht⟩ := hdiv
  have ht1 : 1 ≤ t := by
    by_contra! hn
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have hh := Nat.le_of_dvd (show 0 < t^2+4*t+7 by omega)
    (middle_return_norm (show H ∣ row b from ⟨K,hB.trans (mul_comm _ _)⟩) ht)
  have h₁ : H ≤ 12*t^2 := by nlinarith
  have h₂ : b^2*t ≤ 2*H*(L*Y^2) := by
    have h₃ : 2*(3*b+1) ≤ b^2 := by nlinarith
    linarith only [ht,h₃,Nat.le_mul_of_pos_right (b^2) ht1]
  have h₃ : b^4 ≤ 48*H*L^2*Y^4 := by
    apply Nat.le_of_mul_le_mul_left _ hH
    linarith only [Nat.mul_le_mul_right (b^4) h₁,Nat.pow_le_pow_left h₂ 2]
  have h₄ : K*b^2 ≤ 96*L^2*Y^4 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    linarith only [Nat.mul_le_mul_left K h₃,Nat.mul_le_mul_right (48*L^2*Y^4) hu]
  refine ⟨h₄,?_⟩
  by_cases h : 2*L*Y^2 ≤ b^2
  · have hl := Nat.le_of_dvd (show 0 < K*(2*b+1)+L*Y^2 by positivity) hd
    have hk : b ≤ 5*K := by
      apply Nat.le_of_mul_le_mul_right _ hb0
      linarith only [hl,h,Nat.mul_le_mul_left K (show 2 ≤ b by omega)]
    linarith only [Nat.mul_le_mul_right (b^2) hk,h₄]
  · linarith only [Nat.pow_le_pow_left (le_of_not_ge h) 2,
      Nat.pow_le_pow_right hb0 (by decide : 3 ≤ 4),Nat.zero_le (L^2*Y^4)]

/-- Taking the norm a second time also controls the complementary q-power. -/
lemma middle_second_norm {b K H t U g G : ℕ}
    (hB : row b = K*H) (hU : U*H = 2*b+3+t)
    (hg : t^2+4*t+7 = H*g) (hd₁ : G ∣ K) (hd₂ : G ∣ H) (hH : 0 < H) :
    G ∣ g^2+12*U^2 := by
  have he : g+U^2*H = 4*K+2*(t+2)*U := by
    apply Nat.eq_of_mul_eq_mul_right hH
    unfold row at hB
    linarith only [hB,hg,congrArg (fun x => x^2) hU,
      congrArg (fun x => 2*(t+2)*x) hU]
  have hi : g^2+12*U^2+H*(U^2*(g+2*(t+2)*U)) =
      K*(4*(g+2*(t+2)*U))+H*(4*U^2*g) := by
    linarith only [congrArg (fun x => x*(g+2*(t+2)*U)) he,
      congrArg (fun x => 4*U^2*x) hg]
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hd₂ (U^2*(g+2*(t+2)*U)))).mp
  rw [hi]
  exact dvd_add (dvd_mul_of_dvd_left hd₁ _) (dvd_mul_of_dvd_left hd₂ _)

lemma middle_second_bound {b K F H L Y : ℕ} (hb : 7 ≤ b) (hK : 0 < K)
    (hB : row b = K*H) (hF : H = F*Y) (hpow : F ∣ K ∨ K ∣ F)
    (hd : b^2 ∣ K*(2*b+1)+L*Y^2) :
    b^10 ≤ 20216217600*L^6*Y^13 := by
  have hb0 : 0 < b := by omega
  have hH : 0 < H := Nat.pos_of_ne_zero (fun h => by
    unfold row at hB; rw [h,mul_zero] at hB; omega)
  have hY : 0 < Y := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at hF; omega)
  by_cases h : 2*L*Y^2 ≤ b^2
  case neg =>
    linarith only [Nat.pow_le_pow_left (le_of_not_ge h) 6,
      Nat.pow_le_pow_right hb0 (by decide : 10 ≤ 12),
      Nat.mul_le_mul_left (L^6) (Nat.pow_le_pow_right hY (by decide : 12 ≤ 13)),
      Nat.zero_le (L^6*Y^13)]
  have hcost := (middle_return_bound hb hK hB hd).1
  have hu : K*H ≤ 2*b^2 := hB.symm.trans_le (row_bound (by omega)).le
  have hk : b ≤ 5*K := by
    have hl := Nat.le_of_dvd (show 0 < K*(2*b+1)+L*Y^2 by positivity) hd
    apply Nat.le_of_mul_le_mul_right _ hb0
    linarith only [hl,h,Nat.mul_le_mul_left K (show 2 ≤ b by omega)]
  have hH' : H ≤ 10*b := by
    apply Nat.le_of_mul_le_mul_left _ hb0
    linarith only [hu,Nat.mul_le_mul_right H hk]
  obtain ⟨U,hU⟩ := hd
  have hU1 : 0 < U := Nat.pos_of_ne_zero (fun hu => by
    rw [hu,mul_zero] at hU
    have : 0 < K*(2*b+1)+L*Y^2 := by positivity
    omega)
  have hU2 : U*b ≤ 6*K := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    linarith only [hU,h,Nat.mul_le_mul_right b hk,
      Nat.mul_le_mul_left K (show 2 ≤ 3*b by omega)]
  have hU3 : U*b^3 ≤ 576*L^2*Y^4 := by
    linarith only [Nat.mul_le_mul_right (b^2) hU2,hcost]
  have he : b^2*(2*b+3)+(3*b+1+H*(L*Y^2)) = b^2*(U*H) := by
    unfold row at hB
    linarith only [congrArg (fun x => x*(2*b+1)) hB,congrArg (fun x => x*H) hU]
  have hle : 2*b+3 ≤ U*H := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    linarith only [he,Nat.zero_le (3*b+1+H*(L*Y^2))]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hle
  rw [ht] at he
  have ht' : 3*b+1+H*(L*Y^2) = b^2*t := by linarith only [he]
  have ht1 : 1 ≤ t := by
    by_contra! hn
    rw [show t=0 by omega,mul_zero] at ht'
    omega
  obtain ⟨g,hg⟩ := middle_return_norm (show H ∣ row b from
    ⟨K,hB.trans (mul_comm _ _)⟩) ht'
  have hg1 : H*g ≤ 12*t^2 := by nlinarith
  have ht2 : b^2*t ≤ 2*H*(L*Y^2) := by
    linarith only [ht',show 2*(3*b+1) ≤ b^2 by nlinarith,Nat.le_mul_of_pos_right (b^2) ht1]
  have hg2 : g*b^3 ≤ 480*L^2*Y^4 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b*H by positivity)
    linarith only [Nat.mul_le_mul_right (b^4) hg1,Nat.pow_le_pow_left ht2 2,
      Nat.mul_le_mul_right (48*H*L^2*Y^4) hH']
  have hf1 : F ≤ 50*(g^2+12*U^2) := by
    have hp : 0 < g^2+12*U^2 := by positivity
    have hf : F ∣ H := ⟨Y,hF⟩
    rcases hpow with h|h
    · have := Nat.le_of_dvd hp (middle_second_norm hB ht hg h hf hH)
      omega
    have := Nat.le_of_dvd hp (middle_second_norm hB ht hg (dvd_refl _) (h.trans hf) hH)
    have := Nat.le_of_dvd hH hf
    omega
  have hf2 : F*b^6 ≤ 210585600*L^4*Y^8 := by
    linarith only [Nat.mul_le_mul_right (b^6) hf1,
      Nat.pow_le_pow_left hU3 2,Nat.pow_le_pow_left hg2 2]
  have hprod : b^2 ≤ K*F*Y := by rw [mul_assoc,← hF,← hB]; unfold row; omega
  linarith only [Nat.mul_le_mul hcost hf2,
    Nat.mul_le_mul_right (b^8) hprod, Nat.mul_le_mul_right Y (Nat.mul_le_mul hcost hf2)]

lemma middle_second_power {b q β h L : ℕ} (hb : 7 ≤ b) (hq : 0 < q)
    (hlo : 2*β ≤ h) (hhi : h ≤ 3*β) (hB : q^β ∣ row b)
    (hd : b^2 ∣ q^h+L) :
    (q^β)^13 ≤ 165611254579200*L^6*b^16 := by
  let K := q^(h-2*β)
  let F := q^(3*β-h)
  have he : q^h = K*(q^β)^2 := by
    unfold K
    rw [← pow_mul,← pow_add,show h-2*β+β*2=h by omega]
  have hKF : q^β = K*F := by
    unfold K F
    rw [← pow_add,show h-2*β+(3*β-h)=β by omega]
  have hpow : F ∣ K ∨ K ∣ F :=
    (le_total (3*β-h) (h-2*β)).imp (pow_dvd_pow q) (pow_dvd_pow q)
  obtain ⟨Y,hY⟩ := hB
  have hd' : b^2 ∣ K*(2*b+1)+L*Y^2 := by
    apply sq_residue
    rw [show K*(row b)^2+L*Y^2 = (q^h+L)*Y^2 by rw [he,hY]; ring]
    exact dvd_mul_of_dvd_left hd _
  have hH : row b = K*(F*Y) := by rw [hY,hKF,mul_assoc]
  have hl := middle_second_bound hb (show 0 < K from pow_pos hq _) hH rfl hpow hd'
  have hu : q^β*Y ≤ 2*b^2 := hY.symm.trans_le (row_bound (by omega)).le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b^10 by positivity)
  linarith only [Nat.mul_le_mul_left ((q^β)^13) hl,
    Nat.mul_le_mul_left (20216217600*L^6) (Nat.pow_le_pow_left hu 13)]

theorem Data.middle_second_return {a b c q e s : ℕ} (d : Data a b c q e s)
    (hc : sig (q^e) = c) (hb2 : b^2 ∣ (c+1)/2)
    (hβ : e+1 ≤ 3*(row b).factorization q) :
    (q^(row b).factorization q)^13 ≤ 165611254579200*(q-2)^6*b^16 := by
  have hs : c ∣ sig (q^e) := by rw [hc]
  have hl : 2*(row b).factorization q ≤ e :=
    twice_square_row_valuation_le d.pq d.b7 d.pc.pos d.oc hs hb2
  have hd : b^2 ∣ c+1 := by
    have h := dvd_mul_of_dvd_right hb2 2
    rwa [show 2*((c+1)/2) = c+1 by obtain ⟨k,hk⟩ := d.oc;omega] at h
  apply middle_second_power d.b7 d.pq.pos (by omega) hβ (Nat.ordProj_dvd _ _)
  have hq := d.q3
  rw [show q^(e+1)+(q-2) = (c+1)*(q-1) by
    rw [← d.geom,hc]; linarith only [show 1+(q-2)=q-1 by omega]]
  exact dvd_mul_of_dvd_left hd _

lemma inverse_row_split {a b q n D i j : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hd : 0 < D) (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : q^n ∣ row a) (hb : q^n ∣ row b) (h : q^n ∣ D*a^i*b^j-1) :
    q^n ∣ D-1 ∨ q^n ∣ row D := by
  have cube : ∀ x : ℕ, 0 < x → x^3-1 = (x-1)*row x := by
    intro x hx
    have he : x^3 = (x-1)*row x+1 := by
      unfold row
      linarith only [congrArg (fun t => t*(x^2+x+1)) (Nat.sub_add_cancel hx)]
    rw [he,Nat.add_sub_cancel]
  have root : ∀ x : ℕ, 0 < x → q^n ∣ row x → 1 ≡ x^3 [MOD q^n] := by
    intro x hx hh
    apply (Nat.modEq_iff_dvd' (show 1 ≤ x^3 from Nat.succ_le_of_lt (pow_pos hx _))).mpr
    rw [cube x hx]
    exact dvd_mul_of_dvd_right hh _
  have hc : 1 ≡ D*a^i*b^j [MOD q^n] :=
    (Nat.modEq_iff_dvd' (show 1 ≤ D*a^i*b^j from Nat.succ_le_of_lt (by positivity))).mpr h
  have ht : D^3 ≡ (D*a^i*b^j)^3 [MOD q^n] := by
    rw [mul_pow,mul_pow,pow_right_comm a,pow_right_comm b]
    simpa only [one_pow,mul_one] using
      ((((root a ha0 ha).pow i).mul_left (D^3)).mul ((root b hb0 hb).pow j))
  have hp : q^n ∣ (D-1)*row D := by
    rw [← cube D hd]
    simpa only [one_pow] using ((hc.pow 3).trans ht.symm).dvd'
  by_cases h1 : q ∣ D-1
  · have h2 : ¬ q ∣ row D := by
      intro h2
      rw [show row D = (D-1)*(D+2)+3 by
        unfold row
        linarith only [congrArg (fun t => t*(D+2)) (Nat.sub_add_cancel hd)]] at h2
      have h3 := (Nat.dvd_add_right (dvd_mul_of_dvd_left h1 (D+2))).mp h2
      exact (show 3 < q by omega).not_ge (Nat.le_of_dvd (by decide) h3)
    exact .inl (((pq.coprime_iff_not_dvd.mpr h2).pow_left n).dvd_of_dvd_mul_right hp)
  exact .inr (((pq.coprime_iff_not_dvd.mpr h1).pow_left n).dvd_of_dvd_mul_left hp)

lemma min_a {a b q α β γ D i : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hd : 6 ≤ D) (ho : Odd a) (he : Even D) (ha : q^α ∣ row a)
    (hb : q^β ∣ row b) (h : q^γ ∣ D*a^i*b^2-1) (hb0 : 0 < b) :
    min (q^γ) (min (q^α) (q^β)) ≤ D+a+1 := by
  let n := min γ (min α β)
  have hA : q^n ∣ row a := (pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans ha
  have hB : q^n ∣ row b := (pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hb
  have hC : q^n ∣ D*a^i*b^2-1 :=
    (pow_dvd_pow q (show n ≤ γ by unfold n;omega)).trans h
  have hle : min (q^γ) (min (q^α) (q^β)) ≤ q^n := by
    rcases (show n=γ ∨ n=α ∨ n=β by unfold n;omega) with h|h|h <;> rw [h] <;> omega
  apply hle.trans
  rcases inverse_row_split pq hq (by omega) ho.pos hb0 hA hB hC with hD|hD
  · have := Nat.le_of_dvd (show 0 < D-1 by omega) hD
    omega
  have hne : D ≠ a := fun h => Nat.not_even_iff_odd.mpr ho (h ▸ he)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact common_row_sum hlt pq hq hD hA
  · have := common_row_sum hlt pq hq hA hD
    omega

lemma min_three {a b q α β γ D : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (hd : 6 ≤ D)
    (ha : q^α ∣ row a) (hb : q^β ∣ row b) (h : q^γ ∣ D*a*b-1) :
    q^γ ≤ 3*D^2 ∨ q^α ≤ 3*D^2 ∨ q^β ≤ 3*D^2 := by
  by_cases ha0 : a = 0
  · right;left
    rw [ha0,show row 0 = 1 by decide] at ha
    rw [Nat.dvd_one.mp ha]
    nlinarith
  by_cases hb0 : b = 0
  · right;right
    rw [hb0,show row 0 = 1 by decide] at hb
    rw [Nat.dvd_one.mp hb]
    nlinarith
  let n := min γ (min α β)
  let P := q^n
  have hA : P ∣ row a := (pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans ha
  have hB : P ∣ row b := (pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hb
  have hC : P ∣ D*a*b-1 := (pow_dvd_pow q (show n ≤ γ by unfold n;omega)).trans h
  have hle : P ≤ 3*D^2 := by
    have hc : P ∣ D*a^1*b^1-1 := by simpa only [pow_one] using hC
    rcases inverse_row_split pq hq (by omega) (by omega : 0 < a) (by omega : 0 < b)
      hA hB hc with h|h
    · exact (Nat.le_of_dvd (by omega : 0 < D-1) h).trans ((Nat.sub_le _ _).trans (by nlinarith))
    exact (Nat.le_of_dvd (show 0 < row D by unfold row;omega) h).trans (by unfold row;nlinarith)
  rcases (show n=γ ∨ n=α ∨ n=β by unfold n;omega) with h|h|h
  · exact .inl (by rw [← h];exact hle)
  · exact .inr (.inl (by rw [← h];exact hle))
  · exact .inr (.inr (by rw [← h];exact hle))

lemma hill_expand (b j : ℕ) : ∃ t : ℕ, (row b)^j = b^2*t+(j*b+1) := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t*row b+j*b+j+1,?_⟩
    rw [pow_succ,ht]
    unfold row
    ring

lemma hill_small {b x y u v : ℕ} (h : b^2*u+x = b^2*v+y)
    (hx : x < b^2) (hy : y < b^2) : x = y := by
  have he := congrArg (fun a => a % b^2) h
  change (b^2*u+x) % b^2 = (b^2*v+y) % b^2 at he
  rwa [add_comm (b^2*u),add_comm (b^2*v),Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at he

lemma hill {b q h β j : ℕ} (hb : 7 ≤ b) (hq : 0 < q) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (h1 : j*β ≤ h) (h2 : h ≤ (j+1)*β) (hd : q^β ∣ row b) (hb2 : b^2 ∣ q^h-1) :
    b ≤ 10*(row b / q^β)^j := by
  let M := row b / q^β
  let K := q^(h-j*β)
  let F := q^((j+1)*β-h)
  have hM : row b = q^β*M := (Nat.mul_div_cancel' hd).symm
  have hK : q^h = K*(q^β)^j := by
    unfold K
    rw [← pow_mul,← pow_add,show h-j*β+β*j=h by rw [mul_comm β]; omega]
  have hF : (q^β)^(j+1) = q^h*F := by
    unfold F
    rw [← pow_mul,← pow_add,show h+((j+1)*β-h)=β*(j+1) by rw [mul_comm β]; omega]
  have hR : q^β = K*F := by
    unfold K F
    rw [← pow_add,show h-j*β+((j+1)*β-h)=β by rw [add_mul] at h2 ⊢;simp only [one_mul] at h2 ⊢;omega]
  have hB : row b = K*(F*M) := by rw [hM,hR,mul_assoc]
  obtain ⟨t,ht⟩ := hb2
  have hz : q^h = b^2*t+1 := by have := pow_pos hq h;omega
  have hk : 0 < K := pow_pos hq _
  have hb0 : 0 < b := by omega
  by_contra! hbad
  change 10*M^j < b at hbad
  have hlow : b ≤ 5*K := by
    obtain ⟨u,hu⟩ := hill_expand b j
    have he : b^2*(u*K)+K*(j*b+1) = b^2*(t*M^j)+M^j := by
      calc
        _ = (row b)^j*K := by rw [hu];ring
        _ = q^h*M^j := by rw [hM,mul_pow,hK];ring
        _ = _ := by rw [hz];ring
    have hl : M^j < K*(j*b+1) := by
      have := Nat.le_mul_of_pos_left (j*b+1) hk
      have := Nat.le_mul_of_pos_left b hj
      omega
    have hu' : b^2 ≤ K*(j*b+1) := by
      by_contra! h
      exact hl.ne (hill_small he h (hl.trans h)).symm
    apply Nat.le_of_mul_le_mul_right _ hb0
    linarith only [hu', Nat.mul_le_mul_left K (show j*b+1 ≤ 5*b by
      have := Nat.mul_le_mul_right b hj4;omega)]
  have hh : F*M*M^j < b^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 10*K by omega)
    have hb' := (row_bound (a := b) (by omega))
    rw [hB] at hb'
    linarith only [Nat.mul_lt_mul_of_le_of_lt hb'.le hbad (show 0 < 2*b^2 by positivity),
      Nat.mul_le_mul_right (2*b^2) hlow]
  obtain ⟨u,hu⟩ := hill_expand b (j+1)
  have he : b^2*u+((j+1)*b+1) = b^2*(t*(F*M*M^j))+F*M*M^j := by
    calc
      _ = (row b)^(j+1) := hu.symm
      _ = q^h*(F*M*M^j) := by rw [hM,mul_pow,hF,pow_succ M];ring
      _ = _ := by rw [hz];ring
  have hv : (j+1)*b+1 < b^2 := by nlinarith
  have he' := hill_small he hv hh
  have hg : F*M ∣ (j+1)*b+1 := ⟨_,he'⟩
  have hg' : F*M ∣ j^2+j+1 := by
    have hmul := dvd_mul_of_dvd_left (show F*M ∣ row b from ⟨K,hB.trans (mul_comm _ _)⟩)
      ((j+1)^2)
    rw [show row b*(j+1)^2 = ((j+1)*b+1)*((j+1)*b+j)+(j^2+j+1) by unfold row;ring] at hmul
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hg _)).mp hmul
  have hu' : F*M ≤ 5*(j+1) := (Nat.le_of_dvd (show 0 < j^2+j+1 by omega) hg').trans
    (by nlinarith)
  linarith only [he',Nat.mul_le_mul_right (M^j) hu',
    Nat.mul_lt_mul_of_pos_left hbad (show 0 < j+1 by omega),Nat.zero_le ((j+1)*M^j)]

lemma growth_geo {c V H Y E q γ i : ℕ} (hq : 0 < q) (ho : Odd q)
    (hv : 2 ≤ V) (he : 2 ≤ E) (he2 : Even E) (hH : H = q^γ) (hY : Y = q^i)
    (hc : c+1=H*E) (hz : Y*H=1+c*V) :
    H ≤ V ∧ (H^3 ≤ V ∨ (H ≤ E^2 ∧ H^2 ≤ V) ∨
      (H ≤ E ∧ H^3 ≤ 2*V^2) ∨ H^2 ≤ 2*E) := by
  have h0 : 0 < H := hH.symm ▸ pow_pos hq γ
  have hyodd : Odd Y := hY.symm ▸ ho.pow
  have divpow : ∀ n : ℕ, H^n ≤ Y → H^n ∣ Y := by
    intro n hn
    rw [hH,hY,← pow_mul] at hn ⊢
    rcases le_total (γ*n) i with h|h
    · exact pow_dvd_pow q h
    · rw [le_antisymm hn (Nat.pow_le_pow_right hq h)]
  have hcH : H ≤ c := by
    have := Nat.mul_le_mul_left H he
    omega
  have hd : H ∣ V-1 := by
    apply (Nat.dvd_add_right (dvd_mul_left H Y)).mp
    have h1 : Y*H+(V-1) = H*(E*V) := by
      linarith only [hz,Nat.sub_add_cancel (show 1 ≤ V by omega),
        congrArg (fun x => x*V) hc]
    rw [h1]
    exact dvd_mul_right _ _
  obtain ⟨L,hL⟩ := hd
  have hV : V = 1+H*L := by omega
  have hl : 1 ≤ L := by
    by_contra! hn
    rw [show L = 0 by omega,mul_zero] at hV
    omega
  have hV0 : H ≤ V := by
    have := Nat.mul_le_mul_left H hl
    omega
  have h1 : Y = E+c*L := by
    apply Nat.eq_of_mul_eq_mul_right h0
    linarith only [hz,hc,congrArg (fun x => c*x) hV]
  have h2 : Y+L = E+H*E*L := by
    linarith only [h1,congrArg (fun x => x*L) hc]
  have hdy : H ∣ Y := by
    have h3 : H ≤ Y := by
      have := Nat.mul_le_mul_left c hl
      omega
    simpa only [pow_one] using divpow 1 (by simpa only [pow_one] using h3)
  have hstep : ∀ t : ℕ, Y = H*t → H ≤ t → H ∣ t := by
    intro t ht ht'
    have hh : H^2 ≤ Y := by rw [ht,pow_two];exact Nat.mul_le_mul_left _ ht'
    have hdd := divpow 2 hh
    rw [pow_two,ht] at hdd
    exact Nat.dvd_of_mul_dvd_mul_left h0 hdd
  refine ⟨hV0,?_⟩
  rcases lt_trichotomy E L with h|h|h
  · have hd : H ∣ L-E := by
      apply (Nat.dvd_add_right hdy).mp
      rw [show Y+(L-E) = H*E*L by omega]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    obtain ⟨k,hk⟩ := hd
    have hlk : L = E+H*k := by omega
    have hk1 : 1 ≤ k := by
      by_contra! hn
      rw [show k = 0 by omega,mul_zero] at hlk
      omega
    have h3 : Y = H*(E^2+c*k) := by
      rw [h1,hlk]
      linarith only [congrArg (fun x => x*E) hc]
    have h4 : H ∣ E^2+c*k := by
      apply hstep _ h3
      have := Nat.mul_le_mul_left c hk1
      omega
    have h5 : H^2 ≤ V := by
      have hh : H ≤ L := by
        have := Nat.mul_le_mul_left H hk1
        omega
      linarith only [hV,Nat.mul_le_mul_left H hh]
    by_cases hle : H ≤ E^2
    · exact .inr (.inl ⟨hle,h5⟩)
    have h6 : E^2 ≠ k := by
      intro heq
      have hy : Y = H^2*E^2*E := by
        rw [h3,← heq]
        linarith only [congrArg (fun x => x*(H*E^2)) hc]
      exact (Nat.not_even_iff_odd.mpr hyodd) (hy.symm ▸ he2.mul_left (H^2*E^2))
    have hc1 : H ∣ c*k+k := by
      rw [show c*k+k = H*E*k by linarith only [congrArg (fun x => x*k) hc]]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rcases lt_or_gt_of_ne h6 with hlt|hlt
    · have hd' : H ∣ k-E^2 := by
        rw [show k-E^2 = c*k+k-(E^2+c*k) by omega]
        exact Nat.dvd_sub hc1 h4
      have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd'
      left
      linarith only [hV,congrArg (fun x => H*x) hlk,
        Nat.mul_le_mul_left (H^2) (show H ≤ k by omega),Nat.zero_le (H*E)]
    · have hd' : H ∣ E^2-k := by
        rw [show E^2-k = E^2+c*k-(c*k+k) by omega]
        exact Nat.dvd_sub h4 hc1
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd'
      omega
  · have hy : Y = H*E*E := by rw [← h] at h2;omega
    exact False.elim ((Nat.not_even_iff_odd.mpr hyodd) (hy.symm ▸ he2.mul_left (H*E)))
  · have hd : H ∣ E-L := by
      apply (Nat.dvd_add_right
        (show H ∣ H*E*L from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp
      rw [show H*E*L+(E-L) = Y by omega]
      exact hdy
    obtain ⟨k,hk⟩ := hd
    have hek : E = L+H*k := by omega
    have hk1 : 1 ≤ k := by
      by_contra! hn
      rw [show k = 0 by omega,mul_zero] at hek
      omega
    have h3 : Y = H*(L^2+V*k) := by
      linarith only [h2,hek,congrArg (fun x => H*x*L) hek,congrArg (fun x => x*(H*k)) hV]
    have h4 : H ∣ L^2+V*k := by
      apply hstep _ h3
      have := Nat.mul_le_mul_left V hk1
      omega
    have h5 : H ∣ L^2+k := by
      have ht : L^2+V*k = L^2+k+H*(L*k) := by rw [hV];ring
      rw [ht] at h4
      exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h4
    have h6 := Nat.le_of_dvd (show 0 < L^2+k by omega) h5
    by_cases hle : H ≤ 2*L^2
    · refine .inr (.inr (.inl ⟨?_,?_⟩))
      · have := Nat.mul_le_mul_left H hk1
        omega
      · linarith only [Nat.mul_le_mul_left (H^2) hle,
          Nat.pow_le_pow_left (show H*L ≤ V by omega) 2]
    · refine .inr (.inr (.inr ?_))
      linarith only [Nat.mul_le_mul_left H (show H ≤ 2*k by omega),hek,Nat.zero_le L]

lemma geo_bounds {H V E : ℕ} (hp : 0 < H) (hv : 2 ≤ V) (he : 2 ≤ E)
    (h : H ≤ V ∧ (H^3 ≤ V ∨ (H ≤ E^2 ∧ H^2 ≤ V) ∨
      (H ≤ E ∧ H^3 ≤ 2*V^2) ∨ H^2 ≤ 2*E)) :
    H^5 ≤ 4*E^2*V^2 ∧ H^2 ≤ E^2*V ∧ H^16 ≤ 32*E^5*V^8 ∧
    H^27 ≤ 256*E^8*V^13 := by
  obtain ⟨hV,h⟩ := h
  have hvp : 0 < V := by omega
  have hep : 0 < E := by omega
  have hE : 1 ≤ E^2 := Nat.succ_le_of_lt (pow_pos hep _)
  rcases h with h|⟨h1,h2⟩|⟨h1,h2⟩|h
  · have h2 := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans h
    refine ⟨?_,h2.trans (Nat.le_mul_of_pos_left _ hE),?_,?_⟩
    · linarith only [Nat.mul_le_mul h2 h,Nat.mul_le_mul_right (V^2) hE,Nat.zero_le (V^2)]
    · linarith only [Nat.pow_le_pow_left h2 8,
        Nat.mul_le_mul_right (V^8) (Nat.succ_le_of_lt (show 0 < 32*E^5 by positivity))]
    · linarith only [Nat.pow_le_pow_left h 9,
        Nat.pow_le_pow_right hvp (by decide : 9 ≤ 13),
        Nat.mul_le_mul_right (V^13) (Nat.succ_le_of_lt (show 0 < 256*E^8 by positivity))]
  · refine ⟨?_,h2.trans (Nat.le_mul_of_pos_left _ hE),?_,?_⟩
    · linarith only [Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2),Nat.zero_le (E^2*V^2)]
    · linarith only [Nat.pow_le_pow_left h2 8,
        Nat.mul_le_mul_right (V^8) (Nat.succ_le_of_lt (show 0 < 32*E^5 by positivity))]
    · linarith only [Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 13),
        Nat.mul_le_mul_right (V^13) (Nat.pow_le_pow_right hep (by decide : 2 ≤ 8)),
        Nat.zero_le (E^8*V^13)]
  · refine ⟨?_,?_,?_,?_⟩
    · linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2,Nat.zero_le (E^2*V^2)]
    · exact (Nat.pow_le_pow_left h1 2).trans (Nat.le_mul_of_pos_right _ hvp)
    · linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h1 4) (Nat.pow_le_pow_left h2 4),
        Nat.mul_le_mul_right (V^8) (Nat.pow_le_pow_right hep (by decide : 4 ≤ 5)),
        Nat.zero_le (E^5*V^8)]
    · linarith only [Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h1 8) hV)
        (Nat.pow_le_pow_left h2 6),Nat.zero_le (E^8*V^13)]
  · refine ⟨?_,?_,?_,?_⟩
    · linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h 2) hV,
        Nat.mul_le_mul_left (4*E^2) (Nat.pow_le_pow_right hvp (by decide : 1 ≤ 2))]
    · exact h.trans ((show 2*E ≤ E^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ hvp))
    · linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h 5) (Nat.pow_le_pow_left hV 6),
        Nat.mul_le_mul_left (32*E^5) (Nat.pow_le_pow_right hvp (by decide : 6 ≤ 8))]
    · linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h 8) (Nat.pow_le_pow_left hV 11),
        Nat.mul_le_mul_left (256*E^8) (Nat.pow_le_pow_right hvp (by decide : 11 ≤ 13))]

lemma long_hill_bound {H E V J M y Z : ℕ} (hp : 0 < H) (hv : 0 < V)
    (hm : 0 < M) (hZ : Z ≤ V*H*E) (hy : y^5 ≤ Z)
    (hV : V ≤ 3*J*y) (h27 : H^27 ≤ 256*E^8*V^13) :
    H^5 ≤ 7^10*E^2*(V*J^2*M^5) := by
  have h4 : V^4 ≤ 3^5*J^5*H*E := by
    apply Nat.le_of_mul_le_mul_left _ hv
    linarith only [Nat.pow_le_pow_left hV 5,Nat.mul_le_mul_left (3^5*J^5) (hy.trans hZ)]
  have hconst : 256*3^10 ≤ (7^10)^5 := by
    decide
  have h1 : 256*3^10 ≤ (7^10)^5*M^25 := hconst.trans
    (Nat.le_mul_of_pos_right _ (pow_pos hm 25))
  apply le_of_not_gt
  intro hn
  have hh := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hn (by decide : 5 ≠ 0))
    (show 0 < H^2 by positivity)
  linarith only [hh,h27,Nat.mul_le_mul_left (256*E^8*V^5) (Nat.pow_le_pow_left h4 2),
    Nat.mul_le_mul_left (E^10*V^5*J^10*H^2) h1]

lemma middle_hill_bound {H E V J M y Z : ℕ} (hp : 0 < H) (hv : 0 < V)
    (hm : 0 < M) (hZ : Z ≤ V*H*E) (hy : y^4 ≤ Z)
    (hV : V ≤ 3*J*y) (hM : V ≤ 300*J*M^7) (h16 : H^16 ≤ 32*E^5*V^8) :
    H^5 ≤ 7^10*E^2*(V*J^2*M^5) := by
  have h3 : V^3 ≤ 3^4*J^4*H*E := by
    apply Nat.le_of_mul_le_mul_left _ hv
    linarith only [Nat.pow_le_pow_left hV 4,Nat.mul_le_mul_left (3^4*J^4) (hy.trans hZ)]
  have hconst : 32*3^4*300^2 ≤ (7^10)^3 := by
    decide
  have h1 : 32*3^4*300^2 ≤ (7^10)^3*M := hconst.trans (Nat.le_mul_of_pos_right _ hm)
  apply le_of_not_gt
  intro hn
  have hh := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hn (by decide : 3 ≠ 0)) hp
  linarith only [hh,h16,
    Nat.mul_le_mul_left (32*E^5*V^3) (Nat.mul_le_mul h3 (Nat.pow_le_pow_left hM 2)),
    Nat.mul_le_mul_left (E^6*V^3*J^6*H*M^14) h1]

lemma repeated_b_cost {H E V M b L q h β : ℕ}
    (hb : 7 ≤ b) (hq0 : 0 < q) (hp : 0 < H) (hv : 2 ≤ V) (he : 2 ≤ E)
    (hm : 0 < M) (hL : 0 < L) (hVb : V ≤ 3*L*b^2) (hB : row b = q^β*M)
    (hb2 : b^2 ∣ q^h-1) (hβ : β ≤ h) (hZ : q^h ≤ V*H*E)
    (hg : H ≤ V ∧ (H^3 ≤ V ∨ (H ≤ E^2 ∧ H^2 ≤ V) ∨
      (H ≤ E ∧ H^3 ≤ 2*V^2) ∨ H^2 ≤ 2*E)) :
    H^5 ≤ 7^10*E^2*(V*(L*M)^2*M^5) := by
  obtain ⟨h5,_,h16,h27⟩ := geo_bounds hp hv he hg
  have hB1 : b^2 ≤ q^β*M := by rw [← hB]; unfold row;omega
  let J := L*M
  have hdB : q^β ∣ row b := ⟨M,hB⟩
  have hhill : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → j*β ≤ h → h ≤ (j+1)*β → b ≤ 10*M^j := by
    intro j hj hj4 h1 h2
    have hh := hill hb hq0 hj hj4 h1 h2 hdB hb2
    rw [hB,Nat.mul_div_cancel_left _ (pow_pos hq0 β)] at hh
    exact hh
  by_cases hshort : h ≤ 4*β
  · have hlim : b ≤ 10*M^3 := by
      by_cases h1 : h ≤ 2*β
      · exact (hhill 1 le_rfl (by decide) (by omega) h1).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by decide)))
      by_cases h2' : h ≤ 3*β
      · exact (hhill 2 (by decide) (by decide) (by omega) h2').trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by decide)))
      exact hhill 3 (by decide) (by decide) (by omega) hshort
    have h1 : V ≤ 300*L*M^6 := by
      linarith only [hVb,Nat.mul_le_mul_left (3*L) (Nat.pow_le_pow_left hlim 2)]
    have h2 : 1200 ≤ 7^10*L*M := le_trans (by decide : 1200 ≤ 7^10)
      ((Nat.le_mul_of_pos_right _ hL).trans (Nat.le_mul_of_pos_right _ hm))
    linarith only [h5,Nat.mul_le_mul_left (4*E^2*V) h1,
      Nat.mul_le_mul_left (E^2*V*L*M^6) h2]
  have hVy : V ≤ 3*J*q^β := by
    unfold J
    linarith only [hVb,Nat.mul_le_mul_left (3*L) hB1]
  have hgoal : H^5 ≤ 7^10*E^2*(V*J^2*M^5) := by
    by_cases hlong : 5*β ≤ h
    · have hy : (q^β)^5 ≤ q^h := by
        rw [← pow_mul,mul_comm β]
        exact Nat.pow_le_pow_right hq0 hlong
      exact long_hill_bound hp (by omega : 0 < V) hm hZ hy hVy h27
    have hy : (q^β)^4 ≤ q^h := by
      rw [← pow_mul,mul_comm β]
      exact Nat.pow_le_pow_right hq0 (by omega)
    have hlim := hhill 4 (by decide) le_rfl (by omega) (by omega)
    have hM : V ≤ 300*J*M^7 := by
      unfold J
      linarith only [hVb,Nat.mul_le_mul_left (3*L) (Nat.pow_le_pow_left hlim 2)]
    exact middle_hill_bound hp (by omega : 0 < V) hm hZ hy hVy hM h16
  exact hgoal

lemma one_b_cost {H E V D U M a b q β : ℕ} (hab : a < b) (hq : 7 ≤ q)
    (hd : 6 ≤ D) (hu : 0 < U) (hm : 0 < M) (hV : V ≤ D*a^2*b)
    (hB : row b = q^β*M)
    (hmin : H ≤ 3*D^2 ∨ a^2 ≤ 3*D^2*U ∨ q^β ≤ 3*D^2)
    (h5 : H^5 ≤ 4*E^2*V^2) (h2 : H^2 ≤ E^2*V) :
    H^5 ≤ q^21*E^2*(D*a^2*b^2*D^6*U^7*M^7) := by
  have hq1 : 27 ≤ q^21 := le_trans (by decide) (Nat.pow_le_pow_left hq 21)
  have hU : U ≤ U^7 := by simpa using Nat.pow_le_pow_right hu (show 1 ≤ 7 by decide)
  have hM : M ≤ M^7 := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ 7 by decide)
  have hco : 27*(U*M) ≤ q^21*(U^7*M^7) := Nat.mul_le_mul hq1 (Nat.mul_le_mul hU hM)
  apply le_trans (b := 27*E^2*D^7*a^2*b^2*U*M)
  · rcases hmin with h|h
    · have hb : b ≤ b^2*U*M := by
        have hb0 : 0 < b := by omega
        have hb1 : b ≤ b^2 := by simpa using Nat.pow_le_pow_right hb0 (show 1 ≤ 2 by decide)
        exact (hb1.trans (Nat.le_mul_of_pos_right _ hu)).trans (Nat.le_mul_of_pos_right _ hm)
      linarith only [Nat.mul_le_mul h2 (Nat.pow_le_pow_left h 3),
        Nat.mul_le_mul_left (27*E^2*D^6) hV,
        Nat.mul_le_mul_left (27*E^2*D^7*a^2) hb]
    have ha : a^2 ≤ 3*D^2*U*M := by
      rcases h with h|h
      · exact h.trans (Nat.le_mul_of_pos_right _ hm)
      · have h1 : a^2 ≤ q^β*M := by
          rw [← hB]
          exact (Nat.pow_le_pow_left hab.le 2).trans (by unfold row;omega)
        exact h1.trans (Nat.mul_le_mul_right _ (h.trans (Nat.le_mul_of_pos_right _ hu)))
    have hD : 12*D^4 ≤ 27*D^7 := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right (by omega) (by decide))
    linarith only [h5,Nat.mul_le_mul_left (4*E^2) (Nat.pow_le_pow_left hV 2),
      Nat.mul_le_mul_left (4*E^2*D^2*a^2*b^2) ha,
      Nat.mul_le_mul_right (E^2*a^2*b^2*U*M) hD]
  · linarith only [Nat.mul_le_mul_right (E^2*D^7*a^2*b^2) hco]

lemma last_geo {a b c q s H V E D U M : ℕ} (hd : 0 < D) (hc : c+1=H*E)
    (hv : V=D*a^2*b^2) (hb : D*E*U*M ≤ 2*q*s)
    (h : H^5 ≤ q^21*E^2*(V*D^6*U^7*M^7)) : Bound a b c q s := by
  rw [hv] at h
  unfold Bound
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (show c < H*E by omega) (by decide : 5 ≠ 0)) hd,
    Nat.mul_le_mul_right (D*E^5) h,
    Nat.mul_le_mul_left (D*q^21*a^2*b^2) (Nat.pow_le_pow_left hb 7)]

lemma split_send_prime {p S T : ℕ} (hp : p.Prime)
    (hd : p^2 ∣ S*T) (hn : ¬ p^2 ∣ T) :
    ∃ r : ℕ, (r=p ∨ r=p^2) ∧ r ∣ S ∧ p^2 ∣ r*T := by
  by_cases ht : p ∣ T
  · have hs : p ∣ S := by
      by_contra h
      exact hn (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hd)
    exact ⟨p,.inl rfl,hs,by rw [pow_two];exact Nat.mul_dvd_mul_left p ht⟩
  · have hs := ((hp.coprime_iff_not_dvd.mpr ht).pow_left 2).dvd_of_dvd_mul_right hd
    exact ⟨p^2,.inr rfl,hs,dvd_mul_right _ _⟩

lemma Data.split_send {a b c q e s : ℕ} (d : Data a b c q e s)
    (bad : ¬Bound a b c q s) (hc : c ∣ sig (q^e))
    (hs : a^2*b^2 ∣ sig (q^e)*sig s) :
    ∃ r t v u : ℕ, (r=a ∨ r=a^2) ∧ (t=b ∨ t=b^2) ∧
      sig (q^e)=c*r*t*v ∧ (r*t)*sig s = (a^2*b^2)*u := by
  obtain ⟨r,hr,hrS,hrT⟩ := split_send_prime d.pa ((dvd_mul_right _ _).trans hs)
    (fun h => bad (d.a2_from_tail hc h))
  obtain ⟨t,ht,htS,htT⟩ := split_send_prime d.pb ((dvd_mul_left _ _).trans hs)
    (fun h => bad (d.b2_from_tail hc h))
  have hra : r ∣ a^2 := by
    rcases hr with h|h <;> rw [h]
    exact dvd_pow_self _ (by decide)
  have htb : t ∣ b^2 := by
    rcases ht with h|h <;> rw [h]
    exact dvd_pow_self _ (by decide)
  have hab := ((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).pow 2 2
  have hca := ((Nat.coprime_primes d.pc d.pa).mpr (d.ab.trans d.bc).ne').pow_right 2
  have hcb := ((Nat.coprime_primes d.pc d.pb).mpr d.bc.ne').pow_right 2
  have cr := hca.of_dvd_right hra
  have crt := (hcb.of_dvd_right htb).mul_left ((hab.of_dvd_left hra).of_dvd_right htb)
  obtain ⟨v,hv⟩ := crt.mul_dvd_of_dvd_of_dvd (cr.mul_dvd_of_dvd_of_dvd hc hrS) htS
  have ha : a^2 ∣ r*t*sig s := by
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left hrT _
  have hb : b^2 ∣ r*t*sig s := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right htT _
  obtain ⟨u,hu⟩ := hab.mul_dvd_of_dvd_of_dvd ha hb
  exact ⟨r,t,v,u,hr,ht,hv,hu⟩

lemma Data.share_budget {a b c q e s r t v u : ℕ} (d : Data a b c q e s)
    (hS : sig (q^e) = c*r*t*v) (hT : (r*t)*sig s = (a^2*b^2)*u) :
    let γ := (c+1).factorization q
    let E := (c+1)/q^γ
    let U := row a / q^(row a).factorization q
    let M := row b / q^(row b).factorization q
    γ ≤ e ∧ ((q-1)*v)*E*U*M ≤ 2*q*s := by
  let γ := (c+1).factorization q
  let E := (c+1)/q^γ
  let U := row a / q^(row a).factorization q
  let M := row b / q^(row b).factorization q
  have hq := d.q3
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hc := d.pc.pos
  have heq : v*(c+1)*row a*row b*u = q^e*(2*s) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < a^2*b^2*c by positivity)
    have h := d.full
    rw [hS] at h
    linarith only [h,congrArg (fun x => x*(c*v*row a*row b*(c+1))) hT]
  have hq2 : q.Coprime 2 := d.pq.coprime_iff_not_dvd.mpr (fun h =>
    (show 2 < q by omega).not_ge (Nat.le_of_dvd (by decide) h))
  have hγ : q^γ ∣ q^e := by
    apply ((hq2.mul_right d.cop.symm).pow_left γ).dvd_of_dvd_mul_right
    rw [← heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Nat.ordProj_dvd (c+1) q) _) _) _) _
  have hv : q.Coprime v := by
    apply d.pq.coprime_iff_not_dvd.mpr
    intro h
    have h1 : q ∣ sig (q^e) := by rw [hS];exact dvd_mul_of_dvd_right h _
    have h2 : q ∣ sig (q^e)*(q-1)+1 := by rw [d.geom];exact dvd_pow_self _ (by omega)
    exact d.pq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h1 _)).mp h2)
  have hE : E.Coprime q := coprime_div_pow_factorization d.pq (by omega : c+1 ≠ 0)
  have hU : U.Coprime q := coprime_div_pow_factorization d.pq
    (by unfold row;omega : row a ≠ 0)
  have hM : M.Coprime q := coprime_div_pow_factorization d.pq
    (by unfold row;omega : row b ≠ 0)
  have hdiv : v*E*U*M ∣ 2*s := by
    have hcop := ((hv.mul_right hE.symm).mul_right hU.symm).mul_right hM.symm
    apply (hcop.symm.pow_right e).dvd_of_dvd_mul_left
    rw [← heq]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul_left v (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (c+1) q)))
      (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (row a) q)))
      (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (row b) q))) _
  refine ⟨(Nat.pow_le_pow_iff_right d.pq.one_lt).mp
    (Nat.le_of_dvd (pow_pos d.pq.pos e) hγ),?_⟩
  change (q-1)*v*E*U*M ≤ 2*q*s
  linarith only [Nat.mul_le_mul (Nat.sub_le q 1)
    (Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) d.ps) hdiv)]

lemma Data.residual_budget {a b c q e s v R : ℕ} (d : Data a b c q e s)
    (hR : R ∣ a^2) (hS : sig (q^e)*R=c*a^2*b^2*v) :
    let γ := (c+1).factorization q
    let E := (c+1)/q^γ
    let U := row a/q^(row a).factorization q
    let M := row b/q^(row b).factorization q
    let G := sig s/q^(sig s).factorization q
    γ ≤ e ∧ v*E*U*M*G = 2*s*R := by
  let γ := (c+1).factorization q
  let E := (c+1)/q^γ
  let U := row a/q^(row a).factorization q
  let M := row b/q^(row b).factorization q
  let G := sig s/q^(sig s).factorization q
  let k := γ+(row a).factorization q+(row b).factorization q+(sig s).factorization q
  have hq := d.q3
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hc := d.pc.pos
  have heq : v*(c+1)*row a*row b*sig s = q^e*(2*s*R) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < a^2*b^2*c by positivity)
    have h := d.full
    have h1 := congrArg (fun t => R*t) h
    linarith only [h1,congrArg (fun t => t*(sig s*row a*row b*(c+1))) hS]
  have hsplit : q^k*(v*E*U*M*G) = q^e*(2*s*R) := by
    have e1 : q^γ*E = c+1 := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
    have e2 : q^(row a).factorization q*U = row a := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
    have e3 : q^(row b).factorization q*M = row b := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
    have e4 : q^(sig s).factorization q*G = sig s := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
    unfold k
    rw [pow_add,pow_add,pow_add]
    calc
      _ = v*(q^γ*E)*(q^(row a).factorization q*U)*(q^(row b).factorization q*M)*
          (q^(sig s).factorization q*G) := by ring
      _ = _ := by rw [e1,e2,e3,e4];exact heq
  have hq2 : q.Coprime 2 := d.pq.coprime_iff_not_dvd.mpr (fun h =>
    (show 2 < q by omega).not_ge (Nat.le_of_dvd (by decide) h))
  have hqr : Nat.Coprime q R := d.pq.coprime_iff_not_dvd.mpr fun h =>
    d.qa.ne ((Nat.prime_dvd_prime_iff_eq d.pq d.pa).mp (d.pq.dvd_of_dvd_pow (h.trans hR)))
  have hright := (hq2.mul_right d.cop.symm).mul_right hqr
  have hv : q.Coprime v := by
    apply d.pq.coprime_iff_not_dvd.mpr
    intro h
    have h1 : q ∣ sig (q^e) := by
      apply hqr.dvd_of_dvd_mul_right
      rw [hS]
      exact dvd_mul_of_dvd_right h _
    have h2 : q ∣ sig (q^e)*(q-1)+1 := by rw [d.geom];exact dvd_pow_self _ (by omega)
    exact d.pq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h1 _)).mp h2)
  have hE : E.Coprime q := coprime_div_pow_factorization d.pq (by omega : c+1 ≠ 0)
  have hU : U.Coprime q := coprime_div_pow_factorization d.pq
    (by unfold row;omega : row a ≠ 0)
  have hM : M.Coprime q := coprime_div_pow_factorization d.pq
    (by unfold row;omega : row b ≠ 0)
  have hG : G.Coprime q := coprime_div_pow_factorization d.pq (sig_pos d.ps).ne'
  have hleft := (((hv.mul_right hE.symm).mul_right hU.symm).mul_right hM.symm).mul_right hG.symm
  have hke : q^k = q^e := by
    apply Nat.dvd_antisymm
    · apply (hright.pow_left k).dvd_of_dvd_mul_right
      rw [← hsplit]
      exact dvd_mul_right _ _
    · apply (hleft.pow_left e).dvd_of_dvd_mul_right
      rw [hsplit]
      exact dvd_mul_right _ _
  have he : k ≤ e := (Nat.pow_le_pow_iff_right d.pq.one_lt).mp hke.le
  rw [hke] at hsplit
  exact ⟨(show γ ≤ k by unfold k;omega).trans he,
    Nat.eq_of_mul_eq_mul_left (pow_pos d.pq.pos _) hsplit⟩

lemma no_a_small {b q D γ β : ℕ} (hd : 0 < D) (ob : Odd b) (ed : Even D)
    (hH : q^γ ∣ D*b^2-1) (hR : q^β ∣ row b) :
    min (q^γ) (q^β) ≤ max D b := by
  let P := min (q^γ) (q^β)
  have hb := ob.pos
  have hpair : P ∣ D*b^2-1 ∧ P ∣ row b := by
    unfold P
    rcases le_total γ β with h|h
    · have hr := (pow_dvd_pow q h).trans hR
      have hq := Nat.pos_of_dvd_of_pos hR (show 0 < row b by unfold row;omega)
      rw [min_eq_left (Nat.le_of_dvd hq (pow_dvd_pow q h))]
      exact ⟨hH,hr⟩
    · have hr := (pow_dvd_pow q h).trans hH
      have hq : 0 < q^γ := Nat.pos_of_dvd_of_pos hH (by
        have hb1 : 1 ≤ b^2 := Nat.succ_le_of_lt (pow_pos hb _)
        have hd1 : 2 ≤ D := by obtain ⟨k,hk⟩ := ed;omega
        have := Nat.mul_le_mul hd1 hb1
        omega)
      rw [min_eq_right (Nat.le_of_dvd hq (pow_dvd_pow q h))]
      exact ⟨hr,hR⟩
  have hx : P ∣ (D*b^2-1)*b := dvd_mul_of_dvd_left hpair.1 _
  have hy : P ∣ D*(b-1)*row b := dvd_mul_of_dvd_right hpair.2 _
  have he : (D*b^2-1)*b + b = D*(b-1)*row b + D := by
    have h1 := Nat.sub_add_cancel (show 1 ≤ D*b^2 by
      exact Nat.succ_le_of_lt (by positivity))
    unfold row
    linarith only [congrArg (fun x => x*b) h1,
      congrArg (fun x => D*x*(b^2+b+1)) (Nat.sub_add_cancel hb)]
  have hne : b ≠ D := fun h => Nat.not_even_iff_odd.mpr ob (h.symm ▸ ed)
  rcases lt_or_gt_of_ne hne with h|h
  · have hdvd : P ∣ D-b := by
      apply (Nat.dvd_add_right hy).mp
      rw [show D*(b-1)*row b+(D-b) = (D*b^2-1)*b by omega]
      exact hx
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdvd).trans (by omega)
  · have hdvd : P ∣ b-D := by
      apply (Nat.dvd_add_right hx).mp
      rw [show (D*b^2-1)*b+(b-D) = D*(b-1)*row b by omega]
      exact hy
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdvd).trans (by omega)

lemma no_a_cost {a b q D V E U M G H R : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hq : 7 ≤ q) (hd : 6 ≤ D) (hu : 0 < U) (he : 2 ≤ E) (hm : 0 < M)
    (hg : 0 < G) (hv : V=D*b^2) (hR : b^2 ≤ R*M) (ha2 : a^2 ≤ M*G)
    (hmin : min H R ≤ 3*D^2) (hsmall : min H R ≤ D+b+1)
    (h5 : H^5 ≤ 4*E^2*V^2) :
    H^5*a^12 ≤ q^21*E^2*(V*D^6*U^7*M^7*G^7) := by
  have hd0 : 0 < D := by omega
  have he0 : 0 < E := by omega
  have hv0 : 0 < V := by rw [hv];positivity
  rcases le_total H R with h|h
  · rw [min_eq_left h] at hmin hsmall
    have hH : H^5 ≤ 243*D^6*b^2 := by
      rcases le_total D b with h|h
      · have h2 : H ≤ 3*b := by omega
        linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left hmin 3) (Nat.pow_le_pow_left h2 2)]
      · have h2 : H ≤ 3*D := by omega
        linarith only [Nat.pow_le_pow_left h2 5,
          Nat.pow_le_pow_right hd0 (by decide : 5 ≤ 6),Nat.le_mul_of_pos_right (D^6)
            (pow_pos hb 2)]
    have h14 : a^12 ≤ (M*G)^7 := by
      linarith only [Nat.pow_le_pow_right ha (by decide : 12 ≤ 14),Nat.pow_le_pow_left ha2 7]
    have hq1 : 243 ≤ q^21*E^2*D*U^7 := by
      have h1 : 243 ≤ q^21 := le_trans (by decide) (Nat.pow_le_pow_left hq 21)
      exact h1.trans ((Nat.le_mul_of_pos_right _ (pow_pos he0 2)).trans
        ((Nat.le_mul_of_pos_right _ hd0).trans (Nat.le_mul_of_pos_right _ (pow_pos hu 7))))
    rw [hv]
    linarith only [Nat.mul_le_mul hH h14,Nat.mul_le_mul_right (D^6*b^2*M^7*G^7) hq1]
  · rw [min_eq_right h] at hmin
    have hb2 : b^2 ≤ 3*D^2*M := hR.trans (Nat.mul_le_mul_right M hmin)
    have hV : V ≤ 3*D^3*M := by
      rw [hv]
      linarith only [Nat.mul_le_mul_left D hb2]
    have hq1 : 12*D^3 < q^21*D^6*U^7*G := by
      have h1 : 12 < q^21 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hq 21)
      have h2 : D^3 ≤ D^6 := Nat.pow_le_pow_right hd0 (by decide)
      exact ((Nat.mul_lt_mul_of_pos_right h1 (pow_pos hd0 3)).trans_le
        (Nat.mul_le_mul_left _ h2)).trans_le
          ((Nat.le_mul_of_pos_right _ (pow_pos hu 7)).trans (Nat.le_mul_of_pos_right _ hg))
    linarith only [Nat.mul_le_mul h5 (Nat.pow_le_pow_left ha2 6),
      Nat.mul_le_mul_left (4*E^2*V*M^6*G^6) hV,
      Nat.mul_lt_mul_of_pos_right hq1 (show 0 < E^2*V*M^7*G^6 by positivity)]

lemma share_a_cost {a b D E U M G q H V X R : ℕ}
    (ha : 0 < a) (hab : a < b) (hd : 6 ≤ D) (hu : 0 < U) (hm : 0 < M)
    (hg : 0 < G) (hq : 7 ≤ q) (hv : V=D*a*b^2) (hx : a^2 ≤ X*U)
    (hy : b^2 ≤ R*M) (habu : a^2 ≤ 3*b*U*M) (ha2 : a^2 ≤ 20*q*D*E*U*M*G)
    (hmin : min H (min X R) ≤ 3*D^2) (hsmall : min H (min X R) ≤ D+a+1)
    (h5 : H^5 ≤ 4*E^2*V^2) (hJ : H^5 ≤ 7^10*E^2*(V*(D*a*M)^2*M^5)) :
    H^5*a^6 ≤ q^21*E^2*(V*D^6*U^7*M^7*G^7) := by
  have hd0 : 0 < D := by omega
  by_cases h : H ≤ min X R
  · rw [min_eq_left h] at hmin hsmall
    have hh : H^5 ≤ 243*D^5*a^3 := by
      rcases le_total a D with h|h
      · have hh := Nat.pow_le_pow_left (show H ≤ 3*D by omega) 5
        linarith only [hh,Nat.le_mul_of_pos_right (243*D^5) (pow_pos ha 3)]
      · have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hmin 2)
          (Nat.pow_le_pow_left (show H ≤ 3*a by omega) 3)
        linarith only [hh,Nat.mul_le_mul_right (243*a^3)
          (Nat.pow_le_pow_right hd0 (by decide : 4 ≤ 5))]
    have hc : 243*9*400 ≤ q^19*U^3*M^3*G^5 :=
      (show 243*9*400 ≤ 7^19 by decide).trans
        ((((Nat.pow_le_pow_left hq 19).trans (Nat.le_mul_of_pos_right _ (pow_pos hu 3))).trans
          (Nat.le_mul_of_pos_right _ (pow_pos hm 3))).trans
          (Nat.le_mul_of_pos_right _ (pow_pos hg 5)))
    rw [hv]
    linarith only [Nat.mul_le_mul_right (a^6) hh,
      Nat.mul_le_mul_left (243*D^5*a)
        (Nat.mul_le_mul (Nat.pow_le_pow_left habu 2) (Nat.pow_le_pow_left ha2 2)),
      Nat.mul_le_mul_right (q^2*D^7*a*b^2*E^2*U^4*M^4*G^2) hc]
  rw [min_eq_right (le_of_not_ge h)] at hmin hsmall
  by_cases h : X ≤ R
  · rw [min_eq_left h] at hmin hsmall
    have h4 : a^4 ≤ 27*D^2*U^3 := by
      rcases le_total a D with h|h
      · have h1 : a^2 ≤ 3*D*U :=
          hx.trans (Nat.mul_le_mul_right U (by omega))
        linarith only [Nat.pow_le_pow_left h1 2, Nat.mul_le_mul_left (9*D^2)
          (Nat.pow_le_pow_right hu (by decide : 2 ≤ 3)),Nat.zero_le (D^2*U^3)]
      · have h1 : a ≤ 3*U := by
          apply Nat.le_of_mul_le_mul_left _ ha
          linarith only [hx,Nat.mul_le_mul_right U (show X ≤ 3*a by omega)]
        have h2 := hx.trans (Nat.mul_le_mul_right U hmin)
        linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2]
    have hc : 7^10*27^2 ≤ q^21*U*G^7 :=
      (show 7^10*27^2 ≤ 7^21 by decide).trans
        (((Nat.pow_le_pow_left hq 21).trans (Nat.le_mul_of_pos_right _ hu)).trans
          (Nat.le_mul_of_pos_right _ (pow_pos hg 7)))
    linarith only [Nat.mul_le_mul_right (a^6) hJ,
      Nat.mul_le_mul_left (7^10*E^2*V*D^2*M^7) (Nat.pow_le_pow_left h4 2),
      Nat.mul_le_mul_right (E^2*V*D^6*U^6*M^7) hc]
  rw [min_eq_right (le_of_not_ge h)] at hmin hsmall
  have ha' := (Nat.pow_le_pow_left hab.le 2).trans hy
  have hv' : a^6*V ≤ 3^7*D^6*M^7 := by
    rw [hv]
    rcases le_total a D with h|h
    · have h1 := hy.trans (Nat.mul_le_mul_right M (show R ≤ 3*D by omega))
      have h2 := ha'.trans (Nat.mul_le_mul_right M (show R ≤ 3*D by omega))
      linarith only [Nat.mul_le_mul_left D
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h2 3) h) h1),
        Nat.mul_le_mul_left (3^4*D^6) (Nat.pow_le_pow_right hm (by decide : 4 ≤ 7)),
        Nat.zero_le (D^6*M^7)]
    · have h1 : a ≤ 3*M := by
        apply Nat.le_of_mul_le_mul_left _ ha
        linarith only [ha',Nat.mul_le_mul_right M (show R ≤ 3*a by omega)]
      have h2 := ha'.trans (Nat.mul_le_mul_right M hmin)
      have h8 : a^8 ≤ 3^6*D^4*M^6 := by
        linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h1 4) (Nat.pow_le_pow_left h2 2)]
      have h3 := hy.trans (Nat.mul_le_mul_right M (show R ≤ 3*a by omega))
      linarith only [Nat.mul_le_mul_left (D*a^7) h3,Nat.mul_le_mul_left (3*D*M) h8,
        Nat.mul_le_mul_right (3^7*M^7) (Nat.pow_le_pow_right hd0 (by decide : 5 ≤ 6))]
  have hc : 4*3^7 ≤ q^21*U^7*G^7 :=
    (show 4*3^7 ≤ 7^21 by decide).trans
      (((Nat.pow_le_pow_left hq 21).trans (Nat.le_mul_of_pos_right _ (pow_pos hu 7))).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hg 7)))
  linarith only [Nat.mul_le_mul_right (a^6) h5,
    Nat.mul_le_mul_left (4*E^2*V) hv',Nat.mul_le_mul_right (E^2*V*D^6*M^7) hc]

lemma absorb_residual {a b c q s H V E D U M G R : ℕ}
    (hr : 0 < R) (hc : c+1=H*E) (hv : V*R=D*a^2*b^2) (hb : D*E*U*M*G ≤ 2*q*s*R)
    (h : H^5*R^6 ≤ q^21*E^2*(V*D^6*U^7*M^7*G^7)) :
    Bound a b c q s := by
  unfold Bound
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ R^7 by omega)
  linarith only [Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (show c < H*E by omega) (by decide : 5 ≠ 0)) (pow_pos hr 7),
    Nat.mul_le_mul_right (R*E^5) h,
    congrArg (fun t => t*(q^21*E^7*D^6*U^7*M^7*G^7)) hv,
    Nat.mul_le_mul_left (q^21*a^2*b^2) (Nat.pow_le_pow_left hb 7)]

lemma row_product_loss {a b q U M α β : ℕ} (hab : a < b) (pq : q.Prime) (hq : 7 ≤ q)
    (hu : 0 < U) (hm : 0 < M) (hA : row a = q^α*U) (hB : row b = q^β*M) :
    a^2 ≤ 3*b*U*M := by
  rcases le_total α β with h|h
  · have hx := common_row_bound hab pq hq (show q^α ∣ row a from ⟨U,hA⟩)
      ((pow_dvd_pow q h).trans (show q^β ∣ row b from ⟨M,hB⟩))
    unfold row at hA
    linarith only [hA,Nat.mul_le_mul_right U hx,Nat.le_mul_of_pos_right (3*b*U) hm,
      Nat.zero_le a]
  have hy := common_row_bound hab pq hq
    ((pow_dvd_pow q h).trans (show q^α ∣ row a from ⟨U,hA⟩)) (show q^β ∣ row b from ⟨M,hB⟩)
  unfold row at hB
  linarith only [hB,Nat.mul_le_mul_right M hy,Nat.le_mul_of_pos_right (3*b*M) hu,
    Nat.zero_le b,Nat.pow_le_pow_left hab.le 2]

lemma Data.geo_inputs (d : Data a b c q e s) {V : ℕ}
    (hv : 2 ≤ V) (hz : q^(e+1) = 1+c*V) (hγ : (c+1).factorization q ≤ e) :
    let H := q^(c+1).factorization q
    let E := (c+1)/H
    2 ≤ E ∧ H ∣ V-1 ∧ H ≤ V ∧ (H^3 ≤ V ∨ (H ≤ E^2 ∧ H^2 ≤ V) ∨
      (H ≤ E ∧ H^3 ≤ 2*V^2) ∨ H^2 ≤ 2*E) := by
  let γ := (c+1).factorization q
  let H := q^γ
  let Y := q^(e+1-γ)
  let E := (c+1)/H
  change γ ≤ e at hγ
  have hE : c+1 = H*E := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have he2 : Even E := by
    have h : Even (H*E) := by rw [← hE];obtain ⟨i,hi⟩ := d.oc;exact ⟨i+1,by omega⟩
    apply (Nat.even_mul.mp h).resolve_left
    rintro ⟨u,hu⟩
    obtain ⟨k,hk⟩ := (d.oq.pow : Odd H)
    omega
  have he : 2 ≤ E := by
    have h0 : 0 < E := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hE;omega)
    obtain ⟨z,hz⟩ := he2
    omega
  have hy : Y*H = 1+c*V := by
    unfold Y H
    rw [← pow_add,Nat.sub_add_cancel (by omega : γ ≤ e+1),hz]
  have hh : H ∣ V-1 := by
    have hdv : H ∣ 1+c*V := ⟨Y,hy.symm.trans (mul_comm _ _)⟩
    have heq : H*E*V-(1+c*V) = V-1 := by rw [← hE,add_mul,one_mul];omega
    rw [← heq]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdv
  exact ⟨he,hh,growth_geo d.pq.pos d.oq hv he he2 (show H = q^γ by rfl)
    (show Y = q^(e+1-γ) by rfl) hE hy⟩

lemma Data.clean_rows (d : Data a b c q e s) (h : a^2 ∣ row b*sig s) :
    a^2 ≤ (row b/q^(row b).factorization q)*(sig s/q^(sig s).factorization q) := by
  let M := row b/q^(row b).factorization q
  let G := sig s/q^(sig s).factorization q
  have hB : row b = q^(row b).factorization q*M := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hG : sig s = q^(sig s).factorization q*G := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hm : 0 < M := Nat.pos_of_ne_zero (by intro he;rw [he,mul_zero] at hB;unfold row at hB;omega)
  have hg : 0 < G := Nat.pos_of_ne_zero (by
    intro he;rw [he,mul_zero] at hG;exact (sig_pos d.ps).ne' hG)
  apply Nat.le_of_dvd (Nat.mul_pos hm hg)
  have hcop := ((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').pow 2
    ((row b).factorization q+(sig s).factorization q)
  apply hcop.dvd_of_dvd_mul_left
  rw [pow_add,mul_mul_mul_comm,← hB,← hG]
  exact h

lemma geographic_lift {b q D γ β M : ℕ} (pq : q.Prime) (hd : 6 ≤ D)
    (hH : q^γ ∣ D*b^2-1) (hB : row b = q^β*M) (h : q^γ ≤ q^β)
    (hdb : D < b) : (q^γ)^2 ≤ 6*D*b ∨ b ≤ 6*D*M := by
  have hb : 0 < b := by omega
  have hd0 : 0 < D := by omega
  have hR : q^β ∣ row b := ⟨M,hB⟩
  have hdiv : q^γ ∣ q^β := by
    rcases le_total γ β with hl|hl
    · exact pow_dvd_pow q hl
    rw [le_antisymm h (Nat.pow_le_pow_right pq.pos hl)]
  have hdif : q^γ ∣ b-D := by
    have hx := dvd_mul_of_dvd_left hH b
    have hy : q^γ ∣ D*(b-1)*row b := dvd_mul_of_dvd_right (hdiv.trans hR) _
    have he : (D*b^2-1)*b+b = D*(b-1)*row b+D := by
      have h1 := Nat.sub_add_cancel (show 1 ≤ D*b^2 from Nat.succ_le_of_lt (by positivity))
      unfold row
      linarith only [congrArg (fun x => x*b) h1,
        congrArg (fun x => D*x*(b^2+b+1)) (Nat.sub_add_cancel hb)]
    apply (Nat.dvd_add_right hx).mp
    rw [show (D*b^2-1)*b+(b-D) = D*(b-1)*row b by omega]
    exact hy
  have hsq := pow_dvd_pow_of_dvd hdif 2
  have hs : (b-D)^2 < row b := by
    unfold row
    nlinarith [Nat.pow_le_pow_left (Nat.sub_le b D) 2]
  have hu : row b-(b-D)^2 ≤ 6*D*b := by
    have ht : (b-D)^2+2*b*D = b^2+D^2 := by
      nlinarith [Nat.sub_add_cancel hdb.le]
    unfold row
    apply Nat.sub_le_iff_le_add.mpr
    linarith only [ht,Nat.mul_le_mul_right b hd,hb,Nat.zero_le (D^2)]
  rcases le_total (γ*2) β with hk|hk
  · have h1 : (q^γ)^2 ∣ row b := by
      rw [← pow_mul]
      exact (pow_dvd_pow q hk).trans hR
    exact .inl ((Nat.le_of_dvd (Nat.sub_pos_of_lt hs) (Nat.dvd_sub h1 hsq)).trans hu)
  · have h1 : q^β ∣ (b-D)^2 := by
      rw [← pow_mul] at hsq
      exact (pow_dvd_pow q hk).trans hsq
    have hq1 := (Nat.le_of_dvd (Nat.sub_pos_of_lt hs) (Nat.dvd_sub hR h1)).trans hu
    right
    apply Nat.le_of_mul_le_mul_right _ hb
    unfold row at hB
    linarith only [hB,Nat.mul_le_mul_right M hq1,Nat.zero_le b]

lemma from_a_tail_cost {a b q D V E U M G H R : ℕ} (ha : 0 < a) (hab : a < b)
    (hq : 7 ≤ q) (hd : 6 ≤ D) (hu : 0 < U) (he : 2 ≤ E) (hm : 0 < M)
    (hg : a ≤ G) (hv : V=D*b^2) (hR : b^2 ≤ R*M)
    (h13 : a^13 ≤ 2*(80*(D*U*M)*E*G)^4) (habu : a^2 ≤ 3*b*U*M)
    (hmin : min H R ≤ 3*D^2) (hsmall : min H R ≤ D+b+1)
    (h5 : H^5 ≤ 4*E^2*V^2)
    (hl : H ≤ R → D < b → H^2 ≤ 6*D*b ∨ b ≤ 6*D*M) :
    H^5*a^12 ≤ q^21*E^2*(V*D^6*U^7*M^7*G^7) := by
  have hb := ha.trans hab
  have hd0 : 0 < D := by omega
  have he0 : 0 < E := by omega
  have hg0 := ha.trans_le hg
  rcases le_total R H with h|h
  · rw [min_eq_right h] at hsmall
    have hb7 : b^7 ≤ 3^7*D^5*U^7*M^7 := by
      rcases le_total D b with hdb|hbd
      · have hb3 : b ≤ 3*M := by
          apply Nat.le_of_mul_le_mul_left _ hb
          linarith only [hR,Nat.mul_le_mul_right M (show R ≤ 3*b by omega)]
        have hx : 1 ≤ D^5*U^7 := Nat.succ_le_of_lt (by positivity)
        linarith only [Nat.pow_le_pow_left hb3 7,Nat.mul_le_mul_right (3^7*M^7) hx]
      · have hb2 : b^2 ≤ 3*D*M := hR.trans
          (Nat.mul_le_mul_right M (by omega))
        have hx : 3^4*D^4*M^4 ≤ 3^7*D^5*U^7*M^7 :=
          Nat.mul_le_mul (le_trans (Nat.mul_le_mul (by decide)
            (Nat.pow_le_pow_right hd0 (by decide))) (Nat.le_mul_of_pos_right _ (pow_pos hu 7)))
              (Nat.pow_le_pow_right hm (by decide))
        linarith only [Nat.pow_le_pow_right hb (by decide : 7 ≤ 8),
          Nat.pow_le_pow_left hb2 4,hx]
    have h12 : b^2*a^12 ≤ 3^7*D^5*U^7*M^7*G^7 := by
      linarith only [Nat.mul_le_mul_left (b^2)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hab.le 5) (Nat.pow_le_pow_left hg 7)),
        Nat.mul_le_mul_right (G^7) hb7]
    have hc : 4*3^7 ≤ q^21 := le_trans (by decide) (Nat.pow_le_pow_left hq 21)
    rw [hv] at h5 ⊢
    linarith only [Nat.mul_le_mul_right (a^12) h5,
      Nat.mul_le_mul_left (4*E^2*D^2*b^2) h12,
      Nat.mul_le_mul_right (E^2*D^7*b^2*U^7*M^7*G^7) hc]
  rw [min_eq_left h] at hsmall hmin
  have hsplit : H ≤ 8*D*M ∨ H^2 ≤ 6*D*b := by
    by_cases hdb : D < b
    · rcases hl h hdb with h2|h6
      · exact .inr h2
      · exact .inl (by linarith only [hsmall,h6,hd,Nat.le_mul_of_pos_right D hm])
    exact .inl (by linarith only [hsmall,hdb,hd,Nat.le_mul_of_pos_right D hm])
  have h10 : H^10*a ≤ 8^10*D^10*U^10*M^10*b^4 := by
    rcases hsplit with h8|h2
    · have hx : a ≤ U^10*b^4 := hab.le.trans
        ((show b ≤ b^4 by simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 4)).trans
          (Nat.le_mul_of_pos_left _ (pow_pos hu 10)))
      linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h8 10) hx]
    rcases le_total a (D^2) with hda|had
    · have hx : 6^4*3^2 ≤ 8^10*U^10*M^10 :=
        le_trans (by decide) ((Nat.le_mul_of_pos_right _ (pow_pos hu 10)).trans
          (Nat.le_mul_of_pos_right _ (pow_pos hm 10)))
      linarith only [Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h2 4)
        (Nat.pow_le_pow_left hmin 2)) hda,Nat.mul_le_mul_right (D^10*b^4) hx]
    have hx : 3^13*U^3*M^3*b^3 ≤ 8^10*U^10*M^10*b^4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right hu (by decide))) (Nat.pow_le_pow_right hm (by decide)))
        (Nat.pow_le_pow_right hb (by decide))
    linarith only [Nat.mul_le_mul_right a (Nat.pow_le_pow_left hmin 10),
      Nat.mul_le_mul_left (3^10*D^10*a) (Nat.pow_le_pow_left had 5),
      Nat.mul_le_mul_left (3^10*D^10) (Nat.pow_le_pow_left habu 3),
      Nat.mul_le_mul_right (D^10) hx]
  have h24 : a^24 ≤ 2*80^4*D^4*U^4*M^4*E^4*G^14*a := by
    linarith only [Nat.mul_le_mul_right a (Nat.mul_le_mul h13 (Nat.pow_le_pow_left hg 10))]
  have hc : 2*80^4*8^10 < q^42 :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hq 42)
  rw [hv]
  by_contra! hbad
  linarith only [Nat.pow_lt_pow_left hbad (by decide : 2 ≠ 0),
    Nat.mul_le_mul_left (H^10) h24,
    Nat.mul_le_mul_left (2*80^4*D^4*U^4*M^4*E^4*G^14) h10,
    Nat.mul_lt_mul_of_pos_right hc (show 0 < D^14*U^14*M^14*E^4*G^14*b^4 by positivity)]

lemma factor_row {a r : ℕ} (ha : 0 < a) (hr : r = a ∨ r = a^2) :
    0 < r ∧ r ≤ a^2 ∧ row a ∣ row r := by
  rcases hr with rfl|rfl
  · exact ⟨ha,by nlinarith,dvd_refl _⟩
  refine ⟨pow_pos ha _,le_rfl,a^2-a+1,?_⟩
  unfold row
  linarith only [congrArg (fun t => (a^2+a+1)*t)
    (Nat.sub_add_cancel (show a ≤ a^2 by nlinarith))]

lemma pair_basic {a b q α β γ D : ℕ} (pq : q.Prime) (hq : 7 ≤ q) (hd : 6 ≤ D)
    (hab : a < b) (oa : Odd a) (ob : Odd b) (ed : Even D) (hA : q^α ∣ row a)
    (hB : q^β ∣ row b) (hH : q^γ ∣ D*b^2-1) :
    (q^β ≤ 2*D^2 ∨ q^γ ≤ 2*D^2) ∧
    (q^β ≤ D ∨ q^γ ≤ D ∨ q^β ≤ b ∨ q^γ ≤ b) ∧
    (q^α ≤ 2*b ∨ q^β ≤ 2*b) ∧
    (q^β ≤ 4*a ∨ q^γ ≤ 4*a ∨ q^α ≤ 4*a ∨ q^β ≤ 4*D ∨ q^γ ≤ 4*D ∨ q^α ≤ 4*D) := by
  refine ⟨?_,?_,?_,?_⟩
  · let n := min β γ
    have h : q^n ∣ row b := (pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hB
    have hh : q^n ∣ D*b^1*b^1-1 := by
      rw [pow_one,mul_assoc,← pow_two]
      exact (pow_dvd_pow q (show n ≤ γ by unfold n;omega)).trans hH
    have hl : q^n ≤ 2*D^2 := by
      rcases inverse_row_split pq hq (by omega) ob.pos ob.pos h h hh with h1|h2
      · exact (Nat.le_of_dvd (by omega : 0 < D-1) h1).trans ((Nat.sub_le _ _).trans (by nlinarith))
      exact (Nat.le_of_dvd (show 0 < row D by unfold row;omega) h2).trans (row_bound (by omega)).le
    rcases (show n=β ∨ n=γ by unfold n;omega) with h|h <;> rw [h] at hl <;> omega
  · have hs := no_a_small (by omega : 0 < D) ob ed hH hB
    omega
  · let n := min α β
    have h1 := (pow_dvd_pow q (show n ≤ α by unfold n;omega)).trans hA
    have h2 := (pow_dvd_pow q (show n ≤ β by unfold n;omega)).trans hB
    have hl := common_row_sum hab pq hq h1 h2
    rcases (show n=α ∨ n=β by unfold n;omega) with h|h <;> rw [h] at hl <;> omega
  · have hs := min_a pq hq hd oa ed hA hB (γ := γ) (i := 0)
      (by simpa only [pow_zero,mul_one] using hH) ob.pos
    omega

lemma pair_hill {b q β h V H E : ℕ} (hb : 7 ≤ b) (hq : 0 < q) (hB : q^β ∣ row b)
    (hb2 : b^2 ∣ q^h-1) (hβ : β ≤ h) (hZ : q^h ≤ V*H*E) :
    (q^β)^4 ≤ V*H*E ∨ (q^β)^3 ≤ 32*b^5 := by
  by_cases ht : 4*β ≤ h
  · left
    rw [← pow_mul,mul_comm β]
    exact (Nat.pow_le_pow_right hq ht).trans hZ
  right
  let M := row b / q^β
  have hM : q^β*M = row b := Nat.mul_div_cancel' hB
  have hm : 0 < M := Nat.pos_of_ne_zero (by
    intro h0; rw [h0,mul_zero] at hM;unfold row at hM;omega)
  have hbM : b ≤ 10*M^3 := by
    by_cases h1 : h ≤ 2*β
    · exact (hill hb hq (j:=1) le_rfl (by decide) (by omega) h1 hB hb2).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by decide)))
    by_cases h2 : h ≤ 3*β
    · exact (hill hb hq (j:=2) (by decide) (by decide) (by omega) h2 hB hb2).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by decide)))
    exact hill hb hq (j:=3) (by decide) (by decide) (by omega) (by omega) hB hb2
  have h3 : 3*(q^β*M) ≤ 4*b^2 := by rw [hM];unfold row;nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
  linarith only [Nat.mul_le_mul_right ((q^β)^3) hbM, Nat.pow_le_pow_left h3 3,
    Nat.zero_le (b^6)]

end RedBOneOutsideHighValuationAux
