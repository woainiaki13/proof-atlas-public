import Mathlib.FieldTheory.Finite.Basic
import Conjectures.OddPerfect.RedBEulerTopThreeProduct

namespace RedBOneOutsideHighValuationAux

/-- If c receives the high power and sends two copies to b, the high
power cannot be entirely supplied by two copies of the square row at b. -/
lemma square_row_obstruction {b c X : ℕ} (hb : 7 ≤ b) (hc : 0 < c)
    (hbc : 2 * b ^ 2 ∣ c + 1) (hX : 1 < X) (hmod : c ∣ X - 1) :
    ¬ X ∣ (b ^ 2 + b + 1) ^ 2 := by
  obtain ⟨d, hd⟩ := hbc
  have hsize : 2 * b ^ 2 ≤ c + 1 :=
    Nat.le_of_dvd (by omega) ⟨d, hd⟩
  obtain ⟨v, hv⟩ := hmod
  cases v with
  | zero => simp at hv; omega
  | succ v =>
    have hx : X = c * (v + 1) + 1 := by omega
    rintro ⟨k, hk⟩
    have hdiv : b ^ 2 ∣ 2 * b + 1 + v * k := by
      have h₁ : b ^ 2 ∣ (b ^ 2 + b + 1) ^ 2 + v * k := by
        refine ⟨2 * d * (v + 1) * k, ?_⟩
        rw [hk, hx]
        calc
          _ = (c + 1) * (v + 1) * k := by ring
          _ = _ := by rw [hd]; ring
      have h₂ : b ^ 2 ∣ b ^ 2 * (b ^ 2 + 2 * b + 3) := dvd_mul_right _ _
      rw [show (b ^ 2 + b + 1) ^ 2 + v * k =
          b ^ 2 * (b ^ 2 + 2 * b + 3) + (2 * b + 1 + v * k) by ring] at h₁
      exact (Nat.dvd_add_right h₂).mp h₁
    have hb' := Nat.le_of_dvd (by omega) hdiv
    have hpoly : (b ^ 2 + b + 1) ^ 2 + (2 * b + 1) * c < b ^ 2 * c := by
      have hpos : 6 * b + 6 < b ^ 2 := by nlinarith
      have h1 := Nat.mul_lt_mul_of_pos_left hpos (show 0 < b ^ 2 by positivity)
      have h2 : (2 * b + 1) * (c + 1) + b ^ 2 * (2 * b ^ 2) ≤
          b ^ 2 * (c + 1) + (2 * b + 1) * (2 * b ^ 2) := by
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 * b + 1 ≤ b ^ 2 by omega)
        linarith [Nat.mul_le_mul_left u hsize, congrArg (fun x => x * (c + 1)) hu,
          congrArg (fun x => x * (2 * b ^ 2)) hu]
      linarith
    have hlt : v * k * c ≤ (b ^ 2 + b + 1) ^ 2 := by
      rw [hk, hx]
      nlinarith
    linarith [Nat.mul_le_mul_right c hb']

lemma high_row_congruence {q e c : ℕ} (hq : q.Prime)
    (hs : c ∣ (q ^ e).divisors.sum id) : c ∣ q ^ (e + 1) - 1 := by
  rw [Nat.divisors_prime_pow hq] at hs
  have hs' : c ∣ ∑ i ∈ Finset.range (e + 1), q ^ i := by simpa using hs
  rw [← geom_sum_mul_of_one_le hq.pos (e + 1)]
  exact dvd_mul_of_dvd_left hs' _

lemma twice_square_row_valuation_le {q e b c : ℕ} (hq : q.Prime)
    (hb : 7 ≤ b) (hc : 0 < c) (hodd : Odd c)
    (hs : c ∣ (q ^ e).divisors.sum id) (hbc : b ^ 2 ∣ (c + 1) / 2) :
    2 * (b ^ 2 + b + 1).factorization q ≤ e := by
  have htwo : 2 * b ^ 2 ∣ c + 1 := by
    have h := Nat.mul_dvd_mul_left 2 hbc
    rw [show 2 * ((c + 1) / 2) = c + 1 by obtain ⟨k, rfl⟩ := hodd; omega] at h
    exact h
  have hgt : 1 < q ^ (e + 1) := one_lt_pow₀ hq.one_lt (by omega)
  by_contra! h
  apply square_row_obstruction hb hc htwo hgt (high_row_congruence hq hs)
  apply dvd_trans (pow_dvd_pow q (show e + 1 ≤ (b ^ 2 + b + 1).factorization q * 2 by omega))
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) 2

open RedBEulerTopThreeProductAux

abbrev slots (t : ℕ) := t.primeFactors.filter (fun q => 6 ≤ t.factorization q)
abbrev capped (t : ℕ) := ∏ q ∈ t.primeFactors, q ^ (min 4 (t.factorization q))
abbrev sig (t : ℕ) := t.divisors.sum id
abbrev row (a : ℕ) := a ^ 2 + a + 1

lemma sig_pos {t : ℕ} (ht : 0 < t) : 0 < sig t := by
  have h : t ∈ t.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, ht.ne'⟩
  exact ht.trans_le (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h)

lemma sig_split {x y : ℕ} (h : x.Coprime y) : sig (x*y) = sig x * sig y :=
  Nat.Coprime.sum_divisors_mul h

lemma sig_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sig (p^e) = ∑ i ∈ Finset.range (e+1), p^i := by
  unfold sig
  rw [Nat.divisors_prime_pow hp]
  simp

lemma sig_power_odd {p e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : Odd (sig (p^e))) : Even e := by
  rw [sig_pp hp] at hs
  have hh : (∑ i ∈ Finset.range (e+1), p^i) % 2 = (e+1) % 2 := by
    rw [Finset.sum_nat_mod]
    simp [Nat.pow_mod, Nat.odd_iff.mp ho]
  rw [Nat.odd_iff] at hs
  rw [Nat.even_iff]
  omega

lemma split_cap {t q : ℕ} (ht : 0 < t) (ho : Odd t) (hs : Odd (sig t))
    (hslots : slots t = {q}) :
    capped t = q^4 * (t / q^t.factorization q) := by
  have hmem : q ∈ slots t := by rw [hslots]; simp
  obtain ⟨hm, h6⟩ := Finset.mem_filter.mp hmem
  have hsmall : ∀ p ∈ t.primeFactors.erase q, t.factorization p ≤ 4 := by
    intro p hp
    obtain ⟨hne, hpt⟩ := Finset.mem_erase.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hpt
    have hlt : t.factorization p < 6 := by
      by_contra! he
      have hmem' : p ∈ slots t := Finset.mem_filter.mpr ⟨hpt, he⟩
      rw [hslots, Finset.mem_singleton] at hmem'
      exact hne hmem'
    have cop := (coprime_div_pow_factorization hp' ht.ne').pow_right (t.factorization p)
    have hd : sig (p ^ t.factorization p) ∣ sig t := by
      exact ⟨_, (congrArg sig (Nat.div_mul_cancel (Nat.ordProj_dvd t p)).symm).trans
        ((sig_split cop).trans (mul_comm _ _))⟩
    obtain ⟨k, hk⟩ := sig_power_odd hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpt))
      (hs.of_dvd_nat hd)
    omega
  have ht' : t / q^t.factorization q =
      ∏ p ∈ t.primeFactors.erase q, p^t.factorization p := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.prime_of_mem_primeFactors hm).pos (t.factorization q))
    rw [Nat.div_mul_cancel (Nat.ordProj_dvd t q), Finset.prod_erase_mul _ _ hm]
    exact Nat.prod_primeFactors_pow_factorization ht.ne'
  rw [ht']
  unfold capped
  rw [← Finset.mul_prod_erase _ _ hm, min_eq_left (show 4 ≤ t.factorization q by omega)]
  congr 1
  exact Finset.prod_congr rfl (fun p hp => by rw [min_eq_right (hsmall p hp)])

structure Data (a b c q e s : ℕ) : Prop where
  pa : a.Prime
  pb : b.Prime
  pc : c.Prime
  pq : q.Prime
  oa : Odd a
  ob : Odd b
  oc : Odd c
  oq : Odd q
  qa : q < a
  ab : a < b
  bc : b < c
  ps : 0 < s
  he : 6 ≤ e
  even : Even e
  bal : sig (q^e) * sig s * row a * row b * ((c+1)/2) = q^e * s * a^2 * b^2 * c
  cop : Nat.Coprime s q
  odd_s : Odd s
  small : ∀ p ∈ s.primeFactors, p < a ∧ s.factorization p ≤ 4

lemma extract_data {n a b c : ℕ} (hodd : Odd n) (hperf : n.Perfect)
    (ha_mem : a ∈ n.primeFactors) (hb_mem : b ∈ n.primeFactors) (hc_mem : c ∈ n.primeFactors)
    (hab : a < b) (hbc : b < c)
    (hmax : ∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a)
    (hfa : n.factorization a = 2) (hfb : n.factorization b = 2) (hfc : n.factorization c = 1)
    (hcard : (slots (n / (a^2*b^2*c))).card = 1) :
    ∃ q e s, Data a b c q e s ∧ capped (n / (a^2*b^2*c)) = q^4*s ∧
      q ∈ (n / (a^2*b^2*c)).primeFactors ∧ e = (n / (a^2*b^2*c)).factorization q ∧
      q^e*s*a^2*b^2*c = n := by
  have hn : 0 < n := hperf.2
  have ha := Nat.prime_of_mem_primeFactors ha_mem
  have hb := Nat.prime_of_mem_primeFactors hb_mem
  have hc := Nat.prime_of_mem_primeFactors hc_mem
  have hoa := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors ha_mem)
  have hob := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hb_mem)
  have hoc := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hc_mem)
  have copab := ((Nat.coprime_primes ha hb).mpr hab.ne).pow 2 2
  have copabc := (((Nat.coprime_primes ha hc).mpr (hab.trans hbc).ne).pow_left 2).mul_left
    (((Nat.coprime_primes hb hc).mpr hbc.ne).pow_left 2)
  have hdiv := copabc.mul_dvd_of_dvd_of_dvd
    (copab.mul_dvd_of_dvd_of_dvd ((ha.pow_dvd_iff_le_factorization hn.ne').mpr hfa.ge)
      ((hb.pow_dvd_iff_le_factorization hn.ne').mpr hfb.ge))
    (Nat.dvd_of_mem_primeFactors hc_mem)
  set t := n / (a^2*b^2*c)
  have htn : t * (a^2*b^2*c) = n := Nat.div_mul_cancel hdiv
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at htn; omega)
  have hd : t ∣ n := ⟨_, htn.symm⟩
  have hto := hodd.of_dvd_nat hd
  have hfact : ∀ p ∈ t.primeFactors, p ≠ a ∧ p ≠ b ∧ p ≠ c := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp1 : 1 ≤ t.factorization p := by
      apply (hp'.pow_dvd_iff_le_factorization ht.ne').mp
      simpa using Nat.dvd_of_mem_primeFactors hp
    have hmul : t.factorization p + (a^2*b^2*c).factorization p = n.factorization p := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul ht.ne' (ne_zero_of_dvd_ne_zero hn.ne' hdiv), htn]
    have hv : ∀ k, p ^ k ∣ a^2*b^2*c → k < n.factorization p := by
      intro k hk
      have := (hp'.pow_dvd_iff_le_factorization (ne_zero_of_dvd_ne_zero hn.ne' hdiv)).mp hk
      omega
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact (lt_irrefl 2) ((hv 2 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans_le hfa.le)
    · rintro rfl
      exact (lt_irrefl 2) ((hv 2 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).trans_le hfb.le)
    · rintro rfl
      exact (lt_irrefl 1) ((hv 1 (by rw [pow_one]; exact dvd_mul_left _ _)).trans_le hfc.le)
  have hcop : ∀ p : ℕ, p.Prime → (∀ y ∈ t.primeFactors, y ≠ p) → Nat.Coprime t p := by
    intro p hp hneq
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun h => hneq p (Nat.mem_primeFactors.mpr ⟨hp, h, ht.ne'⟩) rfl
  have hct := (((hcop a ha (fun y hy => (hfact y hy).1)).pow_right 2).mul_right
    ((hcop b hb (fun y hy => (hfact y hy).2.1)).pow_right 2)).mul_right
      (hcop c hc (fun y hy => (hfact y hy).2.2))
  have hC : 2 * ((c + 1) / 2) = c + 1 := by obtain ⟨k, rfl⟩ := hoc; omega
  have hbal : sig t * row a * row b * ((c+1)/2) = n := by
    have hsum : sig n = 2*n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hperf
    have hsig : ∀ p : ℕ, p.Prime → sig (p^2) = row p := by
      intro p hp
      rw [sig_pp hp]
      simp [Finset.sum_range_succ, row]
      ring
    have hsc : sig c = c + 1 := by
      simpa [Finset.sum_range_succ, add_comm] using sig_pp hc 1
    conv_lhs at hsum => rw [← htn, sig_split hct, sig_split copabc, sig_split copab,
      hsig a ha, hsig b hb, hsc, ← hC]
    linarith
  have htso : Odd (sig t) := hodd.of_dvd_nat ⟨row a * row b * ((c+1)/2), by rw [← hbal]; ring⟩
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hmem : q ∈ slots t := by rw [hq]; simp
  obtain ⟨hm, h6⟩ := Finset.mem_filter.mp hmem
  have pq := Nat.prime_of_mem_primeFactors hm
  have dq := dvd_trans (Nat.dvd_of_mem_primeFactors hm) hd
  have oq := hodd.of_dvd_nat dq
  obtain ⟨hna, hnb, hnc⟩ := hfact q hm
  have hqa := lt_of_le_of_ne (hmax q (Nat.mem_primeFactors.mpr ⟨pq, dq, hn.ne'⟩) hnb hnc) hna
  let e := t.factorization q
  let s := t / q^e
  have hst : q^e * s = t := Nat.mul_div_cancel' (Nat.ordProj_dvd t q)
  have hsp : 0 < s := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hst; omega)
  have hsq : s.Coprime q := coprime_div_pow_factorization pq ht.ne'
  have hss : sig t = sig (q^e) * sig s :=
    (congrArg sig hst.symm).trans (sig_split (hsq.symm.pow_left _))
  have heven := sig_power_odd pq oq (htso.of_dvd_nat ⟨_, hss⟩)
  refine ⟨q,e,s, ⟨ha,hb,hc,pq,hoa,hob,hoc,oq,hqa,hab,hbc,hsp,h6,heven,?_,hsq,hto.of_dvd_nat ⟨_,hst.symm.trans (mul_comm _ _)⟩,?_⟩,
    split_cap ht hto htso hq, hm, rfl, by rw [hst, ← htn]; ring⟩
  · rw [← hss, hbal, hst, ← htn]
    ring
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have hds := Nat.dvd_of_mem_primeFactors hp
  have hdt : p ∣ t := by rw [← hst]; exact dvd_mul_of_dvd_right hds _
  have hmm := Nat.mem_primeFactors.mpr ⟨pp,hdt,ht.ne'⟩
  obtain ⟨hpa,hpb,hpc⟩ := hfact p hmm
  have hlt := lt_of_le_of_ne (hmax p (Nat.mem_primeFactors.mpr
    ⟨pp,dvd_trans hdt hd,hn.ne'⟩) hpb hpc) hpa
  have hne : p ≠ q := by
    rintro rfl
    exact (pq.coprime_iff_not_dvd.mp hsq.symm) hds
  have hfe : s.factorization p ≤ t.factorization p :=
    ((Nat.factorization_le_iff_dvd hsp.ne' ht.ne').mpr ⟨_, hst.symm.trans (mul_comm _ _)⟩) p
  have hlt6 : t.factorization p < 6 := by
    by_contra! he6
    have hsl : p ∈ slots t := Finset.mem_filter.mpr ⟨hmm,he6⟩
    rw [hq, Finset.mem_singleton] at hsl
    exact hne hsl
  have hd' : sig (p ^ t.factorization p) ∣ sig t := by
    have cop := (coprime_div_pow_factorization pp ht.ne').pow_right (t.factorization p)
    exact ⟨_, (congrArg sig (Nat.div_mul_cancel (Nat.ordProj_dvd t p)).symm).trans
      ((sig_split cop).trans (mul_comm _ _))⟩
  obtain ⟨k,hk⟩ := sig_power_odd pp (hto.of_dvd_nat hdt) (htso.of_dvd_nat hd')
  exact ⟨hlt, by omega⟩

variable {a b c q e s : ℕ}

lemma Data.q3 (d : Data a b c q e s) : 3 ≤ q := odd_prime_ge_three d.pq d.oq

lemma Data.a5 (d : Data a b c q e s) : 5 ≤ a := by
  have := d.q3
  have := odd_lt_add_two d.oq d.oa d.qa
  omega

lemma Data.b7 (d : Data a b c q e s) : 7 ≤ b := by
  have := d.a5
  have := odd_lt_add_two d.oa d.ob d.ab
  omega

lemma Data.full (d : Data a b c q e s) :
    sig (q^e) * sig s * (row a * row b * (c+1)) = 2*q^e*s*(a^2*b^2*c) := by
  have hC : 2 * ((c + 1) / 2) = c + 1 := by obtain ⟨k, rfl⟩ := d.oc; omega
  have h := d.bal
  rw [← hC]
  linarith

lemma Data.top (d : Data a b c q e s) :
    (a+1) * (a^2*b^2*c) < a * (row a * row b * (c+1)) ∧
    a * (row a * row b * (c+1)) ≤ (a+10) * (a^2*b^2*c) := by
  have ha := d.a5
  have hb := d.ab
  have hc := d.bc
  constructor
  · have hl : (a+1) * a^2 < a * row a := by unfold row; nlinarith
    calc
      _ = (a+1)*a^2 * (b^2*c) := by ring
      _ < a * row a * (row b*(c+1)) := Nat.mul_lt_mul_of_lt_of_le hl
        (Nat.mul_le_mul (by unfold row; omega) (by omega)) (by positivity)
      _ = _ := by ring
  · have h1 : ∀ x : ℕ, a ≤ x → a * row x ≤ (a+2)*x^2 := by
      intro x hx
      unfold row
      nlinarith
    have h := Nat.mul_le_mul (Nat.mul_le_mul (h1 a le_rfl) (h1 b hb.le))
      (show a * (c+1) ≤ (a+2)*c by nlinarith)
    have h' : (a+2)^3 ≤ (a+10)*a^2 := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    linarith [Nat.mul_le_mul_right (a^2*b^2*c) h']

lemma Data.geom (d : Data a b c q e s) :
    sig (q^e)*(q-1)+1 = q^(e+1) := by
  rw [sig_pp d.pq]
  simpa only [Nat.sub_add_cancel (show 1 ≤ q from d.pq.pos)] using geom_sum_mul_add (q-1) (e+1)

lemma integer_gap {P M U V X a L W : ℕ} (hw : 0 < W) (hM : 0 < M) (hX : a < X)
    (hU : 0 < U) (hP : (a+1)*M < a*P) (hP' : W*a*P ≤ (W*a+L)*M)
    (heq : U * P * X = V * M * X + U * P) : W*a < L * V := by
  have hVX : U * M * X < V * M * X := by
    have h1 : X*M+P < X*P := by
      have h2 : M ≤ P := by
        by_contra! h
        nlinarith
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ X from hX)
      rw [hd]
      linarith [Nat.mul_le_mul_left d h2]
    linarith [Nat.mul_lt_mul_of_pos_left h1 hU]
  have hu : U < V := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right hVX (by omega)) (by omega)
  have hle : V*M < U*P := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ X by omega)
    have hPP : 0 < P := by by_contra! hp; simp [show P = 0 by omega] at hP
    exact heq.symm ▸ Nat.lt_add_of_pos_right (Nat.mul_pos hU hPP)
  have hae : W*a*V ≤ (W*a+L)*U := by
    apply Nat.le_of_mul_le_mul_right _ hM
    linarith [Nat.mul_le_mul_left (W*a) hle.le, Nat.mul_le_mul_left U hP']
  have hl : 0 < L := by
    by_contra! hh
    simp [show L = 0 by omega] at hP'
    linarith [Nat.mul_lt_mul_of_pos_left hP hw, Nat.mul_pos hw hM]
  linarith [Nat.mul_le_mul_left (W*a) (show U+1 ≤ V from hu), Nat.mul_lt_mul_of_pos_left hu hl]

lemma Data.scale {W K : ℕ} (d : Data a b c q e s) (hX : a < q^(e+1)) (hw : 0 < W)
    (hP : W*a*(row a*row b*(c+1)) ≤ (W*a+K)*(a^2*b^2*c)) :
    W*a < K * (2*(q-1)*s) := by
  let M := a^2*b^2*c
  let P := row a * row b * (c+1)
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hc := d.pc.pos
  have hq := d.pq.pos
  have hs := d.ps
  have ht := sig_pos d.ps
  have heq : (q*sig s) * P * q^(e+1) =
      (2*(q-1)*s) * M * q^(e+1) + (q*sig s) * P := by
    have h := d.full
    change sig (q^e) * sig s * P = 2*q^e*s*M at h
    calc
      _ = (q*(q-1)) * (sig (q^e) * sig s * P) + (q*sig s) * P := by
        rw [← d.geom]
        ring
      _ = _ := by rw [h, pow_succ]; ring
  exact integer_gap hw (show 0 < M by unfold M; positivity) hX
    (show 0 < q * sig s by positivity) d.top.1 hP heq

lemma Data.size_a (d : Data a b c q e s) (hX : a < q^(e+1)) :
    a < 20*q*s := by
  have h := d.scale (W := 1) (K := 10) hX (by decide) (by rw [one_mul]; exact d.top.2)
  linarith [Nat.mul_le_mul_right s (Nat.sub_le q 1)]

lemma Data.size_sig (d : Data a b c q e s) :
    sig s < 2*s := by
  have hq := d.pq.pos
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hc := d.pc.pos
  have hS : q^e ≤ sig (q^e) := by
    rw [sig_pp d.pq]
    exact Finset.single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hu : a^2*b^2*c < row a * row b * (c+1) := by
    apply Nat.mul_lt_mul_of_le_of_lt _ (by omega) (by positivity)
    exact Nat.mul_le_mul (by unfold row; omega) (by unfold row; omega)
  by_contra! h
  have hl := Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul hS h) hu
    (Nat.mul_pos (sig_pos (pow_pos hq e)) (sig_pos d.ps))
  linarith [d.full]

lemma row_bound {a : ℕ} (ha : 3 ≤ a) : row a < 2*a^2 := by
  unfold row
  nlinarith

lemma Data.size_S (d : Data a b c q e s) : sig (q ^ e) < q^(e+1) := by
  have h := d.q3
  linarith [d.geom, Nat.mul_le_mul_left (sig (q^e)) (show 1 ≤ q-1 by omega)]

lemma Data.bsq (d : Data a b c q e s) :
    b^2 ∣ sig (q^e) * sig s * row a * ((c+1)/2) := by
  have h : b^2 ∣ (sig (q^e) * sig s * row a * ((c+1)/2)) * row b := by
    rw [mul_right_comm, d.bal]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hc : Nat.Coprime b (row b) :=
    d.pb.coprime_iff_not_dvd.mpr (not_dvd_sq_add_self_add_one d.pb)
  exact (hc.pow_left 2).dvd_of_dvd_mul_right h

lemma Data.c_source (d : Data a b c q e s) :
    c ∣ sig (q^e) ∨ c ∣ sig s ∨ c ∣ row a ∨ c ∣ row b := by
  have h : c ∣ sig (q^e) * sig s * row a * row b * ((c+1)/2) := by
    rw [d.bal]; exact dvd_mul_left _ _
  have h' := (d.pc.dvd_mul.mp h).resolve_right (not_dvd_half_succ d.pc d.oc)
  simp only [d.pc.dvd_mul, or_assoc] at h'
  exact h'

lemma Data.size_a_all (d : Data a b c q e s) : a < 20*q*s := by
  by_cases hx : a < q^(e+1)
  · exact d.size_a hx
  have ha := d.a5
  have hb := d.ab
  have hc := d.bc
  have hq := d.q3
  have hs := d.ps
  have hS := d.size_S
  have hS0 := sig_pos (pow_pos d.pq.pos e)
  have hSb : ¬b ∣ sig (q^e) := fun h => by have := Nat.le_of_dvd hS0 h; omega
  have hSc : ¬c ∣ sig (q^e) := fun h => by have := Nat.le_of_dvd hS0 h; omega
  have hg : 2*s ≤ 20*q*s := Nat.mul_le_mul_right s (by omega)
  have hT : ¬ a < 20*q*s → ¬ b ∣ sig s ∧ ¬ c ∣ sig s := by
    intro h
    have := d.size_sig
    constructor <;> intro hd <;> have := Nat.le_of_dvd (sig_pos hs) hd <;> omega
  by_contra h
  obtain ⟨hbT,hcT⟩ := hT h
  have hbb := ((d.pb.coprime_iff_not_dvd.mpr hSb).mul_right
    (d.pb.coprime_iff_not_dvd.mpr hbT)).pow_left 2
  have hbs := d.bsq
  rw [mul_assoc (sig (q^e)*sig s)] at hbs
  have hd := hbb.dvd_of_dvd_mul_left hbs
  have hA : row a < b^2 := sq_add_self_add_one_lt_sq (by omega) (odd_lt_add_two d.oa d.ob hb)
  rcases ((d.c_source.resolve_left hSc).resolve_left hcT) with hca|hcb
  · have hba : ¬b ∣ row a := by
      intro hh
      have hz := Nat.le_of_dvd (show 0 < row a by unfold row; omega)
        (((Nat.coprime_primes d.pb d.pc).mpr hc.ne).mul_dvd_of_dvd_of_dvd hh hca)
      nlinarith
    have hz := ((d.pb.coprime_iff_not_dvd.mpr hba).pow_left 2).dvd_of_dvd_mul_left hd
    have h1 := Nat.le_of_dvd (show 0 < (c+1)/2 by omega) hz
    have h2 := Nat.le_of_dvd (show 0 < row a by unfold row; omega) hca
    omega
  · have hnc : ¬ b ∣ (c+1)/2 := fun h =>
      not_both_cycle d.pb d.pc (by omega) d.oc h hcb
    exact (not_le_of_gt hA) (Nat.le_of_dvd (show 0 < row a by unfold row; omega)
      (((d.pb.coprime_iff_not_dvd.mpr hnc).pow_left 2).dvd_of_dvd_mul_right hd))

abbrev Bound (a b c q s : ℕ) := c^5 < 2^7*a^2*b^2*(q^4*s)^7

lemma Data.small_c (d : Data a b c q e s) (h : c ≤ 2*q^6*s) : Bound a b c q s := by
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hq := d.pq.pos
  have hs := d.ps
  have h1 := Nat.pow_le_pow_left (d.qa.le) 2
  have h2 : q^2 * 1 * 1 ≤ a^2 * b^2 * s^2 :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 (one_le_pow₀ hb)) (one_le_pow₀ hs)
  calc
    c^5 ≤ (2*q^6*s)^5 := Nat.pow_le_pow_left h 5
    _ < (2^7*q^28*s^5) * (q^2 * 1 * 1) := by
      have hpos : 0 < q^30*s^5 := by positivity
      linarith
    _ ≤ (2^7*q^28*s^5) * (a^2 * b^2 * s^2) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

lemma Data.from_a (d : Data a b c q e s) (h : c ∣ row a) : Bound a b c q s := by
  have ha := d.a5
  have hb := d.ab
  have hq := d.q3
  have hs := d.ps
  have hu : c < 2*a^2 :=
    (Nat.le_of_dvd (show 0 < row a by unfold row; omega) h).trans_lt (row_bound (by omega))
  have hcst : 20^6 ≤ 4*q^22*s := by
    have h1 : 4*3^22*1 ≤ 4*q^22*s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hq 22)) hs
    omega
  calc
    c^5 < (2*a^2)^5 := Nat.pow_lt_pow_left hu (by decide)
    _ = 32 * a^2 * a^2 * a^6 := by ring
    _ ≤ 32 * a^2 * b^2 * (20*q*s)^6 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb.le _)) (Nat.pow_le_pow_left d.size_a_all.le _)
    _ = (32*a^2*b^2*q^6*s^6) * 20^6 := by ring
    _ ≤ (32*a^2*b^2*q^6*s^6) * (4*q^22*s) := Nat.mul_le_mul_left _ hcst
    _ = _ := by ring

lemma Data.b_input (d : Data a b c q e s) (h : c ∣ row b) :
    b^2 ∣ sig (q^e) * sig s * row a := by
  have hnc : ¬ b ∣ (c+1)/2 := fun hh =>
    not_both_cycle d.pb d.pc (by have := d.b7; omega) d.oc hh h
  exact ((d.pb.coprime_iff_not_dvd.mpr hnc).pow_left 2).dvd_of_dvd_mul_right d.bsq

lemma Data.b_from_tail (d : Data a b c q e s)
    (h : c ∣ row b) (hS : ¬ b ∣ sig (q^e)) : Bound a b c q s := by
  have ha := d.a5
  have hb := d.ab
  have hq := d.q3
  have hs := d.ps
  have ht := sig_pos d.ps
  have hd := d.b_input h
  rw [mul_assoc] at hd
  have hbt := ((d.pb.coprime_iff_not_dvd.mpr hS).pow_left 2).dvd_of_dvd_mul_left hd
  have hbt' : b ∣ sig s := by
    by_contra hn
    have hba := ((d.pb.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left hbt
    have hA : row a < b^2 := sq_add_self_add_one_lt_sq (by omega) (odd_lt_add_two d.oa d.ob hb)
    exact (not_le_of_gt hA) (Nat.le_of_dvd (show 0 < row a by unfold row; omega) hba)
  have hbb : b ≤ 2*s := (Nat.le_of_dvd ht hbt').trans d.size_sig.le
  have hbb' : b^2 ≤ 2*s * (2*a^2) :=
    (Nat.le_of_dvd (Nat.mul_pos ht (show 0 < row a by unfold row; omega)) hbt).trans
      (Nat.mul_le_mul d.size_sig.le (row_bound (by omega)).le)
  have hu : c < 2*b^2 :=
    (Nat.le_of_dvd (show 0 < row b by unfold row; omega) h).trans_lt (row_bound (by omega))
  calc
    c^5 < (2*b^2)^5 := Nat.pow_lt_pow_left hu (by decide)
    _ = 32*b^2 * (b^6*b^2) := by ring
    _ ≤ 32*b^2 * ((2*s)^6*(2*s * (2*a^2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hbb 6) hbb')
    _ = 2^7*a^2*b^2*s^7 * 64 := by ring
    _ ≤ 2^7*a^2*b^2*s^7 * q^28 :=
      Nat.mul_le_mul_left _ (le_trans (by decide) (Nat.pow_le_pow_left hq 28))
    _ = _ := by ring

abbrev loadQ (a b q s : ℕ) := (sig s * row a * row b).factorization q

lemma Data.high_cancel (d : Data a b c q e s) :
    ∃ D : ℕ, 2 * D * q^e = (c+1) * q^(loadQ a b q s) := by
  let t := sig s * row a * row b
  have ht : 0 < t := by
    have := sig_pos d.ps
    unfold t row
    positivity
  have hc : Nat.Coprime q (sig (q^e)) := by
    apply d.pq.coprime_iff_not_dvd.mpr
    intro h
    have h1 : q ∣ sig (q^e)*(q-1)+1 := by rw [d.geom]; exact dvd_pow_self _ (by omega)
    exact d.pq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h (q-1))).mp h1)
    -- q cannot occur on its own divisor-sum row.
  have htq := (coprime_div_pow_factorization d.pq ht.ne').symm
  have hh : q^e ∣ sig (q^e) * t * ((c+1)/2) := by
    unfold t
    rw [← mul_assoc, ← mul_assoc, d.bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have hd : q^e ∣ ((c+1)/2) * q^(t.factorization q) := by
    apply ((hc.mul_right htq).pow_left e).dvd_of_dvd_mul_left
    rw [show sig (q^e)*(t/q^t.factorization q)*((c+1)/2*q^t.factorization q) =
        sig (q^e)*((t/q^t.factorization q)*q^t.factorization q)*((c+1)/2) by ring,
        Nat.div_mul_cancel (Nat.ordProj_dvd t q)]
    exact hh
  obtain ⟨D,hD⟩ := hd
  have hC : 2 * ((c + 1) / 2) = c + 1 := by obtain ⟨k, rfl⟩ := d.oc; omega
  change ∃ D : ℕ, 2 * D * q^e = (c+1) * q^(t.factorization q)
  exact ⟨D, by rw [← hC, mul_assoc 2 ((c+1)/2), hD]; ring⟩

lemma Data.c_load (d : Data a b c q e s) (h : c ∣ sig (q^e)) :
    c ≤ q^(loadQ a b q s + 1) := by
  let f := loadQ a b q s
  obtain ⟨D,hD⟩ := d.high_cancel
  change 2*D*q^e = (c+1)*q^f at hD
  by_contra! hn
  have hc := d.pc.one_lt
  have hq := d.q3
  have hq0 := d.pq.pos
  have hfe : f < e := by
    by_contra! h'
    have hm := Nat.pow_le_pow_right hq0 (show e+1 ≤ f+1 by omega)
    have hle := (Nat.le_of_dvd (sig_pos (pow_pos hq0 e)) h).trans d.size_S.le
    exact hn.not_ge (hle.trans hm)
  have hsmall : 2*D < c := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ q^e by omega)
    have hp := Nat.pow_le_pow_right hq0 (show f+1 ≤ e by omega)
    rw [pow_succ] at hp
    rw [hD]
    calc
      _ < c * (q^f * q) := by
        rw [mul_left_comm c]
        rw [mul_comm (c+1)]
        exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (pow_pos hq0 f)
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  obtain ⟨v,hv⟩ := h
  have heq : q^(f+1) % c = 2*D % c := by
    have h1 : q^(f+1)*(c+1) = 2*D*(c*v*(q-1)+1) := by
      rw [← hv, d.geom, pow_succ, pow_succ]
      linarith [congrArg (fun x => x*q) hD]
    rw [show q^(f+1)*(c+1) = q^(f+1)+c*q^(f+1) by ring,
      show 2*D*(c*v*(q-1)+1) = 2*D+c*(2*D*v*(q-1)) by ring] at h1
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun x => x % c) h1
  change q^(f+1) < c at hn
  have he : q^(f+1) = 2*D := by
    rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hsmall] at heq
  have ho : Odd (q^(f+1)) := d.oq.pow
  rw [he] at ho
  exact (Nat.not_even_iff_odd.mpr ho) (even_two_mul _)

lemma Data.c_small_load (d : Data a b c q e s) (h : c ∣ sig (q^e))
    (hf : (row a * row b).factorization q ≤ 5) : Bound a b c q s := by
  have hp : 0 < row a * row b := by unfold row; positivity
  have ht := sig_pos d.ps
  have hq := d.pq.pos
  apply d.small_c
  refine (d.c_load h).trans ?_
  unfold loadQ
  rw [mul_assoc, Nat.factorization_mul ht.ne' hp.ne', Finsupp.add_apply, add_assoc, pow_add]
  calc
    _ ≤ 2*s*q^6 := Nat.mul_le_mul
      ((Nat.le_of_dvd ht (Nat.ordProj_dvd _ _)).trans d.size_sig.le)
      (Nat.pow_le_pow_right hq (by omega))
    _ = _ := by ring

lemma Data.from_s (d : Data a b c q e s) (h : c ∣ sig s) : Bound a b c q s := by
  apply d.small_c
  have hq := d.q3
  exact ((Nat.le_of_dvd (sig_pos d.ps) h).trans d.size_sig.le).trans
    (Nat.mul_le_mul_right s (by have : 1 ≤ q^6 := one_le_pow₀ (show 1 ≤ q from d.pq.pos); omega))

lemma Data.bsq_load (d : Data a b c q e s) (h : c ∣ row b) (hS : b^2 ∣ sig (q^e)) :
    b < 3 * q^(loadQ a b q s + 1) := by
  obtain ⟨m,hm⟩ := h
  have hb := d.b7
  have hc := d.bc
  have hq := d.q3
  have hm' : m ≤ b := by
    unfold row at hm
    by_contra! h'
    nlinarith [Nat.mul_le_mul (show b+1 ≤ c by omega) (show b+1 ≤ m by omega)]
  obtain ⟨D,hD⟩ := d.high_cancel
  let X := q^(loadQ a b q s+1)
  have hx : 0 < X := pow_pos d.pq.pos _
  have he : 2*D*m*q^(e+1) = X*(b^2+b+1+m) := by
    change b^2+b+1 = c*m at hm
    unfold X
    rw [hm, pow_succ, pow_succ]
    linarith [congrArg (fun u => u * (m*q)) hD]
  have hsmall : 2*D*m < X := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ q^(e+1) by omega)
    rw [he]
    apply Nat.mul_lt_mul_of_pos_left _ hx
    have h1 := Nat.le_of_dvd (sig_pos (pow_pos d.pq.pos e)) hS
    have h2 := Nat.mul_le_mul h1 (show 2 ≤ q-1 by omega)
    linarith [d.geom, show b+1+m < b^2+1 by nlinarith]
  have hz : b^2 ∣ X*(b+1+m) - 2*D*m := by
    obtain ⟨v,hv⟩ := hS
    rw [← d.geom, hv] at he
    have hrd : 2*D*m ≤ X*(b+1+m) := hsmall.le.trans
      (Nat.le_mul_of_pos_right X (by omega))
    have hzero : X*(b+1+m)-2*D*m + X*b^2 = b^2 * (2*D*m*v*(q-1)) := by
      linarith [Nat.sub_add_cancel hrd]
    exact (Nat.dvd_add_left (dvd_mul_left (b^2) X)).mp ⟨_, hzero⟩
  have hrd : 2*D*m < X*(b+1+m) := hsmall.trans_le (Nat.le_mul_of_pos_right X (by omega))
  have h1 := (Nat.le_of_dvd (Nat.sub_pos_of_lt hrd) hz).trans (Nat.sub_le _ _)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ b by omega)
  change b*b < 3*X*b
  nlinarith [Nat.mul_lt_mul_of_pos_left (show b+1+m < 3*b by omega) hx]

lemma Data.not_high (d : Data a b c q e s) : ¬q^(e+1) ∣ row b * ((c+1)/2) := by
  have hn : Nat.Coprime q (s*a^2*b^2*c) :=
    ((d.cop.symm.mul_right (((Nat.coprime_primes d.pq d.pa).mpr d.qa.ne).pow_right 2)).mul_right
      (((Nat.coprime_primes d.pq d.pb).mpr (d.qa.trans d.ab).ne).pow_right 2)).mul_right
        ((Nat.coprime_primes d.pq d.pc).mpr ((d.qa.trans d.ab).trans d.bc).ne)
  intro h
  have h' : q^e*q ∣ q^e*(s*a^2*b^2*c) := by
    rw [← pow_succ, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← d.bal, mul_assoc _ (row b)]
    exact dvd_mul_of_dvd_right h _
  exact (d.pq.coprime_iff_not_dvd.mp hn) ((Nat.mul_dvd_mul_iff_left (pow_pos d.pq.pos e)).mp h')

lemma Data.b_single_zero (d : Data a b c q e s) (m : ℕ) (h : row b = c*m)
    (hS : b ∣ sig (q^e)) (hf : loadQ a b q s = 0) : b ≤ q*(1+m) := by
  obtain ⟨D,hD⟩ := d.high_cancel
  rw [hf, pow_zero, mul_one] at hD
  have hb := d.b7
  have hc := d.bc
  have hq := d.q3
  unfold row at h
  have hm : m ≤ b := by
    by_contra! h'
    nlinarith [Nat.mul_le_mul (show b+1 ≤ c by omega) (show b+1 ≤ m by omega)]
  have he : 2*D*m*q^(e+1) = q*(b^2+b+1+m) := by
    rw [h, pow_succ]
    linarith [congrArg (fun u => u*(q*m)) hD]
  have hsmall : 2*D*m < 2*b := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ q^(e+1) by omega)
    rw [he]
    have h1 := Nat.le_of_dvd (sig_pos (pow_pos d.pq.pos e)) hS
    have h2 : q+q ≤ 3*(q-1) := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (b^2+b+1+m)*3 < 4*b*b := by nlinarith
    linarith [Nat.mul_lt_mul_of_pos_left h4 d.pq.pos, Nat.mul_le_mul_left (2*b) h3,
      congrArg (fun u => u*(6*b)) d.geom]
  have hne : ¬ q ∣ 2*D*m := by
    intro hd
    apply d.not_high
    have hco := d.pq.coprime_iff_not_dvd.mpr (show ¬q ∣ 2 by
      intro h'; have := Nat.le_of_dvd (by decide : 0 < 2) h'; omega)
    rw [mul_assoc] at hd
    obtain ⟨v,hv⟩ := hco.dvd_of_dvd_mul_left hd
    refine ⟨c*v, ?_⟩
    have hC : (c+1)/2 = D*q^e := by
      rw [← hD, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    unfold row
    rw [h, hC, pow_succ]
    linarith [congrArg (fun u => u * (c*q^e)) hv]
  obtain ⟨v,hv⟩ := hS
  rw [← d.geom, hv] at he
  have hmod : (2*D*m) % b = (q*(1+m)) % b := by
    rw [show 2*D*m*(b*v*(q-1)+1) = 2*D*m+b*(2*D*m*v*(q-1)) by ring,
        show q*(b^2+b+1+m) = q*(1+m)+b*(q*(b+1)) by ring] at he
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun x => x % b) he
  by_contra! hlt
  rw [Nat.mod_eq_of_lt hlt] at hmod
  by_cases hh : 2*D*m < b
  · rw [Nat.mod_eq_of_lt hh] at hmod
    exact hne ⟨_, hmod⟩
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  have hmOdd : Odd m := by
    have hr : Odd (b^2+b+1) := by
      have ho : Odd (b^2) := d.ob.pow
      obtain ⟨u,hu⟩ := ho
      obtain ⟨v,hv⟩ := d.ob
      exact ⟨u+v+1, by omega⟩
    exact hr.of_dvd_nat ⟨c, h.trans (mul_comm _ _)⟩
  obtain ⟨u,hu⟩ := hmOdd
  have h2 : q*(1+m) = 2*(q*(u+1)) := by rw [hu]; ring
  obtain ⟨y,hy⟩ := d.ob
  rw [mul_assoc] at hmod hh
  omega

lemma Data.small_b (d : Data a b c q e s) (h : c ∣ row b)
    (hbb : b < 3*q^3) : Bound a b c q s := by
  have ha := d.a5
  have hb := d.b7
  have hq := d.q3
  have hs := d.ps
  have hu : c < 2*b^2 :=
    (Nat.le_of_dvd (show 0 < row b by unfold row; omega) h).trans_lt (row_bound (by omega))
  have h1 : 3^8 ≤ 4*a^2*q^4*s^7 := by
    have h2 : 4*5^2*3^4*1^7 ≤ 4*a^2*q^4*s^7 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
        (Nat.pow_le_pow_left hq _)) (Nat.pow_le_pow_left hs _)
    omega
  calc
    c^5 < (2*b^2)^5 := Nat.pow_lt_pow_left hu (by decide)
    _ = 32*b^2*b^8 := by ring
    _ ≤ 32*b^2*(3*q^3)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbb.le _)
    _ = 32*b^2*q^24*3^8 := by ring
    _ ≤ 32*b^2*q^24*(4*a^2*q^4*s^7) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring

lemma Data.bound_bsq (d : Data a b c q e s) (h : c ∣ row b) (hS : b^2 ∣ sig (q^e))
    (hf : loadQ a b q s ≤ 2) : Bound a b c q s := by
  have hbb : b < 3*q^3 := (d.bsq_load h hS).trans_le
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right d.pq.pos (by omega)))
  exact d.small_b h hbb

lemma Data.bound_zero (d : Data a b c q e s) (h : c ∣ row b) (hS : b ∣ sig (q^e))
    (hf : loadQ a b q s = 0) : Bound a b c q s := by
  by_cases h2 : b^2 ∣ sig (q^e)
  · exact d.bound_bsq h h2 (by omega)
  have ha := d.a5
  have hb := d.b7
  have hq := d.q3
  have hs := d.ps
  have hbb : b ≤ 2*a^2*s := by
    have ht : b ∣ sig s * row a := by
      by_contra hn
      have hcop := d.pb.coprime_iff_not_dvd.mpr hn
      have hd := d.b_input h
      rw [mul_assoc] at hd
      exact h2 ((hcop.pow_left 2).dvd_of_dvd_mul_right hd)
    rcases d.pb.dvd_mul.mp ht with ht|ht
    · exact (Nat.le_of_dvd (sig_pos hs) ht).trans (d.size_sig.le.trans
        (Nat.mul_le_mul_right s (by nlinarith)))
    · exact (Nat.le_of_dvd (show 0 < row a by unfold row; omega) ht).trans
        ((row_bound (by omega)).le.trans (Nat.le_mul_of_pos_right _ hs))
  obtain ⟨m,hm⟩ := h
  have h1 := d.b_single_zero m hm hS hf
  have hm0 : 0 < m := by by_contra! hh; unfold row at hm; simp [show m=0 by omega] at hm
  have hu : c < 4*q*b := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ m by omega)
    rw [← hm]
    have h3 : b ≤ 2*q*m := by nlinarith
    exact (row_bound (by omega)).trans_le (by linarith [Nat.mul_le_mul_left (2*b) h3])
  have hconstant : 4^5*2^3*20^4 ≤ 2^7*q^19 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 19))
  calc
    c^5 < (4*q*b)^5 := Nat.pow_lt_pow_left hu (by decide)
    _ = 4^5*q^5*b^2*b^3 := by ring
    _ ≤ 4^5*q^5*b^2*(2*a^2*s)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbb 3)
    _ = 4^5*q^5*b^2*2^3*a^2*s^3*a^4 := by ring
    _ ≤ 4^5*q^5*b^2*2^3*a^2*s^3*(20*q*s)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d.size_a_all.le 4)
    _ = (4^5*2^3*20^4)*(a^2*b^2*q^9*s^7) := by ring
    _ ≤ (2^7*q^19)*(a^2*b^2*q^9*s^7) := Nat.mul_le_mul_right _ hconstant
    _ = _ := by ring

lemma Data.size_S' (d : Data a b c q e s) : sig (q^e) < 2*q^e := by
  have h := d.geom
  rw [pow_succ] at h
  have hq := d.q3
  have hq' : q ≤ 2*(q-1) := by omega
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ q-1 by omega)
  linarith [Nat.mul_le_mul_left (q^e) hq']

lemma small_source {b s : ℕ} (hb : b.Prime) (hs : 0 < s) (hd : b ∣ sig s) :
    ∃ p ∈ s.primeFactors, b ∣ sig (p ^ s.factorization p) := by
  have h : sig s = ∏ p ∈ s.primeFactors, sig (p ^ s.factorization p) := by
    have hh := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma hs.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hh
    simpa [sig, ArithmeticFunction.sigma_one_apply] using hh
  rw [h] at hd
  exact (hb.prime.dvd_finsetProd_iff _).mp hd

lemma sig_pp_bounds {p k : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hk : 0 < k) :
    (p+1)*p^k ≤ p*sig (p^k) ∧ p*sig (p^k) ≤ (p+2)*p^k := by
  have he : sig (p^k)*(p-1)+1 = p^(k+1) := by
    rw [sig_pp hp]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp.pos)] using geom_sum_mul_add (p-1) (k+1)
  rw [pow_succ, Nat.mul_sub_left_distrib, mul_one] at he
  have h0 : sig (p^k) ≤ sig (p^k)*p := Nat.le_mul_of_pos_right _ hp.pos
  have h : p ≤ p^k := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ k from hk)
  have hh : sig (p^k)*p + 1 = p^k*p + sig (p^k) := by omega
  have hl : p^k ≤ sig (p^k) := by
    rw [sig_pp hp]
    exact Finset.single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hu : sig (p^k) ≤ 2*p^k := by
    by_contra! ht
    nlinarith [Nat.mul_le_mul (show 2*p^k+1 ≤ sig (p^k) from ht) (show 2 ≤ p-1 by omega),
      Nat.mul_le_mul_left (p^k) (show p ≤ 2*(p-1) by omega),
      Nat.mul_sub_left_distrib (sig (p^k)) p 1]
  constructor
  · have h1 : p^k+1 ≤ sig (p^k) := by
      by_contra! ht
      rw [show sig (p^k) = p^k by omega] at hh
      omega
    linarith
  · linarith

lemma Data.small_prime_gap (d : Data a b c q e s) {p : ℕ} (hp : p ∈ s.primeFactors)
    (hX : p < q^(e+1)) : p ≤ 40*q*(s/p^s.factorization p) := by
  let k := s.factorization p
  let r := s / p^k
  let N := a^2*b^2*c
  let L := row a * row b * (c+1)
  have pp := Nat.prime_of_mem_primeFactors hp
  have hk : 0 < k := by
    have h1 : p^1 ∣ s := by simpa using Nat.dvd_of_mem_primeFactors hp
    exact (pp.pow_dvd_iff_le_factorization d.ps.ne').mp h1
  have h3 := odd_prime_ge_three pp (d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  have hpa := (d.small p hp).1
  have hs : r * p^k = s := Nat.div_mul_cancel (Nat.ordProj_dvd s p)
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by
    have := d.ps; rw [h,zero_mul] at hs; omega)
  have hsig : sig s = sig r * sig (p^k) :=
    (congrArg sig hs.symm).trans
      (sig_split ((coprime_div_pow_factorization pp d.ps.ne').pow_right _))
  have hq := d.pq.pos
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hc := d.pc.pos
  have hN : 0 < N := by unfold N; positivity
  have hL : N < L := by
    have h1 : (a+1)*N < a*L := d.top.1
    by_contra! h'
    linarith [Nat.mul_le_mul_left a h']
  have ht : p*L ≤ (p+10)*N := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hpa.le
    have h1 : a*L ≤ (a+10)*N := d.top.2
    rw [hi] at h1
    linarith [Nat.mul_le_mul_left i hL.le]
  obtain ⟨hl,hu⟩ := sig_pp_bounds pp h3 hk
  have hlow : (p+1)*(p^k*N) < p*(sig (p^k)*L) := by
    rw [← mul_assoc, ← mul_assoc p (sig (p^k)) L]
    exact Nat.mul_lt_mul_of_le_of_lt hl hL (Nat.mul_pos pp.pos (sig_pos (pow_pos pp.pos _)))
  have hhigh : p*(sig (p^k)*L) ≤ (p+20)*(p^k*N) := by
    have hz : (p+2)*(p+10) ≤ p*(p+20) := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    linarith [Nat.mul_le_mul hu ht, Nat.mul_le_mul_right (p^k*N) hz]
  have heq : (q * sig r) * (sig (p^k)*L) * q^(e+1) =
      2*(q-1)*r * (p^k*N) * q^(e+1) + q*sig r*(sig (p^k)*L) := by
    have h := d.full
    change sig (q^e) * sig s * L = 2*q^e*s*N at h
    rw [hsig] at h
    calc
      _ = (q*(q-1)) * (sig (q^e) * (sig r * sig (p^k)) * L) +
          q*sig r*(sig (p^k)*L) := by rw [← d.geom]; ring
      _ = _ := by rw [h, ← hs, pow_succ]; ring
  have h := integer_gap (W := 1) (L := 20) (by decide) (Nat.mul_pos (pow_pos pp.pos k) hN) hX
    (Nat.mul_pos hq (sig_pos hr)) hlow (by rw [one_mul]; exact hhigh) heq
  change p ≤ 40*q*r
  linarith [Nat.mul_le_mul_right r (Nat.sub_le q 1)]

lemma Data.from_Tb (d : Data a b c q e s) (h : c ∣ row b)
    (hS : b ∣ sig (q^e)) (hT : b ∣ sig s) : Bound a b c q s := by
  obtain ⟨p,hp,hd⟩ := small_source d.pb d.ps hT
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
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by
    have := d.ps; rw [h,zero_mul] at hs; omega)
  have hb := d.b7
  have hq := d.q3
  have hb' : b ≤ 2*p^k := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    have hu := (sig_pp_bounds pp h3 hk).2
    linarith [Nat.mul_le_mul_left p (Nat.le_of_dvd (sig_pos (pow_pos pp.pos k)) hd),
      Nat.mul_le_mul_right (p^k) (show p+2 ≤ 2*p by omega)]
  have hu : c < 2*b^2 :=
    (Nat.le_of_dvd (show 0 < row b by unfold row; omega) h).trans_lt (row_bound (by omega))
  have hz : p^k ≤ (40*q)^4*r^7 := by
    calc
      _ ≤ p^4 := Nat.pow_le_pow_right pp.pos hk4
      _ ≤ (40*q*r)^4 := Nat.pow_le_pow_left hbound _
      _ = (40*q)^4*r^4 := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide))
  have h1 : 32*2^8*40^4 ≤ 2^7*a^2*q^24 := le_trans (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d.a5 2))
      (Nat.pow_le_pow_left hq 24))
  calc
    c^5 < (2*b^2)^5 := Nat.pow_lt_pow_left hu (by decide)
    _ = 32*b^2*b^8 := by ring
    _ ≤ 32*b^2*(2*p^k)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb' _)
    _ = 32*b^2*2^8*(p^k)^7*p^k := by ring
    _ ≤ 32*b^2*2^8*(p^k)^7*((40*q)^4*r^7) := Nat.mul_le_mul_left _ hz
    _ = (32*2^8*40^4)*(b^2*q^4*s^7) := by rw [← hs]; ring
    _ ≤ (2^7*a^2*q^24)*(b^2*q^4*s^7) := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

lemma Data.tight_a (d : Data a b c q e s) (ha : 10 ≤ a) (hX : a < q^(e+1)) :
    a < 8*q*s ∧ (5*a ≤ b → 5*a < 16*(q-1)*s) := by
  have hb := d.ab
  have hc := d.bc
  have h1 : ∀ x : ℕ, a ≤ x → 10*a*row x ≤ (10*a+11)*x^2 := by
    intro x hx
    unfold row
    nlinarith
  constructor
  · have ht := Nat.mul_le_mul (Nat.mul_le_mul (h1 a le_rfl) (h1 b hb.le))
      (show 10*a*(c+1) ≤ (10*a+11)*c by nlinarith)
    have hz : (10*a+11)^3 ≤ 1000*a^2*(a+4) := by nlinarith
    have hP : 1*a*(row a*row b*(c+1)) ≤ (1*a+4)*(a^2*b^2*c) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000*a^2 by positivity)
      linarith [Nat.mul_le_mul_right (a^2*b^2*c) hz]
    have h := d.scale hX (by decide) hP
    linarith [Nat.mul_le_mul_right s (Nat.sub_le q 1)]
  · intro h5
    have h2 : 100*a*row b ≤ (100*a+21)*b^2 := by
      unfold row
      nlinarith [Nat.mul_le_mul_right (b+1) h5]
    have ht := Nat.mul_le_mul (Nat.mul_le_mul (h1 a le_rfl) h2)
      (show 100*a*(c+1) ≤ (100*a+21)*c by nlinarith)
    have hz : (10*a+11)*(100*a+21)^2*5 ≤ 100000*a^2*(5*a+8) := by nlinarith
    have hP : 5*a*(row a*row b*(c+1)) ≤ (5*a+8)*(a^2*b^2*c) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 100000*a^2 by positivity)
      linarith [Nat.mul_le_mul_right (a^2*b^2*c) hz]
    linarith [d.scale hX (by decide) hP]

lemma row_odd {p : ℕ} (h : Odd p) : Odd (row p) := by
  have ho : Odd (p^2) := h.pow
  obtain ⟨u,hu⟩ := ho
  obtain ⟨v,hv⟩ := h
  exact ⟨u+v+1, by unfold row; omega⟩

lemma Data.two_rows (d : Data a b c q e s) (hA : b ∣ row a) (hB : c ∣ row b) :
    3*(b*c) ≤ row a * row b := by
  obtain ⟨j,hj⟩ := hA
  obtain ⟨k,hk⟩ := hB
  have hb := d.b7
  have hc := d.bc
  have hjodd := (row_odd d.oa).of_dvd_nat (show j ∣ row a from ⟨_,hj.trans (mul_comm _ _)⟩)
  have hkodd := (row_odd d.ob).of_dvd_nat (show k ∣ row b from ⟨_,hk.trans (mul_comm _ _)⟩)
  have hprod : 3 ≤ j*k := by
    by_contra! hn
    obtain ⟨x,hx⟩ := hjodd
    obtain ⟨y,hy⟩ := hkodd
    have hj1 : j = 1 := by have := Nat.le_mul_of_pos_right j (show 0 < k by omega); omega
    have hk1 : k = 1 := by rw [hj1, one_mul] at hn; omega
    rw [hj1,mul_one] at hj
    rw [hk1,mul_one] at hk
    have ha := Nat.mod_lt a (by decide : 0 < 3)
    have hm : row a % 3 = 0 ∨ row a % 3 = 1 := by
      unfold row
      rw [Nat.add_mod, Nat.add_mod (a^2) a, Nat.pow_mod]
      rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with he|he|he <;> rw [he] <;> decide
    rw [hj] at hm
    rcases hm with hm|hm
    · have hd := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pb).mp
        (Nat.dvd_of_mod_eq_zero hm)
      omega
    · have hd : row b % 3 = 0 := by
        unfold row
        rw [Nat.add_mod, Nat.add_mod (b^2) b, Nat.pow_mod, hm]
      rw [hk] at hd
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pc).mp
        (Nat.dvd_of_mod_eq_zero hd)
      omega
  rw [hj,hk]
  linarith [Nat.mul_le_mul_right (b*c) hprod]

lemma Data.large_ratio (d : Data a b c q e s) (hA : b ∣ row a) (hB : c ∣ row b)
    (ha : 10 ≤ a) (hb : 5*a ≤ b) (hs : 5*a ≤ 16*(q-1)*s)
    (hlim : (q-1)*b ≤ q^7) : Bound a b c q s := by
  have h1 := d.two_rows hA hB
  have h2 : 5*row a ≤ 6*a^2 := by unfold row; nlinarith
  have h3 : 10*row b ≤ 11*b^2 := by unfold row; nlinarith
  have h4 : 25*c ≤ 11*a^2*b := by
    apply Nat.le_of_mul_le_mul_left _ d.pb.pos
    linarith [Nat.mul_le_mul h2 h3]
  have h5 : 10*c ≤ 11*b^2 :=
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (show 0 < row b by unfold row; omega) hB)).trans h3
  have h6 : 25^9*10*c^10 ≤ 11^10*a^18*b^11 := by
    linarith [Nat.mul_le_mul (Nat.pow_le_pow_left h4 9) h5]
  have h7 : 5^14*a^14*b^7 ≤ 16^14*q^56*s^14 := by
    have hh : 5^14*a^14*b^7 ≤ 16^14*(q-1)^7*q^49*s^14 := by
      linarith [Nat.mul_le_mul (Nat.pow_le_pow_left hs 14) (le_refl (b^7)),
        Nat.mul_le_mul_left (16^14*(q-1)^7*s^14) (Nat.pow_le_pow_left hlim 7)]
    linarith [Nat.mul_le_mul_left (16^14*q^49*s^14)
      (Nat.pow_le_pow_left (Nat.sub_le q 1) 7), show (q-1)^7 ≤ q^7 from
        Nat.pow_le_pow_left (Nat.sub_le q 1) 7]
  have h8 : 11^10*16^14 < 25^9*10*5^14*2^14 := by decide
  have hpos : 0 < a^4*b^4*q^56*s^14 := by
    have := d.ps
    have := d.pq.pos
    have := d.pb.pos
    positivity
  unfold Bound
  by_contra! he
  linarith [Nat.mul_le_mul_left (5^14) h6, Nat.mul_le_mul_left (11^10*a^4*b^4) h7,
    Nat.mul_lt_mul_of_pos_right h8 hpos,
    Nat.mul_le_mul_left (25^9*10*5^14) (Nat.pow_le_pow_left he 2)]

lemma Data.from_A_to_B (d : Data a b c q e s) (hA : b ∣ row a) (hB : c ∣ row b)
    (hS : b ∣ sig (q^e)) (hlim : 10 ≤ a → 5*a ≤ b → (q-1)*b ≤ q^7) : Bound a b c q s := by
  have ha := d.a5
  have hb := d.b7
  have hq := d.q3
  have hs := d.ps
  have hu := Nat.le_of_dvd (show 0 < row b by unfold row; omega) hB
  by_cases h10 : 10 ≤ a
  · have hX := d.ab.trans ((Nat.le_of_dvd
      (sig_pos (pow_pos d.pq.pos e)) hS).trans_lt d.size_S)
    obtain ⟨ht,ht'⟩ := d.tight_a h10 hX
    by_cases hlarge : 5*a ≤ b
    · exact d.large_ratio hA hB h10 hlarge (ht' hlarge).le (hlim h10 hlarge)
    have hu' := hu.trans_lt (row_bound (by omega))
    have hc : 32*5^8*8^6 ≤ 2^7*q^22*s :=
      le_trans (by decide)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 22)) hs)
    calc
      c^5 < (2*b^2)^5 := Nat.pow_lt_pow_left hu' (by decide)
      _ = 32*b^2*b^8 := by ring
      _ ≤ 32*b^2*(5*a)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 32*b^2*5^8*a^2*a^6 := by ring
      _ ≤ 32*b^2*5^8*a^2*(8*q*s)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht.le _)
      _ = (32*5^8*8^6)*(b^2*a^2*q^6*s^6) := by ring
      _ ≤ (2^7*q^22*s)*(b^2*a^2*q^6*s^6) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  · have hba := Nat.le_of_dvd (show 0 < row a by unfold row; omega) hA
    have hbl : b ≤ 91 := by unfold row at hba; nlinarith
    have hcl : 5*c ≤ 6*b^2 := by unfold row at hu; nlinarith
    have h1 : 6^5*91^8 < 5^5*2^7*a^2*q^28*s^7 := lt_of_lt_of_le (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2))
        (Nat.pow_le_pow_left hq 28)) (Nat.pow_le_pow_left hs 7))
    unfold Bound
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 5^5 by omega)
    linarith [Nat.pow_le_pow_left hcl 5,
      Nat.mul_le_mul_left (6^5*b^2) (Nat.pow_le_pow_left hbl 8),
      Nat.mul_lt_mul_of_pos_right h1 (show 0 < b^2 by positivity)]

lemma Data.long_row (d : Data a b c q e s) {p i : ℕ} (hp : p.Prime)
    (hlarge : 3*q^3 ≤ p) (hd : p^i ∣ sig (q^e)) (hwide : q^7 < (q-1)*p^i) :
    10 ≤ e := by
  have hq := d.q3
  have h0 := sig_pos (pow_pos d.pq.pos e)
  have h7 : 6 < e := by
    by_contra! h6
    have h1 := Nat.mul_le_mul_left (q-1) (Nat.le_of_dvd h0 hd)
    have h2 := Nat.pow_le_pow_right d.pq.pos (show e+1 ≤ 7 by omega)
    linarith [d.geom]
  by_contra! hlt
  obtain ⟨k,hk⟩ := d.even
  have h8 : e = 8 := by omega
  have he : sig (q^e) = (q^2+q+1)*(q^6+q^3+1) := by
    rw [h8, sig_pp d.pq]
    simp [Finset.sum_range_succ]
    ring
  rw [he] at hd
  have hc : p.Coprime (q^2+q+1) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h'
    have := Nat.le_of_dvd (show 0 < q^2+q+1 by omega) h'
    nlinarith [Nat.pow_le_pow_right d.pq.pos (show 2 ≤ 3 by decide)]
  have h1 := Nat.le_of_dvd (show 0 < q^6+q^3+1 by omega)
    ((hc.pow_left i).dvd_of_dvd_mul_left hd)
  have h2 : (q-1)*(q^6+q^3+1) ≤ q^7 := by
    have h3 : q^4 + q ≤ q^6 := by
      have hh := Nat.pow_le_pow_right d.pq.pos (show 4 ≤ 5 by decide)
      have hh' : q ≤ q^5 := by simpa using Nat.pow_le_pow_right d.pq.pos (show 1 ≤ 5 by decide)
      linarith [Nat.mul_le_mul_right (q^5) hq]
    have hsub : q-1+1 = q := by omega
    linarith [congrArg (fun x => x*(q^6+q^3+1)) hsub, Nat.zero_le (q^3)]
  exact hwide.not_ge ((Nat.mul_le_mul_left _ h1).trans h2)

def Remaining (a b c q e s : ℕ) : Prop :=
  (c ∣ sig (q^e) ∧ 10 ≤ e ∧ 6 ≤ (row a * row b).factorization q ∧
    c ≤ q^(loadQ a b q s+1) ∧
    (b^2 ∣ (c+1)/2 → 2*(row b).factorization q ≤ e)) ∨
  (c ∣ row b ∧ b ∣ sig (q^e) ∧ ¬ b ∣ sig s ∧ 10 ≤ e ∧ 1 ≤ loadQ a b q s ∧
    3*q^3 ≤ b ∧ (¬b^2 ∣ sig (q^e) → b ∣ row a ∧ q^7 < (q-1)*b) ∧
    (b^2 ∣ sig (q^e) → 3 ≤ loadQ a b q s ∧ b < 3*q^(loadQ a b q s+1)))

theorem Data.necessary (d : Data a b c q e s) (bad : ¬Bound a b c q s) :
    Remaining a b c q e s := by
  rcases d.c_source with h|h|h|h
  · left
    refine ⟨h, ?_, ?_, d.c_load h, twice_square_row_valuation_le d.pq d.b7 d.pc.pos d.oc h⟩
    · have hbig : 2*q^6*s < c := lt_of_not_ge (fun hc => bad (d.small_c hc))
      have hq := d.q3
      have h0 := (Nat.le_mul_of_pos_right (2*q^6) d.ps).trans_lt hbig
      have hc : 3*q^3 ≤ c := by
        have h1 : 3 ≤ q^3 := hq.trans (by simpa using Nat.pow_le_pow_right d.pq.pos (show 1 ≤ 3 by decide))
        linarith [Nat.mul_le_mul_right (q^3) h1]
      apply d.long_row (i := 1) d.pc hc (by simpa using h)
      rw [pow_one]
      have h2 : q ≤ 2*(q-1) := by omega
      linarith [Nat.mul_le_mul_right (q^6) h2,
        Nat.mul_lt_mul_of_pos_left h0 (show 0 < q-1 by omega)]
    · by_contra! hl
      exact bad (d.c_small_load h (by omega))
  · exact False.elim (bad (d.from_s h))
  · exact False.elim (bad (d.from_a h))
  · right
    have hS : b ∣ sig (q^e) := by
      by_contra hh
      exact bad (d.b_from_tail h hh)
    have hT : ¬ b ∣ sig s := fun ht => bad (d.from_Tb h hS ht)
    have hbig : 3*q^3 ≤ b := by
      by_contra! hlt
      exact bad (d.small_b h hlt)
    have hsingle : ¬ b^2 ∣ sig (q^e) → b ∣ row a ∧ q^7 < (q-1)*b := by
      intro hn
      have ha : b ∣ row a := by
        by_contra ht
        have hd := d.b_input h
        rw [mul_assoc] at hd
        exact hn ((((d.pb.coprime_iff_not_dvd.mpr hT).mul_right
          (d.pb.coprime_iff_not_dvd.mpr ht)).pow_left 2).dvd_of_dvd_mul_right hd)
      exact ⟨ha, lt_of_not_ge (fun hlim => bad (d.from_A_to_B ha h hS (fun _ _ => hlim)))⟩
    refine ⟨h,hS,hT,?_,?_,hbig,hsingle,fun hb => ⟨?_,d.bsq_load h hb⟩⟩
    · by_cases hbs : b^2 ∣ sig (q^e)
      · apply d.long_row d.pb hbig hbs
        have hq := d.q3
        have h2 : q < 9*(q-1) := by omega
        linarith [Nat.mul_lt_mul_of_pos_right h2 (pow_pos d.pq.pos 6),
          Nat.mul_le_mul_left (q-1) (Nat.pow_le_pow_left hbig 2)]
      · exact d.long_row (i := 1) d.pb hbig (by simpa using hS) (by simpa using (hsingle hbs).2)
    · by_contra! hl
      exact bad (d.bound_zero h hS (by omega))
    · by_contra! hl
      exact bad (d.bound_bsq h hb (by omega))

theorem exponent_at_most_eight
    (n a b c : ℕ) (ho : Odd n) (hp : n.Perfect)
    (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors) (hc : c ∈ n.primeFactors)
    (hab : a < b) (hbc : b < c)
    (hmax : ∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a)
    (hfa : n.factorization a = 2) (hfb : n.factorization b = 2) (hfc : n.factorization c = 1)
    (hcard : (slots (n / (a^2*b^2*c))).card = 1)
    (he8 : ∀ q ∈ (n / (a^2*b^2*c)).primeFactors,
      (n / (a^2*b^2*c)).factorization q ≤ 8) :
    c^5 < 2^7*a^2*b^2*(capped (n / (a^2*b^2*c)))^7 := by
  obtain ⟨q,e,s,d,hu,hm,he,_⟩ := extract_data ho hp ha hb hc hab hbc hmax hfa hfb hfc hcard
  rw [hu]
  by_contra bad
  have hle : e ≤ 8 := he.trans_le (he8 q hm)
  rcases d.necessary bad with h|h
  · exact (by omega : ¬10 ≤ e) h.2.1
  · exact (by omega : ¬10 ≤ e) h.2.2.2.1

lemma prime_index {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hk : (k+1).Prime)
    (hd : q ∣ sig (p^k)) : q = k+1 ∨ k+1 ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  rw [sig_pp hp] at hd
  have hz : (∑ i ∈ Finset.range (k+1), (p : ZMod q)^i) = 0 := by
    have hh := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at hh
    exact hh
  have hpow : (p : ZMod q)^(k+1) = 1 := by
    have hh := geom_sum_mul (p : ZMod q) (k+1)
    rw [hz, zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  have hn : (p : ZMod q) ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  rcases (Nat.dvd_prime hk).mp (orderOf_dvd_of_pow_eq_one hpow) with ho|ho
  · left
    rw [orderOf_eq_one_iff.mp ho] at hz
    have hh : ((k+1 : ℕ) : ZMod q) = 0 := by simpa using hz
    exact (Nat.prime_dvd_prime_iff_eq hq hk).mp ((ZMod.natCast_eq_zero_iff _ q).mp hh)
  · right
    exact ho ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

lemma Data.tail_even (d : Data a b c q e s) {p : ℕ} (hp : p ∈ s.primeFactors) :
    s.factorization p = 2 ∨ s.factorization p = 4 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ s.factorization p := (pp.pow_dvd_iff_le_factorization d.ps.ne').mp
    (by simpa using Nat.dvd_of_mem_primeFactors hp)
  have h2 := (d.small p hp).2
  have hodd : Odd (sig s) := by
    have hn := ((((d.oq.pow (n := e)).mul d.odd_s).mul (d.oa.pow (n := 2))).mul
      (d.ob.pow (n := 2))).mul d.oc
    rw [← d.bal] at hn
    exact hn.of_dvd_nat (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hsig : sig (p ^ s.factorization p) ∣ sig s := by
    have cop := (coprime_div_pow_factorization pp d.ps.ne').pow_right (s.factorization p)
    exact ⟨_, (congrArg sig (Nat.div_mul_cancel (Nat.ordProj_dvd s p)).symm).trans
      ((sig_split cop).trans (mul_comm _ _))⟩
  obtain ⟨k,hk⟩ := sig_power_odd pp (d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    (hodd.of_dvd_nat hsig)
  omega

def allowed (q i : ℕ) := q = i ∨ i ∣ q-1

theorem Data.congruences (d : Data a b c q e s) (bad : ¬Bound a b c q s) :
    (c ∣ sig (q^e) ∧ allowed q 3) ∨
    (c ∣ row b ∧ b ∣ sig (q^e) ∧ (allowed q 3 ∨ allowed q 5)) := by
  have hrow : ∀ p : ℕ, p.Prime → q ∣ row p → allowed q 3 := by
    intro p hp hd
    have he : sig (p^2) = row p := by
      rw [sig_pp hp]
      simp [Finset.sum_range_succ, row]
      ring
    rw [← he] at hd
    exact prime_index hp d.pq (by decide) hd
  have hab : q ∣ row a * row b → allowed q 3 := by
    intro hd
    exact (d.pq.dvd_mul.mp hd).elim (hrow a d.pa) (hrow b d.pb)
  rcases d.necessary bad with ⟨hc,_,hv,_⟩ | ⟨hc,hb,_,_,hf,_⟩
  · left
    refine ⟨hc,hab ?_⟩
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at hv
    omega
  · right
    refine ⟨hc,hb,?_⟩
    have hd : q ∣ sig s * (row a * row b) := by
      unfold loadQ at hf
      rw [mul_assoc] at hf
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at hf
      omega
    rcases d.pq.dvd_mul.mp hd with ht|hr
    · obtain ⟨p,hp,hps⟩ := small_source d.pq d.ps ht
      have pp := Nat.prime_of_mem_primeFactors hp
      rcases d.tail_even hp with he|he
      · rw [he] at hps
        exact Or.inl (prime_index pp d.pq (by decide) hps)
      · rw [he] at hps
        exact Or.inr (prime_index pp d.pq (by decide) hps)
    · exact Or.inl (hab hr)

lemma even_step {b X m V E : ℕ} (ho : Odd b) (hE : Even E) (hm : Odd m)
    (hx : 3 ≤ X) (hv : 0 < V) (hneq : E ≠ X*(1+m))
    (he : E*(b*V+1) = X*(b^2+b+1+m)) :
    2*b ≤ X^2*(1+m) := by
  let L := X*(1+m)
  have hb := ho.pos
  have heq : E + b*(E*V) = L + b*(X*(b+1)) := by unfold L; linarith
  rcases lt_or_gt_of_ne hneq with h|h
  · change E < L at h
    have hd : b ∣ L-E := by
      apply (Nat.dvd_add_left (dvd_mul_right b (X*(b+1)))).mp
      exact ⟨E*V, by linarith [Nat.sub_add_cancel h.le]⟩
    have hb' := (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans (Nat.sub_le _ _)
    rw [sq, mul_assoc]
    exact Nat.mul_le_mul (by omega) hb'
  · change L < E at h
    have hd : b ∣ E-L := by
      apply (Nat.dvd_add_left (dvd_mul_right b (E*V))).mp
      exact ⟨X*(b+1), by linarith [Nat.sub_add_cancel h.le]⟩
    obtain ⟨k,hk⟩ := hd
    have hd' : E = L + b*k := by omega
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      have hk1 : k = 1 := by
        rcases (show k = 0 ∨ k = 1 by omega) with hh|hh
        · rw [hh,mul_zero] at hk; omega
        · exact hh
      rw [hk1,mul_one] at hd'
      obtain ⟨i,hi⟩ := hm
      obtain ⟨j,hj⟩ := ho
      obtain ⟨w,hw⟩ := hE
      have hl : L = 2*(X*(1+i)) := by unfold L; rw [hi]; ring
      omega
    have hx' : k+E*V = X*(b+1) := by
      apply Nat.eq_of_mul_eq_mul_left hb
      linarith
    rw [hd'] at hx'
    have hlx : X ≤ L := Nat.le_mul_of_pos_right X (by omega)
    have hvx : k*V < X := by
      by_contra! hge
      have := Nat.mul_le_mul hlx (show 1 ≤ V by omega)
      linarith [Nat.mul_le_mul_left b hge]
    have hks := Nat.le_mul_of_pos_right k hv
    have hb' : b ≤ L*V := by
      linarith [Nat.mul_le_mul_left b (show k*V+1 ≤ X from hvx)]
    have h2 : 2*V ≤ X := (Nat.mul_le_mul_right V hk2).trans hvx.le
    calc
      _ ≤ 2*(L*V) := Nat.mul_le_mul_left _ hb'
      _ = (2*V)*L := by ring
      _ ≤ X*L := Nat.mul_le_mul_right _ h2
      _ = _ := by unfold L; ring

lemma Data.b_load (d : Data a b c q e s) {m : ℕ} (hm : row b = c*m)
    (hS : b ∣ sig (q^e)) :
    2*b ≤ (q^(loadQ a b q s+1))^2*(1+m) := by
  obtain ⟨D,hD⟩ := d.high_cancel
  obtain ⟨v,hv⟩ := hS
  have hq := d.q3
  have hvp : 0 < v := by
    have := sig_pos (pow_pos d.pq.pos e)
    by_contra! h'
    rw [show v = 0 by omega,mul_zero] at hv
    omega
  have hX : 3 ≤ q^(loadQ a b q s+1) := hq.trans (by
    simpa using Nat.pow_le_pow_right d.pq.pos (show 1 ≤ loadQ a b q s+1 by omega))
  have ho := (row_odd d.ob).of_dvd_nat (show m ∣ row b from ⟨_,hm.trans (mul_comm _ _)⟩)
  apply even_step d.ob (show Even (2*D*m) by rw [mul_assoc]; exact even_two_mul _) ho hX
    (show 0 < v*(q-1) from Nat.mul_pos hvp (by omega))
  · intro h
    have h' : 2*D*m = q^(loadQ a b q s)*q*(1+m) := by rw [h, pow_succ]
    have hC : 2*((c+1)/2) = c+1 := by obtain ⟨k,rfl⟩ := d.oc; omega
    apply d.not_high
    refine ⟨c*((1+m)/2), ?_⟩
    have hm' : 2*((1+m)/2) = 1+m := by obtain ⟨k,rfl⟩ := ho; omega
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*q^(loadQ a b q s) by positivity)
    rw [hm, pow_succ]
    linarith only [congrArg (fun u => u*(m*c)) hD,
      congrArg (fun u => u*(q^e*c)) h',
      congrArg (fun u => u*(q^(loadQ a b q s)*c*m)) hC,
      congrArg (fun u => u*(q^(loadQ a b q s)*q*q^e*c)) hm']
  · have he : b*(v*(q-1))+1 = q^(e+1) := by rw [← mul_assoc, ← hv, d.geom]
    change b^2+b+1 = c*m at hm
    rw [he, hm, pow_succ, pow_succ]
    linarith only [congrArg (fun u => u*(q*m)) hD]

lemma single_criterion {a b c q s X t : ℕ}
    (ht : 0 < t) (ha : 10 ≤ a) (hb : 81 ≤ b) 
    (hq : 3 ≤ q) (hs : 0 < s)
    (hsz : 5*a ≤ 16*(q-1)*s) (hba : b*t ≤ row a) (hcb : 25*c ≤ 17*X^2*b)
    (hcost : X^10*(q-1)^4 ≤ 6*q^28*t^3*s^3) :
    Bound a b c q s := by
  have hbt : 9*b*t ≤ 10*a^2 := by
    unfold row at hba
    nlinarith
  have h1 : 25^5*9^3*5^4*t^3*c^5 ≤
      17^5*10^3*16^4*a^2*b^2*s^4 * (X^10*(q-1)^4) := by
    linarith only [
      Nat.mul_le_mul_left (9^3*5^4*t^3) (Nat.pow_le_pow_left hcb 5),
      Nat.mul_le_mul_left (17^5*5^4*b^2*X^10) (Nat.pow_le_pow_left hbt 3),
      Nat.mul_le_mul_left (17^5*10^3*a^2*b^2*X^10) (Nat.pow_le_pow_left hsz 4)]
  have h2 : (17:ℕ)^5*10^3*16^4*6 < 25^5*9^3*5^4*2^7 := by decide
  have hpos : 0 < t^3*a^2*b^2*q^28*s^7 := by positivity
  unfold Bound
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 25^5*9^3*5^4*t^3 by omega)
  linarith only [h1, Nat.mul_lt_mul_of_pos_right h2 hpos,
    Nat.mul_le_mul_left (17^5*10^3*16^4*a^2*b^2*s^4) hcost]

lemma Data.c_single (d : Data a b c q e s) (hA : b ∣ row a) (hB : c ∣ row b)
    (hS : b ∣ sig (q^e)) (hb : 81 ≤ b) :
    25*c ≤ 17*(q^(loadQ a b q s+1))^2*b := by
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
  let X := q^(loadQ a b q s+1)
  have h1 : 2*b ≤ X^2*(1+m) := d.b_load hm hS
  have h2 : 3*b ≤ 2*X^2*m := by
    linarith [Nat.mul_le_mul_left (X^2) h3m]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
  change 25*c*m ≤ 17*X^2*b*m
  unfold row at hm
  have h3' : 50*(c*m) ≤ 51*b^2 := by nlinarith
  linarith [Nat.mul_le_mul_left b h2]

lemma row_three (p : ℕ) : (row p).factorization 3 ≤ 1 ∧ (3 ∣ row p → p % 3 = 1) := by
  have hh : ∀ r : Fin 9, row r.val % 9 ≠ 0 ∧ (row r.val % 3 = 0 → r.val % 3 = 1) := by decide
  have hv := hh ⟨p % 9, Nat.mod_lt p (by decide)⟩
  have hm : p ≡ p % 9 [MOD 9] := by simp [Nat.ModEq]
  have hrow : row p ≡ row (p % 9) [MOD 9] :=
    ((hm.pow 2).add hm).add (Nat.ModEq.refl _)
  have hr : row p % 9 = row (p % 9) % 9 := hrow
  have hr' : row p % 3 = row (p % 9) % 3 := hrow.of_dvd (by decide : 3 ∣ 9)
  have hp' : p % 3 = (p % 9) % 3 := hm.of_dvd (by decide : 3 ∣ 9)
  constructor
  · by_contra! h
    have hd := ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization
      (show row p ≠ 0 by unfold row; omega)).mpr (show 2 ≤ (row p).factorization 3 from h)
    exact hv.1 (hr.symm.trans (Nat.mod_eq_zero_of_dvd hd))
  · intro hd
    exact hp'.trans (hv.2 (hr'.symm.trans (Nat.mod_eq_zero_of_dvd hd)))

lemma row_five {p : ℕ} (hp : p.Prime) : (sig (p^4)).factorization 5 ≤ 1 := by
  let f (x : ℕ) := x^4+x^3+x^2+x+1
  have hh : ∀ r : Fin 25, f r.val % 25 ≠ 0 := by decide
  have hv := hh ⟨p % 25, Nat.mod_lt p (by decide)⟩
  have hm : p ≡ p % 25 [MOD 25] := by simp [Nat.ModEq]
  have hrow : f p ≡ f (p % 25) [MOD 25] :=
    ((((hm.pow 4).add (hm.pow 3)).add (hm.pow 2)).add hm).add (Nat.ModEq.refl _)
  have hr : f p % 25 = f (p % 25) % 25 := hrow
  have he : sig (p^4) = f p := by
    rw [sig_pp hp]
    simp [Finset.sum_range_succ, f]
    ring
  rw [he]
  by_contra! h
  have hd := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization
    (show f p ≠ 0 by unfold f; omega)).mpr (show 2 ≤ (f p).factorization 5 from h)
  exact hv (hr.symm.trans (Nat.mod_eq_zero_of_dvd hd))

lemma local_load {p q k : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q = 3 ∨ q = 5)
    (hk : k = 2 ∨ k = 4) :
    (q ^ (sig (p^k)).factorization q)^10 ≤ (p^k)^3 := by
  have h3 := odd_prime_ge_three hp ho
  by_cases hd : q ∣ sig (p^k)
  · rcases hk with rfl|rfl
    · have hidx := prime_index hp (show q.Prime by rcases hq with rfl|rfl <;> decide)
        (by decide) hd
      have hq3 : q = 3 := by rcases hq with rfl|rfl <;> first | rfl | exact absurd hidx (by decide)
      subst q
      have hs : sig (p^2) = row p := by
        rw [sig_pp hp]
        simp [Finset.sum_range_succ,row]
        ring
      rw [hs] at hd ⊢
      have hh := (row_three p).2 hd
      have h7 : 7 ≤ p := by obtain ⟨u,hu⟩ := ho; omega
      exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3)
        (row_three p).1) 10).trans (le_trans (by decide)
          (Nat.pow_le_pow_left (Nat.pow_le_pow_left h7 2) 3))
    · have hidx := prime_index hp (show q.Prime by rcases hq with rfl|rfl <;> decide)
        (by decide) hd
      have hq5 : q = 5 := by rcases hq with rfl|rfl <;> first | rfl | exact absurd hidx (by decide)
      subst q
      have h5 : 5 ≤ p := by
        by_contra! hl
        have hp3 : p = 3 := by obtain ⟨u,hu⟩ := ho; omega
        subst p
        rw [sig_pp hp] at hd
        exact absurd hd (by decide)
      exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 5)
        (row_five hp)) 10).trans (le_trans (by decide)
          (Nat.pow_le_pow_left (Nat.pow_le_pow_left h5 4) 3))
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero, one_pow]
    exact Nat.succ_le_of_lt (pow_pos (pow_pos hp.pos k) 3)

lemma Data.tail_load (d : Data a b c q e s) (hq : q = 3 ∨ q = 5) :
    (q ^ (sig s).factorization q)^10 ≤ s^3 := by
  let f := fun p : ℕ => sig (p^s.factorization p)
  have hh : sig s = ∏ p ∈ s.primeFactors, f p := by
    have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma d.ps.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    simpa [sig, f, ArithmeticFunction.sigma_one_apply] using h
  have hf : ∀ p ∈ s.primeFactors, f p ≠ 0 := fun p hp =>
    (sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
  rw [hh, Nat.factorization_prod_apply hf]
  calc
    _ = ∏ p ∈ s.primeFactors, (q ^ (f p).factorization q)^10 := by
      rw [Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ s.primeFactors, (p^s.factorization p)^3 :=
      Finset.prod_le_prod (fun p hp => local_load (Nat.prime_of_mem_primeFactors hp)
        (d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hq (d.tail_even hp))
    _ = s^3 := by rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization d.ps.ne']

lemma Data.load_mul (d : Data a b c q e s) :
    q^(loadQ a b q s+1) =
      q * q^(sig s).factorization q * q^(row a).factorization q * q^(row b).factorization q := by
  have ht := sig_pos d.ps
  have ha : 0 < row a := by unfold row; omega
  have hb : 0 < row b := by unfold row; omega
  unfold loadQ
  rw [Nat.factorization_mul (Nat.mul_pos ht ha).ne' hb.ne',
    Nat.factorization_mul ht.ne' ha.ne', Finsupp.add_apply, Finsupp.add_apply,
    pow_succ, pow_add, pow_add]
  ring

lemma row_part {p : ℕ} (hp : p.Prime) (hq : q = 3 ∨ q = 5) :
    q^(row p).factorization q ≤ 3 := by
  rcases hq with rfl|rfl
  · exact Nat.pow_le_pow_right (by decide : 0 < 3) (row_three p).1
  · have hn : ¬ 5 ∣ row p := by
      intro hd
      have hh : sig (p^2) = row p := by
        rw [sig_pp hp]
        simp [Finset.sum_range_succ,row]
        ring
      rw [← hh] at hd
      exact absurd (prime_index hp (by decide) (by decide) hd) (by decide)
    rw [Nat.factorization_eq_zero_of_not_dvd hn]
    decide

lemma Data.budget_bsq (d : Data a b c q e s) (h : c ∣ row b) (hS : b^2 ∣ sig (q^e))
    (hcost : 3^8*(q^(loadQ a b q s+1))^8 ≤ 4*a^2*q^28*s^7) : Bound a b c q s := by
  have hb := d.b7
  have hu : c < 2*b^2 :=
    (Nat.le_of_dvd (show 0 < row b by unfold row; omega) h).trans_lt (row_bound (by omega))
  calc
    c^5 < (2*b^2)^5 := Nat.pow_lt_pow_left hu (by decide)
    _ = 32*b^2*b^8 := by ring
    _ ≤ 32*b^2*(3*q^(loadQ a b q s+1))^8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (d.bsq_load h hS).le 8)
    _ = 32*b^2*(3^8*(q^(loadQ a b q s+1))^8) := by ring
    _ ≤ 32*b^2*(4*a^2*q^28*s^7) := Nat.mul_le_mul_left _ hcost
    _ = _ := by ring

lemma Data.budget_single (d : Data a b c q e s) (hA : b ∣ row a) (hB : c ∣ row b)
    (hS : b ∣ sig (q^e)) (hb : 81 ≤ b)
    (hcost : (q^(loadQ a b q s+1))^10*(q-1)^4 ≤ 6*q^28*(q^(row a).factorization q)^3*s^3) :
    Bound a b c q s := by
  by_contra bad
  apply bad
  apply d.from_A_to_B hA hB hS
  intro h10 h5
  exfalso
  have hX := d.ab.trans ((Nat.le_of_dvd
    (sig_pos (pow_pos d.pq.pos e)) hS).trans_lt d.size_S)
  have hsz := ((d.tight_a h10 hX).2 h5).le
  have hcp := ((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne').pow_right
    ((row a).factorization q)
  have hbt := Nat.le_of_dvd (show 0 < row a by unfold row; omega)
    (hcp.mul_dvd_of_dvd_of_dvd hA (Nat.ordProj_dvd _ _))
  exact bad (single_criterion (pow_pos d.pq.pos _) h10 hb d.q3 d.ps hsz hbt
    (d.c_single hA hB hS hb) hcost)

theorem Data.small_q (d : Data a b c q e s) (hq : q = 3 ∨ q = 5) :
    Bound a b c q s := by
  let u := q^(row a).factorization q
  let v := q^(row b).factorization q
  let W := q^(sig s).factorization q
  have hu : u ≤ 3 := row_part d.pa hq
  have hv : v ≤ 3 := row_part d.pb hq
  have hw : W^10 ≤ s^3 := d.tail_load hq
  have hw' : W^8 ≤ s^7 := ((Nat.pow_le_pow_right (show 0 < W by
    exact pow_pos d.pq.pos _) (show 8 ≤ 10 by omega)).trans hw).trans
      (Nat.pow_le_pow_right d.ps (by omega))
  have hab : (row a * row b).factorization q ≤ 5 := by
    have hA : 0 < row a := by unfold row; omega
    have hB : 0 < row b := by unfold row; omega
    rw [Nat.factorization_mul hA.ne' hB.ne', Finsupp.add_apply]
    have h1 : (row a).factorization q ≤ 1 := by
      by_contra! he
      have h2 := Nat.pow_le_pow_left d.q3 2
      have h3 := Nat.pow_le_pow_right d.pq.pos he
      unfold u at hu
      linarith
    have h2 : (row b).factorization q ≤ 1 := by
      by_contra! he
      have h2 := Nat.pow_le_pow_left d.q3 2
      have h3 := Nat.pow_le_pow_right d.pq.pos he
      unfold v at hv
      linarith
    omega
  by_contra bad
  rcases d.necessary bad with ⟨_,_,h6,_⟩|⟨hB,hS,_,_,_,hbig,hsingle,_⟩
  · omega
  by_cases h2 : b^2 ∣ sig (q^e)
  · apply bad
    apply d.budget_bsq hB h2
    rw [d.load_mul]
    have hc : 3^8*3^8*3^8 ≤ 4*a^2*q^20 := le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d.a5 2))
        (Nat.pow_le_pow_left d.q3 20))
    change 3^8*(q*W*u*v)^8 ≤ _
    calc
      _ ≤ 3^8*(q^8*s^7*3^8*3^8) := by
        rw [mul_pow,mul_pow,mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ hw') (Nat.pow_le_pow_left hu 8)) (Nat.pow_le_pow_left hv 8))
      _ ≤ _ := by linarith only [Nat.mul_le_mul_right (q^8*s^7) hc]
  · have hb : 81 ≤ b :=
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left d.q3 3)).trans hbig
    apply bad
    apply d.budget_single (hsingle h2).1 hB hS hb
    rw [d.load_mul]
    have hh : q^10*(q-1)^4*3^7*3^10 ≤ 6*q^28 := by rcases hq with rfl|rfl <;> decide
    have ht := Nat.mul_le_mul (Nat.mul_le_mul hw (Nat.pow_le_pow_left hu 7))
      (Nat.pow_le_pow_left hv 10)
    change (q*W*u*v)^10*(q-1)^4 ≤ 6*q^28*u^3*s^3
    linarith only [Nat.mul_le_mul_right (u^3*s^3) hh, Nat.mul_le_mul_left (q^10*u^3*(q-1)^4) ht]

/-- Elimination at the two prime-power moduli. -/
lemma pair_digits {b m Y H V E : ℕ}
    (hb : 7 ≤ b) (hm : 0 < m) (hm' : m ≤ b) (hv : 2 ≤ V)
    (hpow : Y*H = 1+b^2*V) (hrow : b^2+b+1+m = H*E) :
    ∃ K k : ℕ, 0 < K ∧ E < Y ∧ b*K = Y+k ∧ Y*(1+m) = E+b*k ∧
      k*b ≤ 2*Y*m ∧ K*b ≤ 3*Y ∧ V*E = Y+K := by
  have hy : 0 < Y := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hpow; omega)
  have hh : 0 < H := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hpow; omega)
  have hsmall : E < Y := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ H by omega)
    rw [mul_comm H Y, hpow, ← hrow]
    nlinarith [Nat.mul_le_mul_left (b^2) hv]
  have he : Y*(b^2+b+1+m) = E + b^2*(V*E) := by rw [hrow, ← mul_assoc, hpow]; ring
  have hpos : E < Y*(1+m) := hsmall.trans_le (Nat.le_mul_of_pos_right Y (by omega))
  have hdiv : b^2 ∣ Y*(b+1+m)-E := by
    have hl : E ≤ Y*(b+1+m) := hsmall.le.trans (Nat.le_mul_of_pos_right _ (by omega))
    apply (Nat.dvd_add_left (dvd_mul_left (b^2) Y)).mp
    exact ⟨V*E, by linarith [Nat.sub_add_cancel hl]⟩
  obtain ⟨K,hK⟩ := hdiv
  have hK' : Y*(b+1+m) = E+b^2*K := by
    have := hsmall.le.trans (Nat.le_mul_of_pos_right Y (show 0 < b+1+m by omega))
    omega
  have hKp : 0 < K := by
    by_contra! hn
    rw [show K = 0 by omega,mul_zero] at hK'
    nlinarith
  have hle : Y < b*K := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ b by omega)
    linarith
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle.le
  have hk' : Y*(1+m) = E+b*k := by linarith [congrArg (fun x => b*x) hk]
  have hkb : k*b ≤ 2*Y*m := by nlinarith
  have hKb : K*b ≤ 3*Y := by
    have h := Nat.mul_le_mul_left (2*Y) hm'
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    linarith [congrArg (fun x => b*x) hk]
  refine ⟨K,k,hKp,hsmall,hk,hk',hkb,hKb,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < b^2 by positivity)
  linarith only [he,hK']

lemma power_cube {b m Y H V E : ℕ}
    (hb : 7 ≤ b) (hm : 0 < m) (hm' : m ≤ b) (hv : 2 ≤ V)
    (hpow : Y*H = 1+b^2*V) (hrow : b^2+b+1+m = H*E)
    (h : H ∣ Y) : b^3 ≤ 8*Y^2*m := by
  obtain ⟨K,k,hKp,_,hk,hk',hkb,hKb,_⟩ := pair_digits hb hm hm' hv hpow hrow
  have hK' : Y*(b+1+m) = E+b^2*K := by
    linarith only [hk', congrArg (fun t => b*t) hk]
  have hH : H*K+1 = V*(b+1+m) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b^2 by positivity)
    linarith only [congrArg (fun t => t*H) hK',congrArg (fun t => t*(b+1+m)) hpow, hrow]
  have hpos' : K < V*(k+(1+m)*K) := by
    have ht : K < k+(1+m)*K := by linarith only [Nat.mul_pos hm hKp,Nat.zero_le k]
    exact ht.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have heq : H*K^2 = V*Y+(V*(k+(1+m)*K)-K) := by
    linarith only [congrArg (fun t => t*K) hH, congrArg (fun t => V*t) hk,
      Nat.sub_add_cancel hpos'.le]
  have hd : H ∣ V*(k+(1+m)*K)-K := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right h V)).mp
    rw [← heq]
    exact dvd_mul_right _ _
  have hlim := (Nat.le_of_dvd (Nat.sub_pos_of_lt hpos') hd).trans (Nat.sub_le _ _)
  have hh' : b*(k+(1+m)*K) ≤ 8*Y*m := by
    linarith only [hkb,Nat.mul_le_mul (show 1+m ≤ 2*m by omega) hKb]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < V by omega)
  linarith only [Nat.mul_le_mul_left b hpow.ge,Nat.mul_le_mul_left (Y*b) hlim,
    Nat.mul_le_mul_left (V*Y) hh',Nat.zero_le b]

lemma eliminate_pair_sharp {b m Y H V E : ℕ}
    (hb : 7 ≤ b) (hm : 0 < m) (hm' : m ≤ b) (hv : 2 ≤ V)
    (hpow : Y*H = 1+b^2*V) (hrow : b^2+b+1+m = H*E)
    (hchain : Y ∣ H ∨ H ∣ Y) : b^3 ≤ 8*Y^2*m ∨ (b^2 ≤ 28*Y*m^2 ∧ b ≤ 3*Y) := by
  have hy : 0 < Y := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hpow; omega)
  obtain ⟨K,k,hKp,_,hk,_,hkb,hKb,_⟩ := pair_digits hb hm hm' hv hpow hrow
  let P := k^2 + k*K + K^2*(1+m)
  have hp : 0 < P := by unfold P; positivity
  have hP : ∀ Z, Z ∣ H → Z ∣ Y → Z ≤ P := by
    intro Z hH hY
    have hs : Z ∣ K^2 * (b^2+b+1+m) := by
      rw [hrow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hH _) _
    have hi : K^2 * (b^2+b+1+m) = Y*(Y+2*k+K)+P := by
      unfold P
      linarith [congrArg (fun t => t^2) hk, congrArg (fun t => t*K) hk]
    rw [hi] at hs
    exact Nat.le_of_dvd hp ((Nat.dvd_add_right (dvd_mul_of_dvd_left hY _)).mp hs)
  have hbound : P*b^2 ≤ 28*Y^2*m^2 := by
    unfold P
    have h1 : 1+m ≤ 2*m^2 := by nlinarith
    have h2 : m ≤ m^2 := by nlinarith
    linarith only [Nat.pow_le_pow_left hkb 2, Nat.mul_le_mul hkb hKb,
      Nat.mul_le_mul (Nat.pow_le_pow_left hKb 2) h1,
      Nat.mul_le_mul_left (Y^2) h2]
  rcases hchain with h|h
  · have h1 := hP Y h (dvd_refl Y)
    have hb' : b ≤ 3*Y := (Nat.le_mul_of_pos_left b hKp).trans hKb
    right
    refine ⟨?_,hb'⟩
    apply Nat.le_of_mul_le_mul_left _ hy
    linarith only [hbound, Nat.mul_le_mul_right (b^2) h1]
  exact .inl (power_cube hb hm hm' hv hpow hrow h)

/-- Eliminating b successively from the two congruences gives a linear
and a constant remainder, both divisible by the full common power H. -/
lemma pair_residue {b m Y H V E : ℕ} (hm : 0 < m) (hm' : m ≤ b)
    (hv : 2 ≤ V) (hpow : Y*H = 1+b^2*V) (hrow : b^2+b+1+m = H*E) :
    H ∣ b-m+V*(1+m)^2 ∧ H ∣ (V*(1+m)-1)^2+V ∧
    (b*V < 2*Y ∨ b^2 < 8*Y*m^2) := by
  have h0 : 1 ≤ V*(1+m) := by nlinarith
  have h1 : H ∣ V*(b+1+m)-1 := by
    have he : V*(b+1+m)+Y*H = H*E*V+1 := by rw [hpow,← hrow];ring
    have hd : H ∣ V*(b+1+m)+Y*H-1 := by
      rw [he,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [show V*(b+1+m)+Y*H-1 = Y*H+(V*(b+1+m)-1) by
      have : 1 ≤ V*(b+1+m) := by nlinarith
      omega] at hd
    exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp hd
  have hk : V*(b+1+m)-1+1 = V*(b+1+m) := Nat.sub_add_cancel (by nlinarith)
  have h2 : H ∣ b-m+V*(1+m)^2 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left h1 (b-m))).mp
    rw [show (V*(b+1+m)-1)*(b-m)+(b-m+V*(1+m)^2) = H*E*V by
      rw [← hrow]
      linarith only [congrArg (fun x => x*(b-m)) hk,
        congrArg (fun x => V*(b+1+m)*x) (Nat.sub_add_cancel hm')]]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h3 : H ∣ (V*(1+m)-1)^2+V := by
    apply (Nat.dvd_add_right h1).mp
    rw [show V*(b+1+m)-1+((V*(1+m)-1)^2+V) = V*(b-m+V*(1+m)^2) by
      have ht := Nat.sub_add_cancel h0
      linarith only [hk,congrArg (fun x => x^2) ht,ht,
        congrArg (fun x => V*x) (Nat.sub_add_cancel hm')]]
    exact dvd_mul_of_dvd_right h2 _
  refine ⟨h2,h3,?_⟩
  have hle : H ≤ b+4*V*m^2 := by
    have hle := Nat.le_of_dvd (show 0 < b-m+V*(1+m)^2 by positivity) h2
    linarith only [hle,Nat.sub_le b m,Nat.mul_le_mul_left V
      (Nat.pow_le_pow_left (show 1+m ≤ 2*m by omega) 2)]
  by_cases h : b*V < 2*Y
  · exact .inl h
  right
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ V by omega)
  linarith only [hpow,Nat.mul_le_mul_left Y hle,Nat.mul_le_mul_left b (le_of_not_gt h)]

lemma Data.load_pair (d : Data a b c q e s) {m : ℕ} (hm : row b = c*m)
    (hS : b^2 ∣ sig (q^e)) :
    let F := (sig s * row a).factorization q
    let H := q^(e-F)
    let V := sig (q^e) / b^2 * (q-1)
    ∃ Y E : ℕ, Y ≤ q^(F+1) ∧ 0 < m ∧ m ≤ b ∧ 2 ≤ V ∧ Y*H = 1+b^2*V ∧
      b^2+b+1+m = H*E ∧ (Y ∣ H ∨ H ∣ Y) := by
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
  have he : Y*H = 1+b^2*(v*(q-1)) := by rw [hmul, ← d.geom,hv]; ring
  have hv2 : 2 ≤ v*(q-1) :=
    le_trans (by decide) (Nat.mul_le_mul hvp (show 2 ≤ q-1 by omega))
  have hm' : m ≤ b := by
    unfold row at hm
    by_contra! h'
    nlinarith [Nat.mul_le_mul (show b+1 ≤ c by omega) (show b+1 ≤ m by omega)]
  have hchain : Y ∣ H ∨ H ∣ Y :=
    (le_total (min e F + 1) (e-F)).imp (pow_dvd_pow q) (pow_dvd_pow q)
  have h2 : Y ≤ q^(F+1) := Nat.pow_le_pow_right d.pq.pos (by omega)
  have hv' : sig (q^e) / b^2 = v := by
    rw [hv,Nat.mul_div_cancel_left _ (pow_pos d.pb.pos _)]
  dsimp only
  rw [hv']
  exact ⟨Y,E,h2,hm0.pos,hm',hv2,he,hE,hchain⟩

lemma Data.load_sharp (d : Data a b c q e s) {m : ℕ} (hm : row b = c*m)
    (hS : b^2 ∣ sig (q^e)) :
    let Y := q^((sig s * row a).factorization q + 1)
    b^3 ≤ 8*Y^2*m ∨ (b^2 ≤ 28*Y*m^2 ∧ b ≤ 3*Y) := by
  obtain ⟨Y,E,h2,hm0,hm',hv2,he,hE,hchain⟩ := d.load_pair hm hS
  have h1 := eliminate_pair_sharp d.b7 hm0 hm' hv2 he hE hchain
  rcases h1 with h|⟨h,h'⟩
  · exact .inl (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2))))
  · exact .inr ⟨h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)),
      h'.trans (Nat.mul_le_mul_left _ h2)⟩

lemma Data.bsq_residue (d : Data a b c q e s) {m : ℕ} (hm : row b = c*m)
    (hS : b^2 ∣ sig (q^e)) :
    let F := (sig s * row a).factorization q
    let H := q^(e-F)
    let V := sig (q^e) / b^2 * (q-1)
    H ∣ b-m+V*(1+m)^2 ∧ H ∣ (V*(1+m)-1)^2+V ∧
      (b*V < 2*q^(F+1) ∨ b^2 < 8*q^(F+1)*m^2) := by
  obtain ⟨Y,E,h2,hm0,hm',hv2,he,hE,_⟩ := d.load_pair hm hS
  obtain ⟨hlin,hconst,h⟩ := pair_residue hm0 hm' hv2 he hE
  refine ⟨hlin,hconst,h.imp (fun hl => hl.trans_le (Nat.mul_le_mul_left _ h2)) ?_⟩
  exact fun hr => hr.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2))

/-- Taking the cubic norm removes the two copies of a from the constant
remainder in the case where a and b both occur twice in the high row. -/
lemma pair_norm {x a m U : ℕ} (hm : 0 < m) (hu : 0 < U) (ha : 0 < a)
    (hx : x ∣ row a) (hf : x ∣ (a^2*U*(1+m)-1)^2+a^2*U) :
    x ≤ 49*U^4*m^4 := by
  let L := U^2*(1+m)^2+U*(1+2*m)
  let J := U*(1+2*m)+1
  let R := U^2*(1+m)^2-1
  have ht : 1 ≤ U^2*(1+m)^2 := by exact Nat.succ_le_of_lt (by positivity)
  have hr : R+1 = U^2*(1+m)^2 := Nat.sub_add_cancel ht
  have hj : R+J = L := by unfold J L;omega
  have hd : x ∣ (a^2)^2+a^2+1 := by
    have he : a^2-a+a = a^2 := Nat.sub_add_cancel (by nlinarith)
    rw [show (a^2)^2+a^2+1 = row a*(a^2-a+1) by
      unfold row
      linarith only [congrArg (fun t => (a^2+a+1)*t) he]]
    exact dvd_mul_of_dvd_left hx _
  have hs : x ∣ L*a^2+R := by
    have he := Nat.sub_add_cancel (show 1 ≤ a^2*U*(1+m) by
      exact Nat.succ_le_of_lt (by positivity))
    apply (Nat.dvd_add_right hf).mp
    rw [show (a^2*U*(1+m)-1)^2+a^2*U+(L*a^2+R) =
        U^2*(1+m)^2*((a^2)^2+a^2+1) by
      unfold L
      linarith only [congrArg (fun t => t^2) he,he,hr]]
    exact dvd_mul_of_dvd_right hd _
  have hn : x ∣ L*J+R^2 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hs (L*a^2+J))).mp
    rw [show (L*a^2+R)*(L*a^2+J)+(L*J+R^2) = L^2*((a^2)^2+a^2+1) by
      rw [← hj];ring]
    exact dvd_mul_of_dvd_right hd _
  have hl : L ≤ 7*U^2*m^2 := by
    unfold L
    linarith only [Nat.mul_le_mul_left (U^2) (Nat.pow_le_pow_left
      (show 1+m ≤ 2*m by omega) 2), Nat.mul_le_mul_left U
      (show 1+2*m ≤ 3*m by omega), Nat.mul_le_mul
      (show U ≤ U^2 by nlinarith) (show m ≤ m^2 by nlinarith)]
  have hn1 := Nat.le_of_dvd (show 0 < L*J+R^2 by unfold L J;positivity) hn
  have hn2 : L*J+R^2 ≤ L^2 := by rw [← hj];nlinarith
  linarith only [hn1,hn2,Nat.pow_le_pow_left hl 2]

lemma double_square_cost {a b c q s m W x U : ℕ}
    (ha : 0 < a) (hu : 0 < U) (hx : 0 < x) (hq : 3 ≤ q)
    (hW : W ≤ 2*q*s) (hs : x ≤ 2*a^2) (hn : x ≤ 49*U^4*m^4)
    (hV : b*(a^2*U) < 2*(W*x)) (h3 : b^3 ≤ 8*(W*x)^2*m)
    (hc : c*m < 2*b^2) : Bound a b c q s := by
  have h1 : b ≤ 4*W := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
    linarith only [hV,Nat.mul_le_mul_left W hs,Nat.le_mul_of_pos_right (b*a^2) hu]
  have h2 : b^4*a^2 ≤ 6272*W^4*m^4 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x*a^6 by positivity)
    linarith only [Nat.mul_le_mul_left (b^4*a^8) hn,
      Nat.mul_le_mul_right (49*m^4) (Nat.pow_le_pow_left hV.le 4),
      Nat.mul_le_mul_left (784*W^4*x*m^4) (Nat.pow_le_pow_left hs 3)]
  have h4 : b^3 ≤ 32*W^2*a^4*m := by
    linarith only [h3,Nat.mul_le_mul_left (8*W^2*m) (Nat.pow_le_pow_left hs 2)]
  have h8 : b^8 ≤ 802816*W^7*a^2*m^5 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
    linarith only [Nat.mul_le_mul (Nat.mul_le_mul h2 h4) h1]
  have h9 : 32*802816*2^7 ≤ 128*q^21 :=
    le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21))
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
  linarith only [Nat.pow_lt_pow_left hc (by decide : 5 ≠ 0),
    Nat.mul_le_mul_left (32*b^2) h8,
    Nat.mul_le_mul_left (32*802816*b^2*a^2*m^5) (Nat.pow_le_pow_left hW 7),
    Nat.mul_le_mul_right (a^2*b^2*m^5*q^7*s^7) h9]

/-- In the double-square branch a counterexample must satisfy the
quadratic case, even when the high power on B and C is short. -/
lemma Data.load_low (d : Data a b c q e s) {m : ℕ} (hm : row b = c*m)
    (hS : b^2 ∣ sig (q^e)) :
    b^4 ≤ 252*(q^((sig s * row a).factorization q + 1))^3*m^2 := by
  let Y := q^((sig s * row a).factorization q + 1)
  have hp : 0 < Y := pow_pos d.pq.pos _
  have hm' := ((row_odd d.ob).of_dvd_nat
    (show m ∣ row b from ⟨_,hm.trans (mul_comm _ _)⟩)).pos
  change b^4 ≤ 252*Y^3*m^2
  rcases d.load_sharp hm hS with h|⟨h,h'⟩
  · change b^3 ≤ 8*Y^2*m at h
    have hb : b ≤ 2*Y*m := by
      by_contra! hbad
      linarith only [h,Nat.pow_lt_pow_left hbad (by decide : 3 ≠ 0),
        Nat.mul_le_mul (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3))
          (show m ≤ m^3 by simpa using Nat.pow_le_pow_right hm' (show 1 ≤ 3 by decide))]
    linarith only [Nat.mul_le_mul h hb,Nat.zero_le (Y^3*m^2)]
  · change b^2 ≤ 28*Y*m^2 at h
    change b ≤ 3*Y at h'
    linarith only [Nat.mul_le_mul h (Nat.pow_le_pow_left h' 2)]

lemma Data.sq_estimate (d : Data a b c q e s) {m : ℕ} (hm : row b = c*m)
    (hS : b^2 ∣ sig (q^e))
    (hcost : 252^2*(q^((sig s*row a).factorization q+1))^6 ≤ 4*a^2*q^28*s^7*m) :
    Bound a b c q s := by
  have hb := d.b7
  have hm0 := (row_odd d.ob).of_dvd_nat (show m ∣ row b from ⟨_,hm.trans (mul_comm _ _)⟩)
  have hu : c*m < 2*b^2 := hm.symm.trans_lt (row_bound (by omega))
  have h1 := Nat.pow_le_pow_left (d.load_low hm hS) 2
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^5 by omega)
  linarith only [Nat.pow_lt_pow_left hu (by decide : 5 ≠ 0),
    Nat.mul_le_mul_left (32*b^2) h1, Nat.mul_le_mul_left (32*b^2*m^4) hcost]

lemma Data.sq_low_alpha (d : Data a b c q e s) (hB : c ∣ row b) (hS : b^2 ∣ sig (q^e))
    (hq : 7 ≤ q) (hal : (row a).factorization q ≤ 2) : Bound a b c q s := by
  have ha := d.a5
  have ht := sig_pos d.ps
  have hA : 0 < row a := by unfold row; omega
  have h1 : q^((sig s*row a).factorization q+1) ≤ 2*s*q^3 := by
    rw [Nat.factorization_mul ht.ne' hA.ne', Finsupp.add_apply, add_assoc, pow_add]
    exact Nat.mul_le_mul ((Nat.le_of_dvd ht (Nat.ordProj_dvd _ _)).trans d.size_sig.le)
      (Nat.pow_le_pow_right d.pq.pos (by omega))
  obtain ⟨m,hm⟩ := hB
  have hm0 := (row_odd d.ob).of_dvd_nat (show m ∣ row b from ⟨_,hm.trans (mul_comm _ _)⟩)
  apply d.sq_estimate hm hS
  have hc : 252^2*2^6 ≤ 4*a^2*q^10*s*m := le_trans (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)) (Nat.pow_le_pow_left hq 10))
      d.ps) hm0.pos)
  linarith only [Nat.mul_le_mul_left (252^2) (Nat.pow_le_pow_left h1 6),
    Nat.mul_le_mul_right (s^6*q^18) hc]

lemma short_pair {b H Y R G : ℕ} (hb : 7 ≤ b) (hy : 0 < Y)
    (hr : R ≤ 2*b*Y) (hd : b^2 ∣ Y*(b+1)+R)
    (hg : G ∣ H) (hg' : G ∣ Y) (hB : H ∣ row b) :
    b ≤ 4*Y ∧ b^2*G ≤ 7*(Y+R)^2 := by
  obtain ⟨K,hK⟩ := hd
  have hKp : 0 < K := by
    by_contra! hh
    rw [show K = 0 by omega,mul_zero] at hK
    nlinarith
  have hle : Y < b*K := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ b by omega)
    linarith
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle.le
  have hk' : b*k = Y+R := by linarith [congrArg (fun x => b*x) hk]
  have hKb : b*K ≤ 2*(Y+R) := by nlinarith
  have hP : G ≤ k^2+k*K+K^2 := by
    have hs := dvd_mul_of_dvd_right (hg.trans hB) (K^2)
    have hi : K^2 * row b = Y*(Y+2*k+K)+(k^2+k*K+K^2) := by
      unfold row
      linarith [congrArg (fun t => t^2) hk, congrArg (fun t => t*K) hk]
    rw [hi] at hs
    exact Nat.le_of_dvd (by positivity) ((Nat.dvd_add_right (dvd_mul_of_dvd_left hg' _)).mp hs)
  constructor
  · have : b*K ≤ 4*Y := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
      nlinarith
    exact (Nat.le_mul_of_pos_right _ hKp).trans this
  · linarith only [Nat.mul_le_mul_left (b^2) hP, congrArg (fun x => x^2) hk',
      Nat.mul_le_mul hk'.le hKb, Nat.pow_le_pow_left hKb 2]

lemma second_pair_int {b H Y R d : ℤ} (hb : 7 ≤ b) (hr : 0 < R)
    (hB : H ∣ b^2+b+1) (hY : H ∣ Y) (hd : Y = (b-1)*R+b^2*d) :
    H*b^4 ≤ 5*R^2*b^4+2*Y^2 := by
  have h0 : H ∣ (R+d)+b*(d-R) := by
    rw [show R+d+b*(d-R) = (b^2+b+1)*d-Y by rw [hd]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hB _) hY
  have h1 : H ∣ 3*R^2+d^2 := by
    rw [show 3*R^2+d^2 = (R+d+b*(d-R))*(R+d-(b+1)*(d-R))+
        (b^2+b+1)*(d-R)^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left hB _)
  have h2 := Int.le_of_dvd (show 0 < 3*R^2+d^2 by positivity) h1
  have h3 : (b-1)^2 ≤ b^4 := by nlinarith [sq_nonneg (b^2-1)]
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (b^2)),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg R),
    sq_nonneg (Y+(b-1)*R), congrArg (fun t => t^2)
      (show b^2*d = Y-(b-1)*R by linarith)]

lemma second_pair {b H Y R : ℕ} (hb : 7 ≤ b) (hr : 0 < R)
    (hB : H ∣ row b) (hY : H ∣ Y) (hd : b^2 ∣ Y*(b+1)+R) :
    H*b^4 ≤ 5*R^2*b^4+2*Y^2 := by
  obtain ⟨K,hK⟩ := hd
  have hi : (Y : ℤ)*(b+1)+R = (b:ℤ)^2*K := by exact_mod_cast hK
  have hd' : (Y : ℤ) = (b-1)*R+b^2*(K*(1-(b:ℤ))+Y) := by
    linarith only [congrArg (fun x => x*(1-(b:ℤ))) hi]
  unfold row at hB
  exact_mod_cast second_pair_int (H := H) (by exact_mod_cast hb) (by exact_mod_cast hr)
    (by exact_mod_cast hB) (by exact_mod_cast hY) hd'

lemma sq_residue {b x y : ℕ} (hd : b^2 ∣ x * (row b)^2 + y) :
    b^2 ∣ x*(2*b+1)+y := by
  rw [show x * (row b)^2 + y = b^2*(x*(b^2+2*b+3))+(x*(2*b+1)+y) by
    unfold row; ring] at hd
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd

lemma big_quotient {b J H L E : ℕ} (hb : 7 ≤ b) (hh : 2*b ≤ H)
    (hB : row b = H*E) (hpow : ∀ x, x ∣ J → x < H → x ∣ H)
    (hd : b^2 ∣ J*(2*b+1)+L*E^2) (hsmall : 2*b*(L*E^2) < b^2) :
    b^2 ≤ J := by
  by_contra! hn
  let x := 2*b-1
  have hx : x+1 = 2*b := by unfold x; omega
  have h1 : b^2 ∣ 4*b^2*J + x*(L*E^2) - J := by
    rw [show 4*b^2*J + x*(L*E^2) - J = x*(J*(2*b+1)+L*E^2) by
      have he : 4*b^2*J + x*(L*E^2) = x*(J*(2*b+1)+L*E^2)+J := by
        linarith only [congrArg (fun u => u*(J*(2*b+1))) hx]
      rw [he,Nat.add_sub_cancel]]
    exact dvd_mul_of_dvd_right hd _
  have hJ : J = x*(L*E^2) := by
    have hl : J ≤ 4*b^2*J+x*(L*E^2) := by
      have h : 1 ≤ 4*b^2 := by nlinarith
      linarith only [Nat.mul_le_mul_right J h,Nat.zero_le (x*(L*E^2))]
    obtain ⟨v,hv⟩ := h1
    have hz : J+b^2*v = x*(L*E^2)+b^2*(4*J) := by linarith [Nat.sub_add_cancel hl]
    have hl' := (Nat.mul_le_mul_right (L*E^2) (show x ≤ 2*b by omega)).trans_lt hsmall
    have hh' := congrArg (fun u => u % b^2) hz
    change (J+b^2*v) % b^2 = (x*(L*E^2)+b^2*(4*J)) % b^2 at hh'
    rwa [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hl'] at hh'
  have hxB : x ∣ row b := by
    rw [hB]
    exact dvd_mul_of_dvd_left (hpow x ⟨_,hJ⟩ (by omega)) _
  have h7 : x ∣ 7 := by
    have hd' : x ∣ 4 * row b := dvd_mul_of_dvd_right hxB _
    rw [show 4*row b = x*(2*b+3)+7 by
      unfold row
      linarith only [congrArg (fun u => u*(2*b+3)) hx]] at hd'
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd'
  have := Nat.le_of_dvd (by decide : 0 < 7) h7
  omega

lemma when_Y_dvd_H {b Y H L E : ℕ}
    (hb : 7 ≤ b) (hy : 0 < Y) (hl : 0 < L)
    (hB : row b = H*E) (hd : b^2 ∣ Y*H+L) (hd' : Y ∣ H)
    (hlow : b ≤ 4*Y) (hres : b^2*Y ≤ 7*(Y+L*E)^2) :
    H^5 ≤ 33000000*b^2*Y^2*L^5 := by
  obtain ⟨I,hI⟩ := hd'
  have hu : H*E ≤ 2*b^2 := hB.symm.trans_le (row_bound (by omega)).le
  have hd2 : b^2 ∣ 1*(row b)^2+L*(I*E^2) := by
    rw [show 1*(row b)^2+L*(I*E^2) = (Y*H+L)*(I*E^2) by rw [hB,hI];ring]
    exact dvd_mul_of_dvd_left hd _
  have h1 := Nat.le_of_dvd (show 0 < 1*(2*b+1)+L*(I*E^2) by omega) (sq_residue hd2)
  have hm : Y*H ≤ 4*L*b^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    have h2 : b^2 ≤ 2*L*(I*E^2) := by nlinarith
    have h3 : Y*H*I = H^2 := by rw [hI];ring
    have hu' : 3*(H*E) ≤ 4*b^2 := by rw [← hB]; unfold row; nlinarith
    linarith only [Nat.mul_le_mul_left (Y*H) h2, Nat.zero_le (L*b^4),
      congrArg (fun t => t*(2*L*E^2)) h3,Nat.mul_le_mul_left (2*L) (Nat.pow_le_pow_left hu' 2)]
  have h2 : Y*H^2 ≤ 252*L^2*b^2 := by
    have h3 : (Y+L*E)*H ≤ 6*L*b^2 := by linarith only [hm,Nat.mul_le_mul_left L hu]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    linarith only [Nat.mul_le_mul_right (H^2) hres,Nat.pow_le_pow_left h3 2]
  have h4 : H ≤ 2*b^2 := (Nat.le_of_dvd (show 0 < row b by unfold row; omega)
    (show H ∣ row b from ⟨E,hB⟩)).trans (row_bound (by omega)).le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Y^2 by positivity)
  have h5 : 2*252^2*b^4 ≤ 33000000*Y^4*L := by
    linarith only [Nat.pow_le_pow_left hlow 4, Nat.mul_le_mul_left (Y^4) hl, Nat.zero_le (Y^4)]
  linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) h4,Nat.mul_le_mul_left (b^2*L^4) h5]

lemma small_H {b H Y L E : ℕ} (hb : 7 ≤ b) (hl : 0 < L)
    (hu : H*E ≤ 2*b^2) (hlo : b ≤ 4*Y) (hres : b^2*H ≤ 7*(Y+L*E)^2)
    (hle : H ≤ 4*b*L) :
    H^5 ≤ 33000000*b^2*Y^2*L^5 := by
  rcases le_total (L*E) Y with h|h
  · have hz : b^2*H ≤ 28*Y^2 := by
      linarith only [hres,Nat.pow_le_pow_left (show Y+L*E ≤ 2*Y by omega) 2]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    have hc : 28*4^4 ≤ 33000000*L := by omega
    linarith only [Nat.mul_le_mul hz (Nat.pow_le_pow_left hle 4),
      Nat.mul_le_mul_left (b^4*Y^2*L^4) hc]
  · have hz : H^3 ≤ 112*L^2*b^2 := by
      have h1 : (Y+L*E)*H ≤ 4*L*b^2 := by
        linarith only [Nat.mul_le_mul_right H h,Nat.mul_le_mul_left L hu]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
      linarith only [Nat.mul_le_mul_right (H^2) hres,Nat.pow_le_pow_left h1 2]
    have hc : 112*4^2*b^2 ≤ 33000000*Y^2*L := by
      linarith only [Nat.pow_le_pow_left hlo 2,Nat.mul_le_mul_left (Y^2) hl,Nat.zero_le (Y^2)]
    linarith only [Nat.mul_le_mul hz (Nat.pow_le_pow_left hle 2),Nat.mul_le_mul_left (b^2*L^4) hc]

lemma large_H {b H J L E : ℕ} (hb : 7 ≤ b) (hl : 0 < L) (hj : 0 < J)
    (hB : row b = H*E) (hpow : ∀ x, x ∣ J → x < H → x ∣ H)
    (hd : b^2 ∣ H*J*H+L) (hd' : b^2 ∣ H*J*(b+1)+L*E) (hle : 4*b*L < H) :
    H^5 ≤ 33000000*b^2*(H*J)^2*L^5 := by
  have hh : 0 < H := by omega
  have hE : 0 < E := Nat.pos_of_ne_zero (fun he => by
    unfold row at hB; rw [he,mul_zero] at hB; omega)
  have hu : H*E ≤ 2*b^2 := hB.symm.trans_le (row_bound (by omega)).le
  have hsq : b^2 ∣ J*(2*b+1)+L*E^2 := by
    apply sq_residue
    rw [show J*(row b)^2+L*E^2 = (H*J*H+L)*E^2 by rw [hB]; ring]
    exact dvd_mul_of_dvd_left hd _
  suffices H^3 ≤ 33000000*b^2*J^2*L^5 by
    linarith only [Nat.mul_le_mul_left (H^2) this]
  by_cases hbig : 16*b^3*L < H^2
  · have he : 2*b*(L*E^2) < b^2 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ H^2 by omega)
      linarith only [Nat.mul_le_mul_left (2*b*L) (Nat.pow_le_pow_left hu 2),
        Nat.mul_lt_mul_of_pos_right hbig (show 0 < b^2 by positivity), Nat.zero_le (b^5*L)]
    have hj' := big_quotient hb (show 2*b ≤ H by have := Nat.le_mul_of_pos_right (4*b) hl; omega)
      hB hpow hsq he
    have ht : H ≤ 2*b^2 := (Nat.le_mul_of_pos_right H hE).trans hu
    have hc : 8*b^4 ≤ 33000000*J^2*L^5 := by
      linarith only [Nat.pow_le_pow_left hj' 2, Nat.mul_le_mul_left (J^2)
        (show 1 ≤ L^5 from one_le_pow₀ hl),Nat.zero_le (J^2)]
    linarith only [Nat.pow_le_pow_left ht 3,Nat.mul_le_mul_left (b^2) hc]
  have h1 : b ≤ 6*J := by
    have h2 : 2*L*E ≤ b := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
      linarith only [Nat.mul_le_mul_right E hle.le,hu]
    have h3 : 2*(L*E^2) ≤ b^2 := by
      have he : E ≤ b := (Nat.le_mul_of_pos_left _ (show 0 < 2*L by omega)).trans h2
      linarith only [Nat.mul_le_mul h2 he]
    have h4 := Nat.le_of_dvd (show 0 < J*(2*b+1)+L*E^2 by positivity) hsq
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    linarith only [h3,h4,Nat.le_mul_of_pos_left J (show 0 < b by omega)]
  have hr := second_pair hb (Nat.mul_pos hl hE) (show H ∣ row b from ⟨E,hB⟩)
    (dvd_mul_right H J) hd'
  have hm : H^3*b^4 ≤ 20*L^2*b^8+2*J^2*H^4 := by
    linarith only [Nat.mul_le_mul_left (H^2) hr,
      Nat.mul_le_mul_left (5*L^2*b^4) (Nat.pow_le_pow_left hu 2)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b^4 by positivity)
  have hc : 1232*L^2 ≤ 33000000*L^5 := by
    linarith only [Nat.pow_le_pow_right hl (show 2 ≤ 5 by decide),Nat.zero_le (L^5)]
  linarith only [hm,Nat.mul_le_mul_left (20*L^2*b^6) (Nat.pow_le_pow_left h1 2),
    Nat.mul_le_mul_left (2*J^2) (Nat.pow_le_pow_left (le_of_not_gt hbig) 2),
    Nat.mul_le_mul_left (b^6*J^2) hc]

/-- A pure power in the row of b and a second pure power from the other
rows can be compared when both copies of b come from S and C. -/
lemma power_estimate {b q L H Y : ℕ} (hb : 7 ≤ b) (hq : q.Prime)
    (hl : 0 < L) (hx : b*L ≤ Y*H) (hB : H ∣ row b)
    (hd : b^2 ∣ Y*H+L) (hH : ∃ i, H = q^i) (hY : ∃ i, Y = q^i) :
    H^5 ≤ 33000000*b^2*Y^2*L^5 := by
  obtain ⟨i,hi⟩ := hH
  obtain ⟨j,hj⟩ := hY
  have hy : 0 < Y := hj.symm ▸ pow_pos hq.pos j
  obtain ⟨E,hE⟩ := hB
  have hu : H*E ≤ 2*b^2 := hE.symm.trans_le (row_bound (by omega)).le
  have hr : L*E ≤ 2*b*Y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    linarith only [Nat.mul_le_mul_right E hx,Nat.mul_le_mul_left Y hu]
  have hd' : b^2 ∣ Y*(b+1)+L*E := by
    have h1 := dvd_mul_of_dvd_left hd E
    rw [show (Y*H+L)*E = b^2*Y+(Y*(b+1)+L*E) by
      unfold row at hE; linarith only [congrArg (fun x => x*Y) hE]] at h1
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
  rcases le_total j i with hj'|hj'
  · have ha : Y ∣ H := by rw [hi,hj]; exact pow_dvd_pow _ hj'
    obtain ⟨hlo,hres⟩ := short_pair hb hy hr hd' ha (dvd_refl _) (show H ∣ row b from ⟨E,hE⟩)
    exact when_Y_dvd_H hb hy hl hE hd ha hlo hres
  have ha : H ∣ Y := by rw [hi,hj]; exact pow_dvd_pow _ hj'
  obtain ⟨hlo,hres⟩ := short_pair hb hy hr hd' (dvd_refl _) ha (show H ∣ row b from ⟨E,hE⟩)
  by_cases hm : H ≤ 4*b*L
  · exact small_H hb hl hu hlo hres hm
  have hpow : ∀ x, x ∣ q^(j-i) → x < H → x ∣ H := by
    intro x hx' hx''
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hq).mp hx'
    rw [hk,hi] at hx'' ⊢
    apply pow_dvd_pow
    by_contra! h
    exact hx''.not_ge (Nat.pow_le_pow_right hq.pos h.le)
  have he : Y = H*q^(j-i) := by rw [hi,hj,← pow_add,Nat.add_sub_of_le hj']
  rw [he] at hd hd' ⊢
  exact large_H hb hl (pow_pos hq.pos _) hE hpow hd hd' (lt_of_not_ge hm)

lemma Data.return_divisor (d : Data a b c q e s) (hc : c ∣ sig (q^e)) :
    ∃ L : ℕ, 0 < L ∧ c*L ≤ q^(loadQ a b q s+1) ∧
      ∀ p : ℕ, Nat.Coprime p (q*c) → p ∣ sig (q^e)*((c+1)/2) →
        p ∣ q^(loadQ a b q s+1)+L := by
  let f := loadQ a b q s
  let X := q^(f+1)
  obtain ⟨D,hD⟩ := d.high_cancel
  change 2*D*q^e = (c+1)*q^f at hD
  obtain ⟨v,hv⟩ := hc
  let Z := v*(q-1)
  have hz : 2 ≤ Z := by
    have hp := sig_pos (pow_pos d.pq.pos e)
    have hvp : 1 ≤ v := Nat.pos_of_ne_zero (fun h => by rw [hv,h,mul_zero] at hp; omega)
    have hq := d.q3
    exact le_trans (by decide) (Nat.mul_le_mul hvp (show 2 ≤ q-1 by omega))
  have he : X*(c+1) = 2*D*(c*Z+1) := by
    have h1 : c*Z+1 = q^(e+1) := by unfold Z; rw [← mul_assoc,← hv,d.geom]
    unfold X
    rw [h1,pow_succ,pow_succ]
    linarith only [congrArg (fun t => t*q) hD]
  have hsmall : 2*D < X := by
    have hx : 0 < X := pow_pos d.pq.pos _
    have hh : c+1 < c*Z+1 := by have := d.pc.pos; nlinarith
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ c*Z+1 by omega)
    rw [← he]
    exact Nat.mul_lt_mul_of_pos_left hh hx
  have hd : c ∣ X-2*D := by
    have h0 : c ∣ X*c+X-2*D := ⟨2*D*Z, by
      have : X*c+X = 2*D+c*(2*D*Z) := by linarith only [he]
      omega⟩
    rw [Nat.add_sub_assoc hsmall.le] at h0
    exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp h0
  obtain ⟨L,hL⟩ := hd
  have hL' : X = 2*D+c*L := by omega
  have hL0 : 0 < L := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hL; omega)
  have hsum : X+L = 2*D*Z := by
    apply Nat.eq_of_mul_eq_mul_left d.pc.pos
    linarith only [he,hL']
  refine ⟨L,hL0,show c*L ≤ X by omega,?_⟩
  intro p hcop hp
  change p ∣ X+L
  apply ((hcop.of_dvd_right (dvd_mul_right q c)).pow_right e |>.mul_right
      (hcop.of_dvd_right (dvd_mul_left c q))).dvd_of_dvd_mul_right
  have hC : 2*((c+1)/2) = c+1 := by obtain ⟨i,hi⟩ := d.oc; omega
  rw [show (X+L)*(q^e*c) = sig (q^e)*((c+1)/2)*(2*(q-1)*q^f) by
    rw [hsum,hv]
    unfold Z
    linarith only [congrArg (fun t => t*(c*v*(q-1))) hD,
      congrArg (fun t => t*(c*v*(q-1)*q^f)) hC]]
  exact dvd_mul_of_dvd_left hp _

lemma Data.return_cost (d : Data a b c q e s) {p H Y : ℕ} (hc : c ∣ sig (q^e))
    (hp : 7 ≤ p) (hp' : p ≤ c) (hcop : Nat.Coprime (p^2) (q*c))
    (hdiv : p^2 ∣ sig (q^e)*((c+1)/2)) (hB : H ∣ row p)
    (hH : ∃ i, H = q^i) (hY : ∃ i, Y = q^i) (hm : q^(loadQ a b q s+1) = Y*H) :
    c^5 ≤ 33000000*p^2*Y^7 := by
  obtain ⟨L,hl,hx,hd⟩ := d.return_divisor hc
  rw [hm] at hx hd
  have h1 := power_estimate hp d.pq hl ((Nat.mul_le_mul_right L hp').trans hx)
    hB (hd _ hcop hdiv) hH hY
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L^5 by positivity)
  linarith only [Nat.pow_le_pow_left hx 5,Nat.mul_le_mul_left (Y^5) h1]

lemma Data.c_low_alpha (d : Data a b c q e s) (hc : c ∣ sig (q^e))
    (hb : ¬b ∣ sig s * row a) (hq : 7 ≤ q) (hal : (row a).factorization q ≤ 2) :
    Bound a b c q s := by
  let Y := q^((sig s*row a).factorization q+1)
  let H := q^(row b).factorization q
  have ht := sig_pos d.ps
  have hA : 0 < row a := by unfold row; omega
  have hB : 0 < row b := by unfold row; omega
  have hb2 : b^2 ∣ sig (q^e)*((c+1)/2) := by
    apply ((d.pb.coprime_iff_not_dvd.mpr hb).pow_left 2).dvd_of_dvd_mul_right
    rw [show sig (q^e)*((c+1)/2)*(sig s*row a) =
        sig (q^e)*sig s*row a*((c+1)/2) by ring]
    exact d.bsq
  have hcop : Nat.Coprime (b^2) (q*c) :=
    (((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne').mul_right
      ((Nat.coprime_primes d.pb d.pc).mpr d.bc.ne)).pow_left 2
  have hm : q^(loadQ a b q s+1) = Y*H := by
    unfold loadQ Y H
    rw [Nat.factorization_mul (Nat.mul_pos ht hA).ne' hB.ne', Finsupp.add_apply,
      ← pow_add,Nat.add_right_comm]
  have hcost := d.return_cost hc d.b7 d.bc.le hcop hb2 (Nat.ordProj_dvd (row b) q)
    ⟨_,rfl⟩ ⟨_,rfl⟩ hm
  change c^5 ≤ 33000000*b^2*Y^7 at hcost
  have h1 : Y ≤ 2*s*q^3 := by
    unfold Y
    rw [Nat.factorization_mul ht.ne' hA.ne', Finsupp.add_apply, add_assoc, pow_add]
    exact Nat.mul_le_mul ((Nat.le_of_dvd ht (Nat.ordProj_dvd _ _)).trans d.size_sig.le)
      (Nat.pow_le_pow_right d.pq.pos (by omega))
  have h2 : 33000000 < a^2*q^7 := lt_of_lt_of_le (by decide)
    (Nat.mul_le_mul (Nat.pow_le_pow_left (hq.trans d.qa.le) 2) (Nat.pow_le_pow_left hq 7))
  have hq0 := d.pq.pos
  have hb0 := d.pb.pos
  have hs := d.ps
  unfold Bound
  linarith only [hcost,Nat.mul_le_mul_left (33000000*b^2) (Nat.pow_le_pow_left h1 7),
    Nat.mul_lt_mul_of_pos_left h2 (show 0 < 128*b^2*s^7*q^21 by positivity)]

lemma Data.c_tail_alpha (d : Data a b c q e s) (hc : c ∣ sig (q^e))
    (hT : b ∣ sig s) (hq : 7 ≤ q) (hal : (row a).factorization q ≤ 3) :
    Bound a b c q s := by
  obtain ⟨p,hp,hd⟩ := small_source d.pb d.ps hT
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
  have hb := d.b7
  have hb' : b ≤ 2*p^k := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    have hu := (sig_pp_bounds pp h3 hk).2
    linarith [Nat.mul_le_mul_left p (Nat.le_of_dvd (sig_pos (pow_pos pp.pos k)) hd),
      Nat.mul_le_mul_right (p^k) (show p+2 ≤ 2*p by omega)]
  have hbp : b*p ≤ 80*q*s := by
    change p ≤ 40*q*r at hbound
    linarith only [Nat.mul_le_mul hb' hbound,congrArg (fun t => 80*q*t) hs]
  have hb4 : b ≤ 2*p^4 := hb'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hk4))
  have hb3 : b^3 ≤ 12800*q^2*s^2*a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    have h1 : b ≤ 2*p^2*a^2 := by
      linarith only [hb4, Nat.mul_le_mul_left (2*p^2) (Nat.pow_le_pow_left hpa.le 2)]
    linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left hbp 2) h1]
  have hw : b*q^(sig s).factorization q ≤ 2*s :=
    (Nat.le_of_dvd (sig_pos d.ps) (((Nat.coprime_primes d.pb d.pq).mpr
      (d.qa.trans d.ab).ne').pow_right _ |>.mul_dvd_of_dvd_of_dvd hT
        (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hu : c ≤ 4*s*q^4*b := by
    apply Nat.le_of_mul_le_mul_left _ d.pb.pos
    have h1 := d.c_load hc
    rw [d.load_mul] at h1
    have h2 := (Nat.le_of_dvd (show 0 < row b by unfold row; omega)
      (Nat.ordProj_dvd (row b) q)).trans (row_bound (by omega)).le
    linarith only [Nat.mul_le_mul_left b h1,
      Nat.mul_le_mul_left q (Nat.mul_le_mul (Nat.mul_le_mul hw
      (Nat.pow_le_pow_right d.pq.pos hal)) h2)]
  have hcst : 4^5*12800 < 128*q^6 :=
    lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 6))
  have hq0 := d.pq.pos
  have ha0 := d.pa.pos
  have hs0 := d.ps
  unfold Bound
  linarith only [Nat.pow_le_pow_left hu 5,Nat.mul_le_mul_left (4^5*s^5*q^20*b^2) hb3,
    Nat.mul_lt_mul_of_pos_left hcst (show 0 < a^2*b^2*s^7*q^22 by positivity)]

lemma Data.large_q (d : Data a b c q e s) (bad : ¬Bound a b c q s) : 7 ≤ q := by
  have h := d.q3
  have h' : ¬(q = 3 ∨ q = 5) := fun hq => bad (d.small_q hq)
  obtain ⟨i,hi⟩ := d.oq
  omega

lemma Data.three_in_s (d : Data a b c q e s) (hq : 7 ≤ q) (hb : b ∣ row a) :
    3 ∣ s := by
  have hb7 := d.b7
  have h3 : 3 ∣ b-1 := by
    have hr : sig (a^2) = row a := by
      rw [sig_pp d.pa]
      simp [Finset.sum_range_succ, row]
      ring
    rw [← hr] at hb
    exact (prime_index d.pa d.pb (by decide) hb).resolve_left (by omega)
  have h3B : 3 ∣ row b := by
    obtain ⟨k,hk⟩ := h3
    exact ⟨3*k^2+3*k+1, by unfold row; rw [show b = 3*k+1 by omega]; ring⟩
  have h3n : 3 ∣ q^e*s*a^2*b^2*c := by
    rw [← d.bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3B _) _
  have hP : Nat.Prime 3 := by decide
  have hn : ∀ p, Nat.Prime p → 3 < p → ¬ 3 ∣ p :=
    fun _ hp ht hd => ht.ne ((Nat.prime_dvd_prime_iff_eq hP hp).mp hd)
  have ha := d.a5
  have hc := d.bc
  have h1 := (hP.dvd_mul.mp h3n).resolve_right (hn c d.pc (by omega))
  have h2 := (hP.dvd_mul.mp h1).resolve_right (fun h =>
    hn b d.pb (by omega) (hP.dvd_of_dvd_pow h))
  have h3' := (hP.dvd_mul.mp h2).resolve_right (fun h =>
    hn a d.pa (by omega) (hP.dvd_of_dvd_pow h))
  exact (hP.dvd_mul.mp h3').resolve_left (fun h => hn q d.pq (by omega) (hP.dvd_of_dvd_pow h))

def Obstruction (a b c q e s : ℕ) : Prop :=
  Remaining a b c q e s ∧ 7 ≤ q ∧ 10 ≤ e ∧
  (3 ∣ q-1 ∨ 5 ∣ q-1) ∧
  ((b ∣ row a ∧ 3 ∣ s) ∨ (q^3 ∣ row a ∧ 3 ∣ q-1)) ∧
  (c ∣ sig (q^e) → b ∣ sig s → q^4 ∣ row a) ∧
  (c ∣ row b → b^2 ∣ sig (q^e) → q^3 ∣ row a)

theorem Data.obstruction (d : Data a b c q e s) (bad : ¬Bound a b c q s) :
    Obstruction a b c q e s := by
  have hq := d.large_q bad
  have hA : 0 < row a := by unfold row; omega
  have hr := d.necessary bad
  have hs : c ∣ row b → b^2 ∣ sig (q^e) → q^3 ∣ row a := by
    intro hc hb
    apply (d.pq.pow_dvd_iff_le_factorization hA.ne').mpr
    by_contra! h
    exact bad (d.sq_low_alpha hc hb hq (by omega))
  have ht : c ∣ sig (q^e) → b ∣ sig s → q^4 ∣ row a := by
    intro hc hb
    apply (d.pq.pow_dvd_iff_le_factorization hA.ne').mpr
    by_contra! h
    exact bad (d.c_tail_alpha hc hb hq (by omega))
  refine ⟨hr,hq,?_,?_,?_,ht,hs⟩
  · rcases hr with h|h
    · exact h.2.1
    · exact h.2.2.2.1
  · rcases d.congruences bad with ⟨_,h⟩|⟨_,_,h⟩ <;> unfold allowed at h <;> omega
  · by_cases hb : b ∣ row a
    · exact Or.inl ⟨hb,d.three_in_s hq hb⟩
    have hd : q^3 ∣ row a := by
      rcases hr with ⟨hc,_⟩|⟨hc,_,_,_,_,_,h,_⟩
      · by_cases hb' : b ∣ sig s
        · exact dvd_trans (pow_dvd_pow q (show 3 ≤ 4 by decide)) (ht hc hb')
        apply (d.pq.pow_dvd_iff_le_factorization hA.ne').mpr
        by_contra! h
        exact bad (d.c_low_alpha hc (fun hd => (d.pb.dvd_mul.mp hd).elim hb' hb) hq (by omega))
      · exact hs hc (by by_contra hn; exact hb (h hn).1)
    refine Or.inr ⟨hd,?_⟩
    have hd' := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) hd
    have hr' : sig (a^2) = row a := by
      rw [sig_pp d.pa]
      simp [Finset.sum_range_succ,row]
      ring
    rw [← hr'] at hd'
    exact (prime_index d.pa d.pq (by decide) hd').resolve_left (by omega)

end RedBOneOutsideHighValuationAux
