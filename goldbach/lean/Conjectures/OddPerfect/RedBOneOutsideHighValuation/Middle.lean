import Conjectures.OddPerfect.RedBOneOutsideHighValuation.Pair

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

theorem Data.b_outside (d : Data a b c q e s) (hc : c ∣ sig (q^e))
    (hb : b^2 ∣ sig (q^e)*sig s) : Bound a b c q s := by
  by_cases h : b ∣ sig (q^e)
  · by_cases hh : b ∣ sig s
    · exact d.split_b hc h hh
    exact d.both_b hc (((d.pb.coprime_iff_not_dvd.mpr hh).pow_left 2).dvd_of_dvd_mul_right hb)
  exact d.b2_from_tail hc (((d.pb.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hb)

theorem Data.b_return (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) : b ∣ row a ∨ b ∣ (c+1)/2 := by
  by_cases h : b ∣ row a
  · exact .inl h
  have hn : ¬ b ∣ row b := not_dvd_sq_add_self_add_one d.pb
  apply Or.inr
  by_contra hC
  have hco := (((d.pb.coprime_iff_not_dvd.mpr h).mul_right (d.pb.coprime_iff_not_dvd.mpr hn)
    ).mul_right (d.pb.coprime_iff_not_dvd.mpr hC)).pow_left 2
  apply bad
  apply d.b_outside hc
  apply hco.dvd_of_dvd_mul_right
  rw [← mul_assoc,← mul_assoc,d.bal]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma Data.share_size (d : Data a b c q e s)
    {D r v : ℕ} (hd : D = (q-1)*v) (hS : sig (q^e) = c*r*b*v)
    (hr : r = a ∨ r = a^2) (hq : 7 ≤ q)
    (hγ : (c+1).factorization q ≤ e) :
    let H := q^(c+1).factorization q
    let E := (c+1)/H
    let U := row a / q^(row a).factorization q
    let M := row b / q^(row b).factorization q
    H^5 ≤ q^21*E^2*(D*a^2*b^2*D^6*U^7*M^7) := by
  let γ := (c+1).factorization q
  let α := (row a).factorization q
  let β := (row b).factorization q
  let H := q^γ
  let E := (c+1)/H
  let U := row a / q^α
  let M := row b / q^β
  let V := D*r*b
  have hA : row a = q^α*U := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hB : row b = q^β*M := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hu : 0 < U := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hA; unfold row at hA;omega)
  have hm : 0 < M := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hB; unfold row at hB;omega)
  have hd6 : 6 ≤ D := by
    have h0 : 0 < v := Nat.pos_of_ne_zero (by
      intro h;rw [h,mul_zero] at hS;exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
    rw [hd]
    exact le_trans (by omega : 6 ≤ q-1) (Nat.le_mul_of_pos_right _ h0)
  obtain ⟨hr0,hra,hra'⟩ := factor_row d.pa.pos hr
  have ht0 := d.pb.pos
  have hv : 2 ≤ V := le_trans (by omega : 2 ≤ D)
    ((Nat.le_mul_of_pos_right _ hr0).trans (Nat.le_mul_of_pos_right _ ht0))
  have hp : 0 < H := pow_pos d.pq.pos _
  have hz : q^(e+1) = 1+c*V := by rw [← d.geom,hS]; unfold V;rw [hd];ring
  obtain ⟨he,hh,hg⟩ := d.geo_inputs hv hz hγ
  have hmin : H ≤ 3*D^2 ∨ a^2 ≤ 3*D^2*U ∨ q^β ≤ 3*D^2 := by
    rcases min_three d.pq hq hd6 ((Nat.ordProj_dvd (row a) q).trans hra')
      (Nat.ordProj_dvd (row b) q) (γ := γ) hh with h|h|h
    · exact .inl h
    · right;left
      change q^α ≤ 3*D^2 at h
      unfold row at hA
      linarith only [hA,Nat.mul_le_mul_right U h,Nat.zero_le a]
    exact .inr (.inr h)
  have hV : V ≤ D*a^2*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hra)
  obtain ⟨h5,h2,_⟩ := geo_bounds hp hv he hg
  exact one_b_cost d.ab hq hd6 hu hm hV hB hmin h5 h2

/-- If all four copies of a,b come from the outside factor,
the original cap holds, irrespective of the source of c. -/
theorem Data.outside_supply (d : Data a b c q e s)
    (hs : a^2*b^2 ∣ sig (q^e)*sig s) : Bound a b c q s := by
  by_contra bad
  rcases d.necessary bad with ⟨hc,_⟩|⟨hc,_⟩
  · obtain ⟨r,t,v,u,hr,ht,hS,hT⟩ := d.split_send bad hc hs
    rcases ht with ht|ht
    case inr =>
      have hb2 : b^2 ∣ sig (q^e) := by rw [hS,ht];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact bad (d.both_b hc hb2)
    subst t
    obtain ⟨hγ,hbudget⟩ := d.share_budget hS hT
    have hq := d.large_q bad
    have hsize := d.share_size (D := (q-1)*v) rfl hS hr hq hγ
    have hv : 0 < v := Nat.pos_of_ne_zero (by
      intro h;rw [h,mul_zero] at hS; exact (sig_pos (pow_pos d.pq.pos e)).ne' hS)
    exact bad (last_geo (Nat.mul_pos (by omega : 0 < q-1) hv)
      (Nat.mul_div_cancel' (Nat.ordProj_dvd (c+1) q)).symm rfl hbudget hsize)
  obtain ⟨hat,hbt,_⟩ := d.row_precise bad hc
  have has := ((d.pa.coprime_iff_not_dvd.mpr hat).pow_left 2).dvd_of_dvd_mul_right
    ((dvd_mul_right (a^2) (b^2)).trans hs)
  have hbs := ((d.pb.coprime_iff_not_dvd.mpr hbt).pow_left 2).dvd_of_dvd_mul_right
    ((dvd_mul_left (b^2) (a^2)).trans hs)
  exact bad (d.double_source hc hbs has)

theorem Data.forced_link (d : Data a b c q e s) (bad : ¬Bound a b c q s) :
    3 ∣ q^e*s*a^2*b^2*c ∨ a ∣ (c+1)/2 ∨ b ∣ (c+1)/2 := by
  by_cases hA : b ∣ row a
  · left
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (d.three_in_s (d.large_q bad) hA) _) _) _) _
  by_cases hB : a ∣ row b
  · exact .inl (d.three_of_a_row hB)
  right
  by_cases ha : a ∣ (c+1)/2
  · exact .inl ha
  right
  by_contra hb
  have ha2 := ((d.pa.coprime_iff_not_dvd.mpr ha).pow_left 2).dvd_of_dvd_mul_right
    (d.a_input hB)
  have hb2 := ((d.pb.coprime_iff_not_dvd.mpr hA).pow_left 2).dvd_of_dvd_mul_right
    (((d.pb.coprime_iff_not_dvd.mpr hb).pow_left 2).dvd_of_dvd_mul_right d.bsq)
  exact bad (d.outside_supply ((((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).pow 2 2
    ).mul_dvd_of_dvd_of_dvd ha2 hb2))

lemma Data.tail_sigma (d : Data a b c q e s) {n : ℕ} (hn : q^e*s*a^2*b^2*c = n) :
    sig (n/(a^2*b^2*c)) = sig (q^e)*sig s := by
  have hp : 0 < a^2*b^2*c := Nat.mul_pos
    (Nat.mul_pos (pow_pos d.pa.pos _) (pow_pos d.pb.pos _)) d.pc.pos
  rw [← hn,show q^e*s*a^2*b^2*c=q^e*s*(a^2*b^2*c) by ring,Nat.mul_div_cancel _ hp]
  exact sig_split (d.cop.symm.pow_left e)

/-- The cap follows when the divisor sum of t contains both full squares,
or neither a nor b divides (c+1)/2 and 3 does not divide n. -/
theorem outside_case :
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      let t := n / (a^2*b^2*c)
      let u := ∏ q ∈ t.primeFactors, q^(min 4 (t.factorization q))
      (t.primeFactors.filter (fun q => 6 ≤ t.factorization q)).card = 1 →
      (a^2*b^2 ∣ t.divisors.sum id ∨ (¬ 3 ∣ n ∧ ¬a ∣ (c+1)/2 ∧ ¬b ∣ (c+1)/2)) →
      c^5 < 2^7*a^2*b^2*u^7 := by
  intro n a b c ho hp ha hb hc hab hbc hmax hfa hfb hfc t u hcard hn
  obtain ⟨q,e,s,d,hu,_,_,hN⟩ := extract_data ho hp ha hb hc hab hbc hmax hfa hfb hfc hcard
  change c^5 < 2^7*a^2*b^2*(capped (n / (a^2*b^2*c)))^7
  rw [hu]
  by_contra bad
  rcases hn with hout|⟨h3,ha',hb'⟩
  · apply bad
    apply d.outside_supply
    rw [← d.tail_sigma hN]
    exact hout
  have h := d.forced_link bad
  rw [hN] at h
  exact hb' ((h.resolve_left h3).resolve_left ha')

/-- The original inequality when the unique large exponent is at a
prime not congruent to one modulo three. -/
theorem non_cubic_case :
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      let t := n / (a^2*b^2*c)
      let u := ∏ q ∈ t.primeFactors, q^(min 4 (t.factorization q))
      (t.primeFactors.filter (fun q => 6 ≤ t.factorization q)).card = 1 →
      (∀ q ∈ t.primeFactors, 6 ≤ t.factorization q → ¬ 3 ∣ q-1) →
      c^5 < 2^7*a^2*b^2*u^7 := by
  intro n a b c ho hp ha hb hc hab hbc hmax hfa hfb hfc t u hcard hn
  obtain ⟨q,e,s,d,hu,hq,he,_⟩ := extract_data ho hp ha hb hc hab hbc hmax hfa hfb hfc hcard
  change c^5 < 2^7*a^2*b^2*(capped (n / (a^2*b^2*c)))^7
  rw [hu]
  by_contra bad
  exact hn q hq (he ▸ d.he) (d.q_mod_three bad)

/-- The cap holds if c and both copies of b come from the outside part t. -/
theorem both_b_case :
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      let t := n / (a^2*b^2*c)
      let u := ∏ q ∈ t.primeFactors, q^(min 4 (t.factorization q))
      (t.primeFactors.filter (fun q => 6 ≤ t.factorization q)).card = 1 →
      c ∣ t.divisors.sum id → b^2 ∣ t.divisors.sum id →
      c^5 < 2^7*a^2*b^2*u^7 := by
  intro n a b c ho hp ha hb hc hab hbc hmax hfa hfb hfc t u hcard hct hbt
  obtain ⟨q,e,s,d,hu,_,_,hn⟩ := extract_data ho hp ha hb hc hab hbc hmax hfa hfb hfc hcard
  change c^5 < 2^7*a^2*b^2*(capped (n / (a^2*b^2*c)))^7
  change c ∣ sig (n/(a^2*b^2*c)) at hct
  change b^2 ∣ sig (n/(a^2*b^2*c)) at hbt
  rw [hu]
  rw [d.tail_sigma hn] at hct hbt
  rcases d.pc.dvd_mul.mp hct with h|h
  · exact d.b_outside h hbt
  exact d.from_s h

private lemma gap_cube_cost {a b d l w : ℕ} (ha : 64 < a) (hb : 64*a^3 < b)
    (hl : a*l = 2*w+d) (hdb : a*b*d ≤ w*(8*a^4+b)) :
    let F := 4*w*d+d^2+(2*w+d)*l+l^2
    a*F ≤ 64*w^2 ∨ b*F ≤ 64*a^3*w^2 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hdw : d ≤ w := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a*b by positivity)
    linarith only [hdb,Nat.mul_le_mul_left (a*w) hb.le,
      Nat.mul_le_mul_left (w*b) ha.le,Nat.zero_le (a*b*w)]
  have hl3 : a*l ≤ 3*w := by omega
  have hlw : l ≤ w := by
    apply Nat.le_of_mul_le_mul_left _ ha0
    linarith only [hl3,Nat.mul_le_mul_right w ha.le,Nat.zero_le w]
  have hcost : a*(4*w*d+d^2+(2*w+d)*l+l^2) ≤ 5*w*(a*d)+12*w^2 := by
    linarith only [Nat.mul_le_mul_left (a*d) hdw, Nat.mul_le_mul_left (a*l) hdw,
      Nat.mul_le_mul_left (a*l) hlw, Nat.mul_le_mul_left w hl3]
  rcases le_total (a^4) b with h|h
  · left
    apply Nat.le_of_mul_le_mul_left _ hb0
    linarith only [Nat.mul_le_mul_left b hcost,Nat.mul_le_mul_left w hdb,
      Nat.mul_le_mul_left (w^2) h,Nat.zero_le (w^2*b)]
  · right
    apply Nat.le_of_mul_le_mul_left _ ha0
    linarith only [Nat.mul_le_mul_left b hcost,Nat.mul_le_mul_left w hdb,
      Nat.mul_le_mul_left (w^2) h,Nat.zero_le (w^2*a^4)]

lemma gap_cube_div {a b j W R x q i g : ℕ} (ha : 10 ≤ a) (hq : 0 < q)
    (hw : W = q^g) (hx : x = q^i) (hi : i ≤ g) (hR : a^2*j = W*(a+1)+R)
    (hr : R*b ≤ 2*W*row a) (hd : x ∣ row a) :
    a ≤ 64 ∨ b ≤ 64*a^3 ∨ a*x^3 ≤ 64*W^2 ∨ b*x^3 ≤ 64*a^3*W^2 := by
  rcases le_or_gt a 64 with h|ha64
  · exact .inl h
  right
  rcases le_or_gt b (64*a^3) with h|hb64
  · exact .inl h
  right
  let w := q^(g-i)
  have hw0 : 0 < w := pow_pos hq _
  have ha0 : 0 < a := by omega
  have hW : W = x*w := by rw [hw,hx]; unfold w; rw [← pow_add,Nat.add_sub_of_le hi]
  obtain ⟨U,hU⟩ := hd
  have hWU : W*U = w*row a := by rw [hW,hU]; ring
  have hj : a^2*(j*U) = a^2*(w*(a+2)) + (R*U+w*(2*a+1)) := by
    unfold row at hWU
    linarith only [congrArg (fun t => t*U) hR,congrArg (fun t => t*(a+1)) hWU]
  have hle : w*(a+2) ≤ j*U := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hle
  have h1 : a*(a*l) = a*(2*w)+(R*U+w) := by
    rw [hl] at hj
    linarith only [hj]
  have hle2 : 2*w ≤ a*l := Nat.le_of_mul_le_mul_left (by omega) ha0
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle2
  have h2 : a*d = R*U+w := by rw [hd] at h1; linarith only [h1]
  have hd0 : 0 < d := by
    by_contra! hn
    rw [show d = 0 by omega,mul_zero] at h2
    omega
  have hdb : a*b*d ≤ w*(8*a^4+b) := by
    linarith only [Nat.mul_le_mul_right U hr,congrArg (fun t => 2*t*row a) hWU,
      Nat.mul_le_mul_left (2*w) (Nat.pow_le_pow_left (row_bound (a := a) (by omega)).le 2),
      congrArg (fun t => t*b) h2]
  let F := 4*w*d+d^2+(2*w+d)*l+l^2
  have heq : row a*l^2 = 4*w^2+F := by
    rw [show row a*l^2 = (a*l)^2+(a*l)*l+l^2 by unfold row;ring,hd]
    unfold F
    ring
  have hf0 : 0 < F := by unfold F; positivity
  have hcost : a*F ≤ 64*w^2 ∨ b*F ≤ 64*a^3*w^2 := gap_cube_cost ha64 hb64 hd hdb
  have hsmall : F < w^2 := by
    by_contra! hge
    rcases hcost with h|h
    · exact (Nat.mul_lt_mul_of_lt_of_le ha64 hge (by positivity)).not_ge h
    · exact (Nat.mul_lt_mul_of_lt_of_le hb64 hge (by positivity)).not_ge h
  have hxF : x ≤ F := by
    rcases le_total i ((g-i)*2) with h|h
    · have hdiv : x ∣ w^2 := by rw [hx]; unfold w; rw [← pow_mul]; exact pow_dvd_pow q h
      apply Nat.le_of_dvd hf0
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hdiv 4)).mp
      rw [← heq,hU]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · have hdiv : w^2 ∣ x := by rw [hx]; unfold w; rw [← pow_mul]; exact pow_dvd_pow q h
      have hf : w^2 ∣ F := by
        apply (Nat.dvd_add_right (dvd_mul_left (w^2) 4)).mp
        rw [← heq,hU]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _
      exact (hsmall.not_ge (Nat.le_of_dvd hf0 hf)).elim
  rw [hW]
  rcases hcost with h|h
  · left
    linarith only [Nat.mul_le_mul_left (a*x^2) hxF,Nat.mul_le_mul_left (x^2) h]
  · right
    linarith only [Nat.mul_le_mul_left (b*x^2) hxF,Nat.mul_le_mul_left (x^2) h]

private lemma pair_disc_norm {N a f V M : ℕ} (hf : 0 < f)
    (hm : M+1 = V*(1+a*f)) (hA : N ∣ row a)
    (hJ : N ∣ M^2+V) (hV : N ∣ 4*V^2+1) : N ≤ 2048*f^8 := by
  unfold row at hA
  zify at hf hm hA hJ hV ⊢
  let d : ℤ := 1+(a:ℤ)*f
  let L := 2*d-1
  have hd : (M:ℤ) = V*d-1 := by unfold d; linarith only [hm]
  have hu : (N:ℤ) ∣ (d^2-4)+4*L*V := by
    rw [show (d^2-4)+4*L*V = d^2*(4*(V:ℤ)^2+1)-4*(M^2+V) by
      unfold L; rw [hd]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hV _) (dvd_mul_of_dvd_right hJ _)
  have hF : (N:ℤ) ∣ (d^2-4)^2+4*L^2 := by
    rw [show (d^2-4)^2+4*L^2 =
        ((d^2-4)+4*L*V)*(d^2-4-4*L*V)+4*L^2*(4*(V:ℤ)^2+1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right hV _)
  let c : ℤ := 13+4*(f:ℤ)^3-14*(f:ℤ)^2
  let t : ℤ := 4*(f:ℤ)-14*(f:ℤ)^2+(f:ℤ)^4
  have hc : (N:ℤ) ∣ c+t*a := by
    rw [show c+t*a = (d^2-4)^2+4*L^2 -
        ((a:ℤ)^2+a+1)*(((a:ℤ)^2-a)*f^4+4*((a:ℤ)-1)*f^3+14*f^2) by
      unfold c t L d; ring]
    exact dvd_sub hF (dvd_mul_of_dvd_left hA _)
  have hn : (N:ℤ) ∣ c^2-c*t+t^2 := by
    rw [show c^2-c*t+t^2 = (c+t*a)*(c-t-t*a)+((a:ℤ)^2+a+1)*t^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left hA _)
  have ht : t ≠ 0 := by
    by_cases h4 : (4:ℤ) ≤ f
    · have h2 : (16:ℤ) ≤ (f:ℤ)^2 := by nlinarith
      unfold t
      nlinarith only [hf, mul_le_mul_of_nonneg_right h2 (sq_nonneg (f:ℤ))]
    have hca : (f:ℤ) = 1 ∨ (f:ℤ) = 2 ∨ (f:ℤ) = 3 := by omega
    rcases hca with h|h|h <;> unfold t <;> norm_num [h]
  have hpos : 0 < c^2-c*t+t^2 := by
    nlinarith only [sq_nonneg (2*c-t), sq_pos_of_ne_zero ht]
  have h1 : (1:ℤ) ≤ f := by omega
  have h2 : (f:ℤ) ≤ (f:ℤ)^2 := by nlinarith
  have h3 : (f:ℤ)^2 ≤ (f:ℤ)^3 := by nlinarith
  have h4 : (f:ℤ)^3 ≤ (f:ℤ)^4 := by nlinarith
  have hc1 : -(31*(f:ℤ)^4) ≤ c := by unfold c; linarith
  have hc2 : c ≤ 31*(f:ℤ)^4 := by unfold c; linarith
  have ht1 : -(19*(f:ℤ)^4) ≤ t := by unfold t; linarith
  have ht2 : t ≤ 19*(f:ℤ)^4 := by unfold t; linarith
  apply (Int.le_of_dvd hpos hn).trans
  linarith only [mul_nonneg (sub_nonneg.mpr hc2) (show 0 ≤ 31*(f:ℤ)^4+c by linarith),
    mul_nonneg (sub_nonneg.mpr ht2) (show 0 ≤ 19*(f:ℤ)^4+t by linarith),
    mul_nonneg (sub_nonneg.mpr ht2) (sub_nonneg.mpr hc2),
    mul_nonneg (show 0 ≤ 31*(f:ℤ)^4+c by linarith) (show 0 ≤ 19*(f:ℤ)^4+t by linarith),
    sq_nonneg ((f:ℤ)^4)]

lemma pair_disc_input {b m V H P Y K : ℕ}
    (hH : 0 < H) (hm : 0 < m) (hmb : m < b) (hv : 2 ≤ V)
    (hy : Y = P*H) (hpow : Y*H = 1+b^2*V) (hK : K*H+1 = V*(b+1+m)) :
    ∃ M J n : ℕ, M+1 = V*(1+m) ∧ J*H = M^2+V ∧ J*H ≤ 8*m^2*V^2 ∧
      0 < n ∧ n*b^3 ≤ 8*m*Y^2 ∧ n*H+J = 2*K*M ∧
      J^2+4*V*n+n^2*H^2+4*P*V^2 = H*(2*J*n+4*P*V*J) := by
  let M := V*(1+m)-1
  have hM : M+1 = V*(1+m) := Nat.sub_add_cancel (by nlinarith)
  have hm1 : V < M := by nlinarith only [hM, hv, Nat.mul_le_mul_left V hm]
  have hm2 : M ≤ 2*m*V := by
    linarith only [hM, Nat.mul_le_mul_left V hm]
  have hm3 : M ≤ b*V := by
    linarith only [hM, Nat.mul_le_mul_left V (show 1+m ≤ b by omega)]
  have hKM : K*H = b*V+M := by linarith only [hK,hM]
  have hdiv : H ∣ M^2+V := by
    have h1 : M^2+V+H*(2*K*b*V) = H*(K^2*H+V*Y) := by
      linarith only [congrArg (fun t => t*V) hpow,
        congrArg (fun t => t^2) hKM, congrArg (fun t => t*(b*V)) hKM]
    apply (Nat.dvd_add_left (dvd_mul_right H (2*K*b*V))).mp
    rw [h1]
    exact dvd_mul_right _ _
  obtain ⟨J,hJ⟩ := hdiv
  have hj : J*H = M^2+V := by rw [hJ,mul_comm]
  have hjs : J*H ≤ 8*m^2*V^2 := by
    have h1 : V ≤ M^2 := by nlinarith
    linarith only [hj,h1,Nat.pow_le_pow_left hm2 2]
  have hK2 : K^2*H+J = P*V*H+2*K*M := by
    apply Nat.eq_of_mul_eq_mul_right hH
    linarith only [hj,congrArg (fun t => t^2) hKM,
      congrArg (fun t => t*M) hKM,congrArg (fun t => t*V) hpow,
      congrArg (fun t => t*(V*H)) hy]
  have hlt : P*V < K^2 := by
    have h1 : J < 2*K*M := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ H by omega)
      nlinarith only [hj,hm1,Nat.zero_le (b*V*M),congrArg (fun t => t*M) hKM]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ H by omega)
    linarith only [hK2,h1]
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hlt.le
  have hn1 : 0 < n := by omega
  have hn2 : n*H+J = 2*K*M := by
    linarith only [hK2,congrArg (fun t => t*H) hn]
  have hns : n*b^3 ≤ 8*m*Y^2 := by
    have hkk : K*H ≤ 2*b*V := by linarith only [hKM,hm3]
    have hn3 : n*H^2 ≤ 8*b*m*V^2 := by
      linarith only [congrArg (fun t => t*H) hn2,Nat.mul_le_mul hkk hm2,Nat.zero_le (J*H)]
    have hby : b^2*V ≤ Y*H := by omega
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hH 2)
    linarith only [Nat.mul_le_mul_right (b^3) hn3,
      Nat.mul_le_mul_left (8*m) (Nat.pow_le_pow_left hby 2)]
  refine ⟨M,J,n,hM,hj,hjs,hn1,hns,hn2,?_⟩
  linarith only [congrArg (fun t => t^2) hn2,
    congrArg (fun t => t*(4*M^2)) hn,
    congrArg (fun t => t*(4*(P*V+n))) hj]

private lemma pair_disc_step {a q b m V M J n P H α δ γ : ℕ}
    (pq : q.Prime) (hm : 0 < m) (ham : a ∣ m) (hA : q^α ∣ row a)
    (hH : H = q^γ) (hP : P = q^δ) (hpow : P*H*H = 1+b^2*V)
    (hv : 2 ≤ V) (hM : M+1 = V*(1+m)) (hJ : J*H = M^2+V)
    (hn : 0 < n) (hid : J^2+4*V*n+n^2*H^2+4*P*V^2 = H*(2*J*n+4*P*V*J)) :
    (P ≤ J^2+4*V*n ∨ H ≤ J^2+4*V*n) ∧
    (H ≤ P ∨ P*V ≤ J^2+4*V*n ∨ a^8*H ≤ 2048*P*m^8 ∨ a^8*q^α ≤ 2048*m^8) := by
  let D := J^2+4*V*n
  have hd : 0 < D := by unfold D; positivity
  have hall : ∀ N : ℕ, N ∣ H → N ∣ D+P*(4*V^2) := by
    intro N hdH
    have h1 : D+P*(4*V^2)+H*(n^2*H) = H*(2*J*n+4*P*V*J) := by
      unfold D
      linarith only [hid]
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hdH (n^2*H))).mp
    rw [h1]
    exact dvd_mul_of_dvd_left hdH _
  rcases le_total γ δ with hlt | hlt
  · have hHP : H ∣ P := by rw [hP,hH]; exact pow_dvd_pow q hlt
    have hD : H ∣ D := (Nat.dvd_add_left (dvd_mul_of_dvd_left hHP _)).mp
      (hall H (dvd_refl H))
    have hle : H ≤ P := by rw [hH,hP]; exact Nat.pow_le_pow_right pq.pos hlt
    exact ⟨.inr (Nat.le_of_dvd hd hD), .inl hle⟩
  let T := q^(γ-δ)
  have hT : H = P*T := by
    unfold T
    rw [hH,hP, ← pow_add, Nat.add_sub_of_le hlt]
  have hph : P ∣ H := ⟨T,hT⟩
  have hPd : P ∣ D := (Nat.dvd_add_left (dvd_mul_right P _)).mp (hall P hph)
  refine ⟨.inl (Nat.le_of_dvd hd hPd),?_⟩
  obtain ⟨g,hg⟩ := hPd
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hg; omega)
  have hg1 : V ∣ g-1 := by
    let t := (1+m)*(M-1)+1
    have hj : J*H = 1+V*t := by
      have hm1 : 1 ≤ M := by nlinarith only [hv,hM, Nat.zero_le (V*m)]
      unfold t
      linarith only [hJ,congrArg (fun x => x*(M-1)) hM,
        congrArg (fun x => x*M) (Nat.sub_add_cancel hm1),Nat.sub_add_cancel hm1]
    have hh : g + V*(b^2*g) = 1+V*(2*t+V*t^2+4*n*H^2) := by
      unfold D at hg
      linarith only [congrArg (fun x => x*g) hpow,congrArg (fun x => x^2) hj,
        congrArg (fun x => x*H^2) hg]
    apply (Nat.dvd_add_left (dvd_mul_right V (b^2*g))).mp
    rw [show g-1+V*(b^2*g) = V*(2*t+V*t^2+4*n*H^2) by omega]
    exact dvd_mul_right _ _
  by_cases h1 : g = 1
  case neg =>
    have h2 : V ≤ g-1 := Nat.le_of_dvd (by omega) hg1
    exact .inr (.inl ((Nat.mul_le_mul_left P (show V ≤ g by omega)).trans hg.ge))
  have hTV : T ∣ 4*V^2+1 := by
    have h1' : H ∣ D + P*(4*V^2) := hall _ (dvd_refl _)
    rw [hg,h1, mul_one, show P+P*(4*V^2) = P*(4*V^2+1) by ring, hT] at h1'
    exact Nat.dvd_of_mul_dvd_mul_left (hP.symm ▸ pow_pos pq.pos _) h1'
  obtain ⟨f,hf⟩ := ham
  have hf0 : 0 < f := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hf; omega)
  have hJ' : T ∣ M^2+V := by
    rw [← hJ,hT]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [hf] at hM
  right; right
  rcases le_total (γ-δ) α with hh | hh
  · left
    have hbound := pair_disc_norm hf0 hM ((pow_dvd_pow q hh).trans hA) hJ' hTV
    change T ≤ 2048*f^8 at hbound
    rw [hT,hf]
    linarith only [Nat.mul_le_mul_left (P*a^8) hbound]
  · right
    have hd' : q^α ∣ T := pow_dvd_pow q hh
    have hbound := pair_disc_norm hf0 hM hA (hd'.trans hJ') (hd'.trans hTV)
    rw [hf]
    linarith only [Nat.mul_le_mul_left (a^8) hbound]

lemma pair_disc {a b q m V E H P Y α γ δ : ℕ}
    (pq : q.Prime) (_ha : 0 < a) (hb : 7 ≤ b) (hm : 0 < m) (hmb : m < b)
    (hv : 2 ≤ V) (ham : a ∣ m) (hA : q^α ∣ row a) (hh : H = q^γ) (hp : P = q^δ)
    (hy : Y = P*H) (hpow : Y*H = 1+b^2*V) (hrow : b^2+b+1+m = H*E) :
    (P*H^2 ≤ 128*m^4*V^4 ∨ H^3 ≤ 128*m^4*V^4 ∨
      P*b^3 ≤ 64*m*V*Y^2 ∨ H*b^3 ≤ 64*m*V*Y^2) ∧
    (H ≤ P ∨ P*V*H^2 ≤ 128*m^4*V^4 ∨ P*V*b^3 ≤ 64*m*V*Y^2 ∨
      a^8*H ≤ 2048*P*m^8 ∨ a^8*q^α ≤ 2048*m^8) := by
  have hH : 0 < H := hh.symm ▸ pow_pos pq.pos _
  obtain ⟨K,_,_,_,_,_,_,_,hVE⟩ := pair_digits hb hm hmb.le hv hpow hrow
  have hK : K*H+1 = V*(b+1+m) := by
    linarith only [hpow,congrArg (fun t => t*H) hVE,congrArg (fun t => t*V) hrow]
  obtain ⟨M,J,n,hM,hJ,hjs,hn,hns,_,hid⟩ := pair_disc_input hH hm hmb hv hy hpow hK
  obtain ⟨h1,h2⟩ := pair_disc_step (b := b) pq hm ham hA hh hp (by rw [← hy]; exact hpow)
    hv hM hJ hn hid
  have hcost : ∀ t : ℕ, t ≤ J^2+4*V*n →
      t*H^2 ≤ 128*m^4*V^4 ∨ t*b^3 ≤ 64*m*V*Y^2 := by
    intro t ht
    by_cases h : t ≤ 2*J^2
    · left
      linarith only [Nat.mul_le_mul_right (H^2) h,Nat.pow_le_pow_left hjs 2]
    right
    have h' : t ≤ 8*V*n := by linarith only [ht,h]
    linarith only [Nat.mul_le_mul_right (b^3) h',Nat.mul_le_mul_left (8*V) hns]
  constructor
  · rcases h1 with h1|h1
    · rcases hcost P h1 with h|h
      · exact .inl h
      · exact .inr (.inr (.inl h))
    · rcases hcost H h1 with h|h
      · exact .inr (.inl (by linarith only [h]))
      · exact .inr (.inr (.inr h))
  · rcases h2 with h|h|h
    · exact .inl h
    · rcases hcost (P*V) h with h|h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

namespace PairBudget

variable {u : Exp}

/- Here the eight coordinates represent a, b, W, x, m, V, H and 2. -/
set_option maxHeartbeats 4000000 in
private lemma of_middle_coeff (hu : ∀ r, 0 < val u r)
    (v1 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩)
    (v2 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩)
    (v3 : cmp u ⟨0,0,1,1,0,0,1,0⟩ ⟨0,2,0,0,0,1,0,1⟩)
    (v4 : cmp u ⟨0,2,0,0,0,1,0,0⟩ ⟨0,0,1,1,0,0,1,0⟩)
    (v5 : cmp u ⟨0,3,0,0,0,0,0,0⟩ ⟨0,0,2,2,1,0,0,3⟩)
    (v6 : cmp u ⟨0,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,0⟩)
    (c0 : cmp u ⟨1,0,0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0,0,4⟩ ∨
      cmp u ⟨0,1,0,1,0,0,0,0⟩ ⟨2,0,1,0,0,0,0,2⟩)
    (c1 : cmp u ⟨2,0,0,1,0,0,0,0⟩ ⟨0,0,2,0,0,0,0,5⟩ ∨
      cmp u ⟨0,2,0,1,0,0,0,0⟩ ⟨2,0,2,0,0,0,0,8⟩)
    (c2 : cmp u ⟨0,1,0,0,0,1,0,0⟩ ⟨0,0,1,1,0,0,0,1⟩ ∨
      cmp u ⟨0,3,0,0,0,1,0,0⟩ ⟨0,0,2,2,1,0,0,3⟩)
    (c3 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨0,1,0,0,0,0,0,0⟩ ⟨3,0,0,0,0,0,0,6⟩ ∨
      cmp u ⟨1,0,0,3,0,0,0,0⟩ ⟨0,0,2,0,0,0,0,6⟩ ∨
      cmp u ⟨0,1,0,3,0,0,0,0⟩ ⟨3,0,2,0,0,0,0,6⟩)
    (c4 : cmp u ⟨0,0,1,1,0,0,1,0⟩ ⟨0,0,0,0,4,4,0,7⟩ ∨
      cmp u ⟨0,0,0,0,0,0,3,0⟩ ⟨0,0,0,0,4,4,0,7⟩ ∨
      cmp u ⟨0,3,0,0,0,0,0,0⟩ ⟨0,0,1,1,1,1,1,6⟩ ∨
      cmp u ⟨0,3,0,0,0,0,1,0⟩ ⟨0,0,2,2,1,1,0,6⟩)
    (c5 : cmp u ⟨0,0,0,0,0,0,2,0⟩ ⟨0,0,1,1,0,0,0,0⟩ ∨
      cmp u ⟨0,0,1,1,0,0,1,0⟩ ⟨0,0,0,0,4,3,0,7⟩ ∨
      cmp u ⟨0,3,0,0,0,0,0,0⟩ ⟨0,0,1,1,1,0,1,6⟩ ∨
      cmp u ⟨8,0,0,0,0,0,2,0⟩ ⟨0,0,1,1,8,0,0,11⟩ ∨
      cmp u ⟨8,0,0,1,0,0,0,0⟩ ⟨0,0,0,0,8,0,0,11⟩)
    : cmp u ⟨0,8,0,0,0,0,0,0⟩ ⟨2,0,7,0,5,0,0,33⟩ := by
  rcases c0 with v7|v7
  · rcases c3 with v8|v8|v8|v8
    · exact finish 3 ⟨0,0,0,0,0,0,0,20⟩ hu
        (mul (mul (raise 11 v1) (raise 7 v2)) (mul (raise 8 v5) (mul (raise 5 v7) (raise 4 v8)))) (by decide) rfl
    · exact finish 19 ⟨0,0,0,0,4,0,0,0⟩ hu
        (mul (mul (raise 11 v1) (raise 55 v2)) (mul (raise 36 v5) (mul (raise 61 v7) (raise 44 v8)))) (by decide) rfl
    · rcases c4 with v9|v9|v9|v9
      · rcases c5 with v10|v10|v10|v10|v10
        · exact finish 55 ⟨0,0,0,0,83,0,0,964⟩ hu
            (mul (mul (raise 85 v1) (mul (raise 136 v4) (raise 56 v5))) (mul (raise 60 v8) (mul (raise 34 v9) (raise 51 v10)))) (by decide) rfl
        · rcases c2 with v11|v11
          · exact finish 22 ⟨0,0,0,0,6,0,0,287⟩ hu
              (mul (mul (raise 34 v1) (mul (raise 17 v4) (raise 36 v5))) (mul (raise 24 v8) (mul (raise 17 v10) (raise 34 v11)))) (by decide) rfl
          · exact finish 10 ⟨23,0,0,0,0,0,0,132⟩ hu
              (mul (mul (raise 5 v1) (mul (raise 7 v4) (raise 8 v5))) (mul (raise 13 v8) (mul (raise 7 v10) (raise 14 v11)))) (by decide) rfl
        · rcases c2 with v11|v11
          · exact finish 22 ⟨0,0,0,0,6,0,0,202⟩ hu
              (mul (mul (raise 34 v1) (mul (raise 19 v5) (raise 24 v8))) (mul (raise 17 v9) (mul (raise 17 v10) (raise 68 v11)))) (by decide) rfl
          · exact finish 30 ⟨91,0,0,0,6,0,0,339⟩ hu
              (mul (mul (raise 5 v1) (raise 41 v8)) (mul (raise 16 v9) (mul (raise 16 v10) (raise 64 v11)))) (by decide) rfl
        · exact finish 199 ⟨0,0,0,0,11,0,0,2875⟩ hu
            (mul (mul (raise 493 v1) (mul (raise 136 v4) (raise 440 v5))) (mul (raise 180 v8) (mul (raise 34 v9) (raise 51 v10)))) (by decide) rfl
        · exact finish 60 ⟨0,0,0,0,4,0,0,860⟩ hu
            (mul (mul (raise 153 v1) (raise 160 v5)) (mul (raise 50 v8) (raise 17 v10))) (by decide) rfl
      · rcases c2 with v10|v10
        · exact finish 22 ⟨0,0,0,0,23,0,0,355⟩ hu
            (mul (mul (raise 34 v1) (mul (raise 51 v4) (raise 19 v5))) (mul (raise 24 v8) (mul (raise 17 v9) (raise 17 v10)))) (by decide) rfl
        · exact finish 33 ⟨0,0,0,0,43,0,0,541⟩ hu
            (mul (mul (raise 51 v1) (mul (raise 51 v4) (raise 37 v5))) (mul (raise 36 v8) (mul (raise 17 v9) (raise 17 v10)))) (by decide) rfl
      · rcases c5 with v10|v10|v10|v10|v10
        · exact finish 11 ⟨0,0,0,0,37,0,0,169⟩ hu
            (mul (mul (raise 17 v1) (mul (raise 17 v4) v5)) (mul (raise 12 v8) (mul (raise 17 v9) (raise 17 v10)))) (by decide) rfl
        · rcases c2 with v11|v11
          · exact finish 22 ⟨0,0,0,0,6,0,0,287⟩ hu
              (mul (mul (raise 34 v1) (mul (raise 17 v4) (raise 36 v5))) (mul (raise 24 v8) (mul (raise 17 v10) (raise 34 v11)))) (by decide) rfl
          · exact finish 30 ⟨91,0,0,0,6,0,0,339⟩ hu
              (mul (mul (raise 5 v1) (raise 41 v8)) (mul (raise 16 v9) (mul (raise 16 v10) (raise 64 v11)))) (by decide) rfl
        · rcases c2 with v11|v11
          · exact finish 11 ⟨0,0,0,0,20,0,0,84⟩ hu
              (mul (mul (raise 17 v1) (mul (raise 17 v3) (raise 18 v5))) (mul (raise 12 v8) (mul (raise 17 v10) (raise 17 v11)))) (by decide) rfl
          · exact finish 22 ⟨0,0,0,0,40,0,0,270⟩ hu
              (mul (mul (raise 34 v1) (mul (raise 17 v3) (raise 36 v5))) (mul (raise 24 v8) (mul (raise 17 v10) (raise 17 v11)))) (by decide) rfl
        · exact finish 59 ⟨0,0,0,0,13,0,0,806⟩ hu
            (mul (mul (raise 153 v1) (mul (raise 17 v4) (raise 129 v5))) (mul (raise 52 v8) (mul (raise 17 v9) (raise 17 v10)))) (by decide) rfl
        · exact finish 60 ⟨0,0,0,0,4,0,0,860⟩ hu
            (mul (mul (raise 153 v1) (raise 160 v5)) (mul (raise 50 v8) (raise 17 v10))) (by decide) rfl
      · exact finish 10 ⟨1,0,0,0,34,0,0,153⟩ hu
          (mul (mul (raise 15 v1) (raise 16 v4)) (mul (raise 11 v8) (raise 16 v9))) (by decide) rfl
    · rcases c4 with v9|v9|v9|v9
      · rcases c5 with v10|v10|v10|v10|v10
        · exact finish 25 ⟨0,0,0,0,7,0,0,456⟩ hu
            (mul (mul (raise 55 v2) (mul (raise 24 v4) (raise 39 v5))) (mul (raise 35 v8) (mul (raise 6 v9) (raise 9 v10)))) (by decide) rfl
        · rcases c2 with v11|v11
          · exact finish 1 ⟨0,0,0,0,0,0,0,11⟩ hu
              (mul (mul v4 (mul v5 v7)) (mul v8 (mul v10 (raise 2 v11)))) (by decide) rfl
          · exact finish 2 ⟨0,0,0,0,2,0,0,27⟩ hu
              (mul (mul v4 (mul (raise 2 v5) (raise 2 v7))) (mul (raise 2 v8) (mul v10 (raise 2 v11)))) (by decide) rfl
        · rcases c2 with v11|v11
          · exact finish 5 ⟨0,0,0,0,0,0,0,74⟩ hu
              (mul (mul (raise 11 v2) (mul v3 (raise 8 v5))) (mul (mul (raise 7 v8) v9) (mul (raise 2 v10) (raise 5 v11)))) (by decide) rfl
          · exact finish 49 ⟨0,0,22,0,38,0,0,588⟩ hu
              (mul (mul (raise 43 v7) (raise 47 v8)) (mul (raise 23 v9) (mul (raise 23 v10) (raise 92 v11)))) (by decide) rfl
        · exact finish 131 ⟨0,0,0,0,19,0,0,1955⟩ hu
            (mul (mul (raise 17 v1) (mul (raise 104 v4) (raise 220 v5))) (mul (raise 180 v8) (mul (raise 26 v9) (raise 39 v10)))) (by decide) rfl
        · exact finish 40 ⟨0,0,0,0,6,0,0,590⟩ hu
            (mul (mul (raise 17 v1) (raise 90 v5)) (mul (raise 50 v8) (raise 13 v10))) (by decide) rfl
      · rcases c2 with v10|v10
        · exact finish 10 ⟨0,0,0,0,1,0,0,177⟩ hu
            (mul (mul (raise 22 v2) (mul (raise 9 v4) (raise 15 v5))) (mul (raise 14 v8) (mul (raise 3 v9) (raise 3 v10)))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,4,0,0,46⟩ hu
            (mul (mul (raise 6 v4) (mul v5 (raise 3 v7))) (mul (raise 3 v8) (mul (raise 2 v9) (raise 2 v10)))) (by decide) rfl
      · rcases c5 with v10|v10|v10|v10|v10
        · exact finish 5 ⟨0,0,0,0,5,0,0,87⟩ hu
            (mul (mul (raise 11 v2) (mul (raise 3 v4) (raise 6 v5))) (mul (raise 7 v8) (mul (raise 3 v9) (raise 3 v10)))) (by decide) rfl
        · rcases c2 with v11|v11
          · exact finish 1 ⟨0,0,0,0,0,0,0,11⟩ hu
              (mul (mul v4 (mul v5 v7)) (mul v8 (mul v10 (raise 2 v11)))) (by decide) rfl
          · exact finish 49 ⟨0,0,22,0,38,0,0,588⟩ hu
              (mul (mul (raise 43 v7) (raise 47 v8)) (mul (raise 23 v9) (mul (raise 23 v10) (raise 92 v11)))) (by decide) rfl
        · rcases c2 with v11|v11
          · exact finish 5 ⟨0,0,0,0,2,0,0,72⟩ hu
              (mul (mul (raise 11 v2) (mul (raise 3 v3) (raise 9 v5))) (mul (raise 7 v8) (mul (raise 3 v10) (raise 3 v11)))) (by decide) rfl
          · exact finish 1 ⟨0,0,0,0,2,0,0,10⟩ hu
              (mul (mul v3 (mul v5 v7)) (mul v8 (mul v10 v11))) (by decide) rfl
        · exact finish 3 ⟨0,0,0,0,1,0,0,42⟩ hu
            (mul (mul v1 (mul v4 (raise 5 v5))) (mul (raise 4 v8) (mul v9 v10))) (by decide) rfl
        · exact finish 40 ⟨0,0,0,0,6,0,0,590⟩ hu
            (mul (mul (raise 17 v1) (raise 90 v5)) (mul (raise 50 v8) (raise 13 v10))) (by decide) rfl
      · exact finish 11 ⟨0,0,0,0,29,0,0,171⟩ hu
          (mul (mul (raise 11 v2) (raise 15 v4)) (mul (raise 6 v7) (mul (raise 13 v8) (raise 15 v9)))) (by decide) rfl
  · rcases c1 with v8|v8
    · exact finish 3 ⟨0,0,0,0,0,0,0,61⟩ hu
        (mul (mul (raise 10 v2) (raise 5 v5)) (mul (raise 9 v7) v8)) (by decide) rfl
    · exact finish 5 ⟨0,0,0,0,7,0,0,59⟩ hu
        (mul (mul (raise 12 v2) (raise 6 v5)) (mul v6 (raise 11 v8))) (by decide) rfl

set_option maxHeartbeats 1000000 in
lemma of_middle {a b W x m V H : ℕ}
    (ha : 10 ≤ a) (hb : 7 ≤ b) (hw : 0 < W) (hx : 0 < x)
    (hm : 0 < m) (hv : 2 ≤ V) (hh : 0 < H)
    (hx2 : x ≤ 2*a^2) (ham : a ≤ m)
    (hu : W*x*H ≤ 2*b^2*V) (hl : b^2*V ≤ W*x*H) (hb3 : b^3 ≤ 8*(W*x)^2*m) (hxw : x ≤ W)
    (h0 : a*x ≤ 16*W ∨ b*x ≤ 4*W*a^2)
    (h1 : a^2*x ≤ 32*W^2 ∨ b^2*x ≤ 256*W^2*a^2)
    (h2 : b*V ≤ 2*(W*x) ∨ b^3*V ≤ 8*m*(W*x)^2)
    (h3 : a ≤ 64 ∨ b ≤ 64*a^3 ∨ a*x^3 ≤ 64*W^2 ∨ b*x^3 ≤ 64*a^3*W^2)
    (h4 : W*x*H ≤ 128*m^4*V^4 ∨ H^3 ≤ 128*m^4*V^4 ∨
      b^3 ≤ 64*m*V*(W*x)*H ∨ H*b^3 ≤ 64*m*V*(W*x)^2)
    (h5 : H^2 ≤ W*x ∨ W*x*H ≤ 128*m^4*V^3 ∨ b^3 ≤ 64*m*(W*x)*H ∨
      a^8*H^2 ≤ 2048*(W*x)*m^8 ∨ a^8*x ≤ 2048*m^8) :
    b^8 ≤ 2^33*W^7*a^2*m^5 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hv0 : 0 < V := by omega
  have hval : ∀ r, 0 < val ⟨a,b,W,x,m,V,H,2⟩ r := by
    intro r
    simp only [val]
    positivity
  have h := of_middle_coeff hval
  simp only [cmp, val, pow_zero, pow_one, mul_one, one_mul,
    show (2:ℕ)^2 = 4 by decide, show (2:ℕ)^3 = 8 by decide,
    show (2:ℕ)^4 = 16 by decide, show (2:ℕ)^5 = 32 by decide,
    show (2:ℕ)^6 = 64 by decide, show (2:ℕ)^7 = 128 by decide,
    show (2:ℕ)^8 = 256 by decide, show (2:ℕ)^11 = 2048 by decide,
    mul_pow, mul_comm, mul_left_comm, mul_assoc] at h hx2 hu hl hb3 h0 h1 h2 h3 h4 h5
  have hc := h hx2 ham hu hl hb3 hxw h0 h1 h2 h3 h4 h5
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hc

end PairBudget

/-- Cancel the common factor H in two inequalities for P = Y/H. -/
lemma middle_cancel {a b Y x m V H P : ℕ} (hp : 0 < P) (hv : 2 ≤ V)
    (hy : Y = P*H)
    (h1 : P*H^2 ≤ 128*m^4*V^4 ∨ H^3 ≤ 128*m^4*V^4 ∨
      P*b^3 ≤ 64*m*V*Y^2 ∨ H*b^3 ≤ 64*m*V*Y^2)
    (h2 : H ≤ P ∨ P*V*H^2 ≤ 128*m^4*V^4 ∨ P*V*b^3 ≤ 64*m*V*Y^2 ∨
      a^8*H ≤ 2048*P*m^8 ∨ a^8*x ≤ 2048*m^8) :
    (Y*H ≤ 128*m^4*V^4 ∨ H^3 ≤ 128*m^4*V^4 ∨
      b^3 ≤ 64*m*V*Y*H ∨ H*b^3 ≤ 64*m*V*Y^2) ∧
    (H^2 ≤ Y ∨ Y*H ≤ 128*m^4*V^3 ∨ b^3 ≤ 64*m*Y*H ∨
      a^8*H^2 ≤ 2048*Y*m^8 ∨ a^8*x ≤ 2048*m^8) := by
  subst Y
  have hv0 : 0 < V := by omega
  constructor
  · rcases h1 with h|h|h|h
    · exact .inl (by linarith only [h])
    · exact .inr (.inl h)
    · refine .inr (.inr (.inl ?_))
      apply Nat.le_of_mul_le_mul_left _ hp
      linarith only [h]
    · exact .inr (.inr (.inr h))
  rcases h2 with h|h|h|h|h
  · exact .inl (by rw [sq]; exact Nat.mul_le_mul_right H h)
  · refine .inr (.inl ?_)
    apply Nat.le_of_mul_le_mul_left _ hv0
    linarith only [h]
  · refine .inr (.inr (.inl ?_))
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hv0)
    linarith only [h]
  · exact .inr (.inr (.inr (.inl (by linarith only [Nat.mul_le_mul_right H h]))))
  · exact .inr (.inr (.inr (.inr h)))

lemma middle_gap_budget {a b W x m V H P Y q j R i g : ℕ}
    (ha : 10 ≤ a) (hb : 7 ≤ b) (hq : 1 < q) (hm : 0 < m) (ham : a ≤ m)
    (hw : W = q^g) (hx : x = q^i) (hd : x ∣ row a)
    (hj : 0 < j) (haj : a*j ≤ 2*W)
    (hR : a^2*j = W*(a+1)+R) (hr : R*b ≤ 2*W*row a)
    (hV : 2 ≤ V) (hh : 0 < H) (hp : 0 < P)
    (hy : Y = W*x) (hyp : Y = P*H) (hpow : Y*H = 1+b^2*V)
    (hb3 : b^3 ≤ 8*Y^2*m)
    (h2 : b*V < 2*Y ∨ b^3*V ≤ 8*m*Y^2)
    (h4 : P*H^2 ≤ 128*m^4*V^4 ∨ H^3 ≤ 128*m^4*V^4 ∨
      P*b^3 ≤ 64*m*V*Y^2 ∨ H*b^3 ≤ 64*m*V*Y^2)
    (h5 : H ≤ P ∨ P*V*H^2 ≤ 128*m^4*V^4 ∨ P*V*b^3 ≤ 64*m*V*Y^2 ∨
      a^8*H ≤ 2048*P*m^8 ∨ a^8*x ≤ 2048*m^8) :
    b^8 ≤ 2^33*W^7*a^2*m^5 := by
  have hw0 : 0 < W := hw.symm ▸ pow_pos (by omega : 0 < q) _
  have hx0 : 0 < x := hx.symm ▸ pow_pos (by omega : 0 < q) _
  have haw := (Nat.le_mul_of_pos_right a hj).trans haj
  have hx2 := (Nat.le_of_dvd (show 0 < row a by unfold row;omega) hd).trans (row_bound (by omega)).le
  have hdv := gap_square_div ha hw0 hx0 hR hr hd
  by_cases hi : i ≤ g
  · have hxw : x ∣ W := by rw [hw,hx];exact pow_dvd_pow _ hi
    have h0 : a*x ≤ 16*W ∨ b*x ≤ 4*W*a^2 := (hdv.2 hxw).imp (fun h => by omega) id
    have hn := gap_square_norm ha hj haj hR hr hxw hd
    have h1 : a^2*x ≤ 32*W^2 ∨ b^2*x ≤ 256*W^2*a^2 := by
      rcases le_total (a^2) b with h|h
      · left;linarith only [hn.2 h,Nat.zero_le (W^2)]
      right;linarith only [hn.1 (by omega),Nat.zero_le (W^2*a^2)]
    have h3 := gap_cube_div ha (by omega : 0 < q) hw hx hi hR hr hd
    obtain ⟨hc,he⟩ := middle_cancel hp hV hyp h4 h5
    have hlo : b^2*V ≤ Y*H := by rw [hpow];exact Nat.le_add_left _ _
    have hup : Y*H ≤ 2*b^2*V := by
      have : 0 < b^2*V := Nat.mul_pos (pow_pos (by omega) _) (by omega)
      linarith only [this,hpow]
    rw [hy] at hb3 hup hlo h2 hc he
    exact PairBudget.of_middle ha hb hw0 hx0 hm hV hh hx2 ham hup hlo hb3
      (Nat.le_of_dvd hw0 hxw) h0 h1 (h2.imp Nat.le_of_lt id) h3 hc he
  have hwx : W ∣ x := by rw [hw,hx];exact pow_dvd_pow _ (by omega)
  have h := (gap_square_norm ha hj haj hR hr (dvd_refl W) (hwx.trans hd)).1 (hdv.1 hwx)
  have hb2 : b^2 ≤ 169*W*a^2 := by
    apply Nat.le_of_mul_le_mul_left _ hw0
    linarith only [h]
  have hW : 2*169^4*W^5 ≤ 2^33*W^7 := Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right hw0 (by decide))
  have ha6 : a^6 ≤ 2*W*m^5 := by
    rw [show a^6 = a*a^5 by ring]
    exact Nat.mul_le_mul haw (Nat.pow_le_pow_left ham 5)
  linarith only [Nat.pow_le_pow_left hb2 4, Nat.mul_le_mul_left (169^4*W^4*a^2) ha6,
    Nat.mul_le_mul_right (a^2*m^5) hW]

lemma middle_finish {a b c q s m W : ℕ}
    (hq : 7 ≤ q) (hw : W ≤ 2*q*s) (hc : c*m < 2*b^2)
    (h : b^8 ≤ 2^33*W^7*a^2*m^5) : Bound a b c q s := by
  have hconst : 2^38 ≤ q^21 := le_trans (by decide) (Nat.pow_le_pow_left hq _)
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (m^5))
  linarith only [Nat.pow_lt_pow_left hc (by decide : 5 ≠ 0), Nat.mul_le_mul_left (32*b^2) h,
    Nat.mul_le_mul_left (2^38*b^2*a^2*m^5) (Nat.pow_le_pow_left hw 7),
    Nat.mul_le_mul_right (2^7*q^7*s^7*b^2*a^2*m^5) hconst]

/-- If c comes from the b-row and the high row supplies both copies of b,
then the cofactor of c in that row cannot receive a in a counterexample. -/
theorem Data.from_middle (d : Data a b c q e s) (hB : c ∣ row b)
    (hS : b^2 ∣ sig (q^e)) (hA : a ∣ row b) : Bound a b c q s := by
  by_contra bad
  have hq := d.large_q bad
  have hT := (d.row_precise bad hB).1
  obtain ⟨m,hm⟩ := hB
  have ham : a ∣ m :=
    ((Nat.coprime_primes d.pa d.pc).mpr (d.ab.trans d.bc).ne).dvd_of_dvd_mul_left (hm ▸ hA)
  let W := weight q s
  let x := q^(row a).factorization q
  let F := (sig s*row a).factorization q
  let Y := q^(F+1)
  let H := q^(e-F)
  let P := q^(F+1-(e-F))
  let V := sig (q^e)/b^2*(q-1)
  have ha0 : 0 < row a := by unfold row;omega
  have hW : W = q^((sig s).factorization q+1) := by unfold W weight tailQ;rw [pow_succ']
  have hy : Y = W*x := by
    unfold Y F x
    rw [hW, Nat.factorization_mul (sig_pos d.ps).ne' ha0.ne', Finsupp.add_apply,
      ← pow_add, Nat.add_right_comm]
  obtain ⟨ha,hm0,hmb,_,j,R,hj,haj,hR,hr⟩ := d.bsq_gap_input bad hm hS hT
  obtain ⟨_,E,_,_,_,hv,_,hrow,_⟩ := d.load_pair hm hS
  change b^2+b+1+m = H*E at hrow
  change 2 ≤ V at hv
  obtain ⟨hf,hpow,h2⟩ := d.tight_pair bad hm hS
  change e-F < F+1 at hf
  change Y*H = 1+b^2*V at hpow
  have hyp : Y = P*H := by unfold Y P H;rw [← pow_add,Nat.sub_add_cancel hf.le]
  have hh : 0 < H := pow_pos d.pq.pos _
  have hp : 0 < P := pow_pos d.pq.pos _
  have hd : x ∣ row a := Nat.ordProj_dvd _ _
  have hb3 := power_cube d.b7 hm0 hmb.le hv hpow hrow (show H ∣ Y from ⟨P,hyp.trans (mul_comm _ _)⟩)
  obtain ⟨h4,h5⟩ := pair_disc d.pq d.pa.pos d.b7 hm0 hmb hv ham hd
    (show H=q^(e-F) from rfl) (show P=q^(F+1-(e-F)) from rfl) hyp hpow hrow
  have hm8 := middle_gap_budget ha d.b7 d.pq.one_lt hm0 (Nat.le_of_dvd hm0 ham)
    hW (show x = q^(row a).factorization q from rfl) hd hj haj hR hr hv hh hp
    hy hyp hpow hb3 h2 h4 h5
  have hw : W ≤ 2*q*s := by
    have h := (Nat.le_of_dvd (sig_pos d.ps) (Nat.ordProj_dvd (sig s) q)).trans d.size_sig.le
    unfold W weight tailQ
    linarith only [Nat.mul_le_mul_left q h]
  exact bad (middle_finish hq hw (hm.symm.trans_lt (row_bound (by have := d.b7;omega))) hm8)

theorem Data.middle_source (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hB : c ∣ row b) :
    ¬ a ∣ row b ∧ a^2 ∣ sig (q^e)*((c+1)/2) := by
  obtain ⟨hnt,hnb,hb,_⟩ := d.row_precise bad hB
  have hna : ¬ a ∣ row b := by
    by_cases hS : b^2 ∣ sig (q^e)
    · exact fun h => bad (d.from_middle hB hS h)
    have hA : b ∣ row a := by
      by_contra ht
      have hd := d.b_input hB
      rw [mul_assoc] at hd
      exact hS ((((d.pb.coprime_iff_not_dvd.mpr hnb).mul_right
        (d.pb.coprime_iff_not_dvd.mpr ht)).pow_left 2).dvd_of_dvd_mul_right hd)
    exact (d.chain bad hA hB hb).2.1
  refine ⟨hna,?_⟩
  have hd := d.a_input hna
  rw [mul_right_comm] at hd
  exact ((d.pa.coprime_iff_not_dvd.mpr hnt).pow_left 2).dvd_of_dvd_mul_right hd

lemma Data.tail_return_high (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) (ha : ¬ a ∣ row b) :
    q^12*b^9 < (q^(row b).factorization q)^7 := by
  have hq := d.large_q bad
  have hnt : ¬ a ∣ sig s := fun h => bad (d.both_tail hc h ht)
  have ha2 := d.a_input ha
  rw [mul_right_comm] at ha2
  have hdiv := ((d.pa.coprime_iff_not_dvd.mpr hnt).pow_left 2).dvd_of_dvd_mul_right ha2
  have hcop : Nat.Coprime (a^2) (q*c) :=
    (((Nat.coprime_primes d.pa d.pq).mpr d.qa.ne').mul_right
      ((Nat.coprime_primes d.pa d.pc).mpr (d.ab.trans d.bc).ne)).pow_left 2
  let R := q^(row b).factorization q
  let Y := q * tailQ q s * R
  have hy : q^(loadQ a b q s + 1) = Y*q^(row a).factorization q := by
    rw [d.load_mul];unfold Y tailQ R;ring
  have hcst := d.return_cost hc (hq.trans d.qa.le) (d.ab.trans d.bc).le hcop hdiv
    (Nat.ordProj_dvd (row a) q) ⟨_,rfl⟩
    ⟨1+(sig s).factorization q+(row b).factorization q, by
      unfold Y tailQ R;rw [pow_add,pow_add,pow_one]⟩ hy
  have hbt := ((Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne').pow_right
    ((sig s).factorization q)
  have htq : b*tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
    (hbt.mul_dvd_of_dvd_of_dvd ht (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hyb : b*Y ≤ 2*q*s*R := by unfold Y;linarith only [Nat.mul_le_mul_right (q*R) htq]
  have hk : 33000000 < q^9 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hq _)
  change q^12*b^9 < R^7
  have hp : 0 < 2^7*a^2*q^16*s^7 := by
    have := d.pa.pos
    have := d.pq.pos
    have := d.ps
    positivity
  have hpR : 0 < R := pow_pos d.pq.pos _
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold Bound at bad
  linarith only [Nat.mul_le_mul_left (b^7) (le_of_not_gt bad), Nat.mul_le_mul_left (b^7) hcst,
    Nat.mul_le_mul_left (33000000*a^2) (Nat.pow_le_pow_left hyb 7),
    Nat.mul_lt_mul_of_pos_right hk (show 0 < 2^7*a^2*q^7*s^7*R^7 by
      have := d.pa.pos;have := d.pq.pos;have := d.ps;positivity)]

/-- The cap holds if both a and c divide the b-row. -/
theorem middle_case :
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      let t := n / (a^2*b^2*c)
      let u := ∏ q ∈ t.primeFactors, q^(min 4 (t.factorization q))
      (t.primeFactors.filter (fun q => 6 ≤ t.factorization q)).card = 1 →
      a ∣ b^2+b+1 → c ∣ b^2+b+1 →
      c^5 < 2^7*a^2*b^2*u^7 := by
  intro n a b c ho hp ha hb hc hab hbc hmax hfa hfb hfc t u hcard hA hC
  obtain ⟨q,e,s,d,hu,_,_,_⟩ := extract_data ho hp ha hb hc hab hbc hmax hfa hfb hfc hcard
  change c^5 < 2^7*a^2*b^2*(capped (n / (a^2*b^2*c)))^7
  rw [hu]
  by_contra bad
  exact (d.middle_source bad hC).1 hA

private lemma Data.cross_tail_first (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) (hy : c ≤ 8*q*s*b) : False := by
  have hq := d.large_q bad
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hs := d.ps
  have hb4 : b ≤ 2*a^4 := by
    obtain ⟨p,hp,hd⟩ := small_source d.pb d.ps ht
    have pp := Nat.prime_of_mem_primeFactors hp
    have h3 := RedBEulerTopThreeProductAux.odd_prime_ge_three pp
      (d.odd_s.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    obtain ⟨hpa,hk4⟩ := d.small p hp
    have hk : 0 < s.factorization p := (pp.pow_dvd_iff_le_factorization d.ps.ne').mp
      (show p^1 ∣ s by simpa using Nat.dvd_of_mem_primeFactors hp)
    have hbp : b ≤ 2*p^s.factorization p := by
      apply Nat.le_of_mul_le_mul_left _ pp.pos
      have hu := (sig_pp_bounds pp h3 hk).2
      linarith only [hu,Nat.mul_le_mul_left p (Nat.le_of_dvd (sig_pos (pow_pos pp.pos _)) hd),
        Nat.mul_le_mul_right (p^s.factorization p) (show p+2 ≤ 2*p by omega)]
    exact hbp.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right pp.pos hk4).trans
      (Nat.pow_le_pow_left hpa.le 4)))
  have h1 : 2*80^4 ≤ q^12 :=
    (show 2*80^4 ≤ 7^12 by decide).trans (Nat.pow_le_pow_left hq _)
  have hb5 : b^5 ≤ q^16*s^4 := by
    linarith only [d.tail_source_fifth hc d.pb ht, Nat.mul_le_mul_right (q^4*s^4) h1]
  have h2 : 2*8^10 < 2^14*q^30 :=
    (show 2*8^10 < 2^14*7^30 by decide).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
  unfold Bound at bad
  linarith only [Nat.pow_le_pow_left (le_of_not_gt bad) 2,Nat.pow_le_pow_left hy 10,
    Nat.mul_le_mul_left (8^10*q^10*s^10*b^4) (Nat.mul_le_mul hb4 hb5),
    Nat.mul_lt_mul_of_pos_right h2 (show 0 < q^26*a^4*b^4*s^14 by positivity)]

private lemma Data.cross_tail_second (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (ht : b ∣ sig s) (hy : c ≤ 8*q*s*a) : False := by
  have hq := d.large_q bad
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hs := d.ps
  have ha1 := d.ab.le.trans ((Nat.le_of_dvd (sig_pos d.ps) ht).trans d.size_sig.le)
  have h1 : 2*8^5 < 2^7*q^23*s :=
    (show 2*8^5 < 2^7*7^23 by decide).trans_le
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)).trans (Nat.le_mul_of_pos_right _ hs))
  unfold Bound at bad
  linarith only [le_of_not_gt bad,Nat.pow_le_pow_left hy 5,
    Nat.mul_le_mul_left (8^5*q^5*s^5*a^2) (Nat.mul_le_mul (Nat.pow_le_pow_left d.ab.le 2) ha1),
    Nat.mul_lt_mul_of_pos_right h1 (show 0 < q^5*a^2*b^2*s^6 by positivity)]

private lemma Data.cross_tail_third (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    {Y H : ℕ} (hy : Y ≤ 8*q*s*a^2) (hh : H^3 ≤ Y) (hc : c*a^2 ≤ H*Y) : False := by
  have hq := d.large_q bad
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hs := d.ps
  have h3 : (c*a^2)^3 ≤ Y^4 := by
    linarith only [Nat.pow_le_pow_left hc 3, Nat.mul_le_mul_right (Y^3) hh]
  have h1 : 8^20 < 2^21*q^64*s :=
    (show 8^20 < 2^21*7^64 by decide).trans_le
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)).trans (Nat.le_mul_of_pos_right _ hs))
  have h2 : 8^20*a^4 < 2^21*q^64*s*b^6 :=
    Nat.mul_lt_mul_of_lt_of_le h1 ((Nat.pow_le_pow_left d.ab.le _).trans
      (Nat.pow_le_pow_right hb (by decide : 4 ≤ 6))) (by positivity)
  unfold Bound at bad
  linarith only [Nat.mul_le_mul_right (a^30) (Nat.pow_le_pow_left (le_of_not_gt bad) 3),
    Nat.pow_le_pow_left h3 5, Nat.pow_le_pow_left hy 20,
    Nat.mul_lt_mul_of_pos_right h2 (show 0 < q^20*s^20*a^36 by positivity)]

theorem Data.cross_tail (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hc : c ∣ sig (q^e)) (ht : b ∣ sig s) :
    ¬ a^2 ∣ row b ∧ (b ∣ row a → ¬ a ∣ row b ∧ ¬ a^2 ∣ sig (q^e)) := by
  let X := q^(row a).factorization q
  let R := q^(row b).factorization q
  let Y := q*tailQ q s*X*R
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hq := d.pq.pos
  have hA : 0 < row a := by unfold row; omega
  have hB : 0 < row b := by unfold row; omega
  have hx : X ∣ row a := Nat.ordProj_dvd _ _
  have hr : R ∣ row b := Nat.ordProj_dvd _ _
  have hra := (row_bound (a := a) (by have := d.a5;omega)).le
  have hrb := (row_bound (a := b) (by have := d.b7;omega)).le
  have hqa := (Nat.coprime_primes d.pa d.pq).mpr d.qa.ne'
  have hqb := (Nat.coprime_primes d.pb d.pq).mpr (d.qa.trans d.ab).ne'
  have htq : b*tailQ q s ≤ 2*s := (Nat.le_of_dvd (sig_pos d.ps)
    ((hqb.pow_right _).mul_dvd_of_dvd_of_dvd ht (Nat.ordProj_dvd _ _))).trans d.size_sig.le
  have hcy : c ≤ Y := by
    have h := d.c_load hc
    rw [d.load_mul] at h
    exact h
  have hmain : ∀ n : ℕ, X*R ≤ 4*b*n → Y ≤ 8*q*s*n := by
    intro n hn
    apply Nat.le_of_mul_le_mul_left _ hb
    unfold Y
    linarith only [Nat.mul_le_mul_left q (Nat.mul_le_mul_left b
      (Nat.mul_le_mul_left (tailQ q s) hn)),Nat.mul_le_mul_left (4*q*b*n) htq]
  constructor
  · intro h
    have h2 : a^2*R ≤ 2*b^2 := (Nat.le_of_dvd hB
      ((hqa.pow 2 _).mul_dvd_of_dvd_of_dvd h hr)).trans hrb
    apply d.cross_tail_first bad hc ht
    apply hcy.trans
    apply hmain
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    linarith only [Nat.mul_le_mul ((Nat.le_of_dvd hA hx).trans hra) h2]
  intro h
  have h1 : b*X ≤ 2*a^2 := (Nat.le_of_dvd hA
    ((hqb.pow_right _).mul_dvd_of_dvd_of_dvd h hx)).trans hra
  constructor
  · intro h'
    have h2 : a*R ≤ 2*b^2 := (Nat.le_of_dvd hB
      ((hqa.pow_right _).mul_dvd_of_dvd_of_dvd h' hr)).trans hrb
    apply d.cross_tail_second bad ht
    apply hcy.trans
    apply hmain
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a*b by positivity)
    linarith only [Nat.mul_le_mul h1 h2]
  intro h'
  have hy : Y ≤ 8*q*s*a^2 := by
    apply hmain
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [Nat.mul_le_mul h1 ((Nat.le_of_dvd hB hr).trans hrb)]
  let H := q^(c+1).factorization q
  have heq : q^(e+1) = H*Y := d.high_exact
  have hh : H^3 ≤ Y := by
    have hgeo := geometric_valuation d.pq d.oq d.even d.oc hc
    have h4 : H^4 ≤ q^(e+1) := by
      unfold H
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hq (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H from pow_pos hq _)
    linarith only [h4,heq]
  apply d.cross_tail_third bad hy hh
  rw [← heq]
  exact (Nat.le_of_dvd (sig_pos (pow_pos hq e))
    ((((Nat.coprime_primes d.pc d.pa).mpr (d.ab.trans d.bc).ne').pow_right 2
      ).mul_dvd_of_dvd_of_dvd hc h')).trans d.size_S.le

/-- A second integer difference for the chain b ∣ A, c ∣ B, a²b ∣ S.
Its parity permits a factor of two in the final bound. -/
lemma single_chain_gap {a b z m W j Z : ℕ}
    (ha : 10 ≤ a) (hb : 5*a ≤ b) (hz : 0 < z) (hza : z < a) (hm : 3 ≤ m)
    (hw : 0 < W) (hj : 0 < j) (haj : a*j ≤ 2*W)
    (oa : Odd a) (oz : Odd z) (om : Odd m) (ow : Odd W) (oj : Odd j)
    (hA : row a = b*z) (hZ : 2*a^2*b+1 ≤ Z)
    (he : W*z*(row b+m)*Z = (W+j)*a^2*b*Z+W*z*(row b+m)) :
    b ≤ 3*m*W := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hjW : j ≤ W := by nlinarith only [haj,Nat.mul_le_mul_right j ha,Nat.zero_le j]
  let d := 1+m
  have hd : 4 ≤ d := by unfold d;omega
  have hd0 : 0 < d := by omega
  rcases le_total b (a*d) with h|had
  · linarith only [h,Nat.mul_le_mul_right d ((Nat.le_mul_of_pos_right a hj).trans haj),
      Nat.mul_le_mul_left W (show 2*d ≤ 3*m by unfold d;omega)]
  obtain ⟨P,hP⟩ := Nat.exists_eq_add_of_le hZ
  let N := 2*a^2*b+P
  have hn : 0 < N := by unfold N;positivity
  have hZn : Z = N+1 := by unfold N;omega
  have hEq : N*(W*(a+1+z)*b+W*z*d) =
      N*(a^2*j*b)+(W+j)*a^2*b := by
    rw [hZn] at he
    unfold row at he hA
    unfold d
    linarith only [he,congrArg (fun x => N*W*b*x) hA]
  have h1 : (W+j)*a^2*b ≤ N*W := by
    unfold N
    linarith only [Nat.mul_le_mul_right (a^2*b) hjW,Nat.zero_le (P*W)]
  have hdW : W ≤ W*z*d := le_trans (Nat.le_mul_of_pos_right W hz)
    (Nat.le_mul_of_pos_right _ (by omega))
  have hL0 : W*(a+1+z) ≤ a^2*j := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [hEq,h1,Nat.mul_le_mul_left N hdW]
  obtain ⟨L,hL⟩ := Nat.exists_eq_add_of_le hL0
  have hLT : N*(b*L)+(W+j)*a^2*b = N*(W*z*d) := by
    linarith only [hEq,congrArg (fun x => N*x*b) hL]
  have hL' : b*L ≤ W*z*d := by
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [hLT,Nat.zero_le ((W+j)*a^2*b)]
  obtain ⟨T,hT⟩ := Nat.exists_eq_add_of_le hL'
  have ht : T ≤ W := by
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [h1,hLT,congrArg (fun x => N*x) hT]
  let X := d*(W+(1+z)*j)
  let Y := d*(a*j)+L
  have hid : a^2*X+d*a*L = a^2*Y+d*W*(1+2*z)+z*T+(a+1)*L+d*(1+z)*L := by
    unfold X Y
    unfold row at hA
    linarith only [congrArg (fun x => d*a*x) hL,
      congrArg (fun x => d*(1+z)*x) hL,
      congrArg (fun x => x*L) hA,congrArg (fun x => z*x) hT]
  have hxy : Y < X := by
    have hlow : d*a*L ≤ W*z*d := by
      rw [mul_comm d]
      exact (Nat.mul_le_mul_right L had).trans hL'
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (a^2))
    linarith only [hid,hlow,Nat.zero_le (z*T),Nat.zero_le ((a+1)*L),
      Nat.zero_le (d*(1+z)*L),Nat.zero_le (d*W),show 0 < W*z*d by positivity]
  have heL : Even L := by
    have hodd : Odd (W*(a+1+z)) := ow.mul ((oa.add_odd odd_one).add_odd oz)
    have hodd' : Odd (a^2*j) := (oa.pow).mul oj
    obtain ⟨i,hi⟩ := hodd
    obtain ⟨t,ht'⟩ := hodd'
    exact ⟨t-i,by omega⟩
  have heD : Even d := odd_one.add_odd om
  have hxy2 : Y+2 ≤ X := by
    obtain ⟨i,hi⟩ : Even X := heD.mul_right _
    obtain ⟨t,ht'⟩ : Even Y := (heD.mul_right _).add heL
    omega
  have hcost : 2*a^2 ≤ 5*m*W*z := by
    have hL2 : 2*((a+1)*L) ≤ W*z*d := by
      rw [← mul_assoc];exact (Nat.mul_le_mul_right L (show 2*(a+1) ≤ b by omega)).trans hL'
    have hL3 : d*(1+z)*L ≤ d*a*L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_left d (by omega))
    linarith only [hid,Nat.mul_le_mul_left (a^2) hxy2,hL2,hL3,Nat.mul_le_mul_left z ht,
      Nat.mul_le_mul_left (d*W) (show 1+2*z ≤ 3*z by omega),
      Nat.mul_le_mul_left (W*z) (show 7*d+2 ≤ 10*m by unfold d;omega)]
  have hrow : 9*(b*z) ≤ 10*a^2 := by rw [← hA];unfold row;nlinarith
  apply Nat.le_of_mul_le_mul_right _ hz
  linarith only [hcost,hrow,Nat.zero_le (m*W*z)]

/-- A second quotient gives two linear residues. Their product is a
multiple of the whole cofactor z, including its part away from q. -/
lemma quotient_mod {a b z W j L i C R S : ℕ}
    (hj : 0 < j) (oj : Odd j) (ei : Even i) (ec : Even C)
    (hA : row a = b*z) (hi : W+(1+z)*j = a*j+i)
    (hL : a^2*j = W*(a+1+z)+L)
    (hF : (C+L+2*i)+z*R = W*(a+2)^2+z*S)
    (hz : z ∣ W*(W+j)) :
    z ≤ 63*(C+i+j)^2 := by
  let X : ℤ := C+3*(i:ℤ)-2*j
  let Y : ℤ := C-(i:ℤ)+3*j
  unfold row at hA
  zify at hA hi hL hF hz
  have hX : (z:ℤ) ∣ X-W*(4*(a:ℤ)+5) := by
    refine ⟨(S:ℤ)-R+W*(b+1 : ℤ)+j*(1-(b:ℤ)),?_⟩
    unfold X
    linarith only [hF,hL,hi,congrArg (fun t => ((W:ℤ)-j)*t) hA]
  have hY : (z:ℤ) ∣ Y-((W:ℤ)+j)*(4*(a:ℤ)+1) := by
    refine ⟨(S:ℤ)-R+W*(b+1 : ℤ)-j*((b:ℤ)+3),?_⟩
    unfold Y
    linarith only [hF,hL,hi,congrArg (fun t => ((W:ℤ)-j)*t) hA]
  by_cases h : X = 0
  · have h21 : (z:ℤ) ∣ 21*(W:ℤ) := by
      obtain ⟨p,hp⟩ := hX
      refine ⟨p*(4*(a:ℤ)-1)+16*(W:ℤ)*b,?_⟩
      rw [h] at hp
      linarith only [congrArg (fun t => t*(4*(a:ℤ)-1)) hp,
        congrArg (fun t => 16*(W:ℤ)*t) hA]
    have hq : (z:ℤ) ∣ 21*((i:ℤ)^2-3*i*j+3*j^2) := by
      obtain ⟨p,hp⟩ := h21
      have hh : 21*((i:ℤ)-(1-a:ℤ)*j) = z*(p+21*(j:ℤ)) := by linarith only [hi,hp]
      refine ⟨(p+21*(j:ℤ))*((i:ℤ)-(2+a:ℤ)*j)+21*(b:ℤ)*j^2,?_⟩
      linarith only [congrArg (fun t => t*((i:ℤ)-(2+a:ℤ)*j)) hh,
        congrArg (fun t => 21*(j:ℤ)^2*t) hA]
    have hp : 0 < 21*((i:ℤ)^2-3*i*j+3*j^2) := by
      have hj' : 0 < (j:ℤ) := by exact_mod_cast hj
      nlinarith only [sq_nonneg (2*(i:ℤ)-3*j),pow_pos hj' 2]
    have hu : 21*((i:ℤ)^2-3*i*j+3*j^2) ≤ 63*((C:ℤ)+i+j)^2 := by
      have h1 : (0:ℤ) ≤ C := by positivity
      have h2 : (0:ℤ) ≤ i := by positivity
      have h3 : (0:ℤ) ≤ j := by positivity
      nlinarith
    have : (z:ℤ) ≤ 63*((C:ℤ)+i+j)^2 := (Int.le_of_dvd hp hq).trans hu
    exact_mod_cast this
  have hy : Y ≠ 0 := by
    obtain ⟨k,hk⟩ := ei
    obtain ⟨l,hl⟩ := ec
    obtain ⟨t,ht⟩ := oj
    unfold Y
    omega
  have hd : (z:ℤ) ∣ X*Y := by
    let A := 4*(a:ℤ)+5
    let B := 4*(a:ℤ)+1
    rw [show X*Y = (X-W*A)*Y+W*A*(Y-((W:ℤ)+j)*B)+W*((W:ℤ)+j)*(A*B) by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hX _) (dvd_mul_of_dvd_right hY _))
      (dvd_mul_of_dvd_left hz _)
  have hd' : z ∣ X.natAbs*Y.natAbs := by
    rw [← Int.natAbs_mul,← Int.natCast_dvd_natCast,Int.dvd_natAbs]
    exact hd
  have hl : X.natAbs ≤ 3*(C+i+j) := by unfold X;omega
  have hr : Y.natAbs ≤ 3*(C+i+j) := by unfold Y;omega
  have hp := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr h) (Int.natAbs_pos.mpr hy)) hd'
  linarith only [hp,Nat.mul_le_mul hl hr,Nat.zero_le ((C+i+j)^2)]
set_option maxHeartbeats 1500000 in
lemma quotient_identity {a b z W j d L T i D F : ℕ}
    (hA : row a = b*z) (hD : a*j = W+D) (hi : (1+z)*j = D+i)
    (hL : a^2*j = W*(a+1+z)+L) (ht : W*z*d = b*L+T)
    (hF : (L+D+j)^2+(L+D+j)*j*z+d*j^2*z^2 = W*F) :
    W^2*F+W*(4*L*i+i^2) = W^2*(L+2*i) +
      W*(L^2+(5*z+9)*L*j+i*j*z+2*j^2*z+2*j^2)+
      L*(D^2+D*j+j^2)+j^2*z*T := by
  have hD2 : D^2 = i*W+j*L := by
    linarith only [congrArg (fun t => t^2) hD,congrArg (fun t => j*t) hL,
      congrArg (fun t => W*t) hD,congrArg (fun t => W*t) hi]
  have hb : b*z*j^2 = (W+D)^2+(W+D)*j+j^2 := by
    rw [← hD,← hA];unfold row;ring
  have h1 : W^2*F = W*((L+D+j)^2+(L+D+j)*j*z) +
      ((W+D)^2+(W+D)*j+j^2)*L+j^2*z*T := by
    linarith only [congrArg (fun t => W*t) hF,congrArg (fun t => j^2*z*t) ht,
      congrArg (fun t => t*L) hb]
  have h2 : (L+D+j)^2+(L+D+j)*j*z+(2*D+j)*L+4*L*i+i^2 =
      2*i*W+L^2+(5*z+9)*L*j+i*j*z+2*j^2*z+2*j^2 := by
    linarith only [hD2,congrArg (fun t => (4*L+i+j)*t) hi,congrArg (fun t => D*t) hi]
  linarith only [h1,congrArg (fun t => W*t) h2]
set_option maxHeartbeats 1500000 in
lemma quotient_bound {a b z W j d L T i D : ℕ}
    (hj : 0 < j) (hz : 0 < z) (hw : 0 < W) (hW : 10*j^2*z ≤ W) (hiz : i ≤ z)
    (htW : T ≤ W) (oj : Odd j) (oz : Odd z) (ed : Even d) (ow : Odd W)
    (ei : Even i) (el : Even L)
    (hA : row a = b*z) (hD : a*j = W+D) (hi : (1+z)*j = D+i)
    (hL : a^2*j = W*(a+1+z)+L) (ht : W*z*d = b*L+T)
    (h1 : W ∣ z*(b^2+b+d)) (h2 : z ∣ W*(W+j)) :
    ∃ C : ℕ, 0 < C ∧ z ≤ 63*(C+i+j)^2 ∧
      W*C ≤ L^2+15*L*j*z+i*j*z+5*j^2*z := by
  obtain ⟨k,hk⟩ := h1
  let p := a+z+2
  let N := L+D+j
  have hn : b*z*j = N+W*p := by
    rw [← hA];unfold row N p
    linarith only [hD,hL]
  have he : N^2+N*j*z+d*j^2*z^2 + W*(z*(j*p*(2*b+1))) =
      W*(W*p^2+z*(j^2*k)) := by
    linarith only [congrArg (fun t => t^2) hn,congrArg (fun t => t*(2*W*p)) hn,
      congrArg (fun t => t*j*z) hn,congrArg (fun t => t*(z*j^2)) hk]
  have hdiv : W ∣ N^2+N*j*z+d*j^2*z^2 := by
    apply (Nat.dvd_add_left (dvd_mul_right W (z*(j*p*(2*b+1))))).mp
    rw [he];exact dvd_mul_right _ _
  obtain ⟨F,hF⟩ := hdiv
  have hF' : F+z*(j*p*(2*b+1)) = W*p^2+z*(j^2*k) := by
    apply Nat.eq_of_mul_eq_mul_left hw
    rw [mul_add W F,← hF,he]
  have heq := quotient_identity hA hD hi hL ht hF
  have hlow : 4*L*i+i^2 < L^2+(5*z+9)*L*j+i*j*z+2*j^2*z+2*j^2 := by
    have hl : 4*i ≤ (5*z+9)*j :=
      le_trans (by omega : 4*i ≤ 5*z+9) (Nat.le_mul_of_pos_right _ hj)
    linarith only [Nat.mul_le_mul_right L hl,
      Nat.mul_le_mul_left i (hiz.trans (Nat.le_mul_of_pos_left z hj)),
      Nat.zero_le (L^2),Nat.zero_le (j^2*z),pow_pos hj 2]
  have hp : L+2*i < F := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (W^2))
    linarith only [heq,Nat.mul_lt_mul_of_pos_left hlow hw,
      Nat.zero_le (L*(D^2+D*j+j^2)),Nat.zero_le (j^2*z*T)]
  obtain ⟨C,hC⟩ := Nat.exists_eq_add_of_le hp.le
  have ec : Even C := by
    have hodd : Odd (j*z) := oj.mul oz
    have hel : Even (N^2+N*j*z+d*j^2*z^2) := by
      apply Even.add _ ((ed.mul_right _).mul_right _)
      rw [pow_two,mul_assoc N j,← mul_add]
      rcases Nat.even_or_odd N with h|h
      · exact h.mul_right _
      · exact (h.add_odd hodd).mul_left _
    rw [hF] at hel
    have hf := (Nat.even_mul.mp hel).resolve_left (Nat.not_even_iff_odd.mpr ow)
    rw [hC] at hf
    exact (Nat.even_add.mp hf).mp (el.add (even_two_mul _))
  refine ⟨C,by omega,?_,?_⟩
  · apply quotient_mod (W := W) (R := j*p*(2*b+1)) (S := j^2*k+W*(2*(a+2)+z)) hj oj ei ec hA
      (by omega) hL _ h2
    rw [show C+L+2*i = F by omega]
    rw [hF'];unfold p;ring
  have hD1 : D ≤ 2*j*z := by
    linarith only [hi,Nat.zero_le i,Nat.le_mul_of_pos_right j hz]
  have hD2 : D^2+D*j+j^2 ≤ W*z := by
    linarith only [Nat.pow_le_pow_left hD1 2,Nat.mul_le_mul_right j hD1,
      Nat.mul_le_mul_left (j^2) (show z ≤ z^2 by nlinarith),
      Nat.le_mul_of_pos_right (j^2) hz,Nat.mul_le_mul_right z hW,
      Nat.zero_le (j^2*z^2)]
  rw [hC] at heq
  apply Nat.le_of_mul_le_mul_left _ hw
  linarith only [heq,Nat.mul_le_mul_left L hD2,Nat.mul_le_mul_left (j^2*z) htW,
    Nat.le_mul_of_pos_right (W*L*z) hj,Nat.le_mul_of_pos_right (W*L*j) hz,
    Nat.le_mul_of_pos_right (W*j^2) hz,Nat.zero_le (W*(4*L*i+i^2))]
lemma quotient_cost {z m r W j C i L : ℕ}
    (hr : 40 ≤ r) (hz : 0 < z) (hj : 0 < j) (hc : 0 < C)
    (hw : r*j^2*z ≤ 2*W) (hm : r ≤ 3*m) (hi : r*i ≤ 4*z) (hl : r*L ≤ 2*m*z)
    (hcap : z ≤ 63*(C+i+j)^2) (hbound : W*C ≤ L^2+15*L*j*z+i*j*z+5*j^2*z) :
    r^7 ≤ 10^11*m^5*z := by
  have h1 : r^3*j^2*C ≤ 8*m^2*z+60*r*m*j*z+8*r*j*z+10*r^2*j^2 := by
    apply Nat.le_of_mul_le_mul_right _ hz
    linarith only [Nat.mul_le_mul_right (r^2*C) hw,Nat.mul_le_mul_left (2*r^2) hbound,
      Nat.pow_le_pow_left hl 2,Nat.mul_le_mul_right (r*j*z) hl,
      Nat.mul_le_mul_right (r*j*z) hi]
  have h2 : r^3*j*C ≤ 520*m^2*z := by
    apply Nat.le_of_mul_le_mul_right _ hj
    have h3 := Nat.le_mul_of_pos_right (r^3*j^2) hc
    linarith only [h1,h3,Nat.mul_le_mul_right (r^2*j^2) hr,
      Nat.le_mul_of_pos_right (m^2*z) hj,Nat.mul_le_mul_right (m*j*z) hm,
      Nat.mul_le_mul_right (j*z) (show r ≤ 9*m^2 by nlinarith),Nat.zero_le (m^2*z*j)]
  have h3 : r^3*(C+i+j) ≤ 1076*m^2*z := by
    linarith only [h2,Nat.le_mul_of_pos_right (r^3*C) hj,
      Nat.le_mul_of_pos_right (r^3*j) hc,Nat.mul_le_mul_left (r^2) hi,
      Nat.mul_le_mul_right z (Nat.pow_le_pow_left hm 2)]
  apply Nat.le_of_mul_le_mul_right _ hz
  linarith only [Nat.mul_le_mul_left (m*r^6) hcap,
    Nat.mul_le_mul_left m (Nat.pow_le_pow_left h3 2),
    Nat.mul_le_mul_right (r^6*z) hm,Nat.zero_le (m^5*z^2)]
set_option maxHeartbeats 1300000 in
lemma quotient_growth {a b z m j W Z V q w e : ℕ}
    (h10 : 10 ≤ a) (hb7 : 7 ≤ b) (hm3 : 3 ≤ m) (hm' : m ≤ b)
    (hz0 : 0 < z) (hza : z < a) (hZ : 2*a*b ≤ Z) (hz : row a = b*z)
    (he : W*z*(row b+m)*Z = (W+j)*a^2*b*Z+W*z*(row b+m))
    (hZV : Z = 1+a^2*b*V) (hV2 : 2 ≤ V) (hw0 : 0 < W)
    (hj : 0 < j) (haj : a*j ≤ 2*W) (hn : ¬ j ∣ W)
    (pq : Nat.Prime q) (hpw : W = q^w) (hpz : Z = q^e)
    (oa : Odd a) (oz : Odd z) (om : Odd m) (ow : Odd W) (oj : Odd j)
    (hcap : b ≤ 3*m*W) :
    b^7 ≤ 3^7*10^11*W^7*m^5*z := by
  apply norm_scaling h10 hz0 hm3 (by decide) hz hj haj
  intro r hr0 hr
  by_contra! hbad
  have hr40 : 40 ≤ r := by
    by_contra! h
    have h1 : 40^7 ≤ 10^11*m^5*z := le_trans (by decide : 40^7 ≤ 10^11*3^5*1)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm3 5)) hz0)
    exact hbad.not_ge ((Nat.pow_le_pow_left h.le 7).trans h1)
  have hbad1 : 10^6*m^5*z < r^7 := lt_of_le_of_lt
    (Nat.mul_le_mul_right z (Nat.mul_le_mul_right (m^5) (by decide))) hbad
  obtain ⟨_,_,hm4,_,hjW,hwj⟩ := scaled_inputs h10 hb7 hz0 hza hm3 hm'
    hZ hz he hj haj hn hr hbad1
  have hV : 0 < V := by omega
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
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
    rw [hpw,hpz,← pow_mul] at hle ⊢
    exact pow_dvd_pow q ((Nat.pow_le_pow_iff_right pq.one_lt).mp hle)
  have hW : r*j^2*z ≤ 2*W := by linarith only [Nat.mul_le_mul_right j hr,haj]
  have hW10 : 10*j^2*z ≤ W := by
    linarith only [hW,Nat.mul_le_mul_right (j^2*z) hr40,Nat.zero_le (j^2*z)]
  have hd1 : W ∣ z*(b^2+b+(1+m)) := by
    apply Nat.dvd_of_mul_dvd_mul_left hw0
    rw [show W*(z*(b^2+b+(1+m))) = W*z*(row b+m) by unfold row;ring,← pow_two]
    apply dvd_trans hWZ
    apply (Nat.dvd_add_right (dvd_mul_left Z ((W+j)*a^2*b))).mp
    rw [← he];exact dvd_mul_left _ _
  have hd2 : z ∣ W*(W+j) := by
    have hd : z ∣ q^e*(W+j) := by
      refine ⟨W*(row b+m)*V,?_⟩
      rw [← hpz]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < a^2*b by positivity)
      linarith only [he,congrArg (fun t => W*z*(row b+m)*t) hZV]
    have hsmall : q^(z.factorization q) ∣ W := by
      rw [hpw]
      have hle : z ≤ W := by
        linarith only [hW10,Nat.le_mul_of_pos_left z (show 0 < j^2 by positivity),
          Nat.zero_le (j^2*z)]
      rw [hpw] at hle
      exact pow_dvd_pow q ((Nat.pow_le_pow_iff_right pq.one_lt).mp
        ((Nat.le_of_dvd hz0 (Nat.ordProj_dvd z q)).trans hle))
    have hdiv : z / q^(z.factorization q) ∣ W+j :=
      ((coprime_div_pow_factorization pq hz0.ne').pow_right e).dvd_of_dvd_mul_left
        ((Nat.div_dvd_of_dvd (Nat.ordProj_dvd z q)).trans hd)
    have hx := Nat.mul_dvd_mul hsmall hdiv
    rwa [show q^(z.factorization q) * (z/q^(z.factorization q)) = z from
      Nat.mul_div_cancel' (Nat.ordProj_dvd z q)] at hx
  have hZ' : 2*a^2*b+1 ≤ Z := by
    linarith only [hZV,Nat.mul_le_mul_left (a^2*b) hV2]
  let d := 1+m
  have hd : 4 ≤ d := by unfold d;omega
  have hd0 : 0 < d := by omega
  obtain ⟨P,hP⟩ := Nat.exists_eq_add_of_le hZ'
  let N := 2*a^2*b+P
  have hn : 0 < N := by unfold N;positivity
  have hZn : Z = N+1 := by unfold N;omega
  have hEq : N*(W*(a+1+z)*b+W*z*d) =
      N*(a^2*j*b)+(W+j)*a^2*b := by
    rw [hZn] at he
    unfold row at he hz
    unfold d
    linarith only [he,congrArg (fun x => N*W*b*x) hz]
  have h1 : (W+j)*a^2*b ≤ N*W := by
    unfold N
    linarith only [Nat.mul_le_mul_right (a^2*b) hjW,Nat.zero_le (P*W)]
  have hdW : W ≤ W*z*d := le_trans (Nat.le_mul_of_pos_right W hz0)
    (Nat.le_mul_of_pos_right _ (by omega))
  have hL0 : W*(a+1+z) ≤ a^2*j := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [hEq,h1,Nat.mul_le_mul_left N hdW]
  obtain ⟨L,hL⟩ := Nat.exists_eq_add_of_le hL0
  have hLT : N*(b*L)+(W+j)*a^2*b = N*(W*z*d) := by
    linarith only [hEq,congrArg (fun x => N*x*b) hL]
  have hL' : b*L ≤ W*z*d := by
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [hLT,Nat.zero_le ((W+j)*a^2*b)]
  obtain ⟨T,hT⟩ := Nat.exists_eq_add_of_le hL'
  have ht : T ≤ W := by
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [h1,hLT,congrArg (fun x => N*x) hT]
  have heL : Even L := by
    have hodd : Odd (W*(a+1+z)) := ow.mul ((oa.add_odd odd_one).add_odd oz)
    have hodd' : Odd (a^2*j) := (oa.pow).mul oj
    obtain ⟨i,hi⟩ := hodd
    obtain ⟨t,ht'⟩ := hodd'
    exact ⟨t-i,by omega⟩
  have heD : Even d := odd_one.add_odd om
  have hi0 : a*j ≤ W+(1+z)*j := by
    by_contra! h
    have h1 := (norm_gap hb7 hm3 hm' hz0 hza hZ hz he).2.2 h
    have h2 : r^2 ≤ 2*m := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < j*z^2 by positivity)
      linarith only [h1,Nat.pow_le_pow_left hr 2,Nat.mul_le_mul_left (r^2*z^2)
        (show j ≤ j^2 by nlinarith only [hj])]
    omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hi0
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hwj
  have hDi : (1+z)*j = D+i := by omega
  have ei : Even i := by
    obtain ⟨g,hg⟩ : Odd (W+(1+z)*j) := ow.add_even ((odd_one.add_odd oz).mul_right _)
    obtain ⟨k,hk⟩ := oa.mul oj
    exact ⟨g-k,by omega⟩
  have hri : r*i ≤ 4*z := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hj hz0)
    have h1 : (a+1+z)*i+L = (1+z)^2*j := by
      linarith only [hL,congrArg (fun t => t*(a+1+z)) hi]
    linarith only [h1,Nat.mul_le_mul_right i hr,Nat.zero_le L,Nat.zero_le i,
      Nat.zero_le (z*i),Nat.mul_le_mul_right j (Nat.pow_le_pow_left
        (show 1+z ≤ 2*z by omega) 2)]
  have hiz : i ≤ z := by linarith only [hri,Nat.mul_le_mul_right i hr40,Nat.zero_le i]
  have hrow : a^2 ≤ b*z := by rw [←hz];unfold row;omega
  have hrl : r*L ≤ 2*m*z := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a*j*z by positivity)
    unfold d at hL'
    linarith only [Nat.mul_le_mul_right (a*L) hr,Nat.mul_le_mul_right L hrow,
      Nat.mul_le_mul_right z hL',Nat.mul_le_mul_right (z^2)
        (Nat.mul_le_mul hwj (show 1+m ≤ 2*m by omega))]
  have hrm : r ≤ 3*m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a*j*z by positivity)
    linarith only [Nat.mul_le_mul_right a hr,hrow,Nat.mul_le_mul_right z hcap,
      Nat.mul_le_mul_left (3*m*z) hwj]
  obtain ⟨C,hc,hlim,hcost⟩ := quotient_bound hj hz0 hw0 hW10 hiz ht oj oz heD ow
    ei heL hz hD hDi hL hT hd1 hd2
  exact hbad.not_ge (quotient_cost hr40 hz0 hj hc hW hrm hri hrl hlim hcost)
/-- The source a²b ∣ S is impossible in the chain b ∣ A, c ∣ B. -/
theorem Data.single_block (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hA : b ∣ row a) (hB : c ∣ row b) (hS : b ∣ sig (q^e)) (haS : a^2 ∣ sig (q^e)) :
    False := by
  obtain ⟨z,hz⟩ := hA
  obtain ⟨m,hm⟩ := hB
  have hA : b ∣ row a := ⟨z,hz⟩
  have hB : c ∣ row b := ⟨m,hm⟩
  have hq := d.large_q bad
  have h10 : 10 ≤ a := by
    by_contra hh
    exact bad (d.from_A_to_B hA hB hS (fun h => (hh h).elim))
  have h5 : 5*a ≤ b := by
    by_contra hh
    exact bad (d.from_A_to_B hA hB hS (fun _ h => (hh h).elim))
  obtain ⟨hat,_,_,has,_⟩ := d.chain bad hA hB hS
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
  have h3m : 3 ≤ m := by
    rw [hm] at h3B
    have hc := d.bc
    have hn : ¬ 3 ∣ c := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pc).mp h
      omega
    have hdiv := ((show Nat.Prime 3 by decide).dvd_mul.mp h3B).resolve_left hn
    exact Nat.le_of_dvd ((row_odd d.ob).of_dvd_nat (show m ∣ row b from
      ⟨_,hm.trans (mul_comm _ _)⟩)).pos hdiv
  have hoz : Odd z := (row_odd d.oa).of_dvd_nat ⟨_,hz.trans (mul_comm _ _)⟩
  have hza : z < a := by
    unfold row at hz
    by_contra! h
    nlinarith [Nat.mul_le_mul h5 h]
  have he' : W*z*(row b+m)*q^(e+1) = (W+j)*a^2*b*q^(e+1)+W*z*(row b+m) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos d.pb.pos d.pc.pos)
    rw [hz,hm] at he
    rw [hm]
    linarith only [he]
  have hZ2 : 2*a^2*b+1 ≤ q^(e+1) := by
    have h1 := Nat.le_of_dvd (sig_pos (pow_pos d.pq.pos e))
      ((((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).pow_left 2).mul_dvd_of_dvd_of_dvd haS hS)
    linarith only [Nat.mul_le_mul h1 (show 2 ≤ q-1 by omega),d.geom]
  have hom := (row_odd d.ob).of_dvd_nat (show m ∣ row b from ⟨_,hm.trans (mul_comm _ _)⟩)
  have how : Odd W := d.oq.mul d.oq.pow
  have hgap := single_chain_gap h10 h5 hoz.pos hza h3m hw hj haj d.oa hoz hom how ho hz hZ2 he'
  have hm' : m ≤ b := by
    unfold row at hm
    by_contra! h'
    nlinarith [Nat.mul_le_mul (show b+1 ≤ c by omega) (show b+1 ≤ m by omega)]
  have hnd : ¬j ∣ W := by
    intro h
    have hcop := (d.pq.coprime_iff_not_dvd.mpr hn).symm
    have h1 : j = 1 := Nat.dvd_one.mp
      (((hcop.mul_right (hcop.pow_right ((sig s).factorization q))).dvd_of_dvd_mul_left)
        (show j ∣ W*1 by simpa))
    omega
  obtain ⟨v,hv⟩ :=
    (((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).pow_left 2).mul_dvd_of_dvd_of_dvd haS hS
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by
    intro h
    have := sig_pos (pow_pos d.pq.pos e)
    rw [h,mul_zero] at hv
    omega)
  have hZV : q^(e+1) = 1+a^2*b*(v*(q-1)) := by rw [← d.geom,hv];ring
  have hV : 2 ≤ v*(q-1) :=
    le_trans (show 2 ≤ q-1 by omega) (Nat.le_mul_of_pos_left _ hv0)
  have hpw : W = q^((sig s).factorization q+1) := by rw [pow_succ']
  have hg := quotient_growth h10 hb h3m hm' hoz.pos hza hZ hz he' hZV hV hw hj haj hnd
    d.pq hpw rfl d.oa hoz hom how ho hgap
  have hw1 : W ≤ 2*q*s := by
    have hl : tailQ q s ≤ 2*s :=
      (Nat.le_of_dvd (sig_pos d.ps) (Nat.ordProj_dvd _ _)).trans d.size_sig.le
    unfold W weight
    linarith only [Nat.mul_le_mul_left q hl]
  have hlim := scaling_bound h10 hab hz hm hw1 hg
  have hk : 6*11^5*3^7*10^11 ≤ 5*10^5*q^21 :=
    le_trans (by decide : 6*11^5*3^7*10^11 ≤ 5*10^5*7^21)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21))
  apply bad
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (5*10^5))
  linarith only [hlim,Nat.mul_le_mul_right (128*a^2*b^2*q^7*s^7) hk]
theorem Data.middle_return (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hB : c ∣ row b) : ¬ a^2 ∣ sig (q^e) ∧ a ∣ (c+1)/2 := by
  obtain ⟨_,hnb,hb,_⟩ := d.row_precise bad hB
  have hn : ¬ a^2 ∣ sig (q^e) := by
    by_cases hS : b^2 ∣ sig (q^e)
    · exact (d.other_source bad hB hS).1
    have hA : b ∣ row a := by
      by_contra ht
      have hd := d.b_input hB
      rw [mul_assoc] at hd
      exact hS ((((d.pb.coprime_iff_not_dvd.mpr hnb).mul_right
        (d.pb.coprime_iff_not_dvd.mpr ht)).pow_left 2).dvd_of_dvd_mul_right hd)
    exact d.single_block bad hA hB hb
  refine ⟨hn,?_⟩
  by_contra h
  exact hn (((d.pa.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right
    (d.middle_source bad hB).2)

namespace ReturnChain

lemma residues {a b z W j i d f : ℤ}
    (ha : ¬ 3 ∣ a) (hb : 3 ∣ b-1) (hd : 3 ∣ d-1)
    (hw : 3 ∣ W-1) (hj : 3 ∣ W+j)
    (hA : a^2+a+1 = b*z) (hi : W+(1+z)*j = a*j+i)
    (hf : a*f = 1+z+d*z^2) :
    f*j ≠ d*i ∧ ∀ N F : ℤ, N = b*z*j-W*(a+z+2) →
      N^2+N*j*z+d*j^2*z^2 = W*F →
      F-2*i-f*j ≠ 0 ∧ F-2*i-f*j+3*i-2*j ≠ 0 := by
  have h3 : ∀ t : ℤ, (t : ZMod 3) = 0 ↔ 3 ∣ t := by
    intro t
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd t 3
  rw [← h3] at ha hb hd hw hj
  push_cast at hb hd hw hj
  replace hb := sub_eq_zero.mp hb
  replace hd := sub_eq_zero.mp hd
  replace hw := sub_eq_zero.mp hw
  have hj1 : (j : ZMod 3) = -1 := by rw [hw,add_comm] at hj;exact eq_neg_of_add_eq_zero_left hj
  have hA' := congrArg (fun r : ℤ => (r : ZMod 3)) hA
  have hi' := congrArg (fun r : ℤ => (r : ZMod 3)) hi
  have hf' := congrArg (fun r : ℤ => (r : ZMod 3)) hf
  push_cast at hA' hi' hf'
  rw [hb] at hA'
  rw [hw,hj1] at hi'
  rw [hd] at hf'
  have h := (show ∀ A Z I G : ZMod 3, A ≠ 0 → A^2+A+1 = 1*Z →
      1+(1+Z)*(-1) = A*(-1)+I → A*G = 1+Z+1*Z^2 →
      G*(-1) ≠ 1*I ∧
      let t := 1*Z*(-1)-1*(A+Z+2)
      let y := (t^2+t*(-1)*Z+1*(-1)^2*Z^2)-2*I-G*(-1)
      y ≠ 0 ∧ y+3*I-2*(-1) ≠ 0 by decide)
    _ _ _ _ ha hA' hi' hf'
  constructor
  · intro he
    apply h.1
    have he' := congrArg (fun r : ℤ => (r : ZMod 3)) he
    simpa only [Int.cast_mul,hj1,hd] using he'
  intro N F hn hF
  have hn' := congrArg (fun r : ℤ => (r : ZMod 3)) hn
  have hF' := congrArg (fun r : ℤ => (r : ZMod 3)) hF
  push_cast at hn' hF'
  rw [hb,hj1,hw] at hn'
  rw [hw,one_mul,hj1,hd,hn'] at hF'
  constructor
  · intro he
    apply h.2.1
    have he' := congrArg (fun r : ℤ => (r : ZMod 3)) he
    push_cast at he'
    rwa [hj1,← hF'] at he'
  · intro he
    apply h.2.2
    have he' := congrArg (fun r : ℤ => (r : ZMod 3)) he
    push_cast at he'
    rwa [hj1,← hF'] at he'
lemma product {x y X Y z W j : ℤ} (hz : z ∣ W*(W+j))
    (hx : z ∣ x-W*X) (hy : z ∣ y-(W+j)*Y) (h : x ≠ 0) (k : y ≠ 0) :
    z ≤ |x| * |y| := by
  have hd : z ∣ x*y := by
    rw [show x*y = (x-W*X)*y+W*X*(y-(W+j)*Y)+W*(W+j)*(X*Y) by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _))
      (dvd_mul_of_dvd_left hz _)
  rw [← abs_mul]
  apply Int.le_of_dvd (abs_pos.mpr (mul_ne_zero h k))
  rcases le_total 0 (x*y) with g|g
  · rwa [abs_of_nonneg g]
  · rw [abs_of_nonpos g];exact dvd_neg.mpr hd

set_option maxHeartbeats 900000 in
lemma short_product {a b z W j i L f V F Q E : ℤ}
    (hj : 1 ≤ j) (hi : 0 ≤ i) (hA : a^2+a+1 = b*z)
    (hW : W+(1+z)*j = a*j+i) (hL : a^2*j = W*(a+1+z)+L)
    (hf : z ∣ a+f+1) (hF : z ∣ F-W*(a+2)^2) (hz : z ∣ W*(W+j))
    (hq : Q = F-2*i-f*j) (he : E = V*(f*j-L)-j*z)
    (hne : Q+3*i-2*j ≠ 0) (he0 : E ≠ 0) :
    z ≤ 7*(|Q|+3*i+2*j)^2 ∧ (Q+2*j = 0 ∨ z ≤ |E| * (|Q|+2*j)) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hF
  have hx : z ∣ Q+3*i-2*j-W*(3*a+4) := by
    refine ⟨v+W*b+j*(1-u),?_⟩
    linarith only [hq,hv,hW,congrArg (fun t => j*t) hu,congrArg (fun t => W*t) hA]
  have hy : z ∣ Q+2*j-(W+j)*(3*a+1) := by
    refine ⟨v+W*b-j*(2+u),?_⟩
    linarith only [hq,hv,hW,congrArg (fun t => j*t) hu,congrArg (fun t => W*t) hA]
  have he' : z ∣ E-W*(V*(a+1)) := by
    refine ⟨V*(u*j-b*j+W)-j,?_⟩
    linarith only [he,congrArg (fun t => V*j*t) hu,
      congrArg (fun t => V*j*t) hA,congrArg (fun t => V*t) hL]
  by_cases h : Q+2*j = 0
  · refine ⟨?_,Or.inl h⟩
    obtain ⟨p,hp⟩ := hy
    have h7 : 7*(W+j) = z*(p*(3*a+2)+9*b*(W+j)) := by
      rw [h] at hp
      linarith only [congrArg (fun t => t*(3*a+2)) hp,congrArg (fun t => 9*(W+j)*t) hA]
    have hd : z ∣ 7*(i^2-i*j+j^2) := by
      have hk : 7*(i+a*j) = z*(p*(3*a+2)+9*b*(W+j)+7*j) := by linarith only [h7,hW]
      refine ⟨(p*(3*a+2)+9*b*(W+j)+7*j)*(i-(a+1)*j)+7*b*j^2,?_⟩
      linarith only [congrArg (fun t => t*(i-(a+1)*j)) hk,congrArg (fun t => 7*j^2*t) hA]
    have hp' : 0 < 7*(i^2-i*j+j^2) := by nlinarith only [sq_nonneg (i-j),hj,sq_nonneg i]
    have hh := Int.le_of_dvd hp' hd
    nlinarith only [hh,hi,hj,abs_nonneg Q,sq_nonneg i,sq_nonneg j]
  have h1 : |Q+2*j| ≤ |Q|+2*j := by
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (show 0 ≤ 2*j by omega)])
  have h2 : |Q+3*i-2*j| ≤ |Q|+3*i+2*j := by
    apply abs_le.mpr
    constructor <;> linarith only [hi,hj,le_abs_self Q,neg_le_abs Q]
  refine ⟨?_,Or.inr ((product hz he' hy he0 h).trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg E)))⟩
  apply (product hz hx hy hne h).trans
  have h3 : |Q|+2*j ≤ |Q|+3*i+2*j := by omega
  linarith only [mul_le_mul h2 (h1.trans h3) (abs_nonneg _) ((abs_nonneg _).trans h2),
    sq_nonneg (|Q|+3*i+2*j)]
set_option maxHeartbeats 1000000 in
lemma small_Q {r j z W Q L D f i h : ℤ}
    (hr : 200 ≤ r) (hj : 1 ≤ j) (hz : 1 ≤ z) (hh : 1 ≤ h)
    (hi : 0 ≤ i) (hiz : i ≤ z) (hD : 0 ≤ D) (hD' : D ≤ 2*j*z)
    (hf : 0 ≤ f) (hfj : f*j ≤ h*z) (hW : r*j^2*z ≤ 2*W) (hQ : Q ≠ 0)
    (hl : |L| ≤ 2*h*z)
    (heq : W*Q = L^2+L*(3*j*z+6*j-2*i)+D*f*j-i^2+i*j*z+j^2*(1+z)) :
    r*j^2*|Q| ≤ 120*h*(h+j)*z := by
  have h1 : 0 < W := by linarith only [hW,show 0 < r*j^2*z by positivity]
  have h2 : 1 ≤ |Q| := by have := abs_pos.mpr hQ;omega
  have h3 : |3*j*z+6*j-2*i| ≤ 9*j*z := by
    rw [abs_le]
    constructor <;> linarith only [hi,hiz,hj,mul_le_mul_of_nonneg_left hz (show 0 ≤ j by omega),
      mul_le_mul_of_nonneg_right hj (show 0 ≤ z by omega)]
  have h4 : |L*(3*j*z+6*j-2*i)| ≤ 2*h*z*(9*j*z) := by
    rw [abs_mul]
    exact mul_le_mul hl h3 (abs_nonneg _) (by positivity)
  have h5 : W*|Q| ≤ 4*h^2*z^2+20*h*j*z^2+z^2+j*z^2+2*j^2*z := by
    rw [← abs_of_pos h1,← abs_mul,heq,abs_le]
    constructor <;> linarith only [le_abs_self (L*(3*j*z+6*j-2*i)),
      neg_le_abs (L*(3*j*z+6*j-2*i)),h4,
      sq_le_sq.mpr (hl.trans (le_abs_self _)),sq_nonneg L,
      mul_le_mul hD' hfj (by positivity) (by positivity),show 0 ≤ D*f*j by positivity,
      pow_le_pow_left₀ hi hiz 2,sq_nonneg i,sq_nonneg j,
      mul_le_mul_of_nonneg_right hiz (show 0 ≤ j*z by positivity),
      show 0 ≤ i*j*z by positivity,mul_le_mul_of_nonneg_left hz (sq_nonneg j),
      show 0 ≤ j^2*z by positivity,show 0 ≤ h^2*z^2 by positivity,
      show 0 ≤ h*j*z^2 by positivity,show 0 ≤ j*z^2 by positivity]
  apply le_of_mul_le_mul_right _ (show 0 < z by omega)
  linarith only [h5,mul_le_mul_of_nonneg_right hW (abs_nonneg Q),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ j^2*z*|Q| by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ j^2*z by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ j*z^2 by positivity),
    mul_le_mul_of_nonneg_right hj (sq_nonneg z),show 0 ≤ h^2*z^2 by positivity,
    show 0 ≤ h*j*z^2 by positivity]
lemma small_E {a d E r j z V D f l : ℤ}
    (hr : 200 ≤ r) (hj : 1 ≤ j) (hz : 1 ≤ z) (hl : 1 ≤ l)
    (ha : r*(j*z) ≤ a) (hv : 0 < V) (hV : V*l ≤ j) (hjz : j ≤ 2*l*z)
    (hD : 0 ≤ D) (hD' : D ≤ 2*j*z) (hf : 0 ≤ f) (hfj : f*j ≤ l*z)
    (hd : 0 ≤ d) (hdf : d*z^2 ≤ a*f)
    (he : (a^2+a+1)*E = V*(j*f*(a+1)+a*j*(1+z)+d*z^2*D)-z*(a*D+j)) :
    r*|E| ≤ 10*z := by
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hz0 : 0 < z := by omega
  have hV' : V ≤ 2*z := by
    apply le_of_mul_le_mul_right _ (show 0 < l by omega)
    linarith only [hV,hjz]
  have hVf : V*f ≤ z := by
    apply le_of_mul_le_mul_right _ (show 0 < j by omega)
    linarith only [mul_le_mul_of_nonneg_left hfj hv.le,mul_le_mul_of_nonneg_right hV hz0.le]
  have h1 : V*j*f*(a+1) ≤ 2*a*j*z^2 := by
    linarith only [mul_le_mul_of_nonneg_left hVf (show 0 ≤ j*(a+1) by positivity),
      mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ j*z by positivity),
      mul_le_mul_of_nonneg_right hz (show 0 ≤ a*j*z by positivity)]
  have h2 : V*a*j*(1+z) ≤ 4*a*j*z^2 := by
    linarith only [mul_le_mul_of_nonneg_right hV' (show 0 ≤ a*j*(1+z) by positivity),
      mul_le_mul_of_nonneg_right hz (show 0 ≤ a*j*z by positivity)]
  have h3 : V*d*z^2*D ≤ 2*a*j*z^2 := by
    linarith only [mul_le_mul_of_nonneg_left hdf (show 0 ≤ V*D by positivity),
      mul_le_mul_of_nonneg_left hVf (show 0 ≤ a*D by positivity),
      mul_le_mul_of_nonneg_left hD' (show 0 ≤ a*z by positivity)]
  have h4 : (a^2+a+1)*|E| ≤ 10*a*j*z^2 := by
    rw [← abs_of_pos (show 0 < a^2+a+1 by positivity),← abs_mul,he,abs_le]
    constructor <;> linarith only [h1,h2,h3,show 0 ≤ z*(a*D+j) by positivity,
      show 0 ≤ V*(j*f*(a+1)+a*j*(1+z)+d*z^2*D) by positivity,
      mul_le_mul_of_nonneg_left hD' (show 0 ≤ a*z by positivity),
      mul_le_mul_of_nonneg_right (show 1 ≤ a*z by exact one_le_mul_of_one_le_of_one_le (by omega) hz)
        (show 0 ≤ j*z by positivity),show 0 ≤ a*j*z^2 by positivity]
  apply le_of_mul_le_mul_right _ (show 0 < a*j*z by positivity)
  linarith only [h4,mul_le_mul_of_nonneg_right ha (show 0 ≤ a*|E| by positivity),
    show 0 ≤ (a+1)*|E| by positivity]
lemma contradict_size {r j z Q i l E : ℤ}
    (hr : 200 ≤ r) (hj : 1 ≤ j) (hz : 1 ≤ z) (hl : 1 ≤ l) (hi : 0 ≤ i)
    (hri : r*i ≤ 5*z) (hjr : 4000*j ≤ r) (hcost : 90000000*l^5*z < r^2)
    (hne : Q ≠ 0)
    (hshort : z ≤ 7*(|Q|+3*i+2*j)^2 ∧ (Q+2*j = 0 ∨ z ≤ |E| * (|Q|+2*j)))
    (h : r*j^2*|Q| ≤ 120*l*(l+j)*z ∨ (r*|Q| ≤ 240*z ∧ r*|E| ≤ 10*z)) :
    False := by
  have hz0 : 0 < z := by omega
  have hr0 : 0 < r := by omega
  have h1 : z ≤ l^2*z := by
    exact le_mul_of_one_le_left hz0.le (one_le_pow₀ hl)
  have h2 : 90000000*l^4*z < r^2 := by
    linarith only [hcost,mul_le_mul_of_nonneg_right hl (show 0 ≤ l^4*z by positivity)]
  have small : r*(|Q|+3*i+2*j) ≤ 800*l^2*z → False := by
    intro h0
    linarith only [pow_le_pow_left₀ (by positivity) h0 2,
      mul_le_mul_of_nonneg_left hshort.1 (sq_nonneg r),
      mul_lt_mul_of_pos_right h2 hz0,show 0 ≤ l^4*z^2 by positivity]
  rcases h with h|⟨hq,he⟩
  · have ht : r*j*|Q| ≤ 240*l^2*z := by
      apply le_of_mul_le_mul_right _ (show 0 < j by omega)
      linarith only [h,mul_le_mul_of_nonneg_right hj (show 0 ≤ l^2*z by positivity),
        mul_le_mul_of_nonneg_right hl (show 0 ≤ l*j*z by positivity)]
    apply small
    have hq : 1 ≤ |Q| := by have := abs_pos.mpr hne;omega
    linarith only [ht,hri,h1,mul_le_mul_of_nonneg_right hj (show 0 ≤ r*|Q| by positivity),
      mul_le_mul_of_nonneg_left hq (show 0 ≤ r*j by positivity),hz0]
  rcases hshort.2 with heq|hp
  · apply small
    have hq' : |Q| = 2*j := by rw [show Q = -(2*j) by omega,abs_neg,abs_of_pos (by positivity)]
    linarith only [h1,hri,hq,congrArg (fun x => r*x) hq',hz0]
  have h3 : r^2 ≤ 10*(240*z+2*r*j) := by
    apply le_of_mul_le_mul_right _ hz0
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg r),
      mul_le_mul_of_nonneg_right he (show 0 ≤ r*(|Q|+2*j) by positivity),
      mul_le_mul_of_nonneg_left hq hz0.le]
  linarith only [h3,mul_le_mul_of_nonneg_left hjr hr0.le,h2,hz0,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) hl) hz0.le]
set_option maxHeartbeats 900000 in
lemma identities {a b z W j i L f V F Q E D d N : ℤ}
    (hA : a^2+a+1 = b*z) (hD : a*j = W+D) (hDi : (1+z)*j = D+i)
    (hL : a^2*j = W*(a+1+z)+L) (hV : V*(W*z*d-b*L) = a*(W+j))
    (hf : a*f = 1+z+d*z^2)
    (hn : N = b*z*j-W*(a+z+2)) (hF : N^2+N*j*z+d*j^2*z^2 = W*F)
    (hq : Q = F-2*i-f*j) (he : E = V*(f*j-L)-j*z) :
    W*Q = L^2+L*(3*j*z+6*j-2*i)+D*f*j-i^2+i*j*z+j^2*(1+z) ∧
    (a^2+a+1)*E = V*(j*f*(a+1)+a*j*(1+z)+d*z^2*D)-z*(a*D+j) := by
  have hn' : N = L+D+j := by
    linarith only [hn,hL,hD,congrArg (fun x => j*x) hA]
  have hi : W*i = D^2-j*L := by
    linarith only [congrArg (fun x => W*x) hDi,congrArg (fun x => j*x) hL,
      congrArg (fun x => (a*j+D)*x) hD]
  constructor
  · rw [hn'] at hF
    linarith only [congrArg (fun x => W*x) hq,hF,hi,congrArg (fun x => f*j*x) hD,
      congrArg (fun x => j^2*x) hf,congrArg (fun x => 2*L*x) hDi,
      congrArg (fun x => (D-i)*x) hDi,congrArg (fun x => j*x) hDi]
  · linarith only [congrArg (fun x => (a^2+a+1)*x) he,congrArg (fun x => V*L*x) hA,
      congrArg (fun x => z*x) hV,congrArg (fun x => V*a*j*x) hf,
      congrArg (fun x => (V*d*z^2-a*z)*x) hD]
lemma size_L {a b z j W V L r d l : ℤ}
    (ha : 1 ≤ a) (hb : 0 < b) (hz : 1 ≤ z) (hj : 1 ≤ j)
    (hr : 200 ≤ r) (hV : 6 ≤ V) (hd : 4 ≤ d) (hw : 0 < W)
    (hA : a^2+a+1 = b*z) (haj : W ≤ a*j) (hrj : r*(j*z) ≤ a)
    (hdl : d ≤ l*r) (hL : V*(W*z*d-b*L) = a*(W+j)) :
    L ≤ l*z ∧ -(2*j*z) ≤ V*L := by
  constructor
  · have hbl : b*L ≤ W*z*d := by
      apply le_of_mul_le_mul_left _ (show 0 < V by omega)
      linarith only [hL,show 0 ≤ a*(W+j) by positivity]
    have hda : W*z*d ≤ b*(l*z) := by
      have hl : 0 ≤ l := by
        by_contra! h
        linarith only [hdl,hd,mul_nonpos_of_nonpos_of_nonneg h.le (show 0 ≤ r by omega)]
      apply le_of_mul_le_mul_right _ (show 0 < z by omega)
      linarith only [mul_le_mul_of_nonneg_left hdl (show 0 ≤ W*z^2 by positivity),
        mul_le_mul_of_nonneg_right haj (show 0 ≤ l*r*z^2 by positivity),
        mul_le_mul_of_nonneg_left hrj (show 0 ≤ a*l*z by positivity),
        congrArg (fun t => l*z*t) hA,show 0 ≤ l*z*(a+1) by positivity]
    exact le_of_mul_le_mul_left (hbl.trans hda) hb
  · apply le_of_mul_le_mul_left _ hb
    linarith only [hL,mul_le_mul_of_nonneg_left haj (show 0 ≤ a by omega),
      congrArg (fun t => j*t) hA,show 0 ≤ V*W*z*d by positivity,
      show 0 ≤ a^2*j by positivity,show 0 ≤ a*j by positivity,hj]
set_option maxHeartbeats 1700000 in
lemma integer_step {a b z j W V r d l D i f : ℤ}
    (ha : 1 ≤ a) (hb : 0 < b) (hz : 1 ≤ z) (hj : 1 ≤ j)
    (hr : 200 ≤ r) (hV : 6 ≤ V) (hd : 4 ≤ d) (hw : 0 < W)
    (hA : a^2+a+1 = b*z) (haj : W ≤ a*j) (hrj : r*(j*z) ≤ a)
    (hdl : d ≤ l*r) (hL0 : V*(W*z*d+b*(W*(a+1+z))) = V*(b*(a^2*j))+a*(W+j))
    (hW : r*j^2*z ≤ 2*W) (hD : a*j = W+D) (hDi : (1+z)*j = D+i)
    (hf : a*f = 1+z+d*z^2) (hf0 : 0 ≤ f) (hzf : z ∣ a+f+1)
    (hdiv : W ∣ z*(b^2+b+d)) (hzz : z ∣ W*(W+j))
    (h3a : ¬ 3 ∣ a) (h3b : 3 ∣ b-1) (h3d : 3 ∣ d-1) (h3w : 3 ∣ W-1)
    (h3v : 3 ∣ W+j) (hjz0 : Odd (j*z)) (ev : Even V)
    (hi0 : 0 ≤ i) (hri : r*i ≤ 5*z)
    (hl : 1 ≤ l) (hfj : f*j ≤ l*z) (hcost : 90000000*l^5*z < r^2)
    (hjr : 4000*j ≤ r) (hjz : j ≤ 2*l*z) : False := by
  let L := a^2*j-W*(a+1+z)
  have hL : a^2*j = W*(a+1+z)+L := by unfold L;ring
  have hVL : V*(W*z*d-b*L) = a*(W+j) := by unfold L;linarith only [hL0]
  have hwi : W+(1+z)*j = a*j+i := by omega
  obtain ⟨k,hk⟩ := hdiv
  let N := b*z*j-W*(a+z+2)
  let F := W*(a+z+2)^2+z*(j^2*k-j*(a+z+2)*(2*b+1))
  let Q := F-2*i-f*j
  let E := V*(f*j-L)-j*z
  have hF : N^2+N*j*z+d*j^2*z^2 = W*F := by
    unfold F N
    linarith only [congrArg (fun t => z*j^2*t) hk]
  have hFz : z ∣ F-W*(a+2)^2 := by
    refine ⟨W*(2*(a+2)+z)+j^2*k-j*(a+z+2)*(2*b+1),?_⟩
    unfold F
    ring
  have he : E ≠ 0 := by
    intro he
    have h : V*(f*j-L) = j*z := sub_eq_zero.mp he
    obtain ⟨k,hk⟩ := ev.mul_right (f*j-L)
    obtain ⟨u,hu⟩ := hjz0
    omega
  have ⟨hQ,hQ'⟩ := (residues h3a h3b h3d h3w h3v hA hwi hf).2 N F rfl hF
  have hshort := short_product hj hi0 hA hwi hL hzf hFz hzz
    (show Q = F-2*i-f*j by rfl) (show E = V*(f*j-L)-j*z by rfl) hQ' he
  have ⟨hid,hie⟩ := identities hA hD hDi hL hVL hf (show N = b*z*j-W*(a+z+2) by rfl)
    hF (show Q = F-2*i-f*j by rfl) (show E = V*(f*j-L)-j*z by rfl)
  have ⟨hlu,hll⟩ := size_L ha hb hz hj hr hV hd hw hA haj hrj hdl hVL
  have hiz : i ≤ z := by linarith only [hri,mul_le_mul_of_nonneg_right hr hi0,hz]
  have hD0 : 0 ≤ D := by omega
  have hD' : D ≤ 2*j*z := by
    linarith only [hDi,hi0,mul_le_mul_of_nonneg_left hz (show 0 ≤ j by omega)]
  apply contradict_size hr hj hz hl hi0 hri hjr hcost hQ hshort
  rcases le_total j (V*l) with h|h
  · left
    have hl' : |L| ≤ 2*l*z := by
      rw [abs_le]
      constructor
      · apply le_of_mul_le_mul_left _ (show 0 < V by omega)
        linarith only [hll,mul_le_mul_of_nonneg_right h (show 0 ≤ z by omega)]
      · linarith only [hlu,show 0 ≤ l*z by positivity]
    exact small_Q hr hj hz hl hi0 hiz hD0 hD' hf0 hfj hW hQ hl' hid
  have hlj : l ≤ j := by linarith only [h,mul_le_mul_of_nonneg_right hV (show 0 ≤ l by omega),hl]
  have hl' : |L| ≤ 2*j*z := by
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < V by omega)
      linarith only [hll,mul_le_mul_of_nonneg_right hV (show 0 ≤ j*z by positivity),
        show 0 ≤ j*z by positivity]
    · linarith only [hlu,mul_le_mul_of_nonneg_right hlj (show 0 ≤ z by omega),
        show 0 ≤ j*z by positivity]
  right
  refine ⟨?_,small_E hr hj hz hl hrj (by omega) h hjz hD0 hD' hf0 hfj
    (show 0 ≤ d by omega) (by linarith only [hf,hz]) hie⟩
  have hs := small_Q hr hj hz hj hi0 hiz hD0 hD' hf0
    (hfj.trans (mul_le_mul_of_nonneg_right hlj (show 0 ≤ z by omega))) hW hQ hl' hid
  apply le_of_mul_le_mul_right _ (show 0 < j^2 by positivity)
  linarith only [hs]
set_option maxHeartbeats 900000 in
lemma envelope {a b z m j W Z V f g r i D : ℕ}
    (hr : 200 ≤ r) (hz : 200 ≤ z) (hj : 0 < j) (hV : 6 ≤ V) (hf : 14 ≤ f)
    (ha : r*(j*z) ≤ a) (hA : a^2+a+1 = b*z) (hZ : Z = 1+a*b*V)
    (hD : a*j = W+D) (hDi : (1+z)*j = D+i) (hri : r*i ≤ 5*z)
    (hff : 4*z^2 ≤ a*f) (hrf : r*(f*j) ≤ 2*m*z) (hg : a+f+1 = z*g) :
    ∃ t : ℕ, 0 < t ∧ V*(g+2)*W^2 = Z*j^2+t ∧ r*j*t ≤ V*(2*m+10)*W^2 := by
  have haz : 200*z ≤ a := by
    linarith only [ha,Nat.mul_le_mul_right z (Nat.mul_le_mul hr hj)]
  have ha0 : 0 < a := by omega
  have ha1 : 200 ≤ a := by omega
  have hd : D ≤ (1+z)*j := by omega
  have hw : 99*(a*j) ≤ 100*W := by
    linarith only [Nat.mul_le_mul_right j haz,Nat.mul_le_mul_right j hz,hD,hd]
  have hw0 : 0 < W := by
    have : 0 < a*j := by positivity
    omega
  have h1 : 10*((3*a+1)*(1+z)^2+2*a*(1+z)+a+z) ≤ 31*a*z^2 := by
    linarith only [haz,Nat.mul_le_mul_right z ha1,Nat.mul_le_mul_right (z^2) ha1,
      Nat.mul_le_mul_left (a*z) hz,Nat.mul_le_mul_left a hz,ha0]
  have h2 : 5*((3*a+1)*D^2+2*W*D+a*j^2+z*j^2) ≤ 4*f*W^2 := by
    linarith only [Nat.mul_le_mul_left (3*a+1) (Nat.pow_le_pow_left hd 2),
      Nat.mul_le_mul (show W ≤ a*j by omega) hd,Nat.mul_le_mul_right (j^2) h1,
      Nat.mul_le_mul_left (a*j^2) hff,Nat.mul_le_mul_left f (Nat.pow_le_pow_left hw 2),
      Nat.zero_le (f*W^2)]
  have hmain : j*z*(V*(g+2)*W^2)+V*(2*j*W^2+2*j*W*D+j*(3*a+1)*D^2+a*j^3)+z*j^3 =
      j*z*(Z*j^2)+V*((j*f+2*i)*W^2+2*D^3) := by
    rw [hZ]
    linarith only [congrArg (fun t => V*j*t*W^2) hg,congrArg (fun t => V*a*j^3*t) hA,
      congrArg (fun t => 2*V*t*W^2) hDi,
      congrArg (fun t => V*j*(a+1)*(a*j+W+D)*t) hD,
      congrArg (fun t => 2*V*D*W*t) hD,congrArg (fun t => 2*V*D^2*t) hD]
  have hv1 : z*j^3 ≤ V*(z*j^3) := Nat.le_mul_of_pos_left _ (by omega)
  have hlt : Z*j^2 < V*(g+2)*W^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (j*z))
    linarith only [hmain,hv1,Nat.mul_le_mul_left (V*j) h2,
      Nat.mul_le_mul_left (V*j*W^2) hf,show 0 < V*j*W^2 by positivity,
      Nat.zero_le (V*i*W^2),Nat.zero_le (V*D^3)]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hlt.le
  refine ⟨t,by omega,ht,?_⟩
  have hlow : j*z*t ≤ V*((j*f+2*i)*W^2) := by
    rw [ht] at hmain
    linarith only [hmain,Nat.mul_le_mul_right (D^2) (show D ≤ a*j by omega),
      Nat.zero_le (V*j*W^2),Nat.zero_le (V*j*W*D),Nat.zero_le (V*j*D^2),
      Nat.zero_le (V*a*j^3),Nat.zero_le (z*j^3),Nat.zero_le (V*a*j*D^2),
      Nat.mul_le_mul_left (V*D^2) (show D ≤ a*j by omega)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < z by omega)
  linarith only [Nat.mul_le_mul_left r hlow,Nat.mul_le_mul_right (V*W^2) hrf,
    Nat.mul_le_mul_right (V*W^2) hri]
lemma ratio_bound {a b z m j W Z V g r t : ℕ}
    (hr : 200 ≤ r) (hz : 200 ≤ z) (hj : 0 < j) (hV : 6 ≤ V) (hm : 3 ≤ m)
    (ha : r*(j*z) ≤ a) (hA : a^2+a+1 = b*z) (hZ : Z = 1+a*b*V)
    (hw : W ≤ a*j) (hw0 : 0 < W) (hd : W^2 ∣ Z ∨ Z ∣ W^2)
    (hv : V ∣ W+j) (ht : 0 < t) (ht1 : V*(g+2)*W^2 = Z*j^2+t)
    (ht2 : r*j*t ≤ V*(2*m+10)*W^2) : r ≤ 8*m := by
  by_contra! h
  have hlt : 2*(2*m+10) < r := by omega
  have hV0 : 0 < V := by omega
  rcases hd with hd|hd
  · have hd' : W^2 ∣ t := (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (j^2))).mp
      (ht1 ▸ dvd_mul_left _ _ : W^2 ∣ Z*j^2+t)
    obtain ⟨k,hk⟩ := hd'
    have hcop : V.Coprime Z := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      apply Nat.dvd_one.mp
      apply (Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V Z) (a*b))).mp
      rw [← hZ]
      exact Nat.gcd_dvd_right _ _
    have hv' : V ∣ j^2+t := by
      have hd1 : V ∣ Z*j^2+t := by rw [← ht1];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      rw [hZ,show (1+a*b*V)*j^2+t = V*(a*b*j^2)+(j^2+t) by ring] at hd1
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd1
    have hv2 : V ∣ W^2+t := by
      obtain ⟨x,hx⟩ := hv
      have hd1 : V ∣ W^2+t+2*(W*j+j^2) := by
        rw [show W^2+t+2*(W*j+j^2) = (W+j)^2+(j^2+t) by ring,hx]
        exact dvd_add (dvd_pow (dvd_mul_right _ _) (by decide)) hv'
      exact (Nat.dvd_add_left (show V ∣ 2*(W*j+j^2) by
        rw [show 2*(W*j+j^2) = 2*j*(W+j) by ring,hx];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).mp hd1
    rw [hk,show W^2+W^2*k = W^2*(1+k) by ring] at hv2
    have hle := Nat.le_of_dvd (show 0 < 1+k by omega) ((hcop.of_dvd_right hd).dvd_of_dvd_mul_left hv2)
    have hlow : V*W^2 ≤ 2*t := by
      have hk0 : 0 < k := by by_contra! h0;rw [show k=0 by omega,mul_zero] at hk;omega
      linarith only [hk,Nat.mul_le_mul_right (W^2) (show V ≤ 2*k by omega)]
    linarith only [ht2,Nat.mul_le_mul_left (r*t) hj,Nat.mul_le_mul_left r hlow,
      Nat.mul_lt_mul_of_pos_right hlt (show 0 < V*W^2 by positivity)]
  · have hzt : Z ≤ t := Nat.le_of_dvd ht ((Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (show Z ∣ Z*j^2+t by rw [← ht1];exact dvd_mul_of_dvd_right hd _))
    have h1 : a^2*j ≤ a*b := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < z by omega)
      have h0 : j*z ≤ a := (Nat.le_mul_of_pos_left _ (show 0 < r by omega)).trans ha
      linarith only [Nat.mul_le_mul_left (a^2) h0,congrArg (fun x => a*x) hA,
        Nat.zero_le (a^2),Nat.zero_le a]
    have h2 : V*W^2 ≤ j*t := by
      linarith only [Nat.mul_le_mul_left V (Nat.pow_le_pow_left hw 2),
        Nat.mul_le_mul_right (V*j) h1,Nat.mul_le_mul_left j hzt,
        congrArg (fun x => j*x) hZ,hj]
    linarith only [ht2,Nat.mul_le_mul_left (2*m+10) h2,
      Nat.mul_lt_mul_of_pos_right (show 2*m+10 < r by omega) (show 0 < j*t by positivity)]
set_option maxHeartbeats 900000 in
lemma large_z {a b z m j W V r i f : ℕ}
    (hr : 200 ≤ r) (hrz : r ≤ 5*z) (hj : 0 < j) (hV : 6 ≤ V)
    (ha : r*(j*z) ≤ a) (hA : a^2+a+1 = b*z) (hzf : z ∣ row f)
    (hw : W ≤ a*j) (hi : W+(1+z)*j = a*j+i) (hi2 : 2 ≤ i)
    (hL : V*(W*z*(1+m)+b*(W*(a+1+z))) =
      V*(b*(a^2*j))+a*(W+j)) :
    200 ≤ z ∧ 14 ≤ f := by
  have hz : 40 ≤ z := by omega
  have ha0 : 0 < a := lt_of_lt_of_le (show 0 < r*(j*z) by positivity) ha
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hA;omega)
  have h1 : a*(W+j) ≤ V*b*j*z := by
    linarith only [Nat.mul_le_mul_left a hw,congrArg (fun x => j*x) hA,
      Nat.mul_le_mul_right (b*j*z) hV,Nat.zero_le (b*j*z),hj]
  have h2 : a*i ≤ (1+z)^2*j+j*z := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < V*b by positivity)
    linarith only [h1,hL,congrArg (fun x => V*b*(a+1+z)*x) hi,
      Nat.zero_le (V*W*z*(1+m)),Nat.zero_le (V*b*i),Nat.zero_le (V*b*z*i)]
  have hz' : 200 ≤ z := by
    by_contra! h
    linarith only [h2,Nat.mul_le_mul_left a hi2,ha,Nat.mul_le_mul_right (j*z) hr,
      Nat.mul_le_mul_right (j*z) h.le,Nat.mul_le_mul_left j hz,hj]
  refine ⟨hz',?_⟩
  have hf := Nat.le_of_dvd (show 0 < row f by unfold row;omega) hzf
  unfold row at hf
  by_contra! h
  nlinarith only [hf,hz',h]
lemma narrow {a b z m j W Z V r f : ℕ}
    (hz : 200 ≤ z) (hV : 6 ≤ V) (hf : 14 ≤ f)
    (ha : r*(j*z) ≤ a) (hA : a^2+a+1 = b*z) (hZ : Z = 1+a*b*V)
    (hw : W ≤ a*j) (hrf : r*(f*j) ≤ 2*m*z) (hzf : z ∣ row f)
    (hr0 : 0 < r) (hrm : r ≤ 8*m) (hbad : 10^14*m^5*z < r^7) :
    W^2 ≤ Z ∧ ∃ l : ℕ, 1 ≤ l ∧ 2*m ≤ l*r ∧ f*j ≤ l*z ∧
      90000000*l^5*z < r^2 ∧ 4000*j ≤ r ∧ j ≤ 2*l*z := by
  let l := 16*m/r
  have hl : 1 ≤ l := (Nat.le_div_iff_mul_le hr0).mpr (by omega)
  have hl1 : l*r ≤ 16*m := Nat.div_mul_le_self _ _
  have hl2 : 2*m ≤ l*r := by
    have h := Nat.mod_add_div (16*m) r
    rw [mul_comm r] at h
    unfold l
    have := Nat.mod_lt (16*m) hr0
    omega
  have hrf1 : f*j ≤ l*z := by
    apply Nat.le_of_mul_le_mul_left _ hr0
    linarith only [hrf,Nat.mul_le_mul_right z hl2]
  have hcost : 90000000*l^5*z < r^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r^5))
    linarith only [hbad,Nat.mul_le_mul_right z (Nat.pow_le_pow_left hl1 5),Nat.zero_le (m^5*z)]
  have hrow := Nat.le_of_dvd (show 0 < row f by unfold row;omega) hzf
  unfold row at hrow
  have hz3 : z ≤ 3*f^2 := by nlinarith only [hf,hrow]
  have hjr : 4000*j ≤ r := by
    have hz0 : 0 < z := by omega
    have hsq : (4000*j)^2 ≤ r^2 := by
      apply Nat.le_of_mul_le_mul_right _ hz0
      linarith only [Nat.mul_le_mul_right (j^2) hz3,Nat.pow_le_pow_left hrf1 2,
        Nat.mul_le_mul_right (z^2) (Nat.pow_le_pow_right hl (show 2 ≤ 5 by decide)),
        Nat.mul_le_mul_right z hcost.le,Nat.zero_le (l^5*z^2)]
    nlinarith only [hsq]
  refine ⟨?_,l,hl,hl2,hrf1,hcost,hjr,by linarith only [hrf1,Nat.mul_le_mul_right j hf,Nat.zero_le j]⟩
  have h1 : a^2*j^2 ≤ a*b := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < z by omega)
    have h2 : j^2*z ≤ a := by linarith only [ha,Nat.mul_le_mul_right (j*z) hjr,Nat.zero_le (j^2*z)]
    linarith only [Nat.mul_le_mul_left (a^2) h2,congrArg (fun x => a*x) hA,
      Nat.zero_le (a^2),Nat.zero_le a]
  linarith only [hZ,Nat.pow_le_pow_left hw 2,h1,Nat.mul_le_mul_left (a*b) hV,
    Nat.zero_le (a*b)]
set_option maxHeartbeats 2500000 in
lemma growth {a b z m j W Z V q w e f : ℕ}
    (h10 : 10 ≤ a) (hb7 : 7 ≤ b) (hm3 : 3 ≤ m) (hm' : m ≤ b)
    (hz0 : 0 < z) (hza : z < a) (hZ : 2*a*b ≤ Z) (hz : row a = b*z)
    (he : W*z*(row b+m)*Z = (W+j)*a^2*b*Z+W*z*(row b+m))
    (hZV : Z = 1+a*b*V) (hV6 : 6 ≤ V) (hw0 : 0 < W)
    (hj : 0 < j) (haj : a*j ≤ 2*W) (hn : ¬ j ∣ W)
    (pq : Nat.Prime q) (hpw : W = q^w) (hpz : Z = q^e)
    (oa : Odd a) (oz : Odd z) (ow : Odd W) (oj : Odd j)
    (h3a : ¬3 ∣ a) (h3b : 3 ∣ b-1) (h3m : 3 ∣ m) (h3w : 3 ∣ W-1)
    (h3v : 3 ∣ V) (hev : Even V) (hcop : a.Coprime z)
    (hdc : a ∣ row b+m) (haf : a*f = 1+z+(1+m)*z^2) (hzf : z ∣ row f) :
    b^7 ≤ 3^7*10^14*W^7*m^5*z := by
  apply norm_scaling h10 hz0 hm3 (by decide) hz hj haj
  intro r hr0 hr
  by_contra! hbad
  have hr200 : 200 ≤ r := by
    by_contra! h
    have h1 : 200^7 ≤ 10^14*m^5*z := le_trans (by decide : 200^7 ≤ 10^14*3^5*1)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm3 5)) hz0)
    exact hbad.not_ge ((Nat.pow_le_pow_left h.le 7).trans h1)
  have hbad1 : 10^6*m^5*z < r^7 := lt_of_le_of_lt
    (Nat.mul_le_mul_right z (Nat.mul_le_mul_right (m^5) (by decide))) hbad
  obtain ⟨_,_,hm4,hrz,hjW,hwj⟩ := scaled_inputs h10 hb7 hz0 hza hm3 hm'
    hZ hz he hj haj hn hr hbad1
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hW : r*j^2*z ≤ 2*W := by linarith only [Nat.mul_le_mul_right j hr,haj]
  have hcancel : (W+j)*Z*a = W*z*(row b+m)*V := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a*b by positivity)
    linarith only [he,congrArg (fun x => W*z*(row b+m)*x) hZV]
  have hvz : V.Coprime Z := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V Z) (a*b))).mp
    rw [← hZV];exact Nat.gcd_dvd_right _ _
  have hv : V ∣ W+j := by
    obtain ⟨k,hk⟩ := hdc
    apply hvz.dvd_of_dvd_mul_right
    refine ⟨W*z*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_right ha0
    rw [hcancel,hk];ring
  have hdivz : z ∣ q^e*(W+j) := by
    rw [← hpz,mul_comm]
    apply hcop.symm.dvd_of_dvd_mul_right
    rw [hcancel];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hL : V*(W*z*(1+m)+b*(W*(a+1+z))) = V*(b*(a^2*j))+a*(W+j) := by
    rw [hZV] at hcancel
    unfold row at hcancel hz
    linarith only [hcancel,congrArg (fun x => V*W*b*x) hz]
  have ⟨_,hu,hl⟩ := norm_gap hb7 hm3 hm' hz0 hza hZ hz he
  have hi0 : a*j ≤ W+(1+z)*j := by
    by_contra! h
    have h1 : r^2 ≤ 2*m := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < j*z^2 by positivity)
      linarith only [hl h,Nat.pow_le_pow_left hr 2,Nat.mul_le_mul_left (r^2*z^2)
        (show j ≤ j^2 by nlinarith only [hj])]
    omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hi0
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hwj
  have hDi : (1+z)*j = D+i := by omega
  have hi2 : 2 ≤ i := by
    have hn0 : i ≠ 0 := by
      intro h
      rw [h,add_zero] at hi
      exact hn ((Nat.dvd_add_left (dvd_mul_left j (1+z))).mp (by rw [hi];exact dvd_mul_left _ _))
    obtain ⟨g,hg⟩ : Odd (W+(1+z)*j) := ow.add_even ((odd_one.add_odd oz).mul_right _)
    obtain ⟨k,hk⟩ := oa.mul oj
    omega
  have hri : r*i ≤ 5*z := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a*j*z by positivity)
    rw [hi] at hu
    linarith only [hu,Nat.mul_le_mul_right (a*i) hr,Nat.mul_le_mul_right (z^2) hwj]
  have hrf : r*(f*j) ≤ 2*m*z := by
    apply Nat.le_of_mul_le_mul_right _ hz0
    linarith only [Nat.mul_le_mul_right f hr,haf,Nat.mul_le_mul_right (z^2) hm3,
      show z ≤ z^2 by nlinarith only [hz0],hz0]
  have hff : 4*z^2 ≤ a*f := by
    linarith only [haf,Nat.mul_le_mul_right (z^2) hm3,hz0]
  have hg : z ∣ a+f+1 := by
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨b+1+(1+m)*z,?_⟩
    unfold row at hz
    linarith only [hz,haf]
  unfold row at hz
  have ⟨hz',hf'⟩ := large_z hr200 hrz hj hV6 hr hz hzf hwj hi hi2 hL
  obtain ⟨g,hg'⟩ := hg
  obtain ⟨t,ht,ht1,ht2⟩ := envelope hr200 hz' hj hV6 hf' hr hz hZV hD hDi hri hff hrf hg'
  have hd : W^2 ∣ Z ∨ Z ∣ W^2 := by
    rw [hpw,hpz,← pow_mul]
    exact (le_total (w*2) e).imp (pow_dvd_pow q) (pow_dvd_pow q)
  have hrm := ratio_bound hr200 hz' hj hV6 hm3 hr hz hZV hwj hw0 hd hv ht ht1 ht2
  obtain ⟨hwz,l,hl0,hl2,hfj,hcost,hjr,hjz⟩ :=
    narrow hz' hV6 hf' hr hz hZV hwj hrf hzf hr0 hrm hbad
  have hWZ : W^2 ∣ Z := by
    rw [hpw,hpz,← pow_mul] at hwz ⊢
    exact pow_dvd_pow q ((Nat.pow_le_pow_iff_right pq.one_lt).mp hwz)
  have hd1 : W ∣ z*(b^2+b+(1+m)) := by
    apply Nat.dvd_of_mul_dvd_mul_left hw0
    rw [show W*(z*(b^2+b+(1+m))) = W*z*(row b+m) by unfold row;ring,← pow_two]
    apply dvd_trans hWZ
    apply (Nat.dvd_add_right (dvd_mul_left Z ((W+j)*a^2*b))).mp
    rw [← he];exact dvd_mul_left _ _
  have hd2 : z ∣ W*(W+j) := by
    have hsmall : q^(z.factorization q) ∣ W := by
      rw [hpw]
      have hle : z ≤ W := by
        linarith only [hW,Nat.mul_le_mul_right (j^2*z) hr200,
          Nat.le_mul_of_pos_left z (show 0 < j^2 by positivity),hz0]
      rw [hpw] at hle
      exact pow_dvd_pow q ((Nat.pow_le_pow_iff_right pq.one_lt).mp
        ((Nat.le_of_dvd hz0 (Nat.ordProj_dvd z q)).trans hle))
    have hdiv : z / q^(z.factorization q) ∣ W+j :=
      ((coprime_div_pow_factorization pq hz0.ne').pow_right e).dvd_of_dvd_mul_left
        ((Nat.div_dvd_of_dvd (Nat.ordProj_dvd z q)).trans hdivz)
    have hx := Nat.mul_dvd_mul hsmall hdiv
    rwa [show q^(z.factorization q) * (z/q^(z.factorization q)) = z from
      Nat.mul_div_cancel' (Nat.ordProj_dvd z q)] at hx
  have h3vj : 3 ∣ W+j := h3v.trans hv
  have hjz0 : Odd ((j : ℤ)*z) := by
    obtain ⟨k,hk⟩ := oj.mul oz
    exact ⟨k,by exact_mod_cast hk⟩
  have hev' : Even (V : ℤ) := by
    obtain ⟨k,hk⟩ := hev
    exact ⟨k,by exact_mod_cast hk⟩
  have hdl : 1+m ≤ l*r := by omega
  have hw' : 1 ≤ W := hw0
  zify [show 1 ≤ b by omega,hw'] at h3b h3w
  apply integer_step (a:=a) (b:=b) (z:=z) (j:=j) (W:=W) (V:=V) (r:=r) (d:=(1:ℤ)+m)
    (l:=l) (D:=D) (i:=i) (f:=f) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by exact_mod_cast hz) (by exact_mod_cast hwj)
    (by exact_mod_cast hr) (by exact_mod_cast hdl) (by exact_mod_cast hL)
    (by exact_mod_cast hW) (by exact_mod_cast hD) (by exact_mod_cast hDi)
    (by exact_mod_cast haf) (by omega) (by exact_mod_cast (show z ∣ a+f+1 from ⟨g,hg'⟩)) (by exact_mod_cast hd1)
    (by exact_mod_cast hd2) (by exact_mod_cast h3a) h3b (by simpa using
      (show (3:ℤ) ∣ m by exact_mod_cast h3m)) h3w (by exact_mod_cast h3vj) hjz0 hev'
    (by omega) (by exact_mod_cast hri) (by omega) (by exact_mod_cast hfj)
    (by exact_mod_cast hcost) (by exact_mod_cast hjr) (by exact_mod_cast hjz)
end ReturnChain

/-- A chain through both cubic rows cannot supply c in a counterexample. -/
theorem Data.chain_closed (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hA : b ∣ row a) (hB : c ∣ row b) (hS : b ∣ sig (q^e)) :
    False := by
  obtain ⟨z,hz⟩ := hA
  obtain ⟨m,hm⟩ := hB
  have hA : b ∣ row a := ⟨z,hz⟩
  have hB : c ∣ row b := ⟨m,hm⟩
  have hq := d.large_q bad
  have h10 : 10 ≤ a := by
    by_contra hh
    exact bad (d.from_A_to_B hA hB hS (fun h => (hh h).elim))
  have h5 : 5*a ≤ b := by
    by_contra hh
    exact bad (d.from_A_to_B hA hB hS (fun _ h => (hh h).elim))
  obtain ⟨hat,_,_,has,_⟩ := d.chain bad hA hB hS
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
  have hm3 : 3 ∣ m := by
    rw [hm] at h3B
    have hc := d.bc
    have hn : ¬ 3 ∣ c := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pc).mp h
      omega
    exact ((show Nat.Prime 3 by decide).dvd_mul.mp h3B).resolve_left hn
  have h3m : 3 ≤ m := by
    exact Nat.le_of_dvd ((row_odd d.ob).of_dvd_nat (show m ∣ row b from
      ⟨_,hm.trans (mul_comm _ _)⟩)).pos hm3
  have hoz : Odd z := (row_odd d.oa).of_dvd_nat ⟨_,hz.trans (mul_comm _ _)⟩
  have hza : z < a := by
    unfold row at hz
    by_contra! h
    nlinarith [Nat.mul_le_mul h5 h]
  have he' : W*z*(row b+m)*q^(e+1) = (W+j)*a^2*b*q^(e+1)+W*z*(row b+m) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos d.pb.pos d.pc.pos)
    rw [hz,hm] at he
    rw [hm]
    linarith only [he]
  have how : Odd W := d.oq.mul d.oq.pow
  have hm' : m ≤ b := by
    unfold row at hm
    by_contra! h'
    nlinarith [Nat.mul_le_mul (show b+1 ≤ c by omega) (show b+1 ≤ m by omega)]
  have hnd : ¬j ∣ W := by
    intro h
    have hcop := (d.pq.coprime_iff_not_dvd.mpr hn).symm
    have h1 : j = 1 := Nat.dvd_one.mp
      (((hcop.mul_right (hcop.pow_right ((sig s).factorization q))).dvd_of_dvd_mul_left)
        (show j ∣ W*1 by simpa))
    omega
  obtain ⟨v,hv⟩ :=
    ((Nat.coprime_primes d.pa d.pb).mpr d.ab.ne).mul_dvd_of_dvd_of_dvd has hS
  have hv0 : 0 < v := by
    by_contra! h
    have := sig_pos (pow_pos d.pq.pos e)
    rw [hv,show v = 0 by omega,mul_zero] at this
    omega
  have hZV : q^(e+1) = 1+a*b*(v*(q-1)) := by rw [← d.geom,hv];ring
  have hV : 6 ≤ v*(q-1) :=
    le_trans (show 6 ≤ q-1 by omega) (Nat.le_mul_of_pos_left _ hv0)
  have hpw : W = q^((sig s).factorization q+1) := by rw [pow_succ']
  have hC := (d.middle_return bad hB).2
  have hcop := d.pa.coprime_iff_not_dvd.mpr (fun h => hza.not_ge (Nat.le_of_dvd hoz.pos h))
  have hdc : a ∣ row b+m := by
    have h2 : 2*((c+1)/2) = c+1 := by obtain ⟨k,h⟩ := d.oc;omega
    rw [hm,show c*m+m = 2*((c+1)/2)*m by rw [h2];ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hC _) _
  obtain ⟨f,_,haf,hzf⟩ := cross_input d.pa hz hdc
  have h3a : ¬3 ∣ a := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) d.pa).mp h
    omega
  have h3q := d.q_mod_three bad
  have h3W : 3 ∣ W-1 := by
    have hq1 : 1 ≡ q [MOD 3] := (Nat.modEq_iff_dvd' (show 1 ≤ q by omega)).mpr h3q
    apply (Nat.modEq_iff_dvd' (show 1 ≤ W by omega)).mp
    rw [hpw]
    simpa using hq1.pow ((sig s).factorization q+1)
  have hev : Even (v*(q-1)) := by
    obtain ⟨k,hk⟩ := d.oq
    exact Even.mul_left (show Even (q-1) from ⟨k,by omega⟩) _
  have hg := ReturnChain.growth h10 hb h3m hm' hoz.pos hza hZ hz he' hZV hV hw hj haj hnd
    d.pq hpw rfl d.oa hoz how ho h3a h3 hm3 h3W (dvd_mul_of_dvd_right h3q v) hev
    hcop hdc haf hzf
  have hw1 : W ≤ 2*q*s := by
    have hl : tailQ q s ≤ 2*s :=
      (Nat.le_of_dvd (sig_pos d.ps) (Nat.ordProj_dvd _ _)).trans d.size_sig.le
    unfold W weight
    linarith only [Nat.mul_le_mul_left q hl]
  have hlim := scaling_bound h10 hab hz hm hw1 hg
  have hk : 6*11^5*3^7*10^14 ≤ 5*10^5*q^21 :=
    le_trans (by decide : 6*11^5*3^7*10^14 ≤ 5*10^5*7^21)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 21))
  apply bad
  unfold Bound
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (5*10^5))
  linarith only [hlim,Nat.mul_le_mul_right (128*a^2*b^2*q^7*s^7) hk]

theorem Data.middle_square (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hB : c ∣ row b) : b^2 ∣ sig (q^e) ∧ ¬ b ∣ row a := by
  obtain ⟨_,hnb,hb,_⟩ := d.row_precise bad hB
  have ht : ¬ b ∣ row a := fun hA => d.chain_closed bad hA hB hb
  have hd := d.b_input hB
  rw [mul_assoc] at hd
  exact ⟨(((d.pb.coprime_iff_not_dvd.mpr hnb).mul_right
    (d.pb.coprime_iff_not_dvd.mpr ht)).pow_left 2).dvd_of_dvd_mul_right hd,ht⟩

end RedBOneOutsideHighValuationAux
