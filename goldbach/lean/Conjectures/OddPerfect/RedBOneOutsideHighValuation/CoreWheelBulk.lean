import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid0
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid1
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid2
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourB
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreGridUp01
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreOrbit2
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CorePadOuter7
import Mathlib.Tactic.NormNum.Prime

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Supply

variable {s q G m k Q H : ℕ} {D I : Finset ℕ}

lemma Small.part (d : Small s q G) (hs : D ⊆ s.primeFactors) :
    (∏ p ∈ D, charge s q p) ∣ G := by
  rw [d.prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hs

lemma Small.tail_count (d : Small s q G) (hs : D ⊆ s.primeFactors)
    (hn : ∀ p ∈ D, charge s q p ≠ 1)
    (hc : ∀ r ∈ s.primeFactors, r < m → r ∈ I ∧ s.factorization r ≤ k)
    (hm : 0 < m) (hq : Q ≤ q) (hw : 2^60 ≤ Q^3*m^(H+1)) :
    D.card ≤ I.card*k+H := by
  let A := D.filter (fun p => charge s q p < m)
  let B := D.filter (fun p => ¬ charge s q p < m)
  let C := fun r : ℕ => D.filter (fun p => r.Prime ∧ r < m ∧ r ∣ charge s q p)
  have hA : A ⊆ I.biUnion C := by
    intro p hp
    obtain ⟨hp',hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (hn p hp')
    have ht := hd.trans (Finset.dvd_prod_of_mem (charge s q) hp')
    have hu := ht.trans ((d.part hs).trans d.hgs)
    have hh := Nat.mem_primeFactors.mpr ⟨hr,hu,d.ps.ne'⟩
    have hv := (Nat.le_of_dvd (charge_pos q (hs hp')) hd).trans_lt hl
    exact Finset.mem_biUnion.mpr ⟨r,(hc r hh hv).1,Finset.mem_filter.mpr ⟨hp',hr,hv,hd⟩⟩
  have hC (r : ℕ) (_ : r ∈ I) : (C r).card ≤ k := by
    rcases (C r).eq_empty_or_nonempty with he|⟨p,hp⟩
    · simp [he]
    obtain ⟨hp',hr,hl,hd⟩ := Finset.mem_filter.mp hp
    have ht := hd.trans (Finset.dvd_prod_of_mem (charge s q) hp')
    have hu := ht.trans ((d.part hs).trans d.hgs)
    have hh := Nat.mem_primeFactors.mpr ⟨hr,hu,d.ps.ne'⟩
    have hv : r^(C r).card ∣ s := by
      rw [← Finset.prod_const]
      refine (Finset.prod_dvd_prod_of_dvd _ (charge s q)
        (fun x hx => (Finset.mem_filter.mp hx).2.2.2)).trans ?_
      exact (d.part ((Finset.filter_subset _ _).trans hs)).trans d.hgs
    have ht' := (Nat.factorization_le_iff_dvd (pow_ne_zero (C r).card hr.ne_zero) d.ps.ne').mpr hv
    have hu' := Finsupp.le_def.mp ht' r
    rw [hr.factorization_pow,Finsupp.single_eq_same] at hu'
    exact hu'.trans (hc r hh hl).2
  have hB : B.card ≤ H := by
    by_contra! h
    have hu : m^B.card ≤ ∏ p ∈ B, charge s q p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
    have hv : m^B.card ≤ G := hu.trans
      (Nat.le_of_dvd d.hg (d.part ((Finset.filter_subset _ _).trans hs)))
    exact d.low.not_ge (hw.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hq _)
      ((Nat.pow_le_pow_right hm (show H+1 ≤ B.card from h)).trans hv)))
  have ha := (Finset.card_le_card hA).trans (Finset.card_biUnion_le_card_mul I C k hC)
  have ht : A.card+B.card=D.card := Finset.card_filter_add_card_filter_not _
  rw [← ht]
  exact Nat.add_le_add ha hB

set_option maxHeartbeats 1500000 in
lemma Small.large_rate (d : Small s q G) (ho : Odd s) (oq : Odd q)
    (hs : D ⊆ s.primeFactors) (hl : ∀ p ∈ D, m ≤ p)
    (hc : ∀ r ∈ s.primeFactors, r < m → r ∈ I ∧ s.factorization r ≤ k)
    (hm : 43 ≤ m) (hq : Q ≤ q) (hw : 2^60 ≤ Q^3*m^(H+1)) :
    (∏ p ∈ D, rate s p) ≤
      ((m:ℚ)/(m-2))*((m:ℚ)/(m-2))*((m:ℚ)/(m-1))^(I.card*k+H) := by
  let U := D.filter (fun p => charge s q p=1)
  let J := D.filter (fun p => ¬ charge s q p=1)
  have hi : U ⊆ D := Finset.filter_subset _ _
  have hj : J ⊆ D := Finset.filter_subset _ _
  have hi' (p : ℕ) (hp : p ∈ U) : charge s q p=1 := (Finset.mem_filter.mp hp).2
  have h2 : (∏ p ∈ U.filter (fun p => s.factorization p=2), rate s p) ≤ (m:ℚ)/(m-2) := by
    refine pure_bound d ho oq (k:=2) (.inl rfl) hm ?_
    intro p hp
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hp
    exact ⟨hs (hi hr),hl _ (hi hr),he,hi' _ hr⟩
  have h4 : (∏ p ∈ U.filter (fun p => ¬s.factorization p=2), rate s p) ≤ (m:ℚ)/(m-2) := by
    refine pure_bound d ho oq (k:=4) (.inr rfl) hm ?_
    intro p hp
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hp
    exact ⟨hs (hi hr),hl _ (hi hr),(d.even _ (hs (hi hr))).resolve_left he,hi' _ hr⟩
  have h43 : (43:ℚ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m:ℚ)-1 := by linarith
  have hm2 : 0 < (m:ℚ)-2 := by linarith
  have hI : (∏ p ∈ U, rate s p) ≤ (m:ℚ)/(m-2)*((m:ℚ)/(m-2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not U (fun p => s.factorization p=2)]
    exact mul_le_mul h2 h4 (Finset.prod_nonneg (fun p _ => rate_nonneg s p)) (by positivity)
  have h5 := d.tail_count (hj.trans hs) (fun _ hp => (Finset.mem_filter.mp hp).2) hc
    (by omega) hq hw
  have hJ : (∏ p ∈ J, rate s p) ≤ ((m:ℚ)/(m-1))^(I.card*k+H) := by
    calc
      _ ≤ ∏ _p ∈ J, ((m:ℚ)/(m-1)) := by
        refine Finset.prod_le_prod₀ (fun x _ => rate_nonneg s x) ?_
        intro p hp
        have h59 : (m:ℚ) ≤ p := by exact_mod_cast hl p (hj hp)
        refine (rate_bound d (hs (hj hp))).trans ?_
        rw [div_le_div_iff₀ (by linarith) hm1]
        linarith
      _ = _ := Finset.prod_const _
      _ ≤ ((m:ℚ)/(m-1))^(I.card*k+H) :=
        pow_le_pow_right₀ (by rw [le_div_iff₀ hm1];linarith) h5
  rw [← Finset.prod_filter_mul_prod_filter_not D (fun p => charge s q p=1)]
  exact mul_le_mul hI hJ (Finset.prod_nonneg (fun p _ => rate_nonneg s p)) (by positivity)

end Supply

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Supply

variable {s q G p a : ℕ} {D : Finset ℕ}

private lemma cycle_member (d : Small s q G) {k : ℕ} (hk : 0 < k)
    (he : s.factorization p=k) (hp : p.Prime) : p ∈ s.primeFactors := by
  have h := Nat.ordProj_dvd s p
  rw [he] at h
  exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ hk.ne').trans h,d.ps.ne'⟩


set_option maxHeartbeats 1600000 in
lemma Small.no_cycle (d : Small s q G) (h : q*sig s ≤ 2*(q-1)*s) : ¬Cycle s q := by
  rintro ⟨hq,h3,h7,h11,ht⟩
  have hp : (0:ℚ) < s := by exact_mod_cast d.ps
  have h3' : rate s 3 = 121/81 := by
    unfold rate
    rw [h3,sig_pp (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  have h7' : rate s 7 = 57/49 := by
    unfold rate
    rw [h7,sig_pp (by decide : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h11' : rate s 11 = 133/121 := by
    unfold rate
    rw [h11,sig_pp (by decide : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  rcases hq with rfl|rfl
  · have hs : ({3,7,11} : Finset ℕ) ⊆ s.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact cycle_member d (by decide) h3 (by decide)
      · exact cycle_member d (by decide) h7 (by decide)
      exact cycle_member d (by decide) h11 (by decide)
    have hr := rate_mono hs
    rw [prod_rate d.ps,le_div_iff₀ hp] at hr
    have hq' : 19*(sig s : ℚ) ≤ 36*s := by
      change 19*sig s ≤ 36*s at h
      exact_mod_cast h
    have he : (∏ p ∈ ({3,7,11}:Finset ℕ), rate s p) = 121/81*(57/49*(133/121)) := by
      simp [h3',h7',h11']
    rw [he] at hr
    linarith
  have h19 := ht.resolve_left (by decide)
  have h19' : rate s 19 = 381/361 := by
    unfold rate
    rw [h19,sig_pp (by decide : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have hs : ({3,7,11,19} : Finset ℕ) ⊆ s.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact cycle_member d (by decide) h3 (by decide)
    · exact cycle_member d (by decide) h7 (by decide)
    · exact cycle_member d (by decide) h11 (by decide)
    exact cycle_member d (by decide) h19 (by decide)
  have hr := rate_mono hs
  rw [prod_rate d.ps,le_div_iff₀ hp] at hr
  have hq' : 127*(sig s : ℚ) ≤ 252*s := by
    change 127*sig s ≤ 252*s at h
    exact_mod_cast h
  have he : (∏ p ∈ ({3,7,11,19}:Finset ℕ), rate s p) =
      121/81*(57/49*(133/121*(381/361))) := by
    simp [h3',h7',h11',h19']
  rw [he] at hr
  linarith

private def pairRate (p : ℕ) : ℚ := ((p:ℚ)^2+p+1)/(p:ℚ)^2

private lemma small_rate {I : Finset ℕ} (hi : ∀ p ∈ I, p.Prime)
    (hs : ∀ p ∈ D, p ∈ I ∧ s.factorization p=2) :
    (∏ p ∈ D, rate s p) ≤ ∏ p ∈ I, pairRate p := by
  have hu : D ⊆ I := fun p hp => (hs p hp).1
  have he : (∏ p ∈ D, rate s p) = ∏ p ∈ D, pairRate p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    unfold rate pairRate
    rw [(hs _ hp).2,sig_pp (hi p (hu hp))]
    simp [Finset.sum_range_succ]
    ring
  rw [he]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ hu
    (fun p _ => by unfold pairRate;positivity) (fun p hp _ => ?_)
  have h := (hi p hp).pos
  unfold pairRate
  rw [le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ (p:ℚ) by positivity]

private lemma low_impossible {A Q : ℕ} {x : ℚ}
    (ha : A ≤ a) (hq : Q ≤ q) (ha0 : 0 < A) (hq0 : 1 < Q) (hs : 0 < s)
    (h : 4*a*(q-1)*s ≤ (2*a+5)*q*sig s)
    (hv : (∏ p ∈ s.primeFactors, rate s p) ≤ x)
    (hc : (2*(A:ℚ)+5)*Q*x < 4*A*(Q-1:ℚ)) : False := by
  rw [prod_rate hs] at hv
  have hs' : (0:ℚ) < s := by exact_mod_cast hs
  rw [div_le_iff₀ hs'] at hv
  have h1 : 4*(a:ℚ)*(q-1:ℚ)*s ≤ (2*(a:ℚ)+5)*q*sig s := by
    generalize sig s = v at h ⊢
    have ht := (Nat.cast_le (α:=ℚ)).mpr h
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at ht
    exact ht
  have ha' : (A:ℚ) ≤ a := by exact_mod_cast ha
  have hq' : (Q:ℚ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℚ) < A := by exact_mod_cast ha0
  have hQ : (1:ℚ) < Q := by exact_mod_cast hq0
  have hx : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_left _ hs'
    exact (by positivity : 0 ≤ (sig s:ℚ)).trans hv
  have hu := mul_le_mul_of_nonneg_left hv (show 0 ≤ (2*(a:ℚ)+5)*q by positivity)
  have hp' : (0:ℚ) < a := hp.trans_le ha'
  have hq'' : (0:ℚ) < q := by linarith
  linarith only [mul_le_mul_of_nonneg_left (h1.trans hu) (show 0 ≤ (A:ℚ)*Q by positivity),
    mul_lt_mul_of_pos_right hc (show 0 < (a:ℚ)*q*s by positivity),
    mul_le_mul_of_nonneg_right ha' (show 0 ≤ 5*(Q:ℚ)*q*x*s by positivity),
    mul_le_mul_of_nonneg_right hq' (show 0 ≤ 4*(A:ℚ)*a*s by positivity)]


private lemma Small.split_rates (d : Small s q G) {m A Q : ℕ} {x y : ℚ}
    (hsa : ∀ p ∈ s.primeFactors, p < a)
    (hl : 4*a*(q-1)*s ≤ (2*a+5)*q*sig s) (ha : A ≤ a) (hq : Q ≤ q)
    (ha0 : 0 < A) (hq0 : 1 < Q) (hm : 0 < m)
    (hs : (∏ p ∈ s.primeFactors.filter (fun p => p < m), rate s p) ≤ x)
    (ht : (∏ p ∈ s.primeFactors.filter (fun p => ¬ p < m), rate s p) ≤ y)
    (h1 : (2*(A:ℚ)+5)*Q*x < 4*A*(Q-1:ℚ))
    (h2 : (2*(m:ℚ)+5)*Q*(x*y) < 4*m*(Q-1:ℚ)) : False := by
  let D := s.primeFactors.filter (fun p => p < m)
  let E := s.primeFactors.filter (fun p => ¬ p < m)
  have hr : (∏ p ∈ s.primeFactors, rate s p) =
      (∏ p ∈ D, rate s p)*(∏ p ∈ E, rate s p) :=
    (Finset.prod_filter_mul_prod_filter_not _ (fun p => p < m) _).symm
  rcases lt_or_ge a m with ha'|ha'
  · have he : E=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp',hbp⟩ := Finset.mem_filter.mp hp
      exact hbp ((hsa p hp').trans ha')
    rw [he,Finset.prod_empty,mul_one] at hr
    exact low_impossible ha hq ha0 hq0 d.ps hl (hr.trans_le hs) h1
  have hv : (∏ p ∈ s.primeFactors, rate s p) ≤ x*y := by
    rw [hr]
    exact mul_le_mul hs ht (Finset.prod_nonneg fun p _ => rate_nonneg s p)
      ((Finset.prod_nonneg fun p _ => rate_nonneg s p).trans hs)
  exact low_impossible ha' hq hm hq0 d.ps hl hv h2

set_option maxHeartbeats 3000000 in
lemma Small.impossible (d : Small s q G) (ho : Odd s) (oq : Odd q) (ha : 11 ≤ a)
    (haq : q < a) (hsa : ∀ p ∈ s.primeFactors, p < a)
    (hl : 4*a*(q-1)*s ≤ (2*a+5)*q*sig s)
    (hh : q*sig s ≤ 2*(q-1)*s) : False := by
  have hn := d.no_cycle hh
  by_cases hx : Special q
  · let D := s.primeFactors.filter (fun p => p < 97)
    let E := s.primeFactors.filter (fun p => ¬ p < 97)
    have hD (p : ℕ) (hp : p ∈ D) :
        (q=13 ∧ p=3 ∧ s.factorization p=2) ∨
        ((q=61 ∨ q=97) ∧ (p=3 ∨ p=13 ∨ p=61) ∧ s.factorization p=2) := by
      rcases d.locate97 ho hx (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 with h|h|h|h
      · exact .inl h
      · exact .inr h
      · exact (h.1.2 hx).elim
      exact (hn h).elim
    have ha' : 13 ≤ q := by unfold Special at hx;omega
    have hc (p : ℕ) (hp : p ∈ D) : p ∈ ({3,13,61}:Finset ℕ) ∧ s.factorization p=2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases hD p hp with h|h
      · exact ⟨.inl h.2.1,h.2.2⟩
      exact h.2
    have hE : (∏ p ∈ E, rate s p) ≤ 12054/10000 := by
      refine (d.large_rate ho oq (m:=97) (D:=E) (I:={3,13,61}) (k:=2) (H:=8)
        (Finset.filter_subset _ _) (fun _ hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
        (fun r hr hh => ?_) (by decide) ha' (by decide)).trans ?_
      · have hv := hc r (Finset.mem_filter.mpr ⟨hr,hh⟩)
        exact ⟨hv.1,hv.2.le⟩
      rw [show ({3,13,61}:Finset ℕ).card=3 by decide]
      norm_num
    by_cases h13 : q=13
    · have h1 : (∏ p ∈ D, rate s p) ≤ 13/9 := by
        refine (small_rate (I:={3}) (by decide) ?_).trans (by norm_num [pairRate])
        intro p hp
        rcases hD p hp with h|h
        · exact ⟨Finset.mem_singleton.mpr h.2.1,h.2.2⟩
        have := h.1;omega
      exact d.split_rates (m:=97) hsa hl (by omega : 13 ≤ a) ha' (by decide)
        (by decide) (by decide) h1 hE (by norm_num) (by norm_num)
    have h1 : (∏ p ∈ D, rate s p) ≤ 13/9*(183/169*(3783/3721)) := by
      exact (small_rate (I:={3,13,61}) (by decide) hc).trans (by norm_num [pairRate])
    have h61 : 61 ≤ q := by unfold Special at hx;omega
    exact d.split_rates (m:=97) hsa hl (by omega : 61 ≤ a) h61 (by decide)
      (by decide) (by decide) h1 hE (by norm_num) (by norm_num)
  let D := s.primeFactors.filter (fun p => p < 43)
  let E := s.primeFactors.filter (fun p => ¬ p < 43)
  have hD (p : ℕ) (hp : p ∈ D) : 31 ≤ q ∧ p=lone q ∧ 5 ≤ p := by
    rcases d.locate43 ho (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 with h|h|h|h
    · exact (hx (.inl h.1)).elim
    · exact (hx (.inr h.1)).elim
    · exact ⟨h.1.1,h.2⟩
    exact (hn h).elim
  by_cases hq : 31 ≤ q
  · have hE : (∏ p ∈ E, rate s p) ≤ 146/100 := by
      refine (d.large_rate ho oq (m:=43) (D:=E) (I:={lone q}) (k:=4) (H:=8)
        (Finset.filter_subset _ _) (fun _ hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
        (fun r hr hh => ?_) (by decide) hq (by decide)).trans ?_
      · have hv := hD r (Finset.mem_filter.mpr ⟨hr,hh⟩)
        exact ⟨Finset.mem_singleton.mpr hv.2.1,by have := d.even r hr;omega⟩
      rw [Finset.card_singleton]
      norm_num
    have h1 : (∏ p ∈ D, rate s p) ≤ 5/4 := by
      rcases D.eq_empty_or_nonempty with he|⟨p,hp⟩
      · rw [he,Finset.prod_empty];norm_num
      have h5 : (5:ℚ) ≤ p := by exact_mod_cast (hD p hp).2.2
      have he : D={p} := by
        ext r
        rw [Finset.mem_singleton]
        exact ⟨fun hr => (hD r hr).2.1.trans (hD p hp).2.1.symm,fun h => h.symm ▸ hp⟩
      rw [he,Finset.prod_singleton]
      refine (rate_bound d (Finset.mem_filter.mp hp).1).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact d.split_rates (m:=43) hsa hl (by omega : 31 ≤ a) hq (by decide)
      (by decide) (by decide) h1 hE (by norm_num) (by norm_num)
  have hE : (∏ p ∈ E, rate s p) ≤ 136/100 := by
    refine (d.large_rate ho oq (m:=43) (D:=E) (I:=∅) (k:=0) (H:=9)
      (Finset.filter_subset _ _) (fun _ hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun r hr hh => ?_) (by decide) d.hq (by decide)).trans ?_
    · exact (hq (hD r (Finset.mem_filter.mpr ⟨hr,hh⟩)).1).elim
    rw [Finset.card_empty]
    norm_num
  have h1 : (∏ p ∈ D, rate s p) ≤ 1 := by
    have ht : D=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      exact hq (hD p hp).1
    exact le_of_eq (by rw [ht,Finset.prod_empty])
  exact d.split_rates (m:=43) hsa hl ha d.hq (by decide)
    (by decide) (by decide) h1 hE (by norm_num) (by norm_num)

end Supply

set_option maxHeartbeats 1500000 in
lemma Empty.Budget.large60 {a b c q e s α β i L G j : ℕ} (u : Empty.Budget a b q s α β i L G j)
    (d : Data a b c q e s) (h3 : 3 ∣ q-1) : 2^60 ≤ q^3*G := by
  by_contra! h
  have h2 : 2 ∣ q-1 := by obtain ⟨k,hk⟩ := d.oq;exact ⟨k,by omega⟩
  have h6 : 6 ∣ q-1 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have hp : G = ∏ p ∈ s.primeFactors, Supply.charge s q p := by
    let f := fun p : ℕ => sig (p^s.factorization p)
    have hf : ∀ p ∈ s.primeFactors, f p ≠ 0 := fun p hp =>
      (sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
    have hs : sig s = ∏ p ∈ s.primeFactors, f p := by
      have h' := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
        (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma d.ps.ne'
      rw [Nat.prod_factorization_eq_prod_primeFactors] at h'
      simpa [sig, f, ArithmeticFunction.sigma_one_apply] using h'
    have ht : tailQ q s = ∏ p ∈ s.primeFactors, q^((f p).factorization q) := by
      unfold tailQ
      rw [hs,Nat.factorization_prod_apply hf,Finset.prod_pow_eq_pow_sum]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < tailQ q s from pow_pos d.pq.pos _)
    rw [← u.hG,hs,ht,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => Supply.charge_eq s q p)
  have hu : Supply.Small s q G :=
    ⟨d.pq,u.h.hq,h6,u.hg,u.hgs,h,d.ps,d.cop,fun _ ht => d.tail_even ht,hp⟩
  have h0 : G*weight q s=q*sig s := by unfold weight;rw [u.hG];ring
  apply hu.impossible d.odd_s d.oq u.h.ha d.qa (fun _ ht => (d.small _ ht).1)
  · linarith only [congrArg (fun t => 2*a*t) u.hbal,Nat.mul_le_mul_left G u.haj,
      congrArg (fun t => (2*a+5)*t) h0]
  linarith only [u.hbal,h0,Nat.zero_le (G*j)]

lemma Empty.Budget.bound60 {a b c q e s α β i L G j : ℕ} (u : Empty.Budget a b q s α β i L G j)
    (d : Data a b c q e s) (h3 : 3 ∣ q-1) :
    ¬ (q^α)^7*(q^β)^7 ≤ 2^420*a^2*b^2*(q^i)^2*L^5 := by
  intro h
  have ht := Nat.pow_le_pow_left (u.large60 d h3) 7
  rw [← pow_mul] at ht
  exact u.limit (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)))))


lemma Empty.Budget.large {a b c q e s α β i L G j : ℕ} (u : Empty.Budget a b q s α β i L G j)
    (d : Data a b c q e s) (h3 : 3 ∣ q-1) : 2^30 ≤ q^3*G :=
  (by decide : (2:ℕ)^30 ≤ 2^60).trans (u.large60 d h3)

lemma Empty.Budget.bound {a b c q e s α β i L G j : ℕ} (u : Empty.Budget a b q s α β i L G j)
    (d : Data a b c q e s) (h3 : 3 ∣ q-1) :
    ¬ (q^α)^7*(q^β)^7 ≤ 2^210*a^2*b^2*(q^i)^2*L^5 := by
  intro h
  have ht := Nat.pow_le_pow_left (u.large d h3) 7
  rw [← pow_mul] at ht
  exact u.limit (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)))))

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux SmallRows
namespace Empty.Wheel

set_option maxHeartbeats 1100000 in
private lemma descend {T B X Y C D K L h Z : ℕ} (hb : h ≤ B) (hh : 0<h)
    (hZ : 0<Z) (hc : C^7*D^10 ≤ C^10) (hl : L^10 ≤ Z^7*h^291)
    (ht : T ≤ Y^2*B^2) (hi : T^11*Z ≤ C*Y^12*B^119) (hy : Y^15 ≤ D*X*K*L) :
    T^11 ≤ C*X*K*B^119 := by
  by_contra! he
  refine (Nat.pow_lt_pow_left he (by decide : 10 ≠ 0)).not_ge ?_
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hZ 7)
  calc
    _ = (T^11*Z)^7*T^33 := by ring
    _ ≤ (C*Y^12*B^119)^7*(Y^2*B^2)^33 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hi _) (Nat.pow_le_pow_left ht _)
    _ = C^7*(Y^15)^10*B^899 := by ring
    _ ≤ C^7*(D*X*K*L)^10*B^899 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _))
    _ = (C^7*D^10)*L^10*(X^10*K^10*B^899) := by ring
    _ ≤ C^10*(Z^7*B^291)*(X^10*K^10*B^899) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul hc (hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))))
    _ = _ := by ring

variable {q a s k m n u A d : ℕ} {t f : ℕ → ℕ} {D : Finset ℕ}

structure Rule (q k m n u A d : ℕ) : Prop where
  pq : q.Prime
  oq : Odd q
  hq : 7 ≤ q
  h3 : 3 ∣ q-1
  hk : k=2 ∨ k=4
  ha : 7*A+10*u ≤ 10*A
  hn : 10*n ≤ 7*d+291
  hd : d+m=119
  hm : 2*m ≤ 240
  hn' : n ≤ 105
  pair : ∀ (p r i j g h : ℕ), p.Prime → Odd p → r.Prime → Odd r → r ≠ p →
    j ≤ i → sig (p^k)=q^i*g → sig (r^k)=q^j*h →
    (q^j)^15 ≤ 2^u*q^i*g^m*h^n

set_option maxHeartbeats 1300000 in
private lemma Rule.selected (z : Rule q k m n u A d)
    (hf : ∀ r ∈ D, 0<f r)
    (hd : ∀ r ∈ D, r.Prime ∧ Odd r ∧ sig (r^k)=q^(t r)*f r) :
    ∀ p ∈ D, (∀ r ∈ D, t r ≤ t p) →
      (∏ r ∈ D, q^(t r))^11*(f p)^d ≤ 2^A*(q^(t p))^12*(∏ r ∈ D, f r)^119 := by
  induction D using Finset.strongInductionOn with
  | _ I ih =>
    intro p hp hmax
    let E := I.erase p
    let X := q^(t p)
    let B := ∏ r ∈ E, f r
    let T := ∏ r ∈ E, q^(t r)
    have hs : E ⊆ I := Finset.erase_subset _ _
    have hd0 : ∀ r ∈ E, r.Prime ∧ Odd r ∧ sig (r^k)=q^(t r)*f r :=
      fun r hr => hd r (hs hr)
    have hf0 : ∀ r ∈ E, 0<f r := fun r hr => hf r (hs hr)
    have hu : 0<X := pow_pos z.pq.pos _
    have hv := hf p hp
    have h0 : 0<B := Finset.prod_pos hf0
    have ht : T^11 ≤ 2^A*X*(f p)^m*B^119 := by
      rcases E.eq_empty_or_nonempty with h|h
      · have he : T=1 := by unfold T;rw [h,Finset.prod_empty]
        rw [he,one_pow]
        exact Nat.succ_le_of_lt (by positivity)
      obtain ⟨r,hr,hm⟩ := Finset.exists_max_image E t h
      have h1 : T ≤ (q^(t r))^2*B^2 := by
        obtain ⟨Y,hY,hy⟩ := row_product z.pq z.oq z.hq z.h3 z.hk t f E hd0
        have hle : Y ≤ q^(t r) := by
          rcases hY with rfl|⟨w,hw,rfl⟩
          · exact pow_pos z.pq.pos _
          exact Nat.pow_le_pow_right z.pq.pos (hm w hw)
        exact hy.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle _))
      have h2 := ih E (Finset.erase_ssubset hp) hf0 hd0 r hr hm
      obtain ⟨pp,op,hpp⟩ := hd p hp
      obtain ⟨pr,orr,hrr⟩ := hd0 r hr
      have h3 := z.pair _ _ _ _ _ _ pp op pr orr (Finset.mem_erase.mp hr).1 (hmax r (hs hr)) hpp hrr
      have hrp := hf0 r hr
      refine descend (Finset.single_le_prod hf0 hr) hrp (pow_pos hrp d) ?_ ?_ h1 h2 h3
      · rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have := z.ha
        omega
      rw [← pow_mul,← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right hrp
      have := z.hn
      omega
    rw [← Finset.mul_prod_erase I (fun r => q^(t r)) hp,← Finset.mul_prod_erase I f hp]
    calc
      _ = T^11*(X^11*(f p)^d) := by unfold T X E;ring
      _ ≤ 2^A*X*(f p)^m*B^119*(X^11*(f p)^d) := Nat.mul_le_mul_right _ ht
      _ = 2^A*X^12*((f p)^d*(f p)^m)*B^119 := by ring
      _ = _ := by rw [← pow_add,z.hd];unfold X B E;ring

set_option maxHeartbeats 1300000 in
lemma Rule.short (z : Rule q k m n u A d)
    (hf : ∀ r ∈ D, 0<f r)
    (hd : ∀ r ∈ D, r.Prime ∧ Odd r ∧ sig (r^k)=q^(t r)*f r)
    (p : ℕ) (hp : p ∈ D) (hmax : ∀ r ∈ D, t r ≤ t p) :
    (∏ r ∈ D, q^(t r))^15*(f p)^(240-2*m) ≤
      2^(u+u)*(q^(t p))^17*(∏ r ∈ D, f r)^240 := by
  let E := D.erase p
  let X := q^(t p)
  let B := ∏ r ∈ E, f r
  let T := ∏ r ∈ E, q^(t r)
  have hs : E ⊆ D := Finset.erase_subset _ _
  have hd0 : ∀ r ∈ E, r.Prime ∧ Odd r ∧ sig (r^k)=q^(t r)*f r :=
    fun r hr => hd r (hs hr)
  have hf0 : ∀ r ∈ E, 0<f r := fun r hr => hf r (hs hr)
  obtain ⟨Y,hY,ht⟩ := row_product z.pq z.oq z.hq z.h3 z.hk t f E hd0
  have hy : Y^15 ≤ 2^u*X*(f p)^m*B^105 := by
    rcases hY with rfl|⟨r,hr,rfl⟩
    · have hu : 0<X := pow_pos z.pq.pos _
      have hv := hf p hp
      have h0 : 0<B := Finset.prod_pos hf0
      rw [one_pow]
      exact Nat.succ_le_of_lt (by positivity)
    obtain ⟨pp,op,hpp⟩ := hd p hp
    obtain ⟨pr,orr,hrr⟩ := hd0 r hr
    refine (z.pair _ _ _ _ _ _ pp op pr orr (Finset.mem_erase.mp hr).1
      (hmax r (hs hr)) hpp hrr).trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.pow_le_pow_right (hf0 r hr) z.hn').trans
      (Nat.pow_le_pow_left (Finset.single_le_prod hf0 hr) _)
  rw [← Finset.mul_prod_erase D (fun r => q^(t r)) hp,← Finset.mul_prod_erase D f hp]
  calc
    _ = X^15*T^15*(f p)^(240-2*m) := by unfold X T E;ring
    _ ≤ X^15*(Y^2*B^2)^15*(f p)^(240-2*m) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
    _ = X^15*(Y^15)^2*B^30*(f p)^(240-2*m) := by ring
    _ ≤ X^15*(2^u*X*(f p)^m*B^105)^2*B^30*(f p)^(240-2*m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _)))
    _ = 2^(u+u)*X^17*((f p)^(240-2*m)*(f p)^(2*m))*B^240 := by
      rw [pow_add 2 u u,mul_comm 2 m,pow_mul (f p) m 2]
      ring
    _ = _ := by
      rw [← pow_add,Nat.sub_add_cancel z.hm]
      unfold X B E
      ring

private lemma Rule.pick (z : Rule q k m n u A d)
    (hf : ∀ r ∈ D, 0<f r)
    (hd : ∀ r ∈ D, r.Prime ∧ Odd r ∧ r<a ∧ s.factorization r=k ∧
      sig (r^k)=q^(t r)*f r) :
    ∃ p X g : ℕ, Cell a q s k p X g ∧ g ≤ ∏ r ∈ D, f r ∧
      X ≤ ∏ r ∈ D, q^(t r) ∧
      (∏ r ∈ D, q^(t r))^15*g^(240-2*m) ≤ 2^(u+u)*X^17*(∏ r ∈ D, f r)^240 ∧
      (∏ r ∈ D, q^(t r))^11*g^d ≤ 2^A*X^12*(∏ r ∈ D, f r)^119 := by
  rcases D.eq_empty_or_nonempty with h|h
  · subst D
    refine ⟨1,1,1,⟨by decide,by decide,.inl ⟨rfl,rfl,rfl⟩⟩,by simp,by simp,?_,?_⟩ <;>
      simp only [Finset.prod_empty,one_pow,mul_one] <;> exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image D t h
  obtain ⟨pp,op,hpa,hk',he⟩ := hd p hp
  refine ⟨p,q^(t p),f p,⟨pow_pos z.pq.pos _,hf p hp,.inr ⟨pp,op,hpa,hk',⟨_,rfl⟩,he⟩⟩,
    Finset.single_le_prod hf hp,Finset.single_le_prod (f:=fun r => q^(t r))
      (fun _ _ => pow_pos z.pq.pos _) hp,?_,?_⟩
  · exact z.short hf (fun r hr =>
      ⟨(hd r hr).1,(hd r hr).2.1,(hd r hr).2.2.2.2⟩) p hp hm
  exact z.selected hf (fun r hr =>
    ⟨(hd r hr).1,(hd r hr).2.1,(hd r hr).2.2.2.2⟩) p hp hm

lemma rule2 (pq : q.Prime) (oq : Odd q) (hq : 7 ≤ q) (h3 : 3 ∣ q-1) :
    Rule q 2 31 90 348 1160 88 := by
  refine ⟨pq,oq,hq,h3,.inl rfl,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro p r i j g h pp op pr orr hne hji hp hr
  exact square_pair pp op pr orr hne pq oq hq h3 hji hp hr

lemma rule4 (pq : q.Prime) (oq : Odd q) (hq : 7 ≤ q) (h3 : 3 ∣ q-1) :
    Rule q 4 7 105 492 1640 112 := by
  refine ⟨pq,oq,hq,h3,.inr rfl,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro p r i j g h pp op pr orr hne hji hp hr
  exact (outer_fourth_plus pr orr pp op hne pq hq h3 hji hr hp).trans_eq (by ring)

end Empty.Wheel
open RedBOneOutsideHighValuationAux.Empty Empty.Wheel

set_option maxHeartbeats 2400000 in
lemma Data.wheelSingle {a b c q e s G : ℕ} (d : Data a b c q e s)
    (hq : 7 ≤ q) (h3 : 3 ∣ q-1) (hG : sig s=tailQ q s*G) :
    ∃ p r X Y g h : ℕ, Coupled a q s G p r X Y g h ∧
      (weight q s)^11*g^88*h^112 ≤ 2^2800*q^11*(X*Y)^12*G^119 := by
  let f := fun p : ℕ => sig (p^s.factorization p)
  let t := fun p : ℕ => (f p).factorization q
  let g := fun p : ℕ => f p/q^(t p)
  let D := s.primeFactors
  have hf : ∀ p ∈ D, f p ≠ 0 := fun p hp =>
    (sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
  have hg : ∀ p, f p = q^(t p)*g p := fun p =>
    (Nat.mul_div_cancel' (Nat.ordProj_dvd (f p) q)).symm
  have hg0 : ∀ p ∈ D, 0 < g p := by
    intro p hp
    exact Nat.pos_of_ne_zero (by intro h;apply hf p hp;rw [hg p,h,mul_zero])
  have hs : sig s = ∏ p ∈ D, f p := by
    have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma d.ps.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    simpa [sig, f, D, ArithmeticFunction.sigma_one_apply] using h
  have ht : tailQ q s = ∏ p ∈ D, q^(t p) := by
    unfold tailQ
    rw [hs,Nat.factorization_prod_apply hf,Finset.prod_pow_eq_pow_sum]
  have hgp : G = ∏ p ∈ D, g p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < tailQ q s from pow_pos d.pq.pos _)
    rw [← hG,hs,ht,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => hg p)
  let F := fun p : ℕ => s.factorization p=2
  let I := D.filter F
  let J := D.filter (fun p => ¬ F p)
  have hi : I ⊆ D := Finset.filter_subset _ _
  have hJ : J ⊆ D := Finset.filter_subset _ _
  have hJ4 : ∀ p ∈ J, s.factorization p=4 := fun p hp =>
    (d.tail_even (hJ hp)).resolve_left (Finset.mem_filter.mp hp).2
  have hsplit : G=(∏ p ∈ I, g p)*(∏ p ∈ J, g p) := hgp.trans
    (Finset.prod_filter_mul_prod_filter_not D F g).symm
  have hweight : weight q s=q*(∏ p ∈ I, q^(t p))*(∏ p ∈ J, q^(t p)) := by
    unfold weight
    rw [ht,← Finset.prod_filter_mul_prod_filter_not D F,mul_assoc]
  obtain ⟨p,X,u,hp,hu,hX,hx0,hx⟩ :=
    (rule2 d.pq d.oq hq h3).pick (a:=a) (s:=s) (D:=I) (t:=t) (f:=g)
      (fun p hp => hg0 p (hi hp)) (by
        intro p hp
        have he : s.factorization p=2 := (Finset.mem_filter.mp hp).2
        refine ⟨Nat.prime_of_mem_primeFactors (hi hp),d.odd_s.of_dvd_nat
          (Nat.dvd_of_mem_primeFactors (hi hp)),(d.small p (hi hp)).1,he,?_⟩
        rw [← he]
        exact hg p)
  obtain ⟨r,Y,v,hr,hv,hY,hy0,hy⟩ :=
    (rule4 d.pq d.oq hq h3).pick (a:=a) (s:=s) (D:=J) (t:=t) (f:=g)
      (fun p hp => hg0 p (hJ hp)) (by
        intro p hp
        refine ⟨Nat.prime_of_mem_primeFactors (hJ hp),d.odd_s.of_dvd_nat
          (Nat.dvd_of_mem_primeFactors (hJ hp)),(d.small p (hJ hp)).1,hJ4 p hp,?_⟩
        rw [← hJ4 p hp]
        exact hg p)
  refine ⟨p,r,X,Y,u,v,⟨hp,hr,(Nat.mul_le_mul hu hv).trans_eq hsplit.symm,?_,?_⟩,?_⟩
  · rw [hweight,mul_assoc]
    exact (Nat.mul_le_mul hX hY).trans (Nat.le_mul_of_pos_left _ d.pq.pos)
  · have hx1 : (∏ p ∈ I, q^(t p))^15*u^140 ≤ 2^1480*X^17*(∏ p ∈ I, g p)^240 := by
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.hg (by decide :
        140 ≤ 240-2*31))).trans (hx0.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide)))))
    rw [hweight,hsplit]
    calc
      _ = q^15*(((∏ p ∈ I, q^(t p))^15*u^140)*((∏ p ∈ J, q^(t p))^15*v^226)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx1 hy0)
      _ = _ := by ring
  rw [hweight,hsplit]
  calc
    _ = q^11*(((∏ p ∈ I, q^(t p))^11*u^88)*((∏ p ∈ J, q^(t p))^11*v^112)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hy)
    _ = _ := by ring

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel

variable {a q i w p j F h Y D E m : ℕ}

private def step (p : ℕ) := 1+2*p+3*p^2+4*p^3

private lemma full_row (hp : p.Prime) (hr : sig (p^4)=F*h) :
    p^4+p^3+p^2+p+1=F*h ∧
    F*h ≤ 2*p^4 ∧ step p ≤ 10*p^3 ∧
    (F*h)^2=step p+p^4*(p^4+2*p^3+3*p^2+4*p+5) := by
  have hh : p^4+p^3+p^2+p+1=F*h := by
    rw [← hr,sig_pp hp]
    simp [Finset.sum_range_succ]
    ring
  have h1 := hp.two_le
  have h2 := Nat.mul_le_mul_left p h1
  have h3 := Nat.mul_le_mul_left (p^2) h1
  have h4 := Nat.mul_le_mul_left (p^3) h1
  unfold step
  refine ⟨hh,?_,?_,?_⟩
  · linarith only [hh,h1,h2,h3,h4]
  · linarith only [h1,h2,h3]
  rw [← hh]; ring

set_option maxHeartbeats 900000 in
private lemma low_four (hp : p.Prime) (hh : 0<h) (hr : sig (p^4)=F*h)
    (hY : 0<Y) (hd : p^4 ∣ Y+j) (he : Y=F^2*D) :
    F^9 ≤ 2^19*Y^4 ∨ F ≤ 4*j*h := by
  obtain ⟨_,h1,h2,h3⟩ := full_row hp hr
  have hD : 0<D := Nat.pos_of_ne_zero (by intro h0;rw [he,h0,mul_zero] at hY;omega)
  have hd' : p^4 ∣ step p*D+j*h^2 := by
    have h0 := dvd_mul_of_dvd_left hd (h^2)
    rw [show (Y+j)*h^2=(F*h)^2*D+j*h^2 by rw [he];ring,h3,add_mul] at h0
    rw [add_right_comm] at h0
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp h0
  have hs : 0<step p := by unfold step;omega
  have hl := Nat.le_of_dvd (by positivity) hd'
  rcases le_or_gt (p^4) (2*j*h^2) with hc|hc
  · right
    apply Nat.le_of_mul_le_mul_right _ hh
    linarith only [h1,hc]
  left
  have hP : p ≤ 20*D := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 3)
    linarith only [hl,hc,Nat.mul_le_mul_right D h2]
  have hF : F ≤ 2^19*D^4 := by
    linarith only [Nat.le_mul_of_pos_right F hh,h1,Nat.pow_le_pow_left hP 4,Nat.zero_le (D^4)]
  rw [he]
  linarith only [Nat.mul_le_mul_left (F^8) hF]

private lemma norm_step (hp : p.Prime) (hr : sig (p^4)=F*h)
    (hm : 0<m) (he : E ∣ F) (hs : step p+j*E*h^2=p^4*m) :
    E ≤ 8192*m^4 := by
  let P := (m+5)^4+(m+5)^3*m+(m+5)^2*m^2+(m+5)*m^3+m^4
  have hP : E ∣ P := by
    have hr0 := (full_row hp hr).1
    have h0 := (ZMod.natCast_eq_zero_iff _ E).mpr (he.trans (dvd_mul_right F h))
    rw [← hr0] at h0
    have h1 := congrArg (fun n : ℕ => (n:ZMod E)) hs
    unfold step at h1
    push_cast at h0 h1
    rw [ZMod.natCast_self,mul_zero,zero_mul,add_zero] at h1
    have h5 : (p:ZMod E)^5=1 := by linear_combination ((p:ZMod E)-1)*h0
    have hm' : (p:ZMod E)*m=m+5 := by
      have hh : (p:ZMod E)^4*(p*m-(m+5))=0 := by
        linear_combination (1-(p:ZMod E))*h1-h0
      have hu : (p:ZMod E)^5*(p*m-(m+5))=0 := by
        linear_combination (p:ZMod E)*hh
      rw [h5,one_mul] at hu
      exact sub_eq_zero.mp hu
    apply (ZMod.natCast_eq_zero_iff _ E).mp
    unfold P
    push_cast
    rw [← hm']
    linear_combination (m:ZMod E)^4*h0
  have hP0 : 0<P := by unfold P;positivity
  apply (Nat.le_of_dvd hP0 hP).trans
  have hl : m+5 ≤ 6*m := by omega
  unfold P
  linarith only [Nat.pow_le_pow_left hl 4,Nat.mul_le_mul_right m (Nat.pow_le_pow_left hl 3),
    Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hl 2),Nat.mul_le_mul_right (m^3) hl,
    Nat.zero_le (m^4)]

set_option maxHeartbeats 1500000 in
private lemma high_four (hp : p.Prime) (hh : 0<h) (hr : sig (p^4)=F*h)
    (hY : 0<Y) (hF : 2^15<F) (hd : p^4 ∣ Y+j) (he : F^2=Y*E) (hEF : E ∣ F)
    (haj : 2*a*j ≤ 5*Y) (hj : F^3 ≤ 8*j^4*h) :
    a^20 ≤ 2^99*Y^11*h^14 := by
  obtain ⟨_,h1,_,h3⟩ := full_row hp hr
  have h11 : 11 ≤ p := by
    by_contra! h0
    have h2 : F ≤ 2*10^4 :=
      (Nat.le_mul_of_pos_right _ hh).trans (h1.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show p≤10 by omega) 4)))
    omega
  have hstep : 2*step p ≤ p^4 := by
    unfold step
    linarith only [h11,Nat.mul_le_mul_left p h11,Nat.mul_le_mul_left (p^2) h11,
      Nat.mul_le_mul_left (p^3) h11]
  have hd' : p^4 ∣ step p+j*E*h^2 := by
    have h0 := dvd_mul_of_dvd_left hd (E*h^2)
    rw [show (Y+j)*(E*h^2)=(F*h)^2+j*E*h^2 by rw [mul_pow,he];ring,h3,add_right_comm] at h0
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h0
  obtain ⟨m,hm⟩ := hd'
  have hm0 : 0<m := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hm;unfold step at hm;omega)
  have hE := norm_step hp hr hm0 hEF hm
  have hm1 : m*F*h ≤ 4*j*E*h^2 := by
    linarith only [hm,hstep,Nat.mul_le_mul_left (p^4) hm0,Nat.mul_le_mul_left m h1]
  have hF0 : 0<F := by omega
  have hm2 : m*a ≤ 10*F*h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < F*h*Y by positivity)
    have h0 := Nat.mul_le_mul_right (a*Y) hm1
    linarith only [h0,Nat.mul_le_mul_right (E*h^2*Y) haj,
      congrArg (fun x => 10*x*h^2*Y) he]
  have h4 : a^4 ≤ 2^27*F^2*h^4*Y := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hF0 2)
    calc
      _ = E*Y*a^4 := by rw [he];ring
      _ ≤ 8192*m^4*Y*a^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE)
      _ = 8192*(m*a)^4*Y := by ring
      _ ≤ 8192*(10*F*h)^4*Y := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm2 _))
      _ ≤ _ := by linarith only [Nat.zero_le (F^4*h^4*Y)]
  have h5 : F^3*a^4 ≤ 2^9*Y^4*h := by
    linarith only [Nat.mul_le_mul_right (a^4) hj,
      Nat.mul_le_mul_right h (Nat.pow_le_pow_left haj 4),Nat.zero_le (Y^4*h)]
  calc
    _ = (a^4)^3*(a^4)^2 := by ring
    _ ≤ (2^27*F^2*h^4*Y)^3*(a^4)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h4 3)
    _ = 2^81*h^12*Y^3*(F^3*a^4)^2 := by ring
    _ ≤ 2^81*h^12*Y^3*(2^9*Y^4*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2)
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
lemma half_four (pq : q.Prime) (hq : 7 ≤ q)
    (hp : p.Prime) (hh : 0<h) (hr : sig (p^4)=F*h)
    (hF : F=q^i) (hY : Y=q^w) (hsize : F ≤ Y) (hbig : 2^15<F)
    (hd : p^4 ∣ Y+j) (haj : 2*a*j ≤ 5*Y) (hj : 5 ≤ j) (hjq : ¬q ∣ j) :
    F^9 ≤ 2^19*Y^4 ∨ F*a ≤ 16*Y*h ∨
      F^3*a^4 ≤ 2^9*Y^4*h ∧ a^20 ≤ 2^99*Y^11*h^14 := by
  have hY0 : 0<Y := hY.symm ▸ pow_pos pq.pos w
  have he : i ≤ w := (Nat.pow_le_pow_iff_right pq.one_lt).mp (by rwa [← hF,← hY])
  by_cases hx : F^2 ≤ Y
  · obtain ⟨D,hD⟩ : F^2 ∣ Y := by
      rw [hF,hY,← pow_mul] at hx ⊢
      exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right pq.one_lt).mp hx)
    rcases low_four hp hh hr hY0 hd hD with ha|ha
    · exact .inl ha
    exact .inr (.inl (by linarith only [Nat.mul_le_mul_right a ha,
      Nat.mul_le_mul_right h haj,Nat.zero_le (Y*h)]))
  have hL : w ≤ i*2 := by
    apply (Nat.pow_le_pow_iff_right pq.one_lt).mp
    rw [pow_mul,← hF,← hY]
    exact (lt_of_not_ge hx).le
  obtain ⟨E,hE⟩ : Y ∣ F^2 := by rw [hY,hF,← pow_mul];exact pow_dvd_pow _ hL
  have hEF : E ∣ F := by
    obtain ⟨D,hD⟩ : F ∣ Y := by rw [hF,hY];exact pow_dvd_pow _ he
    refine ⟨D,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<F)
    rw [hD] at hE
    linarith only [hE]
  have hp3 : 3≤p := by
    have h0 := (Nat.le_mul_of_pos_right F hh).trans (full_row hp hr).2.1
    by_contra! hv
    have := h0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show p≤2 by omega) 4))
    omega
  have h3 := SmallRows.largest_four pq hq hp hp3 hF hY hsize (lt_of_not_ge hx) hr hj hjq hd
  exact .inr (.inr ⟨by
    linarith only [Nat.mul_le_mul_right (a^4) h3,
      Nat.mul_le_mul_right h (Nat.pow_le_pow_left haj 4),Nat.zero_le (Y^4*h)],
    high_four hp hh hr hY0 hbig hd hE hEF haj h3⟩)

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux Supply

namespace Empty

structure Support (s q : ℕ) : Prop where
  ps : 0 < s
  pq : q.Prime
  hq : 31 ≤ q
  h30 : 30 ∣ q-1
  h3 : 3 ∈ s.primeFactors
  odd : Odd s
  even : ∀ p ∈ s.primeFactors, s.factorization p=2 ∨ s.factorization p=4
  hbal : q*sig s ≤ 2*(q-1)*s
  feed : ∀ r : ℕ, r.Prime → r ∣ sig s → r=q ∨ r ∈ s.primeFactors
  three : s.factorization 3 = 2 → ¬9 ∣ sig s

variable {a b c q e s α β i L G j p r : ℕ}

lemma Budget.support (d : Budget a b q s α β i L G j) (dt : Data a b c q e s)
    (h30 : 30 ∣ q-1) (h3 : 3 ∣ s) (ht : 3 ∣ row a*row b) : Support s q := by
  have hq' := dt.pq.two_le
  have hq : 31 ≤ q := by omega
  refine ⟨dt.ps,dt.pq,hq,h30,Nat.mem_primeFactors.mpr ⟨by decide,h3,dt.ps.ne'⟩,
    dt.odd_s,fun _ h => dt.tail_even h,?_,?_,?_⟩
  · rw [d.hG,← d.hbal]
    unfold weight
    linarith only [Nat.zero_le (G*j)]
  · intro r hr hd
    rw [d.hG] at hd
    rcases hr.dvd_mul.mp hd with h|h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hr dt.pq).mp (hr.dvd_of_dvd_pow h)
    exact .inr (Nat.mem_primeFactors.mpr ⟨hr,h.trans d.hgs,dt.ps.ne'⟩)
  intro h hd
  have hz : 27 ∣ 2*q^e*s*(a^2*b^2*c) := by
    rw [←dt.full]
    exact (show 9*3 ∣ _ from mul_dvd_mul (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left ht _))
  have hP : Nat.Prime 3 := by decide
  have H : ∀ n : ℕ, n.Prime → 3<n → Nat.Coprime 3 n :=
    fun n hn hl => (Nat.coprime_primes hP hn).mpr hl.ne
  have ha := dt.qa
  have hb := dt.ab
  have hc := dt.bc
  have hc0 : Nat.Coprime 3 (2*q^e*(a^2*b^2*c)) :=
    ((show Nat.Coprime 3 2 by decide).mul_right ((H q dt.pq (by omega)).pow_right _)).mul_right
      ((((H a dt.pa (by omega)).pow_right _).mul_right
        ((H b dt.pb (by omega)).pow_right _)).mul_right (H c dt.pc (by omega)))
  rw [mul_right_comm] at hz
  have hd' : 3^3 ∣ s := (hc0.pow_left 3).dvd_of_dvd_mul_left hz
  have := (hP.pow_dvd_iff_le_factorization dt.ps.ne').mp hd'
  omega

namespace Support

lemma prod_eq (d : Support s q) : sig s = ∏ p ∈ s.primeFactors, sig (p^s.factorization p) := by
  have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma d.ps.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  simpa [sig, ArithmeticFunction.sigma_one_apply] using h

lemma via2 (d : Support s q) (hp : p ∈ s.primeFactors) (he : s.factorization p=2)
    (hr : r.Prime) (hn : r ≠ q) (hd : r ∣ p^2+p+1) : r ∈ s.primeFactors := by
  refine (d.feed _ hr ?_).resolve_left hn
  rw [d.prod_eq]
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun p => sig (p^s.factorization p)) hp)
  rw [he,sig_pp (Nat.prime_of_mem_primeFactors hp)]
  simpa [Finset.sum_range_succ,add_assoc,add_comm,add_left_comm] using hd

lemma via4 (d : Support s q) (hp : p ∈ s.primeFactors) (he : s.factorization p=4)
    (hr : r.Prime) (hn : r ≠ q) (hd : r ∣ p^4+p^3+p^2+p+1) : r ∈ s.primeFactors := by
  refine (d.feed _ hr ?_).resolve_left hn
  rw [d.prod_eq]
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun p => sig (p^s.factorization p)) hp)
  rw [he,sig_pp (Nat.prime_of_mem_primeFactors hp)]
  simpa [Finset.sum_range_succ,add_assoc,add_comm,add_left_comm] using hd

lemma no_double (d : Support s q) (h3 : s.factorization 3=2)
    (hp : p ∈ s.primeFactors) (hr : r ∈ s.primeFactors) (hne : p ≠ r)
    (hP : s.factorization p=2) (hR : s.factorization r=2)
    (hd : 3 ∣ p^2+p+1) (hd' : 3 ∣ r^2+r+1) : False := by
  apply d.three h3
  rw [d.prod_eq]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _
    (show ({p,r} : Finset ℕ) ⊆ s.primeFactors by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption))
  rw [Finset.prod_insert (by simpa using hne),Finset.prod_singleton,hP,hR,
    sig_pp (Nat.prime_of_mem_primeFactors hp),sig_pp (Nat.prime_of_mem_primeFactors hr)]
  simpa [Finset.sum_range_succ,add_assoc,add_comm,add_left_comm] using mul_dvd_mul hd hd'

private def low (p : ℕ) : ℚ := ((p:ℚ)^2+p+1)/(p:ℚ)^2

private lemma low_le (d : Support s q) (hp : p ∈ s.primeFactors) :
    low p ≤ rate s p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h := pp.pos
  unfold low rate
  rcases d.even p hp with he|he
  · rw [he,sig_pp pp]
    simp [Finset.sum_range_succ]
    exact le_of_eq (by ring)
  rw [he,sig_pp pp]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,Nat.cast_add,
    Nat.cast_pow,Nat.cast_zero,Nat.cast_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ (p:ℚ)^2*(p+1) by positivity]

private lemma low_rate (d : Support s q) {I : Finset ℕ} (hi : I ⊆ s.primeFactors) :
    (∏ p ∈ I, low p) ≤ 2 ∧ (q=31 → (∏ p ∈ I, low p) ≤ 60/31) := by
  have hr := le_trans (Finset.prod_le_prod₀ (f:=low) (g:=rate s)
    (fun p _ => by unfold low;positivity) (fun p h => d.low_le (hi h))) (rate_mono hi)
  have hs : (0:ℚ)<s := by exact_mod_cast d.ps
  rw [prod_rate d.ps,le_div_iff₀ hs] at hr
  constructor
  · apply le_of_mul_le_mul_right _ hs
    have ht : sig s ≤ 2*s := by
      apply Nat.le_of_mul_le_mul_left _ d.pq.pos
      exact d.hbal.trans (by linarith only [Nat.mul_le_mul_left (2*s) (Nat.sub_le q 1)])
    exact hr.trans (by exact_mod_cast ht)
  intro h
  have ht := d.hbal
  rw [h] at ht
  have ht' : 31*(sig s:ℚ) ≤ 60*s := by
    change 31*sig s ≤ 60*s at ht
    exact_mod_cast ht
  apply le_of_mul_le_mul_right _ hs
  linarith only [ht',hr]

private lemma bad3 (d : Support s q) (h : s.factorization 3=4) {I : Finset ℕ}
    (hi : I ⊆ s.primeFactors) (hn : 3 ∉ I)
    (ht : 2 < 121/81*(∏ p ∈ I, low p)) : False := by
  have hr := rate_mono (show insert 3 I ⊆ s.primeFactors from Finset.insert_subset d.h3 hi)
  have hs : (0:ℚ)<s := by exact_mod_cast d.ps
  rw [Finset.prod_insert hn,prod_rate d.ps,le_div_iff₀ hs] at hr
  have h3 : rate s 3 = 121/81 := by
    unfold rate
    rw [h,sig_pp (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  have hl : (∏ p ∈ I, low p) ≤ ∏ p ∈ I, rate s p :=
    Finset.prod_le_prod₀ (fun p _ => by unfold low;positivity) (fun p hp => d.low_le (hi hp))
  have ht' : sig s ≤ 2*s := by
    apply Nat.le_of_mul_le_mul_left _ d.pq.pos
    exact d.hbal.trans (by linarith only [Nat.mul_le_mul_left (2*s) (Nat.sub_le q 1)])
  have hh : (sig s:ℚ) ≤ 2*s := by exact_mod_cast ht'
  rw [h3] at hr
  exact (not_lt_of_ge (hr.trans hh))
    (mul_lt_mul_of_pos_right (ht.trans_le (mul_le_mul_of_nonneg_left hl (by norm_num))) hs)

lemma three_sq (d : Support s q) : s.factorization 3=2 := by
  rcases d.even _ d.h3 with h|h
  · exact h
  have hq := d.hq
  have h11 := d.via4 d.h3 h (r:=11) (by decide) (by omega) (by decide)
  exfalso
  rcases d.even _ h11 with he|he
  · have h7 := d.via2 h11 he (r:=7) (by decide) (by omega) (by decide)
    have h19 := d.via2 h11 he (r:=19) (by decide) (by omega) (by decide)
    exact d.bad3 h (I:={7,11,19}) (by intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl|rfl|rfl <;> first | assumption | exact d.h3 | exact d.mem13) (by decide) (by norm_num [low])
  have h5 := d.via4 h11 he (r:=5) (by decide) (by omega) (by decide)
  exact d.bad3 h (I:={5,11}) (by intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl|rfl <;> first | assumption | exact d.h3 | exact d.mem13) (by decide) (by norm_num [low])

lemma mem13 (d : Support s q) : 13 ∈ s.primeFactors :=
  d.via2 d.h3 d.three_sq (by decide) (by have := d.hq;omega) (by decide)

lemma not11 (d : Support s q) : 11 ∉ s.primeFactors := by
  intro h11
  have hq := d.hq
  rcases d.even _ h11 with he|he
  · have h7 := d.via2 h11 he (r:=7) (by decide) (by omega) (by decide)
    have h19 := d.via2 h11 he (r:=19) (by decide) (by omega) (by decide)
    have := (d.low_rate (I:={3,7,11,13,19}) (by intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact d.h3 | exact d.mem13)).1
    norm_num [low] at this
  have h5 := d.via4 h11 he (r:=5) (by decide) (by omega) (by decide)
  have := (d.low_rate (I:={3,5,11,13}) (by intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl|rfl|rfl|rfl <;> first | assumption | exact d.h3 | exact d.mem13)).1
  norm_num [low] at this

lemma not5 (d : Support s q) : 5 ∉ s.primeFactors := by
  intro h5
  have hq := d.hq
  rcases d.even _ h5 with he|he
  · have h31 : 31 ≠ q := by
      intro hh
      have := (d.low_rate (I:={3,5,13}) (by intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl|rfl|rfl <;> first | assumption | exact d.h3 | exact d.mem13)).2 hh.symm
      norm_num [low] at this
    have hm := d.via2 h5 he (r:=31) (by decide) h31 (by decide)
    have := (d.low_rate (I:={3,5,13,31}) (by intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl|rfl|rfl|rfl <;> first | assumption | exact d.h3 | exact d.mem13)).1
    norm_num [low] at this
  exact d.not11 (d.via4 h5 he (by decide) (by omega) (by decide))

lemma excluded5 (d : Support s q) (hp : p ∈ s.primeFactors) (he : s.factorization p=4) :
    p % 5 ≠ 1 := by
  intro h
  apply d.not5 (d.via4 hp he (by decide) (by have := d.hq;omega) _)
  have hm : p ≡ 1 [MOD 5] := h
  have hn : p^4+p^3+p^2+p+1 ≡ 1^4+1^3+1^2+1+1 [MOD 5] :=
    ((((hm.pow 4).add (hm.pow 3)).add (hm.pow 2)).add hm).add (Nat.ModEq.refl _)
  exact Nat.dvd_of_mod_eq_zero hn

lemma excluded11 (d : Support s q) (hp : p ∈ s.primeFactors) (he : s.factorization p=4)
    (hd : 11 ∣ p^4+p^3+p^2+p+1) : False :=
  d.not11 (d.via4 hp he (by decide) (by have := d.hq;omega) hd)

set_option maxHeartbeats 1200000 in
lemma thirteen_sq (d : Support s q) : s.factorization 13=2 := by
  rcases d.even _ d.mem13 with h|h
  · exact h
  have h30 := d.h30
  have hp : Nat.Prime 30941 := by norm_num
  have h9 := d.via4 d.mem13 h hp (by omega) (by decide)
  have he := (d.even _ h9).resolve_right (fun hh => d.excluded5 h9 hh (by decide))
  have ha := d.via2 h9 he (r:=157) (by norm_num) (by omega) (by decide)
  have hb := d.via2 h9 he (r:=433) (by norm_num) (by omega) (by decide)
  have hA := (d.even _ ha).resolve_right (fun hh => d.excluded11 ha hh (by decide))
  have hB := (d.even _ hb).resolve_right (fun hh => d.excluded11 hb hh (by decide))
  exact (d.no_double d.three_sq ha hb (by decide) hA hB (by decide) (by decide)).elim

lemma excluded3 (d : Support s q) (hp : p ∈ s.primeFactors) (he : s.factorization p=2)
    (hne : p ≠ 13) : p % 3 ≠ 1 := by
  intro h
  refine d.no_double d.three_sq hp d.mem13 hne he d.thirteen_sq ?_ (by decide)
  have hm : p ≡ 1 [MOD 3] := h
  have hn : p^2+p+1 ≡ 1^2+1+1 [MOD 3] := ((hm.pow 2).add hm).add (Nat.ModEq.refl _)
  exact Nat.dvd_of_mod_eq_zero hn

lemma eq61 (d : Support s q) : q=61 := by
  by_contra h
  have h61 := d.via2 d.mem13 d.thirteen_sq (r:=61) (by norm_num) (Ne.symm h) (by decide)
  rcases d.even _ h61 with he|he
  · exact d.excluded3 h61 he (by decide) (by decide)
  exact d.excluded5 h61 he (by decide)

end Support
end Empty
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Bulk
open Supply
variable {s p : ℕ}

private lemma miss5 (d : Support s 61) (h : 5 ∈ s.primeFactors) : False := by
  exact d.not5 h

private lemma miss11 (d : Support s 61) (h : 11 ∈ s.primeFactors) : False := by
  exact d.not11 h

private lemma miss37 (d : Support s 61) (h : 37 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded11 h he (by decide)

private lemma miss2801 (d : Support s 61) (h : 2801 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss37 d (d.via2 h he pr37 (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss7 (d : Support s 61) (h : 7 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss2801 d (d.via4 h he pr2801 (by decide) (by decide))

private lemma miss1051 (d : Support s 61) (h : 1051 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss307 (d : Support s 61) (h : 307 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss1051 d (d.via4 h he pr1051 (by decide) (by decide))

private lemma miss88741 (d : Support s 61) (h : 88741 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss17 (d : Support s 61) (h : 17 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss307 d (d.via2 h he pr307 (by decide) (by decide))
  exact miss88741 d (d.via4 h he pr88741 (by decide) (by decide))

private lemma miss151 (d : Support s 61) (h : 151 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss19 (d : Support s 61) (h : 19 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss151 d (d.via4 h he pr151 (by decide) (by decide))

private lemma miss292561 (d : Support s 61) (h : 292561 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss23 (d : Support s 61) (h : 23 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss7 d (d.via2 h he pr7 (by decide) (by decide))
  exact miss292561 d (d.via4 h he pr292561 (by decide) (by decide))

private lemma miss26881 (d : Support s 61) (h : 26881 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss67 (d : Support s 61) (h : 67 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss26881 d (d.via4 h he pr26881 (by decide) (by decide))

private lemma miss732541 (d : Support s 61) (h : 732541 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss29 (d : Support s 61) (h : 29 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss67 d (d.via2 h he pr67 (by decide) (by decide))
  exact miss732541 d (d.via4 h he pr732541 (by decide) (by decide))

private lemma miss31 (d : Support s 61) (h : 31 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss6101 (d : Support s 61) (h : 6101 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss7 d (d.via2 h he pr7 (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss1723 (d : Support s 61) (h : 1723 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss6101 d (d.via4 h he pr6101 (by decide) (by decide))

private lemma miss41 (d : Support s 61) (h : 41 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss1723 d (d.via2 h he pr1723 (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss139 (d : Support s 61) (h : 139 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss41 d (d.via4 h he pr41 (by decide) (by decide))

private lemma miss3500201 (d : Support s 61) (h : 3500201 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss139 d (d.via2 h he (by norm_num : Nat.Prime 139) (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss43 (d : Support s 61) (h : 43 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss3500201 d (d.via4 h he pr3500201 (by decide) (by decide))

private lemma miss47 (d : Support s 61) (h : 47 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss37 d (d.via2 h he pr37 (by decide) (by decide))
  exact d.excluded11 h he (by decide)

private lemma miss53 (d : Support s 61) (h : 53 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss7 d (d.via2 h he pr7 (by decide) (by decide))
  exact d.excluded11 h he (by decide)

private lemma miss3541 (d : Support s 61) (h : 3541 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss59 (d : Support s 61) (h : 59 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss3541 d (d.via2 h he pr3541 (by decide) (by decide))
  exact d.excluded11 h he (by decide)

private lemma miss61 (d : Support s 61) (h : 61 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss5113 (d : Support s 61) (h : 5113 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded11 h he (by decide)

private lemma miss71 (d : Support s 61) (h : 71 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss5113 d (d.via2 h he pr5113 (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss28792661 (d : Support s 61) (h : 28792661 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss7 d (d.via2 h he pr7 (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss73 (d : Support s 61) (h : 73 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss28792661 d (d.via4 h he pr28792661 (by decide) (by decide))

private lemma miss39449441 (d : Support s 61) (h : 39449441 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss19 d (d.via2 h he pr19 (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss79 (d : Support s 61) (h : 79 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss39449441 d (d.via4 h he pr39449441 (by decide) (by decide))

private lemma miss48037081 (d : Support s 61) (h : 48037081 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss83 (d : Support s 61) (h : 83 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss19 d (d.via2 h he pr19 (by decide) (by decide))
  exact miss48037081 d (d.via4 h he pr48037081 (by decide) (by decide))

private lemma miss8011 (d : Support s 61) (h : 8011 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss384481 (d : Support s 61) (h : 384481 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

set_option maxHeartbeats 2800000 in
private lemma miss17293 (d : Support s 61) (h : 17293 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss384481 d (d.via4 h he (by norm_num : Nat.Prime 384481) (by decide) (by decide))

private lemma miss131 (d : Support s 61) (h : 131 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss17293 d (d.via2 h he (by norm_num : Nat.Prime 17293) (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss89 (d : Support s 61) (h : 89 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss8011 d (d.via2 h he pr8011 (by decide) (by decide))
  exact miss131 d (d.via4 h he pr131 (by decide) (by decide))

private lemma miss97 (d : Support s 61) (h : 97 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded11 h he (by decide)

private lemma miss30241 (d : Support s 61) (h : 30241 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss10303 (d : Support s 61) (h : 10303 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss30241 d (d.via4 h he (by norm_num : Nat.Prime 30241) (by decide) (by decide))

private lemma miss101 (d : Support s 61) (h : 101 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss10303 d (d.via2 h he (by norm_num : Nat.Prime 10303) (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss103 (d : Support s 61) (h : 103 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded11 h he (by decide)

private lemma miss211 (d : Support s 61) (h : 211 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss107 (d : Support s 61) (h : 107 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss7 d (d.via2 h he pr7 (by decide) (by decide))
  exact miss211 d (d.via4 h he pr211 (by decide) (by decide))

private lemma miss109 (d : Support s 61) (h : 109 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss31 d (d.via4 h he pr31 (by decide) (by decide))

private lemma miss991 (d : Support s 61) (h : 991 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss113 (d : Support s 61) (h : 113 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss991 d (d.via2 h he (by norm_num : Nat.Prime 991) (by decide) (by decide))
  exact d.excluded11 h he (by decide)

private lemma miss1231 (d : Support s 61) (h : 1231 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded5 h he (by decide)

private lemma miss262209281 (d : Support s 61) (h : 262209281 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss1231 d (d.via2 h he (by norm_num : Nat.Prime 1231) (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss127 (d : Support s 61) (h : 127 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss262209281 d (d.via4 h he pr262209281 (by decide) (by decide))

private lemma miss137 (d : Support s 61) (h : 137 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss7 d (d.via2 h he pr7 (by decide) (by decide))
  exact d.excluded11 h he (by decide)

private lemma miss251 (d : Support s 61) (h : 251 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss43 d (d.via2 h he pr43 (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss149 (d : Support s 61) (h : 149 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss7 d (d.via2 h he pr7 (by decide) (by decide))
  exact miss251 d (d.via4 h he (by norm_num : Nat.Prime 251) (by decide) (by decide))

private lemma miss157 (d : Support s 61) (h : 157 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded11 h he (by decide)

private lemma miss163 (d : Support s 61) (h : 163 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact d.excluded11 h he (by decide)

private lemma miss28057 (d : Support s 61) (h : 28057 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss31 d (d.via4 h he pr31 (by decide) (by decide))

private lemma miss167 (d : Support s 61) (h : 167 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss28057 d (d.via2 h he (by norm_num : Nat.Prime 28057) (by decide) (by decide))
  exact miss71 d (d.via4 h he pr71 (by decide) (by decide))

private lemma miss30103 (d : Support s 61) (h : 30103 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact d.excluded3 h he (by decide) (by decide)
  exact miss31 d (d.via4 h he pr31 (by decide) (by decide))

private lemma miss9431 (d : Support s 61) (h : 9431 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss7 d (d.via2 h he pr7 (by decide) (by decide))
  exact d.excluded5 h he (by decide)

private lemma miss173 (d : Support s 61) (h : 173 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss30103 d (d.via2 h he (by norm_num : Nat.Prime 30103) (by decide) (by decide))
  exact miss9431 d (d.via4 h he (by norm_num : Nat.Prime 9431) (by decide) (by decide))

private lemma miss179 (d : Support s 61) (h : 179 ∈ s.primeFactors) : False := by
  rcases d.even _ h with he|he
  · exact miss7 d (d.via2 h he pr7 (by decide) (by decide))
  exact d.excluded11 h he (by decide)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma inter : ∀ j : Fin 181, j.val.Prime → j.val ≠ 2 →
    j.val=3 ∨ j.val=13 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 ∨ j.val=17 ∨ j.val=19 ∨ j.val=23 ∨ j.val=29 ∨ j.val=31 ∨ j.val=37 ∨ j.val=41 ∨ j.val=43 ∨ j.val=47 ∨ j.val=53 ∨ j.val=59 ∨ j.val=61 ∨ j.val=67 ∨ j.val=71 ∨ j.val=73 ∨ j.val=79 ∨ j.val=83 ∨ j.val=89 ∨ j.val=97 ∨ j.val=101 ∨ j.val=103 ∨ j.val=107 ∨ j.val=109 ∨ j.val=113 ∨ j.val=127 ∨ j.val=131 ∨ j.val=137 ∨ j.val=139 ∨ j.val=149 ∨ j.val=151 ∨ j.val=157 ∨ j.val=163 ∨ j.val=167 ∨ j.val=173 ∨ j.val=179 := by
  decide +kernel

set_option maxHeartbeats 2800000 in
lemma locate (d : Support s 61) (hp : p ∈ s.primeFactors) (hl : p<181) :
    p ∈ ({3,13} : Finset ℕ) ∧ s.factorization p ≤ 2 := by
  have h := inter ⟨p,hl⟩ (Nat.prime_of_mem_primeFactors hp)
    (by
      change p ≠ 2
      have := d.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨k,hk⟩ := this
      omega)
  change p=3 ∨ p=13 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 ∨ p=97 ∨ p=101 ∨ p=103 ∨ p=107 ∨ p=109 ∨ p=113 ∨ p=127 ∨ p=131 ∨ p=137 ∨ p=139 ∨ p=149 ∨ p=151 ∨ p=157 ∨ p=163 ∨ p=167 ∨ p=173 ∨ p=179 at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,d.three_sq.le⟩
  · exact ⟨by decide,d.thirteen_sq.le⟩
  · exact (miss5 d hp).elim
  · exact (miss7 d hp).elim
  · exact (miss11 d hp).elim
  · exact (miss17 d hp).elim
  · exact (miss19 d hp).elim
  · exact (miss23 d hp).elim
  · exact (miss29 d hp).elim
  · exact (miss31 d hp).elim
  · exact (miss37 d hp).elim
  · exact (miss41 d hp).elim
  · exact (miss43 d hp).elim
  · exact (miss47 d hp).elim
  · exact (miss53 d hp).elim
  · exact (miss59 d hp).elim
  · exact (miss61 d hp).elim
  · exact (miss67 d hp).elim
  · exact (miss71 d hp).elim
  · exact (miss73 d hp).elim
  · exact (miss79 d hp).elim
  · exact (miss83 d hp).elim
  · exact (miss89 d hp).elim
  · exact (miss97 d hp).elim
  · exact (miss101 d hp).elim
  · exact (miss103 d hp).elim
  · exact (miss107 d hp).elim
  · exact (miss109 d hp).elim
  · exact (miss113 d hp).elim
  · exact (miss127 d hp).elim
  · exact (miss131 d hp).elim
  · exact (miss137 d hp).elim
  · exact (miss139 d hp).elim
  · exact (miss149 d hp).elim
  · exact (miss151 d hp).elim
  · exact (miss157 d hp).elim
  · exact (miss163 d hp).elim
  · exact (miss167 d hp).elim
  · exact (miss173 d hp).elim
  · exact (miss179 d hp).elim

end RedBOneOutsideHighValuationAux.Empty.Bulk

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Bulk
open Supply

structure Pool (s q G : ℕ) : Prop where
  pq : q.Prime
  hq : 7 ≤ q
  h6 : 6 ∣ q-1
  hg : 0 < G
  hgs : G ∣ s
  low : q^3*G < 2^250
  ps : 0 < s
  even : ∀ p ∈ s.primeFactors, s.factorization p=2 ∨ s.factorization p=4
  prod : G=∏ p ∈ s.primeFactors, charge s q p

variable {s q G p r k m a Q H : ℕ} {D I : Finset ℕ}

lemma bulkRate (d : Pool s q G) (hp : p ∈ s.primeFactors) :
    rate s p ≤ (p:ℚ)/(p-1) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h : (1:ℚ) < p := by exact_mod_cast pp.one_lt
  have h' : 0 < (p:ℚ) := by linarith
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  rw [sig_pp pp]
  rcases d.even p hp with he|he
  · rw [he];simp [Finset.sum_range_succ]
    linarith
  rw [he];simp [Finset.sum_range_succ]
  linarith

private lemma rate_step {x : ℚ} (hx : 3 ≤ x) :
    x/(x-1)*(2*x/(2*x-2)) ≤ x/(x-2) := by
  have h1 : 0 < x-1 := by linarith
  have h2 : 0 < 2*x-2 := by linarith
  have h3 : 0 < x-2 := by linarith
  field_simp
  linarith

private lemma pure_gap_aux (hp : p.Prime) (hr : r.Prime)
    (hl : 43 ≤ p) (hk : k=2 ∨ k=4) (hpr : p < r) (hb : sig (p^k)^2 ≤ sig (r^k)) :
    2*p ≤ r := by
  by_contra! he
  have h1 := (sig_pp_bounds hr (by omega) (show 0 < k by omega)).2
  have h2 : sig (r^k) ≤ 2*r^k := by
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    linarith only [h1,Nat.mul_le_mul_right (r^k) (show r+2 ≤ 2*r by omega)]
  have h3 : p^k ≤ sig (p^k) := by
    rw [sig_pp hp]
    exact Finset.single_le_sum (f:=fun j => p^j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hh := (Nat.pow_le_pow_left h3 2).trans
    (hb.trans (h2.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left he.le k))))
  have hu : 43^k ≤ p^k := Nat.pow_le_pow_left hl _
  have hz : 0 < p^k := pow_pos hp.pos _
  rw [mul_pow] at hh
  have hle : p^k ≤ 2*2^k := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [mul_assoc,← sq]
    exact hh
  rcases hk with rfl|rfl <;> norm_num at hle hu <;> omega

private lemma pure_gap (d : Pool s q G) (ho : Odd s) (oq : Odd q)
    (hp : p ∈ s.primeFactors) (hr : r ∈ s.primeFactors) (hl : 43 ≤ p)
    (hk : k=2 ∨ k=4) (he : s.factorization p=k) (he' : s.factorization r=k)
    (hx : charge s q p=1) (hy : charge s q r=1) (hpr : p < r) :
    2*p ≤ r := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pr := Nat.prime_of_mem_primeFactors hr
  have hu := charge_eq s q p
  have hv := charge_eq s q r
  rw [he,hx,mul_one] at hu
  rw [he',hy,mul_one] at hv
  have hs : sig (p^k) ≤ sig (r^k) := by
    rw [sig_pp pp,sig_pp pr]
    exact Finset.sum_le_sum (fun _ _ => Nat.pow_le_pow_left hpr.le _)
  have hi : (sig (p^k)).factorization q ≤ (sig (r^k)).factorization q :=
    (Nat.pow_le_pow_iff_right d.pq.one_lt).mp (by rw [← hu,← hv];exact hs)
  have h := SmallRows.common_cost pp pr d.pq (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr))
    d.hq ((show 3 ∣ 6 by decide).trans d.h6) oq hk hpr
    (dvd_of_eq hu.symm) (g:=1) (hv.trans (mul_one _).symm) hi
  rw [one_pow,mul_one,← hu,← hv] at h
  exact pure_gap_aux pp pr hl hk hpr h

set_option maxHeartbeats 1600000 in
lemma bulkPure (d : Pool s q G) (ho : Odd s) (oq : Odd q) (hk : k=2 ∨ k=4)
    {m : ℕ} (hm : 43 ≤ m) (hd : ∀ p ∈ D, p ∈ s.primeFactors ∧ m ≤ p ∧
      s.factorization p=k ∧ charge s q p=1) :
    (∏ p ∈ D, rate s p) ≤ (m:ℚ)/(m-2) := by
  induction D using Finset.strongInductionOn generalizing m with
  | _ I ih =>
    have h1 : (43:ℚ) ≤ m := by exact_mod_cast hm
    rcases I.eq_empty_or_nonempty with he|hn
    · rw [he,Finset.prod_empty,le_div_iff₀ (by linarith)];linarith
    let p := I.min' hn
    have hp : p ∈ I := I.min'_mem hn
    obtain ⟨hs,hmp,he,hc⟩ := hd p hp
    have hp0 := hm.trans hmp
    have hD : ∀ r ∈ I.erase p, r ∈ s.primeFactors ∧ 2*p ≤ r ∧
        s.factorization r=k ∧ charge s q r=1 := by
      intro r hr
      obtain ⟨hne,hr'⟩ := Finset.mem_erase.mp hr
      obtain ⟨hr1,_,hr2,hr3⟩ := hd r hr'
      have hpr : p < r := lt_of_le_of_ne (I.min'_le _ hr') hne.symm
      exact ⟨hr1,pure_gap d ho oq hs hr1 hp0 hk he hr2 hc hr3 hpr,hr2,hr3⟩
    have h0 := ih (I.erase p) (Finset.erase_ssubset hp) (m:=2*p) (by omega) hD
    have h2 : (m:ℚ) ≤ p := by exact_mod_cast hmp
    rw [← Finset.mul_prod_erase _ _ hp]
    refine (mul_le_mul (bulkRate d hs) h0 (Finset.prod_nonneg
      (fun x _ => rate_nonneg s x)) (div_nonneg (by positivity) (by linarith))).trans ?_
    push_cast
    refine (rate_step (x:=p) (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

lemma Pool.part (d : Pool s q G) (hs : D ⊆ s.primeFactors) :
    (∏ p ∈ D, charge s q p) ∣ G := by
  rw [d.prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hs

lemma Pool.tail_count (d : Pool s q G) (hs : D ⊆ s.primeFactors)
    (hn : ∀ p ∈ D, charge s q p ≠ 1)
    (hc : ∀ r ∈ s.primeFactors, r < m → r ∈ I ∧ s.factorization r ≤ k)
    (hm : 0 < m) (hq : Q ≤ q) (hw : 2^250 ≤ Q^3*m^(H+1)) :
    D.card ≤ I.card*k+H := by
  let A := D.filter (fun p => charge s q p < m)
  let B := D.filter (fun p => ¬ charge s q p < m)
  let C := fun r : ℕ => D.filter (fun p => r.Prime ∧ r < m ∧ r ∣ charge s q p)
  have hA : A ⊆ I.biUnion C := by
    intro p hp
    obtain ⟨hp',hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (hn p hp')
    have ht := hd.trans (Finset.dvd_prod_of_mem (charge s q) hp')
    have hu := ht.trans ((d.part hs).trans d.hgs)
    have hh := Nat.mem_primeFactors.mpr ⟨hr,hu,d.ps.ne'⟩
    have hv := (Nat.le_of_dvd (charge_pos q (hs hp')) hd).trans_lt hl
    exact Finset.mem_biUnion.mpr ⟨r,(hc r hh hv).1,Finset.mem_filter.mpr ⟨hp',hr,hv,hd⟩⟩
  have hC (r : ℕ) (_ : r ∈ I) : (C r).card ≤ k := by
    rcases (C r).eq_empty_or_nonempty with he|⟨p,hp⟩
    · simp [he]
    obtain ⟨hp',hr,hl,hd⟩ := Finset.mem_filter.mp hp
    have ht := hd.trans (Finset.dvd_prod_of_mem (charge s q) hp')
    have hu := ht.trans ((d.part hs).trans d.hgs)
    have hh := Nat.mem_primeFactors.mpr ⟨hr,hu,d.ps.ne'⟩
    have hv : r^(C r).card ∣ s := by
      rw [← Finset.prod_const]
      refine (Finset.prod_dvd_prod_of_dvd _ (charge s q)
        (fun x hx => (Finset.mem_filter.mp hx).2.2.2)).trans ?_
      exact (d.part ((Finset.filter_subset _ _).trans hs)).trans d.hgs
    have ht' := (Nat.factorization_le_iff_dvd (pow_ne_zero (C r).card hr.ne_zero) d.ps.ne').mpr hv
    have hu' := Finsupp.le_def.mp ht' r
    rw [hr.factorization_pow,Finsupp.single_eq_same] at hu'
    exact hu'.trans (hc r hh hl).2
  have hB : B.card ≤ H := by
    by_contra! h
    have hu : m^B.card ≤ ∏ p ∈ B, charge s q p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
    have hv : m^B.card ≤ G := hu.trans
      (Nat.le_of_dvd d.hg (d.part ((Finset.filter_subset _ _).trans hs)))
    exact d.low.not_ge (hw.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hq _)
      ((Nat.pow_le_pow_right hm (show H+1 ≤ B.card from h)).trans hv)))
  have ha := (Finset.card_le_card hA).trans (Finset.card_biUnion_le_card_mul I C k hC)
  have ht : A.card+B.card=D.card := Finset.card_filter_add_card_filter_not _
  rw [← ht]
  exact Nat.add_le_add ha hB

set_option maxHeartbeats 1500000 in
lemma Pool.large_rate (d : Pool s q G) (ho : Odd s) (oq : Odd q)
    (hs : D ⊆ s.primeFactors) (hl : ∀ p ∈ D, m ≤ p)
    (hc : ∀ r ∈ s.primeFactors, r < m → r ∈ I ∧ s.factorization r ≤ k)
    (hm : 43 ≤ m) (hq : Q ≤ q) (hw : 2^250 ≤ Q^3*m^(H+1)) :
    (∏ p ∈ D, rate s p) ≤
      ((m:ℚ)/(m-2))*((m:ℚ)/(m-2))*((m:ℚ)/(m-1))^(I.card*k+H) := by
  let U := D.filter (fun p => charge s q p=1)
  let J := D.filter (fun p => ¬ charge s q p=1)
  have hi : U ⊆ D := Finset.filter_subset _ _
  have hj : J ⊆ D := Finset.filter_subset _ _
  have hi' (p : ℕ) (hp : p ∈ U) : charge s q p=1 := (Finset.mem_filter.mp hp).2
  have h2 : (∏ p ∈ U.filter (fun p => s.factorization p=2), rate s p) ≤ (m:ℚ)/(m-2) := by
    refine bulkPure d ho oq (k:=2) (.inl rfl) hm ?_
    intro p hp
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hp
    exact ⟨hs (hi hr),hl _ (hi hr),he,hi' _ hr⟩
  have h4 : (∏ p ∈ U.filter (fun p => ¬s.factorization p=2), rate s p) ≤ (m:ℚ)/(m-2) := by
    refine bulkPure d ho oq (k:=4) (.inr rfl) hm ?_
    intro p hp
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hp
    exact ⟨hs (hi hr),hl _ (hi hr),(d.even _ (hs (hi hr))).resolve_left he,hi' _ hr⟩
  have h43 : (43:ℚ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m:ℚ)-1 := by linarith
  have hm2 : 0 < (m:ℚ)-2 := by linarith
  have hI : (∏ p ∈ U, rate s p) ≤ (m:ℚ)/(m-2)*((m:ℚ)/(m-2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not U (fun p => s.factorization p=2)]
    exact mul_le_mul h2 h4 (Finset.prod_nonneg (fun p _ => rate_nonneg s p)) (by positivity)
  have h5 := d.tail_count (hj.trans hs) (fun _ hp => (Finset.mem_filter.mp hp).2) hc
    (by omega) hq hw
  have hJ : (∏ p ∈ J, rate s p) ≤ ((m:ℚ)/(m-1))^(I.card*k+H) := by
    calc
      _ ≤ ∏ _p ∈ J, ((m:ℚ)/(m-1)) := by
        refine Finset.prod_le_prod₀ (fun x _ => rate_nonneg s x) ?_
        intro p hp
        have h59 : (m:ℚ) ≤ p := by exact_mod_cast hl p (hj hp)
        refine (bulkRate d (hs (hj hp))).trans ?_
        rw [div_le_div_iff₀ (by linarith) hm1]
        linarith
      _ = _ := Finset.prod_const _
      _ ≤ ((m:ℚ)/(m-1))^(I.card*k+H) :=
        pow_le_pow_right₀ (by rw [le_div_iff₀ hm1];linarith) h5
  rw [← Finset.prod_filter_mul_prod_filter_not D (fun p => charge s q p=1)]
  exact mul_le_mul hI hJ (Finset.prod_nonneg (fun p _ => rate_nonneg s p)) (by positivity)

private def pairRate (p : ℕ) : ℚ := ((p:ℚ)^2+p+1)/(p:ℚ)^2

private lemma small_rate {I : Finset ℕ} (hi : ∀ p ∈ I, p.Prime)
    (hs : ∀ p ∈ D, p ∈ I ∧ s.factorization p=2) :
    (∏ p ∈ D, rate s p) ≤ ∏ p ∈ I, pairRate p := by
  have hu : D ⊆ I := fun p hp => (hs p hp).1
  have he : (∏ p ∈ D, rate s p) = ∏ p ∈ D, pairRate p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    unfold rate pairRate
    rw [(hs _ hp).2,sig_pp (hi p (hu hp))]
    simp [Finset.sum_range_succ]
    ring
  rw [he]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ hu
    (fun p _ => by unfold pairRate;positivity) (fun p hp _ => ?_)
  have h := (hi p hp).pos
  unfold pairRate
  rw [le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ (p:ℚ) by positivity]

private lemma low_impossible {A Q : ℕ} {x : ℚ}
    (ha : A ≤ a) (hq : Q ≤ q) (ha0 : 0 < A) (hq0 : 1 < Q) (hs : 0 < s)
    (h : 4*a*(q-1)*s ≤ (2*a+5)*q*sig s)
    (hv : (∏ p ∈ s.primeFactors, rate s p) ≤ x)
    (hc : (2*(A:ℚ)+5)*Q*x < 4*A*(Q-1:ℚ)) : False := by
  rw [prod_rate hs] at hv
  have hs' : (0:ℚ) < s := by exact_mod_cast hs
  rw [div_le_iff₀ hs'] at hv
  have h1 : 4*(a:ℚ)*(q-1:ℚ)*s ≤ (2*(a:ℚ)+5)*q*sig s := by
    generalize sig s = v at h ⊢
    have ht := (Nat.cast_le (α:=ℚ)).mpr h
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at ht
    exact ht
  have ha' : (A:ℚ) ≤ a := by exact_mod_cast ha
  have hq' : (Q:ℚ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℚ) < A := by exact_mod_cast ha0
  have hQ : (1:ℚ) < Q := by exact_mod_cast hq0
  have hx : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_left _ hs'
    exact (by positivity : 0 ≤ (sig s:ℚ)).trans hv
  have hu := mul_le_mul_of_nonneg_left hv (show 0 ≤ (2*(a:ℚ)+5)*q by positivity)
  have hp' : (0:ℚ) < a := hp.trans_le ha'
  have hq'' : (0:ℚ) < q := by linarith
  linarith only [mul_le_mul_of_nonneg_left (h1.trans hu) (show 0 ≤ (A:ℚ)*Q by positivity),
    mul_lt_mul_of_pos_right hc (show 0 < (a:ℚ)*q*s by positivity),
    mul_le_mul_of_nonneg_right ha' (show 0 ≤ 5*(Q:ℚ)*q*x*s by positivity),
    mul_le_mul_of_nonneg_right hq' (show 0 ≤ 4*(A:ℚ)*a*s by positivity)]


private lemma Pool.split_rates (d : Pool s q G) {m A Q : ℕ} {x y : ℚ}
    (hsa : ∀ p ∈ s.primeFactors, p < a)
    (hl : 4*a*(q-1)*s ≤ (2*a+5)*q*sig s) (ha : A ≤ a) (hq : Q ≤ q)
    (ha0 : 0 < A) (hq0 : 1 < Q) (hm : 0 < m)
    (hs : (∏ p ∈ s.primeFactors.filter (fun p => p < m), rate s p) ≤ x)
    (ht : (∏ p ∈ s.primeFactors.filter (fun p => ¬ p < m), rate s p) ≤ y)
    (h1 : (2*(A:ℚ)+5)*Q*x < 4*A*(Q-1:ℚ))
    (h2 : (2*(m:ℚ)+5)*Q*(x*y) < 4*m*(Q-1:ℚ)) : False := by
  let D := s.primeFactors.filter (fun p => p < m)
  let E := s.primeFactors.filter (fun p => ¬ p < m)
  have hr : (∏ p ∈ s.primeFactors, rate s p) =
      (∏ p ∈ D, rate s p)*(∏ p ∈ E, rate s p) :=
    (Finset.prod_filter_mul_prod_filter_not _ (fun p => p < m) _).symm
  rcases lt_or_ge a m with ha'|ha'
  · have he : E=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp',hbp⟩ := Finset.mem_filter.mp hp
      exact hbp ((hsa p hp').trans ha')
    rw [he,Finset.prod_empty,mul_one] at hr
    exact low_impossible ha hq ha0 hq0 d.ps hl (hr.trans_le hs) h1
  have hv : (∏ p ∈ s.primeFactors, rate s p) ≤ x*y := by
    rw [hr]
    exact mul_le_mul hs ht (Finset.prod_nonneg fun p _ => rate_nonneg s p)
      ((Finset.prod_nonneg fun p _ => rate_nonneg s p).trans hs)
  exact low_impossible ha' hq hm hq0 d.ps hl hv h2

set_option maxHeartbeats 3200000 in
lemma Pool.impossible (d : Pool s 61 G) (w : Support s 61) (oq : Odd 61)
    (ha : 61 ≤ a) (hsa : ∀ p ∈ s.primeFactors, p < a)
    (hl : 4*a*(61-1)*s ≤ (2*a+5)*61*sig s) : False := by
  let D := s.primeFactors.filter (fun p => p < 181)
  let E := s.primeFactors.filter (fun p => ¬ p < 181)
  have hE : (∏ p ∈ E, rate s p) ≤ 1235/1000 := by
    refine (d.large_rate w.odd oq (m:=181) (D:=E) (I:={3,13}) (k:=2) (H:=30)
      (Finset.filter_subset _ _) (fun _ hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun r hr hh => locate w hr hh) (by decide) (Q:=61) (by decide) (by decide)).trans ?_
    rw [show ({3,13} : Finset ℕ).card=2 by decide]
    norm_num
  have hD : (∏ p ∈ D, rate s p) ≤ 61/39 := by
    refine (small_rate (D:=D) (s:=s) (I:={3,13}) ?_ ?_).trans ?_
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl <;> decide
    · intro p hp
      obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
      have hu := locate w hm hp'
      exact ⟨hu.1,by have := d.even _ hm;omega⟩
    norm_num [pairRate]
  exact d.split_rates (m:=181) hsa hl ha (Q:=61) (by decide) (by decide)
    (by decide) (by decide) hD hE (by norm_num) (by norm_num)

end Empty.Bulk

set_option maxHeartbeats 1600000 in
lemma Empty.Budget.large250 {a b c e s α β i L G j : ℕ} (u : Empty.Budget a b 61 s α β i L G j)
    (d : Data a b c 61 e s) (hd : b ∣ row a ∨ a ∣ row b) : 2^250 ≤ 61^3*G := by
  by_contra! h
  have w := Empty.Wheel.all_support d u hd (by decide)
  have W : Empty.Support s 61 :=
    ⟨w.ps,w.pq,by decide,by decide,w.h3,w.odd,w.even,w.hbal,w.feed,w.three⟩
  have hp : G = ∏ p ∈ s.primeFactors, Supply.charge s 61 p := by
    let f := fun p : ℕ => sig (p^s.factorization p)
    have hf : ∀ p ∈ s.primeFactors, f p ≠ 0 := fun p hp =>
      (sig_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
    have hs : sig s = ∏ p ∈ s.primeFactors, f p := by
      exact w.prod_eq
    have ht : tailQ 61 s = ∏ p ∈ s.primeFactors, 61^((f p).factorization 61) := by
      unfold tailQ
      rw [hs,Nat.factorization_prod_apply hf,Finset.prod_pow_eq_pow_sum]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < tailQ 61 s from pow_pos d.pq.pos _)
    rw [← u.hG,hs,ht,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => Supply.charge_eq s 61 p)
  have hu : Empty.Bulk.Pool s 61 G :=
    ⟨d.pq,u.h.hq,by decide,u.hg,u.hgs,h,d.ps,w.even,hp⟩
  have h0 : G*weight 61 s=61*sig s := by unfold weight;rw [u.hG];ring
  apply hu.impossible W d.oq d.qa.le (fun _ ht => (d.small _ ht).1)
  linarith only [congrArg (fun t => 2*a*t) u.hbal,Nat.mul_le_mul_left G u.haj,
    congrArg (fun t => (2*a+5)*t) h0]

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Pad13

/- Newton lifting of the root 3 modulo 13. Only the resulting congruence
   and size of each candidate are used below. -/
private def advance (M v : ℕ) : ℕ := (v + row v*(2*v+1)*((2*M+1)/3)) % M

private def lift (M : ℕ) : ℕ → ℕ
  | 0 => 3
  | j+1 => advance M (lift M j)

private def small (k : ℕ) :=
  let Q := 13^k
  let v := lift Q 13
  min v (Q-1-v)

private abbrev clean (k : ℕ) :=
  13^k ∣ row (small k) ∧ ¬ 13 ∣ 2*small k+1 ∧ 2*small k+1 ≤ 13^k

private lemma root_le {a α k : ℕ} (hd : 13^α ∣ row a) (hk : k ≤ α) (hc : clean k) :
    small k ≤ a := by
  obtain ⟨hu,hv,hw⟩ := hc
  by_contra! h
  have hmul : 13^k ∣ (small k-a)*(small k+a+1) := by
    have he : row (small k) = row a + (small k-a)*(small k+a+1) := by
      obtain ⟨d,hd'⟩ := Nat.exists_eq_add_of_le h.le
      rw [hd',Nat.add_sub_cancel_left]
      unfold row
      ring
    rw [he] at hu
    exact (Nat.dvd_add_right ((pow_dvd_pow _ hk).trans hd)).mp hu
  have hp : Nat.Prime 13 := by decide
  by_cases h1 : 13 ∣ small k-a
  · have h2 : ¬ 13 ∣ small k+a+1 := by
      intro hh
      apply hv
      rw [show 2*small k+1 = (small k-a)+(small k+a+1) by omega]
      exact dvd_add h1 hh
    have hh := ((hp.coprime_iff_not_dvd.mpr h2).pow_left k).dvd_of_dvd_mul_right hmul
    have := Nat.le_of_dvd (by omega) hh
    omega
  have hh := ((hp.coprime_iff_not_dvd.mpr h1).pow_left k).dvd_of_dvd_mul_left hmul
  have := Nat.le_of_dvd (by omega) hh
  omega

private lemma short {a α k K : ℕ} (hd : 13^α ∣ row a) (hk : k ≤ α) (hu : α ≤ K)
    (hc : clean k ∧ (13^K)^50 ≤ (small k)^77) : (13^α)^50 ≤ a^77 :=
  (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 13) hu) 50).trans
    (hc.2.trans (Nat.pow_le_pow_left (root_le hd hk hc.1) 77))

private lemma step {a α k K : ℕ} (hd : 13^α ∣ row a) (hk : k ≤ α) (hu : α ≤ K)
    (hc : clean k ∧ 13^(k-1) ≤ small k) (hp : 50*K ≤ 77*(k-1)) :
    (13^α)^50 ≤ a^77 := by
  apply (show (13^α)^50 ≤ (13^(k-1))^77 by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)).trans
  exact Nat.pow_le_pow_left (hc.2.trans (root_le hd hk hc.1)) _

set_option maxHeartbeats 2000000 in
theorem tight_small {a α : ℕ} (ha : 13 < a) (oa : Odd a) (hd : 13^α ∣ row a)
    (hα : α ≤ 800) : (13^α)^50 ≤ a^77 := by
  by_cases h : α ≤ 1
  · apply (show (13^α)^50 ≤ 13^77 by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)).trans
    exact Nat.pow_le_pow_left ha.le 77
  by_cases h : α ≤ 2
  · rw [show α=2 by omega] at hd ⊢
    have ha' : 28 ≤ a := by
      by_contra! hh
      have hn : ∀ n : Fin 28, 13 < n.val → n.val % 2 = 1 → ¬ 13^2 ∣ row n.val := by
        decide +kernel
      obtain ⟨t,ht⟩ := oa
      exact hn ⟨a,by omega⟩ ha (show a % 2 = 1 by omega) hd
    exact (show (13^2)^50 ≤ 28^77 by decide +kernel).trans (Nat.pow_le_pow_left ha' _)
  by_cases h : α ≤ 4
  · exact short (k:=3) hd (by omega) h (by decide +kernel)
  by_cases h : α ≤ 7
  · exact short (k:=5) hd (by omega) h (by decide +kernel)
  by_cases h : α ≤ 11
  · exact short (k:=8) hd (by omega) h (by decide +kernel)
  by_cases h : α ≤ 17
  · exact short (k:=12) hd (by omega) h (by decide +kernel)
  by_cases h : α ≤ 26
  · exact step (k:=18) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 40
  · exact step (k:=27) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 61
  · exact step (k:=41) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 93
  · exact step (k:=62) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 143
  · exact step (k:=94) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 220
  · exact step (k:=144) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 338
  · exact step (k:=221) hd (by omega) h (by decide +kernel) (by decide)
  by_cases h : α ≤ 520
  · exact step (k:=339) hd (by omega) h (by decide +kernel) (by decide)
  exact step (k:=521) hd (by omega) hα (by decide +kernel) (by decide)

lemma witness {a α : ℕ} (ha : 0 < a) (hα : 0 < α) (hd : 169^α ∣ row a) :
    ∃ t : ℤ, (169:ℤ) ∣ t-1 ∧ (169:ℤ)^α ∣ -675-t^2 ∧ t.natAbs ≤ 45*a := by
  let u : ℤ := 15*(2*(a:ℤ)+1)
  have hu : u.natAbs ≤ 45*a := by
    unfold u
    omega
  have hh : (169:ℤ)^α ∣ -675-u^2 := by
    have h : (169:ℤ)^α ∣ (row a:ℤ) := by exact_mod_cast hd
    rw [show -675-u^2 = -900*(row a:ℤ) by unfold row u;push_cast;ring]
    exact dvd_mul_of_dvd_right h _
  have ht : (169:ℤ) ∣ (u-1)*(u+1) := by
    rw [show (u-1)*(u+1) = -676 - (-675-u^2) by ring]
    exact dvd_sub (by decide) ((dvd_pow_self _ hα.ne').trans hh)
  have ht' : (169:ℕ) ∣ (u-1).natAbs*(u+1).natAbs := by
    rw [← Int.natAbs_mul,← Int.natCast_dvd_natCast,Int.dvd_natAbs]
    exact ht
  have hp : Nat.Prime 13 := by decide
  have h1 : (169:ℤ) ∣ u-1 ∨ (169:ℤ) ∣ u+1 := by
    have hd1 : 13^2 ∣ (u-1).natAbs*(u+1).natAbs := ht'
    by_cases hb : 13 ∣ (u-1).natAbs
    · left
      have hn : ¬13 ∣ (u+1).natAbs := by
        intro hv
        rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs] at hb hv
        have h2 := dvd_sub hv hb
        rw [show (u+1)-(u-1)=2 by ring] at h2
        exact (show ¬(13:ℤ) ∣ 2 by decide) h2
      have hm : 169 ∣ (u-1).natAbs := ((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right hd1
      rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs] at hm
      exact hm
    right
    have hm : 169 ∣ (u+1).natAbs := ((hp.coprime_iff_not_dvd.mpr hb).pow_left 2).dvd_of_dvd_mul_left hd1
    rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs] at hm
    exact hm
  rcases h1 with h|h
  · exact ⟨u,h,hh,hu⟩
  refine ⟨-u,?_,by simpa only [neg_sq] using hh,by simpa using hu⟩
  rw [show -u-1 = -(u+1) by ring]
  exact dvd_neg.mpr h

private lemma den_tight (m r : ℕ) (h : 2*m ≤ r) (hr : r ≤ 9*m) :
    (den r (2*m)).natAbs^5 ≤ 169^(18*m) := by
  have hd := (den_bound _ _ h).trans ((Nat.mul_le_mul_right _
    (Nat.choose_le_choose (2*m) (by omega : r+2*m ≤ 11*m))))
  have hb := bin_upper 2 9 (11*m) (2*m) (by omega)
  rw [show 11*m-2*m=9*m by omega] at hb
  have he : (2^2*9^9)^m * (den r (2*m)).natAbs ≤ (11^11*677^2)^m := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_pow,← pow_mul,← pow_mul]
    apply (Nat.mul_le_mul_left _ hd).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  have hn := Nat.pow_le_pow_left (by decide +kernel :
    (11^11*677^2)^5 ≤ (2^2*9^9)^5 * 169^18) m
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ((2^2*9^9)^m)^5 by positivity)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left he 5).trans
  rw [pow_right_comm _ m 5,pow_right_comm _ m 5,pow_mul 169,← mul_pow]
  exact hn

private lemma large_estimate {t : ℤ} {m r a : ℕ} (hm : 1 ≤ m)
    (ht : t.natAbs ≤ 45*a) (h1 : (169:ℤ) ∣ t-1)
    (hα : (169:ℤ)^(11*m+1) ∣ -675-t^2)
    (hr : r ≤ 9*m) (hr' : 9*m ≤ r+1) (he : err t r (2*m) ≠ 0) :
    169^(37*m-5) ≤ a^5 := by
  have hdiv : (169:ℕ)^(r+2*m+1) ∣ (err t r (2*m)).natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, Nat.cast_pow]
    exact err_dvd t h1 r (2*m) _ le_rfl ((pow_dvd_pow _ (by omega : r+2*m+1 ≤ 11*m+1)).trans hα)
  have hsize := Nat.le_of_dvd (Int.natAbs_pos.mpr he) hdiv
  have hcomp : (err t r (2*m)).natAbs ≤ (num r (2*m)).natAbs + 45*a*(den r (2*m)).natAbs := by
    unfold err
    rw [sub_eq_add_neg]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_neg,Int.natAbs_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
  have hpow := Nat.mul_le_mul_right (169^(9*m-r)) (hsize.trans hcomp)
  rw [← pow_add,show r+2*m+1+(9*m-r)=11*m+1 by omega,pow_succ,add_mul] at hpow
  have hnum : (num r (2*m)).natAbs * 169^(9*m-r) ≤ 4*169^(11*m) :=
    (num_estimate m r hm hr).trans (Nat.mul_le_mul_right _ (by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9*m-r ≤ 1)
      omega))
  have hden : 45*a*(den r (2*m)).natAbs*169^(9*m-r) ≤ 45*a*(den r (2*m)).natAbs*169 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 9*m-r ≤ 1))
  have h := hpow.trans (Nat.add_le_add hnum hden)
  have hb : 169^(11*m) ≤ 169*a*(den r (2*m)).natAbs := by
    linarith only [h,Nat.zero_le (a*(den r (2*m)).natAbs)]
  have hh := Nat.pow_le_pow_left hb 5
  rw [mul_pow,mul_pow] at hh
  have hv := hh.trans (Nat.mul_le_mul_left _ (den_tight m r (by omega) hr))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 169^5*169^(18*m) by positivity)
  rw [← mul_assoc,← pow_add,← pow_add]
  rw [← pow_mul] at hv
  rw [show 37*m-5+5+18*m=11*m*5 by omega]
  exact hv.trans_eq (by rw [mul_comm (169^5),mul_assoc])

theorem tight (a α : ℕ) (ha : 13 < a) (oa : Odd a) (hd : 13^α ∣ row a) :
    (13^α)^50 ≤ a^77 := by
  by_cases h : α ≤ 800
  · exact tight_small ha oa hd h
  let m := (α-2)/22
  have hlower : 2*(11*m+1) ≤ α := by unfold m;omega
  have hupper : α ≤ 22*m+23 := by unfold m;omega
  have hm : 1 ≤ m := by omega
  have hd' : 169^(11*m+1) ∣ row a := by
    rw [show (169:ℕ)=13^2 by decide,← pow_mul]
    exact (pow_dvd_pow _ hlower).trans hd
  obtain ⟨t,h1,hα,ht⟩ := witness (by omega) (by omega) hd'
  have he : 169^(37*m-5) ≤ a^5 := by
    rcases adjacent t (9*m-1) (2*m) with he|he
    · exact large_estimate hm ht h1 hα (by omega) (by omega) he
    exact large_estimate hm ht h1 hα (by omega) (by omega) he
  by_contra! hs
  have hl := Nat.pow_lt_pow_left hs (by decide : 5 ≠ 0)
  rw [pow_right_comm a,← pow_mul (13^α),← pow_mul 13] at hl
  have hu := Nat.pow_le_pow_left he 77
  rw [show (169:ℕ)=13^2 by decide,← pow_mul,← pow_mul] at hu
  have hsmall : α*(50*5) ≤ 2*((37*m-5)*77) := by omega
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 13) hsmall)) (hu.trans_lt hl)

end RedBOneOutsideHighValuationAux.Pad13

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Offset

variable {a b W Z d m I Y L j : ℕ}

set_option maxHeartbeats 1400000 in
private lemma separated (ha : 0 < a) (hw : 0 < W) (hd : 0 < d)
    (hb : a^2 ∣ row b) (hm : m*b=W*a^2+(2*W*a+d))
    (hs : 8*W*(d+m) ≤ a) : False := by
  let r := 2*W*a+d
  have h0 : a^2 ∣ r^2+r*m+m^2 := by
    have h1 := (ZMod.natCast_eq_zero_iff _ (a^2)).mpr hb
    have h2 := congrArg (fun x : ℕ => (x : ZMod (a^2))) hm
    have h3 : (a : ZMod (a^2))^2=0 := by
      rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold row at h1
    unfold r
    push_cast at h1 h2 ⊢
    rw [h3,mul_zero,zero_add] at h2
    rw [← h2]
    linear_combination (m : ZMod (a^2))^2*h1
  have hlow : a^2*(4*W^2) < r^2+r*m+m^2 := by
    have hr : 2*W*a < r := by unfold r;omega
    linarith only [Nat.pow_lt_pow_left hr (by decide : (2:ℕ) ≠ 0),
      Nat.zero_le (r*m),Nat.zero_le (m^2)]
  have hs' : 8*(d+m) ≤ a := by
    linarith only [hs,Nat.mul_le_mul_right (8*(d+m)) (show 1 ≤ W by omega)]
  have hhigh : r^2+r*m+m^2 < a^2*(4*W^2)+a^2 := by
    unfold r
    linarith only [Nat.mul_le_mul_left a hs,Nat.pow_le_pow_left hs' 2,
      Nat.zero_le ((2*W*a+d)*m),pow_pos ha 2]
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hlow.le
  have hv' : a^2 ∣ v := (Nat.dvd_add_right (dvd_mul_right (a^2) (4*W^2))).mp
    (by rw [← hv];exact h0)
  have := Nat.le_of_dvd (show 0 < v by omega) hv'
  omega

set_option maxHeartbeats 1700000 in
private lemma error_bound (ha : 11 ≤ a) (hab : a < b) (hw : 0 < W)
    (hi : 0 < I) (hd : 0 < d)
    (hb : a^2 ∣ row b) (hm : m*b=W*a^2+(2*W*a+d))
    (hc : a^2*b*I*d ≤ W*(7*a*b^2*I+2*a^4*I+4*a^4*b^2*L)) :
    a^2 ≤ 256*W^2*b ∨ b ≤ 256*W^2*a ∨ I ≤ 256*W^2*a*b*L := by
  by_contra! h
  obtain ⟨h1,h2,h3⟩ := h
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have h4 : 16*W*d ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2*b*I by positivity)
    linarith only [Nat.mul_le_mul_left (256*W) hc,
      Nat.mul_le_mul_right (a*b*I) h1.le,Nat.mul_le_mul_right (a^3*I) h2.le,
      Nat.mul_le_mul_right (a^3*b) h3.le,Nat.zero_le (a^3*b*I)]
  have h5 : d ≤ a := by
    linarith only [h4,Nat.le_mul_of_pos_left d hw,Nat.zero_le d]
  have h6 : m*b ≤ 2*W*a^2 := by
    linarith only [hm,h5,Nat.le_mul_of_pos_left a hw,
      Nat.mul_le_mul_right (W*a) ha,Nat.zero_le (W*a)]
  have h7 : 16*W*m ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    linarith only [Nat.mul_le_mul_left (16*W) h6,Nat.mul_le_mul_right a h2.le,
      Nat.zero_le (W^2*a^2)]
  exact separated ha0 hw hd hb hm (by linarith only [h4,h7])

set_option maxHeartbeats 1800000 in
private lemma row_bound (ha : 11 ≤ a) (hab : a < b) (hw : 0 < W)
    (hi : 0 < I) (hl : b*L < I) (hz : Z*Y=W*row a) (hz' : Z ∣ row a)
    (hZ : Z*j=W*(a+2)+m) (hm : m*b=W*a^2+(2*W*a+d))
    (hc : a^2*b*I*d ≤ W*(7*a*b^2*I+2*a^4*I+4*a^4*b^2*L)) :
    a^2 ≤ 512*W*Y ∨ b^2 ≤ 512*W*Y*a^2 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hz1 : Z ∣ m^2+3*m*W+3*W^2 := by
    have h1 := (ZMod.natCast_eq_zero_iff _ Z).mpr hz'
    have h2 := (ZMod.natCast_eq_zero_iff _ Z).mpr
      (show Z ∣ W*(a+2)+m by rw [← hZ];exact dvd_mul_right _ _)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold row at h1
    push_cast at h1 h2 ⊢
    linear_combination (W : ZMod Z)^2*h1 + ((m:ZMod Z)+W-W*a)*h2
  have hz2 := Nat.le_of_dvd (by positivity) hz1
  have hd : d ≤ 7*W*b+6*W*a^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2*b*I by positivity)
    linarith only [hc,Nat.mul_le_mul_right (4*W*a^4*b) hl.le,
      Nat.mul_le_mul_right (7*W*a*b^2*I) (show 1 ≤ a by omega),
      Nat.mul_le_mul_right (2*W*a^4*I) (show 1 ≤ b by omega)]
  have hm1 : m*b ≤ 9*W*(a^2+b) := by
    linarith only [hd,hm,Nat.mul_le_mul_left W (Nat.le_self_pow (by decide : 2 ≠ 0) a),
      Nat.zero_le (W*b)]
  have hza : W*a^2 ≤ Z*Y := by
    rw [hz]
    exact Nat.mul_le_mul_left _ (by unfold row;omega)
  rcases le_total (a^2) b with hx|hx
  · left
    have hm2 : m ≤ 18*W := by
      apply Nat.le_of_mul_le_mul_right _ hb0
      linarith only [hm1,Nat.mul_le_mul_left W hx]
    have hh : Z ≤ 512*W^2 := by
      linarith only [hz2,Nat.pow_le_pow_left hm2 2,Nat.mul_le_mul_right W hm2,
        Nat.zero_le (W^2)]
    apply Nat.le_of_mul_le_mul_left _ hw
    linarith only [hza,Nat.mul_le_mul_right Y hh]
  right
  have hm2 : m*b ≤ 18*W*a^2 := by linarith only [hm1,Nat.mul_le_mul_left W hx]
  have hh : Z*b^2 ≤ 512*W^2*a^4 := by
    linarith only [Nat.mul_le_mul_right (b^2) hz2,Nat.pow_le_pow_left hm2 2,
      Nat.mul_le_mul hm2 (Nat.mul_le_mul_left W hx),
      Nat.mul_le_mul_left (W^2) (Nat.pow_le_pow_left hx 2),Nat.zero_le (W^2*a^4)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < W*a^2 by positivity)
  linarith only [Nat.mul_le_mul_right (b^2) hza,Nat.mul_le_mul_right Y hh]

set_option maxHeartbeats 2000000 in
lemma derive (ha : 11 ≤ a) (hab : a < b) (hw : 0 < W)
    (hi : 0 < I) (hl : b*L < I) (hz : Z*Y=W*row a) (hz' : Z ∣ row a)
    (hb : a^2 ∣ row b)
    (hj : a^2*b^2*(Y+j)*I=Y*row a*row b*(I+L)) :
    (a^2 ≤ 256*W^2*b ∨ b ≤ 256*W^2*a ∨ I ≤ 256*W^2*a*b*L) ∧
    (a^2 ≤ 512*W*Y ∨ b^2 ≤ 512*W*Y*a^2) := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  let C := (2*a+1)*b^2*I+(3*a^2+2*a+1)*b*I+(row a)^2*I+(row a)^2*row b*L
  have hC : 0 < C := by unfold C;positivity
  have hc : C ≤ 7*a*b^2*I+2*a^4*I+4*a^4*b^2*L := by
    have hA : 4*row a ≤ 5*a^2 := by unfold row;nlinarith only [ha]
    have hA2 : (row a)^2 ≤ 2*a^4 := by
      linarith only [Nat.pow_le_pow_left hA 2,Nat.zero_le (a^4)]
    have hB : row b ≤ 2*b^2 := by unfold row;nlinarith only [ha,hab]
    have h2 : 3*a^2+2*a+1 ≤ 4*a*b := by
      nlinarith only [ha,hab,Nat.mul_le_mul_left a hab.le]
    unfold C
    linarith only [Nat.mul_le_mul_right (b^2*I) (show 2*a+1 ≤ 3*a by omega),
      Nat.mul_le_mul_right (b*I) h2,Nat.mul_le_mul_right I hA2,
      Nat.mul_le_mul_right L (Nat.mul_le_mul hA2 hB)]
  have h1 : a^2*b^2*(W*row a+Z*j)*I=W*(row a)^2*row b*(I+L) := by
    rw [← hz]
    calc
      _ = Z*(a^2*b^2*(Y+j)*I) := by ring
      _ = Z*Y*row a*row b*(I+L) := by rw [hj];ring
      _ = _ := by rw [hz];ring
  have h2 : a^2*b^2*I*(Z*j) =
      a^2*b^2*I*(W*(a+2))+a^2*b*I*(W*a^2+2*W*a)+W*C := by
    unfold C
    unfold row at h1 ⊢
    linarith only [h1]
  have h3 : W*(a+2) ≤ Z*j := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2*b^2*I by positivity)
    rw [h2]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h3
  have h4 : a^2*b*I*(m*b)=a^2*b*I*(W*a^2+2*W*a)+W*C := by
    rw [hm] at h2
    linarith only [h2]
  have h5 : W*a^2+2*W*a < m*b := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (a^2*b*I))
    rw [h4]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hw hC)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h5.le
  have hd0 : 0 < d := by omega
  have h6 : a^2*b*I*d ≤ W*(7*a*b^2*I+2*a^4*I+4*a^4*b^2*L) := by
    rw [hd] at h4
    linarith only [h4,Nat.mul_le_mul_left W hc]
  rw [add_assoc] at hd
  exact ⟨error_bound ha hab hw hi hd0 hb hd h6,
    row_bound ha hab hw hi hl hz hz' hm hd h6⟩

end Empty.Offset

namespace Empty

set_option maxHeartbeats 1200000 in
lemma Budget.offset {a b q s α β i L G j : ℕ}
    (d : Budget a b q s α β i L G j) (hb : a^2 ∣ row b) :
    ∃ W : ℕ, (W=1 ∨ W*q^α=weight q s) ∧
    (a^2 ≤ 256*W^2*b ∨ b ≤ 256*W^2*a ∨ q^i ≤ 256*W^2*a*b*L) ∧
    (a^2 ≤ 512*W*weight q s ∨ b^2 ≤ 512*W*weight q s*a^2) := by
  have hI := pow_pos d.h.pq.pos i
  have hY : 0 < weight q s := by
    by_contra! h
    rw [d.hI,show weight q s=0 by omega,zero_mul,zero_mul] at hI
    omega
  have he : a^2*b^2*(weight q s+j)*q^i=weight q s*row a*row b*(q^i+L) := by
    calc
      _ = ((weight q s+j)*a^2*b^2*(q^α*q^β))*weight q s := by rw [d.hI];ring
      _ = _ := by rw [d.he];ring
  have hY' : weight q s=q^(1+(sig s).factorization q) := by
    unfold weight tailQ
    rw [pow_add,pow_one]
  rcases le_total (1+(sig s).factorization q) α with ha|ha
  · have hd : weight q s ∣ row a := by
      rw [hY']
      exact (pow_dvd_pow q ha).trans d.h.hA
    obtain ⟨Z,hz⟩ := hd
    refine ⟨1,Or.inl rfl,?_⟩
    refine Offset.derive (Z:=Z) d.h.ha d.h.hab (by decide) hI d.h.hlb ?_ ?_ hb he
    · rw [one_mul,hz,mul_comm]
    · rw [hz];exact dvd_mul_left _ _
  obtain ⟨W,hw⟩ : q^α ∣ weight q s := by rw [hY'];exact pow_dvd_pow _ ha
  obtain ⟨Z,hz⟩ := d.h.hA
  have hw0 : 0 < W := by by_contra! h;rw [hw,show W=0 by omega,mul_zero] at hY;omega
  refine ⟨W,Or.inr (by rw [hw,mul_comm]),?_⟩
  refine Offset.derive (Z:=Z) d.h.ha d.h.hab hw0 hI d.h.hlb ?_ ?_ hb he
  · rw [hw,hz];ring
  · rw [hz];exact dvd_mul_left _ _

end Empty

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Grid

open PairBudget
variable {a b q s α β i T L G j : ℕ}

structure Joint (a b q s α β i T L G j : ℕ) : Prop where
  d : Budget a b q s α β i L G j
  ds : Interpolation.Setup a b q α β i T L 0 2
  hs : a^2 ∣ row b
  h1 : a % 3 = 1
  hb : 13 ≤ b
  hx : (q^α)^50 ≤ a^77
  hr : (q^β)^50 ≤ b^77
  strong : cmp (params a b q α β i T L) ⟨570,570,0,0,661,1425,0,37317⟩ ⟨0,0,2086,2086,0,0,0,0⟩

namespace Joint

variable (d : Joint a b q s α β i T L G j)
include d

lemma h : Input a b q α β i L := d.d.h

lemma equality : q^i+L=b^2*T := by
  simpa only [pow_zero,one_mul] using d.ds.he

lemma size : b^2*T ≤ q^i*2 := by
  have hx : L ≤ q^i := (Nat.le_mul_of_pos_left L d.h.pb.pos).trans d.h.hlb.le
  linarith only [d.equality,hx]

lemma index : α+β ≤ i := by
  apply (Nat.pow_le_pow_iff_right d.h.pq.one_lt).mp
  rw [pow_add]
  exact le_trans (Nat.le_mul_of_pos_left (q^α*q^β) d.h.pa.pos) (by rw [← mul_assoc];exact d.h.hi)

lemma bigA : q^α*2 ≤ a^2 := by
  have ha := d.h.ha
  have hq := d.h.hq
  have h3 : 3 ∣ row a := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold row
    push_cast
    rw [Interpolation.mod_one d.h1]
    decide
  have hq3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h;omega
  have h := ((d.ds.pq.coprime_iff_not_dvd.mpr hq3).pow_left α).mul_dvd_of_dvd_of_dvd
    d.ds.hA h3
  have hb := Nat.le_of_dvd (by unfold row;positivity) h
  unfold row at hb
  nlinarith

lemma bigB : a^2*q^β ≤ b^2*2 := by
  have h := (((Nat.coprime_primes d.h.pa d.h.pq).mpr d.h.hqa.ne').pow_left 2
    |>.pow_right β).mul_dvd_of_dvd_of_dvd d.hs d.h.hB
  rw [mul_comm (b^2)]
  exact (Nat.le_of_dvd (by unfold row;positivity) h).trans (row_bound (by have := d.hb;omega)).le

lemma v8 : (q^β)^7 ≤ b^2*(q^i)^2*L^5*2^25 := by
  have hi := d.index
  have h : q^i=q^(i-β)*q^β := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have hb := d.hb
  have he : b*L ≤ q^(i-β)*q^β := by rw [← h];exact d.h.hlb.le
  have hd : b^2 ∣ q^(i-β)*q^β+L := by rw [← h,d.equality];exact dvd_mul_right _ _
  have hv := power_estimate (by omega) d.h.pq (lt_of_lt_of_le (by decide) d.h.hl)
    he d.h.hB hd ⟨β,rfl⟩ ⟨i-β,rfl⟩
  rw [h]
  linarith only [Nat.mul_le_mul_right ((q^β)^2) hv,
    Nat.zero_le (b^2*(q^(i-β))^2*L^5*(q^β)^2)]

lemma normB {S : ℕ} (hlS : L ≤ S) (htS : T ≤ S) : q^β ≤ S^2*2^2 := by
  have hp : q^β ∣ T^2+T*L+L^2 := by
    have hb := d.ds.hB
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
  have hl : 0 < L := lt_of_lt_of_le (by decide) d.h.hl
  have h := Nat.le_of_dvd (show 0 < T^2+T*L+L^2 by positivity) hp
  linarith only [h,Nat.pow_le_pow_left htS 2,Nat.mul_le_mul htS hlS,
    Nat.pow_le_pow_left hlS 2,Nat.zero_le (S^2)]

set_option maxHeartbeats 1000000 in
lemma off :
    a^2 ≤ b*2^8 ∨ a^2*(q^α)^4*(q^β)^2 ≤ b*(q^i)^2*2^8 ∨
    b ≤ a*2^8 ∨ b*(q^α)^4*(q^β)^2 ≤ a*(q^i)^2*2^8 ∨
    q^i ≤ a*b*L*2^8 ∨ (q^α)^4*(q^β)^2 ≤ a*b*q^i*L*2^8 := by
  obtain ⟨W,hw,h,_⟩ := d.d.offset d.hs
  rcases hw with rfl|hw
  · rcases h with h|h|h
    · exact .inl (by linarith only [h])
    · exact .inr (.inr (.inl (by linarith only [h])))
    · exact .inr (.inr (.inr (.inr (.inl (by linarith only [h])))))
  have hI : q^i=W*q^α*q^α*q^β := by rw [hw,d.d.hI]
  rcases h with h|h|h
  · right;left
    rw [hI]
    linarith only [Nat.mul_le_mul_right ((q^α)^4*(q^β)^2) h]
  · right;right;right;left
    rw [hI]
    linarith only [Nat.mul_le_mul_right ((q^α)^4*(q^β)^2) h]
  · right;right;right;right;right
    apply Nat.le_of_mul_le_mul_left _ (pow_pos d.h.pq.pos i)
    rw [hI] at h ⊢
    linarith only [Nat.mul_le_mul_right ((q^α)^4*(q^β)^2) h]

set_option maxHeartbeats 1000000 in
lemma ob :
    a^2*q^α*q^β ≤ q^i*2^9 ∨ a^2*(q^α)^3*(q^β)^2 ≤ (q^i)^2*2^9 ∨
    b^2*q^α*q^β ≤ a^2*q^i*2^9 ∨ b^2*(q^α)^3*(q^β)^2 ≤ a^2*(q^i)^2*2^9 := by
  obtain ⟨W,hw,_,h⟩ := d.d.offset d.hs
  rw [d.d.hI]
  rcases hw with rfl|hw
  · rcases h with h|h
    · left;linarith only [Nat.mul_le_mul_right (q^α*q^β) h]
    · right;right;left;linarith only [Nat.mul_le_mul_right (q^α*q^β) h]
  rw [← hw] at h ⊢
  rcases h with h|h
  · right;left;linarith only [Nat.mul_le_mul_right ((q^α)^3*(q^β)^2) h]
  · right;right;right;linarith only [Nat.mul_le_mul_right ((q^α)^3*(q^β)^2) h]

lemma hu : ∀ t, 0 < val ⟨a,b,q^α,q^β,q^i,L,T,2⟩ t := by
  intro t
  have ha := d.h.pa.pos
  have hb := d.h.pb.pos
  have hq := d.h.pq.pos
  have hl : 0 < L := lt_of_lt_of_le (by decide) d.h.hl
  have ht : 0 < T := by
    by_contra! ht
    have he := d.equality
    rw [show T=0 by omega,mul_zero] at he
    omega
  simp only [val]
  positivity

lemma arc :
    a^4 ≤ b^3*2^9 ∨ a*T ≤ b*L*2^9 ∨ (q^α)^2*(q^β)^2 ≤ q^i := by
  rcases le_total i (2*(α+β)) with hh|hh
  · rcases d.h.second d.ds d.hs hh with h|h
    · left
      rw [mul_comm (b^3)]
      exact h
    right;left
    simpa only [show (512:ℕ)=2^9 by decide,mul_comm,mul_left_comm,mul_assoc] using h
  right;right
  rw [← mul_pow,← pow_add,← pow_mul,mul_comm (α+β)]
  exact Nat.pow_le_pow_right d.h.pq.pos hh

end Joint

def gridTwo (O U : List Interpolation.Index) (k d z : ℕ) : Rect.Block :=
  .rect (O.map fun o => ⟨d,0,o.u,o.v,o.h,0,0,0⟩)
    (U.map fun t => ⟨t.u,t.v,0,0,0,k-t.h,t.h,z⟩)

end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b q α β i L T t u k W N V X : ℕ}

set_option maxHeartbeats 800000 in
lemma first (d : Input a b q α β i L)
    (hi : i ≤ 2*β) (he : q^i+L=a^2*b*T) :
    ∃ t : ℕ, 0 < t ∧ q^i*b*t=q^i+L*(row b)^2 ∧ a^2 ∣ t+b^3+2*b^2+3*b+2 := by
  have hq : 0 < q^i := pow_pos d.pq.pos _
  have hb := d.pb.pos
  have h0 : q^i ∣ (row b)^2 := by
    apply (pow_dvd_pow q hi).trans
    rw [mul_comm 2 β,pow_mul]
    exact pow_dvd_pow_of_dvd d.hB _
  obtain ⟨v,hv⟩ := h0
  have hbd : b ∣ 1+L*v := by
    apply ((Nat.coprime_primes d.pb d.pq).mpr (d.hqa.trans d.hab).ne' |>.pow_right i).dvd_of_dvd_mul_left
    rw [show q^i*(1+L*v) = q^i+L*(row b)^2 by rw [hv];ring]
    refine ⟨a^2*T+L*(b^3+2*b^2+3*b+2),?_⟩
    unfold row
    linarith only [he]
  obtain ⟨t,ht⟩ := hbd
  have h : q^i*b*t=q^i+L*(row b)^2 := by rw [hv,mul_assoc,← ht];ring
  refine ⟨t,Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at ht;omega),h,?_⟩
  have hqa := (Nat.coprime_primes d.pa d.pq).mpr d.hqa.ne'
  have h0 : a^2 ∣ q^i*(t+b^3+2*b^2+3*b+2) := by
    refine ⟨T*(row b)^2,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hb
    have h1 := congrArg (fun y => y*(row b)^2) he
    unfold row at h1 h ⊢
    linarith only [h1,h]
  exact ((hqa.pow_left 2).pow_right i).dvd_of_dvd_mul_left h0

set_option maxHeartbeats 1000000 in
lemma firstDiv (hu : 0 < u) (hA : row a = b*u)
    (ht : a^2 ∣ t+b^3+2*b^2+3*b+2) (ha : a.Prime) :
    ∃ N k W : ℕ, 0 < N ∧ 0 < k ∧ 0 < W ∧
      u^3*(t+2)+3*u^2+2*u+1+a*(3*u^2+4*u+3)=N*a^2 ∧
      N+2*a+3=k*u ∧
      (2*a+1)*(b+2)+3*u*(1+a)+u^2*(t+2)=k*a^2 ∧
      N^2+4*N+7=W*u ∧ W+2*k*(2*a+1)=k^2*u+4*b := by
  unfold row at hA
  have hN : a^2 ∣ u^3*(t+2)+3*u^2+2*u+1+a*(3*u^2+4*u+3) := by
    apply (ZMod.natCast_eq_zero_iff _ (a^2)).mp
    have h1 := (ZMod.natCast_eq_zero_iff _ (a^2)).mpr ht
    have h2 := congrArg (fun z : ℕ => (z:ZMod (a^2))) hA
    push_cast at h2
    have h3 := (ZMod.natCast_eq_zero_iff _ (a^2)).mpr (dvd_refl (a^2))
    push_cast at h1 h3 ⊢
    have h4 : (b:ZMod (a^2))*u=a+1 := by rw [← h2,h3,zero_add]
    have h5 := congrArg (fun y : ZMod (a^2) => y*u^3) h1
    rw [show ((t:ZMod (a^2))+b^3+2*b^2+3*b+2)*u^3 =
        (u:ZMod (a^2))^3*(t+2)+(b*u)^3+2*(b*u)^2*u+3*(b*u)*u^2 by ring,
      h4,zero_mul] at h5
    linear_combination h5 - ((a:ZMod (a^2))+3+2*u)*h3
  obtain ⟨N,hN⟩ := hN
  rw [mul_comm (a^2)] at hN
  have hn : 0 < N := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hN;omega)
  have hh : (N+2*a+3)*a^2=u*((2*a+1)*(b+2)+3*u*(1+a)+u^2*(t+2)) := by
    linarith only [hN,congrArg (fun z => (2*a+1)*z) hA]
  have hcop : a.Coprime u := by
    apply ha.coprime_iff_not_dvd.mpr
    intro hc
    exact not_dvd_sq_add_self_add_one ha (by rw [hA];exact dvd_mul_of_dvd_right hc b)
  have hk : u ∣ N+2*a+3 :=
    (hcop.symm.pow_right 2).dvd_of_dvd_mul_right ⟨_,hh⟩
  obtain ⟨k,hk⟩ := hk
  rw [mul_comm u] at hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hk;omega)
  have hk' : (2*a+1)*(b+2)+3*u*(1+a)+u^2*(t+2)=k*a^2 := by
    apply Nat.eq_of_mul_eq_mul_left hu
    rw [hk] at hh
    linarith only [hh]
  have hw : N^2+4*N+7+u*(2*k*(2*a+1))=u*(k^2*u+4*b) := by
    linarith only [hA,congrArg (fun z => z^2) hk,congrArg (fun z => z*(2*a+1)) hk]
  have hW : u ∣ N^2+4*N+7 := (Nat.dvd_add_left (dvd_mul_right u _)).mp ⟨_,hw⟩
  obtain ⟨W,hW⟩ := hW
  rw [mul_comm u] at hW
  refine ⟨N,k,W,hn,hk0,Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hW;omega),
    hN,hk,hk',hW,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hu
  linarith only [hw,hW]

set_option maxHeartbeats 1300000 in
lemma nextDiv (hu : 0 < u) (hA : row a = b*u)
    (hk : (2*a+1)*(b+2)+3*u*(1+a)+u^2*(t+2)=k*a^2)
    (hw : W+2*k*(2*a+1)=k^2*u+4*b) :
    let Y := 2*k+W+8
    ∃ V : ℕ, 0 < V ∧ 3*Y^2+16*k^2=V*u ∧
      V+(4*k+Y*(2*a+1))*(k^2*(2*a+1)) =
        4*b*Y^2+(4*k+Y*(2*a+1))*(4*k*b+12*(a+1)+4*u*(t+2)) := by
  intro Y
  let C := k^2*(2*a+1)
  let D := 4*k*b+12*(a+1)+4*u*(t+2)
  unfold row at hA
  have h : Y*(2*a+1)+u*D=4*k+u*C := by
    unfold Y D C
    linarith only [hk,congrArg (fun z => z*(2*a+1)) hw,congrArg (fun z => z*k) hA]
  have h1 : 3*Y^2+16*k^2+u*((4*k+Y*(2*a+1))*C) =
      u*(4*b*Y^2+(4*k+Y*(2*a+1))*D) := by
    linarith only [congrArg (fun z => z*(4*k+Y*(2*a+1))) h,congrArg (fun z => z*Y^2) hA]
  obtain ⟨V,hV⟩ : u ∣ 3*Y^2+16*k^2 :=
    (Nat.dvd_add_left (dvd_mul_right u _)).mp ⟨_,h1⟩
  rw [mul_comm u] at hV
  have hv : 0 < V := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0,zero_mul] at hV
    have : 0 < Y^2 := by unfold Y;positivity
    omega)
  refine ⟨V,hv,hV,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hu
  change u*(V+(4*k+Y*(2*a+1))*C)=u*(4*b*Y^2+(4*k+Y*(2*a+1))*D)
  linarith only [hV,h1]

set_option maxHeartbeats 1800000 in
private lemma residues {R : Type} [CommRing R] {a b k W V : R}
    (ha : a^2+a+1=0) (hb : a=b ∨ a+b+1=0)
    (hk : (2*a+1)*(b+2)=k*a^2)
    (hw : W+2*k*(2*a+1)=4*b)
    (hv : V+(4*k+(2*k+W+8)*(2*a+1))*(k^2*(2*a+1)) =
      4*b*(2*k+W+8)^2+(4*k+(2*k+W+8)*(2*a+1))*(4*k*b+12*(a+1))) :
    (W^2+22*W+196=0 ∧ V^2+508608-192*V=0) ∨
    (W^2+4*W+52=0 ∧ V^2+384*V+38592=0) := by
  have h : k=(2*a+1)*(b+2)*a := by
    linear_combination -a*hk - k*(a-1)*ha
  rcases hb with hb|hb
  · left
    rw [← hb] at h hw hv
    have h1 : k = -3*a-3 := by linear_combination h+(2*a+3)*ha
    rw [h1] at hw hv
    have h2 : W=10*a-6 := by linear_combination hw+12*ha
    rw [h2] at hv
    have h3 : V = -816*a-312 := by
      linear_combination hv+(-144*a^3-24*a^2+1144*a+264)*ha
    rw [h2,h3]
    constructor
    · linear_combination 100*ha
    · linear_combination 665856*ha
  right
  have hb' : b = -a-1 := by linear_combination hb
  rw [hb'] at h hw hv
  have h1 : k = -3 := by linear_combination h+(3-2*a)*ha
  rw [h1] at hw hv
  have h2 : W=8*a+2 := by linear_combination hw
  rw [h2] at hv
  have h3 : V=48*a-168 := by linear_combination hv+(-160*a-16)*ha
  rw [h2,h3]
  constructor
  · linear_combination 64*ha
  · linear_combination 2304*ha

set_option maxHeartbeats 1300000 in
lemma estimates (hA : row a=b*u) (hab : a ≤ b)
    (hx : X ∣ u) (hb : X ∣ b-a ∨ X ∣ a+b+1)
    (hk : (2*a+1)*(b+2)+3*u*(1+a)+u^2*(t+2)=k*a^2)
    (hw : W+2*k*(2*a+1)=k^2*u+4*b)
    (hv : V+(4*k+(2*k+W+8)*(2*a+1))*(k^2*(2*a+1)) =
      4*b*(2*k+W+8)^2+(4*k+(2*k+W+8)*(2*a+1))*(4*k*b+12*(a+1)+4*u*(t+2))) :
    X ≤ W^2+22*W+196 ∧ X ≤ V^2+384*V+508608 := by
  unfold row at hA
  have h1 := congrArg (fun n : ℕ => (n:ZMod X)) hA
  have h2 := congrArg (fun n : ℕ => (n:ZMod X)) hk
  have h3 := congrArg (fun n : ℕ => (n:ZMod X)) hw
  have h4 := congrArg (fun n : ℕ => (n:ZMod X)) hv
  have h5 : (a:ZMod X)=b ∨ (a:ZMod X)+b+1=0 := by
    rcases hb with hb|hb
    · have h := (ZMod.natCast_eq_zero_iff _ X).mpr hb
      rw [Nat.cast_sub hab] at h
      exact .inl (sub_eq_zero.mp h).symm
    · right
      have h := (ZMod.natCast_eq_zero_iff _ X).mpr hb
      push_cast at h
      exact h
  push_cast at h1 h2 h3 h4
  have h0 := (ZMod.natCast_eq_zero_iff _ X).mpr hx
  simp only [h0,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero] at h1 h2 h3 h4
  rcases residues h1 h5 h2 h3 h4 with ⟨h6,h7⟩|⟨h6,h7⟩
  · constructor
    · exact Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ X).mp (by push_cast;exact h6))
    have hpos : 192*V<V^2+508608 := by
      rcases le_total 192 V with h|h
      · linarith only [Nat.mul_le_mul_right V h]
      omega
    have hd : X ∣ V^2+508608-192*V := by
      apply (ZMod.natCast_eq_zero_iff _ X).mp
      rw [Nat.cast_sub hpos.le]
      push_cast
      exact h7
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hpos) hd
    omega
  have hd : X ∣ W^2+4*W+52 := (ZMod.natCast_eq_zero_iff _ X).mp (by push_cast;exact h6)
  have hd' : X ∣ V^2+384*V+38592 := (ZMod.natCast_eq_zero_iff _ X).mp (by push_cast;exact h7)
  have := Nat.le_of_dvd (by positivity) hd
  have := Nat.le_of_dvd (by positivity) hd'
  omega

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Wheel
variable {a b q α β i L T t u k W N V X I x y : ℕ}

set_option maxHeartbeats 1000000 in
private lemma firstSize (hb : 11 ≤ b) (ht : 0 < t)
    (he : I*b*t=I+L*(row b)^2) :
    I*t ≤ 2*L*b^3 ∧ I ≤ 2*L*b^3 := by
  have hb0 : 0 < b := by omega
  have h1 : 8*row b ≤ 9*b^2 := by
    unfold row
    linarith only [Nat.mul_le_mul_left b hb,hb]
  have hh : 8*I ≤ I*b*t := by
    calc
      _ = I*8 := by ring
      _ ≤ I*b := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ ht
  have h2 : I*t ≤ 2*L*b^3 := by
    apply Nat.le_of_mul_le_mul_left _ hb0
    linarith only [he,hh,Nat.mul_le_mul_left L (Nat.pow_le_pow_left h1 2),
      Nat.zero_le (L*b^4)]
  exact ⟨h2,(Nat.le_mul_of_pos_right I ht).trans h2⟩

set_option maxHeartbeats 1300000 in
private lemma nSize (ha : 11 ≤ a) (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hi : 0 < I) (hA : row a=b*u) (he : I*t ≤ 2*L*b^3)
    (hN : u^3*(t+2)+3*u^2+2*u+1+a*(3*u^2+4*u+3)=N*a^2)
    (h1 : a^4*L*y ≤ I*x) (h2 : a^3*y ≤ b^2*x) :
    N*y ≤ 24*x := by
  have ha0 : 0 < a := by omega
  have hu0 : 8*(b*u) ≤ 9*a^2 := by
    rw [← hA]
    unfold row
    linarith only [Nat.mul_le_mul_left a ha,ha]
  have hh : N*a^2 ≤ 3*u^3*t+11*a*u^2 := by
    linarith only [hN,Nat.mul_le_mul_left (u^3) ht,Nat.mul_le_mul_right (u^2) ha,
      Nat.mul_le_mul_left u hu,Nat.mul_le_mul_left (a*u) hu,Nat.mul_le_mul_left a hu,hu]
  have hA1 : 512*(3*u^3*t*y) ≤ 4374*a^2*x := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos hb 3) hi)
    have hp := Nat.mul_le_mul (Nat.pow_le_pow_left hu0 3) he
    linarith only [Nat.mul_le_mul_right y hp,Nat.mul_le_mul_left (a^2*b^3) h1]
  have hA2 : 64*(11*a*u^2*y) ≤ 891*a^2*x := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 2)
    linarith only [Nat.mul_le_mul_right (a*y) (Nat.pow_le_pow_left hu0 2),
      Nat.mul_le_mul_left (a^2) h2]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos ha0 2)
  linarith only [Nat.mul_le_mul_right y hh,hA1,hA2,Nat.zero_le (a^2*x)]

set_option maxHeartbeats 1100000 in
private lemma vSize (ha : 11 ≤ a) (hu : 0 < u) (hv : 0 < V)
    (hA : row a=b*u) (hk : N+2*a+3=k*u) (hw : N^2+4*N+7=W*u)
    (hV : 3*(2*k+W+8)^2+16*k^2=V*u) (hx : X ≤ V^2+384*V+508608)
    (h1 : W*y ≤ 8192*x) (h2 : b*y ≤ a*x) (hab : a < b) :
    a^2*y^2 ≤ 2^34*b*x^2 ∧ X*a^4*y^4 ≤ 2^86*b^2*x^4 := by
  have ha0 : 0 < a := by omega
  have h0 : a^2 ≤ b*u := by rw [← hA];unfold row;omega
  have hy : y ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ ha0
    exact (Nat.mul_le_mul_right y hab.le).trans h2
  have hay : a*y ≤ u*x := by
    apply Nat.le_of_mul_le_mul_left _ ha0
    linarith only [Nat.mul_le_mul_right y h0,Nat.mul_le_mul_right u h2]
  have hky : k*y ≤ 8196*x := by
    apply Nat.le_of_mul_le_mul_left _ hu
    have hh : N ≤ W*u := by rw [← hw];omega
    linarith only [congrArg (fun v => v*y) hk,Nat.mul_le_mul_right y hh,
      Nat.mul_le_mul_left u h1,Nat.mul_le_mul_right y ha,hay,Nat.zero_le (u*x)]
  have hY : (2*k+W+8)*y ≤ 24592*x := by linarith only [hky,h1,hy]
  have h1 : V*u*y^2 ≤ 2^32*x^2 := by
    rw [← hV]
    linarith only [Nat.pow_le_pow_left hky 2,Nat.pow_le_pow_left hY 2,Nat.zero_le (x^2)]
  have h2 : V*a^2*y^2 ≤ 2^32*b*x^2 := by
    linarith only [Nat.mul_le_mul_left (V*y^2) h0,Nat.mul_le_mul_left b h1]
  constructor
  · linarith only [h2,Nat.mul_le_mul_right (a^2*y^2) hv,Nat.zero_le (b*x^2)]
  have hs : X ≤ 2^19*V^2 := by
    linarith only [hx,hv,Nat.mul_le_mul_left V hv]
  linarith only [Nat.mul_le_mul_right (a^4*y^4) hs,Nat.pow_le_pow_left h2 2,
    Nat.zero_le (b^2*x^4)]

set_option maxHeartbeats 1400000 in
private lemma scaled (ha : 11 ≤ a) (hab : a < b) (hu : 0 < u)
    (hn : 0 < N) (hv : 0 < V) (hA : row a=b*u)
    (hk : N+2*a+3=k*u) (hw : N^2+4*N+7=W*u)
    (hV : 3*(2*k+W+8)^2+16*k^2=V*u)
    (hx : X ≤ W^2+22*W+196) (hx' : X ≤ V^2+384*V+508608)
    (h : N*y ≤ 24*x) :
    a^2*y^2 ≤ 2^16*b*x^2 ∧ X*a^4*y^4 ≤ 2^35*b^2*x^4 ∧
    ((a^4 ≤ 2^34*b^3 ∧ X*a^8 ≤ 2^86*b^6) ∨
      (a^6*y^4 ≤ 2^34*b^3*x^4 ∧ X*a^12*y^8 ≤ 2^86*b^6*x^8)) := by
  have ha0 : 0 < a := by omega
  have hw0 : 0 < W := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hw;omega)
  have hw1 : W*u ≤ 12*N^2 := by linarith only [hw,hn,Nat.mul_le_mul_left N hn]
  have hw2 : W*u*y^2 ≤ 8192*x^2 := by
    linarith only [Nat.pow_le_pow_left h 2,Nat.mul_le_mul_right (y^2) hw1,Nat.zero_le (x^2)]
  have h0 : a^2 ≤ b*u := by rw [← hA];unfold row;omega
  have hw3 : W*a^2*y^2 ≤ 8192*x^2*b := by
    linarith only [Nat.mul_le_mul_right b hw2,Nat.mul_le_mul_left (W*y^2) h0]
  have h4 : X ≤ 219*W^2 := by linarith only [hx,hw0,Nat.mul_le_mul_left W hw0]
  refine ⟨?_,?_,?_⟩
  · linarith only [hw3,Nat.mul_le_mul_right (a^2*y^2) hw0,Nat.zero_le (b*x^2)]
  · linarith only [Nat.mul_le_mul_right (a^4*y^4) h4,Nat.pow_le_pow_left hw3 2,
      Nat.zero_le (b^2*x^4)]
  rcases le_total (W*a) (8192*b) with h1|h1
  · have hh := vSize ha hu hv hA hk hw hV hx' h1 (by rw [mul_comm]) hab
    left
    constructor
    · linarith only [hh.1]
    · linarith only [hh.2]
  have h6 : b*(a^2*y^2) ≤ a*(x^2*b) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8192)
    linarith only [Nat.mul_le_mul_right (a^2*y^2) h1,Nat.mul_le_mul_left a hw3]
  have hh := vSize ha hu hv hA hk hw hV hx'
    (show W*(a^2*y^2) ≤ 8192*(x^2*b) by linarith only [hw3]) h6 hab
  right
  constructor
  · linarith only [hh.1]
  · linarith only [hh.2]

set_option maxHeartbeats 1700000 in
lemma cost (d : Input a b q α β i L) (hba : b ∣ row a)
    (hi : i ≤ 2*β) (hc : α ≤ β) (he : q^i+L=a^2*b*T) :
    q^i ≤ 2*L*b^3 ∧
    ((q^i)^2 ≤ 2^16*a^6*b*L^2 ∨ b^3 ≤ 2^16*a^4) ∧
    (q^α*(q^i)^4 ≤ 2^35*a^12*b^2*L^4 ∨ q^α*b^6 ≤ 2^35*a^8) ∧
    (a^4 ≤ 2^34*b^3 ∨ (q^i)^4 ≤ 2^34*a^10*b^3*L^4 ∨ b^5 ≤ 2^34*a^6) ∧
    (q^α*a^8 ≤ 2^86*b^6 ∨ q^α*(q^i)^8 ≤ 2^86*a^20*b^6*L^8 ∨ q^α*b^10 ≤ 2^86*a^12) := by
  obtain ⟨u,hA⟩ := hba
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hA;unfold row at hA;omega)
  have hxu : q^α ∣ u :=
    (((Nat.coprime_primes d.pq d.pb).mpr (d.hqa.trans d.hab).ne).pow_left α).dvd_of_dvd_mul_left
      (by rw [← hA];exact d.hA)
  have hr := pair_cross_roots d.pq d.hq d.hab d.hA ((pow_dvd_pow q hc).trans d.hB)
  obtain ⟨t,ht,h,hd⟩ := first d hi he
  obtain ⟨N,k,W,hn,_,_,hN,hk0,hk,hw0,hw⟩ := firstDiv hu hA hd d.pa
  obtain ⟨V,hv,hV,hv'⟩ := nextDiv hu hA hk hw
  obtain ⟨hx,hx'⟩ := estimates hA d.hab.le hxu hr hk hw hv'
  have h1 := firstSize (d.ha.trans d.hab.le) ht h
  refine ⟨h1.2,?_⟩
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hI := pow_pos d.pq.pos i
  rcases le_total (a^3*q^i) (b^2*(a^4*L)) with h2|h2
  · have hs := nSize d.ha hb hu ht hI hA h1.1 hN
      (show a^4*L*q^i ≤ q^i*(a^4*L) by rw [mul_comm]) h2
    obtain ⟨h3,h4,h5⟩ := scaled d.ha d.hab hu hn hv hA hk0 hw0 hV hx hx' hs
    refine ⟨.inl ?_,.inl ?_,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 2)
      linarith only [h3]
    · apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 4)
      linarith only [h4]
    rcases h5 with h5|h5
    · exact ⟨.inl h5.1,.inl h5.2⟩
    refine ⟨.inr (.inl ?_),.inr (.inl ?_)⟩
    · apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 6)
      linarith only [h5.1]
    · apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 12)
      linarith only [h5.2]
  have hs := nSize d.ha hb hu ht hI hA h1.1 hN
    (show a^4*L*b^2 ≤ q^i*a^3 by linarith only [h2])
    (show a^3*b^2 ≤ b^2*a^3 by rw [mul_comm])
  obtain ⟨h3,h4,h5⟩ := scaled d.ha d.hab hu hn hv hA hk0 hw0 hV hx hx' hs
  refine ⟨.inr ?_,.inr ?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos ha 2) hb)
    linarith only [h3]
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos ha 4) (pow_pos hb 2))
    linarith only [h4]
  rcases h5 with h5|h5
  · exact ⟨.inl h5.1,.inl h5.2⟩
  refine ⟨.inr (.inr ?_),.inr (.inr ?_)⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos ha 6) (pow_pos hb 3))
    linarith only [h5.1]
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos ha 12) (pow_pos hb 6))
    linarith only [h5.2]

end Empty.Wheel
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid

open PairBudget Interpolation
variable {a b q α β i T L : ℕ}

abbrev SimpleOne (a b q α β i T L : ℕ) := Context a b q α β i T L 1 2 false 1

structure Single (a b q α β i T L : ℕ) : Prop where
  toSimpleOne : SimpleOne a b q α β i T L
  bad : ¬ (q^α)^7*(q^β)^7 ≤ 2^210*a^2*b^2*(q^i)^2*L^5

namespace Single
variable (u : Single a b q α β i T L)
include u

lemma h : Input a b q α β i L := u.toSimpleOne.h
lemma ds : Setup a b q α β i T L 1 2 := u.toSimpleOne.ds

lemma squareB : Square b q β i L := by
  exact ⟨u.h.ha.trans u.h.hab.le,u.h.pq,by have := u.h.hl;omega,u.h.hB,by
    rw [u.ds.he,mul_comm (a^1),mul_assoc]
    exact dvd_mul_right _ _,u.h.hlb.le,
    (Nat.le_add_left β α).trans u.toSimpleOne.index⟩

lemma largeA : 13 ≤ a := by
  by_contra! hs
  have hx := (Nat.le_of_dvd (show 0 < row a by unfold row;omega) u.h.hA).trans
    (show row a ≤ 256 by
      unfold row
      have := Nat.pow_le_pow_left (show a ≤ 12 by omega) 2
      omega)
  have hv : 256^7*2^25 ≤ 2^210*a^2 :=
    (show 256^7*2^25 ≤ 2^210 by decide).trans (Nat.le_mul_of_pos_right _ (pow_pos u.h.pa.pos 2))
  apply u.bad
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hx 7) u.squareB.basic).trans ?_
  calc
    _ = 256^7*2^25*(b^2*(q^i)^2*L^5) := by ring
    _ ≤ 2^210*a^2*(b^2*(q^i)^2*L^5) := Nat.mul_le_mul_right _ hv
    _ = _ := by ring

lemma fullB : a*q^β ≤ 2*b^2 := by
  have hd : a ∣ row b := by simpa using u.toSimpleOne.hrow
  have hc := (Nat.coprime_primes u.h.pa u.h.pq).mpr u.h.hqa.ne'
  exact (Nat.le_of_dvd (by unfold row;omega)
    ((hc.pow_right β).mul_dvd_of_dvd_of_dvd hd u.h.hB)).trans
      (row_bound (by have := u.h.ha;have := u.h.hab;omega)).le

lemma low1 : (q^β)^2 ≤ q^i ∨ q^i*(q^β) ≤ b^2*L^2*2^5 := by
  rcases le_total (2*β) i with h|h
  · exact .inl (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.h.pq.pos h)
  exact .inr (by rw [mul_comm (q^i)];exact (u.squareB.low (u.largeA.trans u.h.hab.le) h).2)

lemma low2 : (q^β)^2 ≤ q^i ∨ (q^β)^7 ≤ b^4*L^6*2^23 := by
  rcases le_total (2*β) i with h|h
  · exact .inl (by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.h.pq.pos h)
  exact .inr (u.squareB.low (u.largeA.trans u.h.hab.le) h).1

lemma min_bound :
    q^(min α β) ≤ b*2^2 := by
  have hab := u.h.hab
  have hr := pair_cross_roots u.h.pq u.h.hq hab
    ((pow_dvd_pow q (min_le_left α β)).trans u.h.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans u.h.hB)
  rcases hr with h|h
  · exact (Nat.le_of_dvd (by omega) h).trans (by omega)
  exact (Nat.le_of_dvd (by omega) h).trans (by omega)

lemma smallA (hl : α ≤ β) : q^α ≤ b*2^2 := by simpa only [min_eq_left hl] using u.min_bound
lemma smallB (hl : β ≤ α) : q^β ≤ b*2^2 := by simpa only [min_eq_right hl] using u.min_bound

lemma ht : 4 ≤ T := by
  have h0 : 0 < T := Nat.pos_of_ne_zero (by
    intro h
    have h1 := u.ds.he
    rw [h,mul_zero] at h1
    have := u.h.hl
    omega)
  obtain ⟨j,hj⟩ := u.ds.et
  have := u.ds.ht3
  omega

lemma upper : a^1*b^2*T ≤ q^i*2 := by
  have ht := (Nat.le_mul_of_pos_left L u.h.pb.pos).trans u.h.hlb.le
  rw [← u.ds.he]
  omega

lemma cross :
    (q^α)^3 ≤ a^4*2^4 ∨ (q^α)^3 ≤ b^2*2^4 ∨
    q^α*q^β ≤ a^4*2^4 ∨ q^α*q^β ≤ b^2*2^4 :=
  ScBounds.cross u.h.pq u.h.hq u.h.ha u.h.hA u.h.hB

lemma hu : ∀ r, 0 < val (params a b q α β i T L) r := by
  intro r
  have ha := u.h.pa.pos
  have hb := u.h.pb.pos
  have hq := u.h.pq.pos
  have hl : 0 < L := by have := u.h.hl;omega
  have ht : 0 < T := by have := u.ht;omega
  unfold val params
  dsimp
  positivity

lemma goal (h : PairBudget.cmp (params a b q α β i T L)
    ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩) : False := by
  apply u.bad
  simpa only [PairBudget.cmp,PairBudget.val,params,pow_zero,mul_one,one_mul,
    mul_assoc,mul_left_comm,mul_comm] using h

end Single

end Empty.Grid

end RedBOneOutsideHighValuationAux
