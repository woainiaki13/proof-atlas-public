import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OrderOneRank

open Finset

private theorem unique {r b x y : ℕ} (hr : r.Prime)
    (hx : x < r^b) (hxy : y ≤ x)
    (he : (x : ZMod r) = y) (hn : (x : ZMod r) ≠ 0)
    (h1 : (x : ZMod (r^b))^(r-1) = 1) (h2 : (y : ZMod (r^b))^(r-1) = 1) :
    x = y := by
  let : Fact r.Prime := ⟨hr⟩
  let g := ∑ i ∈ Finset.range (r-1), x^i*y^(r-1-1-i)
  have hg : ¬ r ∣ g := by
    intro hg
    rw [← ZMod.natCast_eq_zero_iff] at hg
    unfold g at hg
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,← he,geom_sum₂_self] at hg
    have h0 : ((r-1 : ℕ) : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      have h := hr.two_le
      exact fun hdiv => (by have := Nat.le_of_dvd (by omega : 0 < r-1) hdiv; omega)
    exact (mul_ne_zero h0 (pow_ne_zero _ hn)) hg
  have hd : r^b ∣ g*(x-y) := by
    unfold g
    rw [geom_sum₂_mul_of_ge hxy, ← ZMod.natCast_eq_zero_iff,
        Nat.cast_sub (Nat.pow_le_pow_left hxy _), Nat.cast_pow,Nat.cast_pow,h1,h2,sub_self]
  have hc : Nat.Coprime (r^b) g := (hr.coprime_iff_not_dvd.mpr hg).pow_left b
  have hz := hc.dvd_of_dvd_mul_left hd
  by_contra hne
  have := Nat.le_of_dvd (by omega : 0 < x-y) hz
  omega


private def mon {s : Finset ℕ} {m : ℕ} (l : s → Fin (m+1)) : ℕ :=
  ∏ p : s, p.val ^ (l p).val

private theorem coord {s : Finset ℕ} {m : ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (l : s → Fin (m+1)) (q : s) : (mon l).factorization q.val = (l q).val := by
  have hn : ∀ p : s, p ∈ Finset.univ → p.val ^ (l p).val ≠ 0 :=
    fun p _ => pow_ne_zero _ (hp p p.property).ne_zero
  unfold mon
  rw [Nat.factorization_prod_apply hn, Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · rw [(hp q q.property).factorization_pow,Finsupp.single_eq_same]
  · intro p _ h
    rw [(hp p p.property).factorization_pow,Finsupp.single_eq_of_ne
      (show q.val ≠ p.val from fun he => h (Subtype.ext he.symm))]

private theorem mon_root {s : Finset ℕ} {m d N : ℕ} (l : s → Fin (m+1))
    (h : ∀ p ∈ s, (p : ZMod N)^d = 1) : (mon l : ZMod N)^d = 1 := by
  unfold mon
  rw [Nat.cast_prod, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun p _ => by
    rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul, h p p.property, one_pow]

theorem box {s : Finset ℕ} {m b r : ℕ} (hr : r.Prime)
    (hp : ∀ p ∈ s, Nat.Prime p) (hn : ∀ p ∈ s, p ≠ r)
    (hv : ∀ p ∈ s, (p : ZMod (r^b))^(r-1) = 1)
    (hmax : (∏ x ∈ s, x)^m < r^b) : (m+1)^s.card ≤ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hzero : ∀ l : s → Fin (m+1), (mon l : ZMod r) ≠ 0 := by
    intro l
    have hh : ∀ p ∈ s, (p : ZMod r)^(r-1) = 1 := by
      intro p h
      apply ZMod.pow_card_sub_one_eq_one
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun hd => hn p h ((Nat.prime_dvd_prime_iff_eq hr (hp p h)).mp hd).symm
    have he := mon_root l hh
    intro hz
    have h2 := hr.two_le
    rw [hz,zero_pow (by omega : r-1 ≠ 0)] at he
    exact zero_ne_one he
  have hlt : ∀ l : s → Fin (m+1), mon l < r^b := by
    intro l
    apply lt_of_le_of_lt _ hmax
    have he : (∏ x : s, x.val) = ∏ x ∈ s, x := Finset.prod_attach s (fun x => x)
    rw [← he, ← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p _ =>
      Nat.pow_le_pow_right (hp p p.property).pos (Nat.le_of_lt_succ (l p).isLt)
  let g : (s → Fin (m+1)) → (Finset.univ.erase (0:ZMod r)) :=
    fun l => ⟨mon l,Finset.mem_erase.mpr ⟨hzero l,Finset.mem_univ _⟩⟩
  have hi : Function.Injective g := by
    intro a c he
    have heq : (mon a : ZMod r) = mon c := congrArg Subtype.val he
    have hval : mon a = mon c := by
      rcases le_total (mon c) (mon a) with h|h
      · exact unique hr (hlt a) h heq (hzero a) (mon_root a hv) (mon_root c hv)
      · exact (unique hr (hlt c) h heq.symm (hzero c) (mon_root c hv) (mon_root a hv)).symm
    funext p
    apply Fin.ext
    rw [← coord hp a p, ← coord hp c p, hval]
  have ht := Fintype.card_le_of_injective g hi
  rw [Fintype.card_fun, Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,ZMod.card] at ht
  exact ht

def block (x m : ℕ) := ∑ i ∈ Finset.range m, x^i

private theorem block_pos {x m : ℕ} (hm : 0 < m) : 0 < block x m := by
  apply lt_of_lt_of_le (show 0 < x^0 by simp)
  exact Finset.single_le_sum (f := fun i : ℕ => x^i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr hm)

private theorem block_eq {x : ℕ} (hx : 1 ≤ x) (m : ℕ) :
    block x m * (x-1) + 1 = x^m := by
  simpa only [block, Nat.sub_add_cancel hx] using geom_sum_mul_add (x-1) m

private theorem split {x : ℕ} (hx : 1 < x) (m n : ℕ) :
    block x (m*n) = block x m * block (x^m) n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x-1 by omega)
  have hm := block_eq hx.le m
  have he : block x m * (x-1) = x^m-1 := by omega
  have hmn := block_eq hx.le (m*n)
  have hpow := block_eq (show 1 ≤ x^m from pow_pos (by omega : 0 < x) m) n
  rw [pow_mul] at hmn
  rw [mul_right_comm, he, mul_comm (x^m-1)]
  omega

private theorem twice_geom {R : Type*} [CommRing R] (d : R) (hd : d ^ 2 = 0) (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, (1 + d) ^ i) =
      2 * (m : R) + (m : R) * ((m : R) - 1) * d := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [geom_sum_succ, mul_add, mul_left_comm, ih, Nat.cast_succ]
    apply sub_eq_zero.mp
    calc
      _ = (k : R) * ((k : R) - 1) * d ^ 2 := by ring
      _ = 0 := by rw [hd, mul_zero]

private theorem geom_not_sq {y q : ℕ} (hq : q.Prime) (hodd : Odd q) (hy : 1 ≤ y)
    (hone : (y : ZMod q) = 1) :
    ¬ q ^ 2 ∣ ∑ i ∈ Finset.range q, y ^ i := by
  intro h
  have hdiv : q ∣ y - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hy, Nat.cast_one, hone, sub_self]
  obtain ⟨k, hk⟩ := hdiv
  have he : y = 1 + q * k := by omega
  have hz : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have heq := twice_geom ((q : ZMod (q ^ 2)) * k) (by rw [mul_pow, hz, zero_mul]) q
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [he, Nat.cast_sum] at hzero
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hzero
  rw [hzero, mul_zero] at heq
  have htail : (q : ZMod (q ^ 2)) * (q - 1) * (q * k) = 0 := by
    rw [mul_mul_mul_comm, ← sq, hz, zero_mul]
  rw [htail, add_zero] at heq
  have hd : q ^ 2 ∣ q * 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    exact heq.symm
  rw [sq] at hd
  have ht := (Nat.dvd_of_mul_dvd_mul_left hq.pos hd)
  have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
  exact (by decide : ¬ Odd 2) (h2 ▸ hodd)

private theorem factor_one {x q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hx : 1 ≤ x) (h : (x : ZMod q) = 1) :
    (block x q).factorization q = 1 := by
  have hd : q ∣ block x q := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [block, h]
  have hs : ¬ q^2 ∣ block x q := geom_not_sq hq hodd hx h
  have hne : block x q ≠ 0 := (block_pos hq.pos).ne'
  have hlt := hq.factorization_pos_of_dvd hne hd
  have hle : ¬ 2 ≤ (block x q).factorization q :=
    fun hh => hs ((hq.pow_dvd_iff_le_factorization hne).mpr hh)
  omega

private theorem cast_block {x m r : ℕ} (hd : r ∣ block x m) :
    (∑ i ∈ Finset.range m, (x : ZMod r)^i) = 0 := by
  simpa [block] using (ZMod.natCast_eq_zero_iff (block x m) r).mpr hd

private theorem sigma_pow {p a : ℕ} (hp : p.Prime) :
    (p ^ a).divisors.sum id = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  simpa [ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := a) hp)

theorem exponent_eq {x q M : ℕ} (hx : 1 < x) (hq : q.Prime)
    (hodd : Odd q) (ho : (x : ZMod q) = 1) (hm : 0 < M) :
    (block x M).factorization q = M.factorization q := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases h : q ∣ M
    · obtain ⟨K,hK⟩ := h
      have hk : 0 < K := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hK; omega)
      have hlt : K < M := by
        rw [hK]
        exact lt_mul_of_one_lt_left hk hq.one_lt
      rw [hK, mul_comm q, split hx,
        Nat.factorization_mul (block_pos hk).ne' (block_pos hq.pos).ne',
        Nat.factorization_mul hk.ne' hq.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
        ih K hlt hk, factor_one hq hodd (pow_pos (by omega : 0 < x) K) (by rw [Nat.cast_pow,ho,one_pow]),
        hq.factorization, Finsupp.single_eq_same]
    · have hn : ¬ q ∣ block x M := by
        intro hh
        apply h
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ho] using cast_block hh
      rw [Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_eq_zero_of_not_dvd h]


theorem strip {x r a b : ℕ} (hx : x.Prime) (hr : r.Prime) (ho : Odd r) (hne : x ≠ r)
    (h : b + (a+1).factorization r ≤ ((x^a).divisors.sum id).factorization r) :
    (x : ZMod (r^b))^(r-1) = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have h0 : (x : ZMod r) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr hx).mp hd).symm
  have he : ((x^(r-1) : ℕ) : ZMod r) = 1 := by
    rw [Nat.cast_pow]
    exact ZMod.pow_card_sub_one_eq_one h0
  have h1 : 0 < r-1 := by have := hr.two_le; omega
  have h2 : 0 < a+1 := Nat.succ_pos _
  have hdiv : block x (a+1) ∣ block x ((r-1)*(a+1)) := by
    rw [mul_comm (r-1), split hx.one_lt]
    exact dvd_mul_right _ _
  rw [sigma_pow hx] at h
  change b+(a+1).factorization r ≤ (block x (a+1)).factorization r at h
  have hl : b+(a+1).factorization r ≤ (block x ((r-1)*(a+1))).factorization r := by
    apply (hr.pow_dvd_iff_le_factorization (block_pos (Nat.mul_pos h1 h2)).ne').mp
    exact ((hr.pow_dvd_iff_le_factorization (block_pos h2).ne').mpr h).trans hdiv
  rw [split hx.one_lt, Nat.factorization_mul (block_pos h1).ne' (block_pos h2).ne',
    Finsupp.add_apply, exponent_eq (one_lt_pow₀ hx.one_lt h1.ne') hr ho he h2] at hl
  have hd : r^b ∣ block x (r-1) :=
    (hr.pow_dvd_iff_le_factorization (block_pos h1).ne').mpr (by omega)
  rw [← sub_eq_zero, ← geom_sum_mul, cast_block hd, zero_mul]



private theorem top (v : ℕ → ℕ) (s : Finset ℕ) (h : ℕ) (hh : h ≤ s.card) :
    ∃ t ⊆ s, t.card = h ∧ ∀ x ∈ s \ t, ∀ y ∈ t, v x ≤ v y := by
  induction h generalizing s with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
  | succ h ih =>
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z,hz,hm⟩ := Finset.exists_max_image s v hs
    obtain ⟨t,ht,hc,hv⟩ := ih (s.erase z) (by rw [Finset.card_erase_of_mem hz]; omega)
    have hn : z ∉ t := fun hy => (Finset.mem_erase.mp (ht hy)).1 rfl
    refine ⟨insert z t,Finset.insert_subset hz (ht.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hn,hc],?_⟩
    intro x hx y hy
    obtain ⟨hx',hx''⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_insert.mp hy with rfl|hy'
    · exact hm x hx'
    · apply hv _ _ _ hy'
      simp only [Finset.mem_insert,not_or] at hx''
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx''.1,hx'⟩,hx''.2⟩


theorem trim (s : Finset ℕ) (v : ℕ → ℕ) {h m : ℕ}
    (hh : 0 < h) (hp : ∀ x ∈ s, 0 < x)
    (hcost : ∀ t ⊆ s, t.card = h → ∃ x ∈ t, v x ≤ (∏ y ∈ t, y)^m) :
    ∃ e ⊆ s, e.card < h ∧ (∏ x ∈ s \ e, v x) ≤ (∏ x ∈ s, x)^(m*h) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hlt : s.card < h
    · refine ⟨s,Finset.Subset.refl _,hlt,?_⟩
      rw [show s \ s = (∅ : Finset ℕ) by ext; simp,prod_empty]
      exact pow_pos (Finset.prod_pos hp) _
    obtain ⟨t,ht,hc,hu⟩ := top v s h (by omega)
    obtain ⟨x,hx,hv⟩ := hcost t ht hc
    let u := s \ t
    have hs : u ⊆ s := Finset.sdiff_subset
    have hn : x ∉ u := fun hh => (Finset.mem_sdiff.mp hh).2 hx
    have hss : u ⊂ s := ⟨hs,fun hsu => hn (hsu (ht hx))⟩
    obtain ⟨f,hf,hcard,hpay⟩ := ih u hss (fun y hy => hp _ (hs hy))
      (fun a ha => hcost a (ha.trans hs))
    refine ⟨t.erase x,(Finset.erase_subset _ _).trans ht,
      by rw [Finset.card_erase_of_mem hx,hc]; omega,?_⟩
    have he : s \ t.erase x = insert x u := by
      ext y
      simp only [u, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hy : y = x
      · subst y
        simp [ht hx]
      · simp [hy]
    have hf' : (∏ y ∈ f, v y) ≤ ((∏ y ∈ t, y)^m)^f.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun y hy =>
        (hu _ (hf hy) x hx).trans hv
    have ht0 : 0 < (∏ y ∈ t, y)^m :=
      pow_pos (Finset.prod_pos fun y hy => hp y (ht hy)) _
    have hpart : v x * (∏ y ∈ f, v y) ≤ (∏ y ∈ t, y)^(m*h) := by
      rw [pow_mul]
      apply le_trans (Nat.mul_le_mul hv hf')
      rw [← pow_succ']
      exact Nat.pow_le_pow_right ht0 hcard
    rw [he, Finset.prod_insert hn, ← Finset.prod_sdiff hf (f := v),
      mul_comm (∏ y ∈ u \ f, v y), ← mul_assoc, ← Finset.prod_sdiff ht (f := fun y => y),
      mul_comm (∏ y ∈ s \ t, y), mul_pow]
    exact Nat.mul_le_mul hpart hpay

def excess (a : ℕ → ℕ) (r x : ℕ) :=
  ((x^(a x)).divisors.sum id).factorization r - (a x+1).factorization r

theorem tail {s : Finset ℕ} (a : ℕ → ℕ) {h m r : ℕ}
    (hh : 0 < h) (hr : r.Prime) (ho : Odd r) (hm : r ≤ (m+1)^h)
    (hs : ∀ x ∈ s, x.Prime ∧ x ≠ r) :
    ∃ e ⊆ s, e.card < h ∧ (∏ x ∈ s \ e, r^excess a r x) ≤ (∏ x ∈ s, x)^(m*h) := by
  refine trim s (fun x => r^excess a r x) hh (fun x hx => (hs x hx).1.pos) ?_
  intro t ht hc
  have htne : t.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image t (excess a r) htne
  refine ⟨z,hz,?_⟩
  by_contra! hbad
  have hb : 0 < excess a r z := by
    have hl := pow_pos (Finset.prod_pos (s := t) (f := fun x => x)
      (fun x hx => (hs x (ht hx)).1.pos)) m
    by_contra! h0
    rw [show excess a r z = 0 by omega, pow_zero] at hbad
    omega
  have hh' : ∀ p ∈ t, (p : ZMod (r^excess a r z))^(r-1) = 1 := by
    intro p hp
    have h := hs p (ht hp)
    apply strip (a := a p) h.1 hr ho h.2
    have he := hmin p hp
    unfold excess at he hb ⊢
    omega
  have hcount := box hr (fun p hp => (hs p (ht hp)).1)
    (fun p hp => (hs p (ht hp)).2) hh' hbad
  rw [hc] at hcount
  have := hr.two_le
  omega

#print axioms OrderOneRank.box
#print axioms OrderOneRank.tail
end OrderOneRank

