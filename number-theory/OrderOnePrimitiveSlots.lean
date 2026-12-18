import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

namespace OrderOneReduction

private theorem sigma_pow {p a : ℕ} (hp : p.Prime) :
    (p ^ a).divisors.sum id = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  simpa [ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := a) hp)

theorem sigma_dvd_iff_index {p q a : ℕ} (hp : p.Prime)
    (h : (p : ZMod q) = 1) :
    q ∣ (p ^ a).divisors.sum id ↔ q ∣ a + 1 := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  rw [sigma_pow hp, Nat.cast_sum]
  simp [h]

theorem order_one_edge_iff {p q a : ℕ} (hp : p.Prime) :
    (q ∣ (p ^ a).divisors.sum id ∧ orderOf (p : ZMod q) = 1) ↔
      ((p : ZMod q) = 1 ∧ q ∣ a + 1) := by
  rw [orderOf_eq_one_iff]
  exact ⟨fun ⟨d, h⟩ => ⟨h, (sigma_dvd_iff_index hp h).1 d⟩,
    fun ⟨h, d⟩ => ⟨(sigma_dvd_iff_index hp h).2 d, h⟩⟩


/-- The witness need not have its target in the retained support. -/
def witnessed (n q : ℕ) : Prop :=
  ∃ x ∈ n.primeFactors, q ∣ x - 1 ∧ q ∣ n.factorization x + 1

noncomputable def labels (n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter (witnessed n)

theorem mem_labels {n q : ℕ} :
    q ∈ labels n ↔ q ∈ n.primeFactors ∧ witnessed n q := by
  classical
  simp [labels]

private theorem smaller {x q : ℕ} (hx : x.Prime) (h : q ∣ x - 1) : q < x := by
  have hx2 := hx.two_le
  have := Nat.le_of_dvd (show 0 < x - 1 by omega) h
  omega

private theorem cast_one {x q : ℕ} (hx : x.Prime) :
    (x : ZMod q) = 1 ↔ q ∣ x - 1 := by
  have h := hx.one_lt
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one,
    sub_eq_zero]

theorem official_labels (n : ℕ) :
    (by
      classical
      exact
        let sigma := fun m : ℕ => m.divisors.sum id
        let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
          p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
        let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
        let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
          n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
            0 < degree p q ∧ degree p q ≤ D ∧ choose p q
        targets 1 n (fun _ _ => True) : Finset ℕ) = labels n := by
  classical
  ext q
  simp only [Finset.mem_filter, mem_labels, witnessed]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x, ⟨hx, _, hdiv⟩, hpos, hle, _⟩
    have hp := Nat.prime_of_mem_primeFactors hx
    obtain ⟨hone, hm⟩ := (order_one_edge_iff hp).mp ⟨hdiv, by omega⟩
    exact ⟨x, hx, (cast_one hp).mp hone, hm⟩
  · rintro ⟨x, hx, hd, hm⟩
    have hp := Nat.prime_of_mem_primeFactors hx
    obtain ⟨hs, ho⟩ := (order_one_edge_iff (a := n.factorization x) hp).mpr
      ⟨(cast_one hp).mpr hd, hm⟩
    exact ⟨x, ⟨hx, (smaller hp hd).ne', hs⟩, by omega, by omega, trivial⟩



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

theorem prime_power_head {x q : ℕ} (hx : x.Prime) (hq : q.Prime)
    (hodd : Odd q) (h : q ∣ x - 1) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ orderOf (x : ZMod r) = q ^ (j + 1) := by
  let y := x ^ (q ^ j)
  let G := ∑ i ∈ Finset.range q, y ^ i
  have hy : x ≤ y := Nat.le_self_pow (by exact pow_ne_zero _ hq.ne_zero) _
  have hone : (y : ZMod q) = 1 := by
    simp [y, (cast_one hx).mpr h]
  have hqG : q ∣ G := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [G, hone]
  have hs : ¬ q ^ 2 ∣ G := geom_not_sq hq hodd (hx.one_lt.le.trans hy) hone
  have hlt : q < G := by
    apply ((smaller hx h).trans_le hy).trans_le
    have ht := Finset.single_le_sum (f := fun i : ℕ => y ^ i)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hq.one_lt)
    simpa [G] using ht
  obtain ⟨c, hc⟩ := hqG
  have hc1 : c ≠ 1 := by
    intro he
    rw [he, mul_one] at hc
    exact hlt.ne hc.symm
  obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd hc1
  have hrq : ¬ r ∣ q := by
    intro he
    have hh := (Nat.prime_dvd_prime_iff_eq hr hq).mp he
    apply hs
    rw [hc, sq]
    exact Nat.mul_dvd_mul_left q (hh ▸ hrc)
  have hrG : r ∣ G := hc.symm ▸ dvd_mul_of_dvd_right hrc q
  have hzero : (∑ i ∈ Finset.range q, (y : ZMod r) ^ i) = 0 := by
    simpa [G] using (ZMod.natCast_eq_zero_iff G r).mpr hrG
  have hno : (y : ZMod r) ≠ 1 := by
    intro he
    apply hrq
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [he] using hzero
  have hpow : (y : ZMod r) ^ q = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, hzero, zero_mul]
  let : Fact q.Prime := ⟨hq⟩
  refine ⟨r, hr, orderOf_eq_prime_pow ?_ ?_⟩
  · simpa [y] using hno
  · rw [pow_succ, pow_mul]
    simpa [y] using hpow



private theorem sigma_of_order {x r a : ℕ} (hx : x.Prime) (hr : r.Prime)
    (hlt : 1 < orderOf (x : ZMod r)) (hd : orderOf (x : ZMod r) ∣ a + 1) :
    r ∣ (x ^ a).divisors.sum id := by
  let : Fact r.Prime := ⟨hr⟩
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hd
  have hxne : (x : ZMod r) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun he => hlt.ne' (orderOf_eq_one_iff.mpr he))
  have hzero := geom_sum_mul (x : ZMod r) (a + 1)
  rw [hpow, sub_self] at hzero
  rw [sigma_pow hx, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [Nat.cast_pow]
  exact (mul_eq_zero.mp hzero).resolve_right hxne

private theorem support_of_order {n x r : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hr : r.Prime)
    (hlt : 1 < orderOf (x : ZMod r))
    (hd : orderOf (x : ZMod r) ∣ n.factorization x + 1) : r ∈ n.primeFactors := by
  obtain ⟨px, hxdiv, hn0⟩ := Nat.mem_primeFactors.mp hx
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    exact hlt.ne' (orderOf_eq_one_iff.mpr (ho.of_dvd_nat hxdiv).natCast_zmod_two)
  have hs := sigma_of_order px hr hlt hd
  have hc := (Nat.coprime_ordCompl px hn0).pow_left (n.factorization x)
  have hprod := hc.sum_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self, (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn] at hprod
  have hrn : r ∣ 2 * n := by
    rw [hprod]
    exact dvd_mul_of_dvd_left hs _
  exact hr.mem_primeFactors ((hr.dvd_mul.mp hrn).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))) hn0


noncomputable def witnesses (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.primeFactors ×ˢ n.primeFactors).filter fun z =>
    z.2 ∣ z.1 - 1 ∧ z.2 ∣ n.factorization z.1 + 1

theorem labels_image (n : ℕ) : labels n = (witnesses n).image Prod.snd := by
  ext q
  simp only [mem_labels, witnessed, witnesses, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hq, x, hx, h, hd⟩
    exact ⟨x, q, ⟨⟨hx, hq⟩, h, hd⟩, rfl⟩
  · rintro ⟨x, q, ⟨⟨hx, hq⟩, h, hd⟩, rfl⟩
    exact ⟨hq, x, hx, h, hd⟩

noncomputable def degreePair (z : ℕ × ℕ) : ℕ × ℕ := (z.1, orderOf (z.1 : ZMod z.2))

noncomputable def slots (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (n.primeFactors ×ˢ n.primeFactors).filter fun z =>
    ∃ q ∈ n.primeFactors, q ∣ z.1 - 1 ∧
      ∃ j : ℕ, q ^ (j + 1) ∣ n.factorization z.1 + 1 ∧
        orderOf (z.1 : ZMod z.2) = q ^ (j + 1)

theorem slot_is_payment {n x r : ℕ} (hs : (x,r) ∈ slots n) :
    1 < orderOf (x : ZMod r) ∧ r ∣ (x ^ n.factorization x).divisors.sum id := by
  classical
  obtain ⟨hmem, q, hq, _, j, hd, he⟩ := Finset.mem_filter.mp hs
  obtain ⟨hx, hr⟩ := Finset.mem_product.mp hmem
  have hlt : 1 < orderOf (x : ZMod r) := he.symm ▸
    one_lt_pow₀ (Nat.prime_of_mem_primeFactors hq).one_lt (Nat.succ_ne_zero j)
  exact ⟨hlt, sigma_of_order (Nat.prime_of_mem_primeFactors hx)
    (Nat.prime_of_mem_primeFactors hr) hlt (he.symm ▸ hd)⟩

theorem layer_in_image {n x q j : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (h : q ∣ x - 1)
    (hd : q ^ (j + 1) ∣ n.factorization x + 1) :
    (x, q ^ (j + 1)) ∈ (slots n).image degreePair := by
  classical
  have px := Nat.prime_of_mem_primeFactors hx
  have pq := Nat.prime_of_mem_primeFactors hq
  obtain ⟨r, hr, he⟩ :=
    prime_power_head px pq (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)) h j
  have hlt : 1 < orderOf (x : ZMod r) := he.symm ▸ one_lt_pow₀ pq.one_lt (Nat.succ_ne_zero j)
  have hrn := support_of_order ho hn hx hr hlt (he.symm ▸ hd)
  apply Finset.mem_image.mpr
  refine ⟨(x, r), ?_, Prod.ext rfl he⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx, hrn⟩, q, hq, h, j, hd, he⟩

def reserved (z : ℕ × ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ z.2 = p ^ 2

def heavyReverse (n : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 ∣ z.2 - 1 ∧ z.1 ^ 2 ∣ n.factorization z.2 + 1

noncomputable def entrances (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((slots n).image degreePair).filter fun z => ¬reserved z

noncomputable def freeSlots (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (slots n).filter fun z => ¬heavyReverse n z

theorem witnesses_entrances {n : ℕ} (ho : Odd n) (hn : n.Perfect) :
    witnesses n ⊆ entrances n := by
  classical
  rintro ⟨x, q⟩ hz
  obtain ⟨hm, h, hd⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx, hq⟩ := Finset.mem_product.mp hm
  have hh := layer_in_image (j := 0) ho hn hx hq h (by simpa using hd)
  refine Finset.mem_filter.mpr ⟨by simpa using hh, ?_⟩
  rintro ⟨p, _, he⟩
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  change q = p ^ 2 at he
  rw [he] at hqp
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hqp

private def shift (z : ℕ × ℕ) : ℕ × ℕ := (z.2, z.1 ^ 2)

private theorem shift_inj : Function.Injective shift := by
  intro u v h
  exact Prod.ext (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) (congrArg Prod.snd h))
    (congrArg Prod.fst h)

theorem entrances_le_free {n : ℕ} (ho : Odd n) (hn : n.Perfect) :
    (entrances n).card ≤ (freeSlots n).card := by
  classical
  have hc : ((slots n).filter (heavyReverse n)).card ≤
      (((slots n).image degreePair).filter reserved).card := by
    refine Finset.card_le_card_of_injOn shift ?_ shift_inj.injOn
    rintro ⟨x, r⟩ hz
    obtain ⟨hs, h, hd⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx, hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hs).1
    exact Finset.mem_filter.mpr ⟨layer_in_image (j := 1) ho hn hr hx h hd,
      x, Nat.prime_of_mem_primeFactors hx, rfl⟩
  have ha := Finset.card_filter_add_card_filter_not (s := (slots n).image degreePair) reserved
  have hb := Finset.card_filter_add_card_filter_not (s := slots n) (heavyReverse n)
  have hd : ((slots n).image degreePair).card ≤ (slots n).card := Finset.card_image_le
  unfold entrances freeSlots
  omega

theorem labels_le_free {n : ℕ} (ho : Odd n) (hn : n.Perfect) :
    (labels n).card ≤ (freeSlots n).card := by
  rw [labels_image]
  exact Finset.card_image_le.trans ((Finset.card_le_card (witnesses_entrances ho hn)).trans
    (entrances_le_free ho hn))

end OrderOneReduction

#print axioms OrderOneReduction.labels_le_free



