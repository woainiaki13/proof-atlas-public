import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OrderOneSelection

open Finset

def parents (x : ℕ → ℕ) (s : Finset ℕ) (p : ℕ) :=
  s.filter (fun q => q ≠ p ∧ q ∣ (x p - 1)*(p-1))

def children (x : ℕ → ℕ) (s : Finset ℕ) (p : ℕ) :=
  s.filter (fun q => p ≠ q ∧ p ∣ (x q - 1)*(q-1))

def away (x : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, q ≠ p → ¬q ∣ (x p-1)*(p-1)

private theorem pivot {s : Finset ℕ} (hs : s.Nonempty) (x : ℕ → ℕ) :
    ∃ p ∈ s, (children x s p).card ≤ (parents x s p).card := by
  have he : (∑ p ∈ s, (parents x s p).card) = ∑ p ∈ s, (children x s p).card := by
    simp only [parents,children,Finset.card_filter]
    exact Finset.sum_comm
  by_contra! h
  exact (Finset.sum_lt_sum_of_nonempty hs h).ne he

def pile (x : ℕ → ℕ) (s : Finset ℕ) (p : ℕ) :=
  insert p (parents x s p) ∪ children x s p

private theorem price {s : Finset ℕ} {x : ℕ → ℕ} {k p : ℕ}
    (hk : 1 ≤ k) (h : ∀ i ∈ s, Nat.Prime i ∧ k ≤ i ∧ i < x i ∧ i ∣ x i-1)
    (hp : p ∈ s) (hc : (children x s p).card ≤ (parents x s p).card) :
    k^(pile x s p).card ≤ (x p)^4 := by
  let d := (x p-1)*(p-1)
  let a := insert p (parents x s p)
  have h2 := (h p hp).1.two_le
  have hlt := (h p hp).2.2.1
  have hd : 0 < d := Nat.mul_pos (by omega) (by omega)
  have hsub : a ⊆ s := Finset.insert_subset hp (Finset.filter_subset _ _)
  have hm : a ⊆ d.primeFactors := by
    intro i hi
    refine (h i (hsub hi)).1.mem_primeFactors ?_ hd.ne'
    rcases Finset.mem_insert.mp hi with he|he
    · subst i
      exact dvd_mul_of_dvd_left (h p hp).2.2.2 _
    · exact (Finset.mem_filter.mp he).2.2
  have ha : k^a.card ≤ (x p)^2 := by
    have hdv : (∏ i ∈ a, i) ∣ d :=
      (Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hm).trans d.prod_primeFactors_dvd
    rw [← Finset.prod_const, sq]
    exact le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun i hi => (h i (hsub hi)).2.1))
      ((Nat.le_of_dvd hd hdv).trans (Nat.mul_le_mul (by omega) (by omega)))
  have hsize : (pile x s p).card ≤ a.card*2 := by
    have hl : (parents x s p).card ≤ a.card :=
      Finset.card_le_card (Finset.subset_insert _ _)
    exact (Finset.card_union_le a (children x s p)).trans (by omega)
  apply le_trans (Nat.pow_le_pow_right hk hsize)
  rw [pow_mul, show 4=2*2 by decide, pow_mul]
  exact Nat.pow_le_pow_left ha _

theorem choose_set {k : ℕ} (hk : 1 ≤ k) (x : ℕ → ℕ) (s : Finset ℕ)
    (h : ∀ i ∈ s, Nat.Prime i ∧ k ≤ i ∧ i < x i ∧ i ∣ x i-1) :
    ∃ a : Finset ℕ, a ⊆ s ∧ away x a ∧
      k^s.card ≤ (∏ p ∈ a, x p)^4 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hs
    · subst s
      exact ⟨∅, Finset.Subset.refl _, by simp [away], by simp⟩
    obtain ⟨p,hp,hc⟩ := pivot hs x
    let u := pile x s p
    let t := s \ u
    have hu : u ⊆ s := Finset.union_subset
      (Finset.insert_subset hp (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hpu : p ∈ u := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hpt : p ∉ t := fun hh => (Finset.mem_sdiff.mp hh).2 hpu
    have hts : t ⊆ s := Finset.sdiff_subset
    have hss : t ⊂ s := ⟨hts, fun sub => hpt (sub hp)⟩
    obtain ⟨a,ha,hfree,hbound⟩ := ih t hss (fun i hi => h i (hts hi))
    have hpa : p ∉ a := fun hp' => hpt (ha hp')
    refine ⟨insert p a, Finset.insert_subset hp (ha.trans hts),?_,?_⟩
    · intro i hi j hj hne
      rcases Finset.mem_insert.mp hi with rfl|hi'
      · have hj' : j ∈ a := (Finset.mem_insert.mp hj).resolve_left hne
        intro hd
        exact (Finset.mem_sdiff.mp (ha hj')).2
          (Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hts (ha hj'),hne,hd⟩)))
      rcases Finset.mem_insert.mp hj with rfl|hj''
      · intro hd
        exact (Finset.mem_sdiff.mp (ha hi')).2
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hts (ha hi'),hne,hd⟩))
      exact hfree i hi' j hj'' hne
    · have hc' : s.card = t.card + u.card := (Finset.card_sdiff_add_card_eq_card hu).symm
      rw [hc',pow_add,Finset.prod_insert hpa,mul_pow,mul_comm ((x p)^4)]
      exact Nat.mul_le_mul hbound (price hk h hp hc)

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





def high (n x q : ℕ) := block (x^((n.factorization x+1)/q)) q / q

theorem high_out {n x q : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hx : x ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hd : q ∣ x-1) (hm : q ∣ n.factorization x+1) :
    x^(q-2) ≤ high n x q ∧
    high n x q ∣ (x^n.factorization x).divisors.sum id ∧
    ∀ r : ℕ, r.Prime → r ∣ high n x q →
      r ∈ n.primeFactors ∧ q ∣ r-1 ∧ r ≠ x ∧
      1 < orderOf (x : ZMod r) := by
  let j := (n.factorization x+1)/q
  let y := x^j
  have px := Nat.prime_of_mem_primeFactors hx
  have pq := Nat.prime_of_mem_primeFactors hq
  have oddq := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hj : 0 < j := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hm) pq.pos
  have hj' : j*q = n.factorization x+1 := Nat.div_mul_cancel hm
  have hy : x ≤ y := Nat.le_self_pow hj.ne' _
  have hq2 := pq.two_le
  have hxy := smaller px hd
  have hone : (y : ZMod q) = 1 := by
    simp [y,(cast_one px).mpr hd]
  have hG : q ∣ block y q := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [block,hone]
  have hprod : q * high n x q = block y q := Nat.mul_div_cancel' hG
  have hf : high n x q ∣ (x^n.factorization x).divisors.sum id := by
    rw [sigma_pow px]
    change high n x q ∣ block x (n.factorization x+1)
    have hblock := split px.one_lt j q
    rw [hj'] at hblock
    rw [hblock]
    exact dvd_mul_of_dvd_right ((dvd_mul_left (high n x q) q).trans (dvd_of_eq hprod)) _
  refine ⟨?_,hf,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ pq.pos
    rw [hprod]
    calc
      _ ≤ y*y^(q-2) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hy _)
      _ = y^(q-1) := by rw [← pow_succ',show q-2+1 = q-1 by omega]
      _ ≤ block y q := Finset.single_le_sum (f := fun i => y^i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  intro r hr hrh
  have hrq : ¬r ∣ q := by
    intro h
    have hh := (Nat.prime_dvd_prime_iff_eq hr pq).mp h
    subst r
    have he : ¬q^2 ∣ block y q := geom_not_sq pq oddq (px.one_lt.le.trans hy) hone
    exact he (by rw [← hprod,sq]; exact Nat.mul_dvd_mul_left q hrh)
  have hg : r ∣ block y q := (dvd_mul_of_dvd_right hrh q).trans (dvd_of_eq hprod)
  have hno : (y : ZMod r) ≠ 1 := by
    intro he
    apply hrq
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [he] using cast_block hg
  have hpow : (y : ZMod r)^q = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, cast_block hg, zero_mul]
  let : Fact r.Prime := ⟨hr⟩
  have h0 : (y : ZMod r) ≠ 0 := by
    intro hz
    rw [hz,zero_pow pq.ne_zero] at hpow
    exact zero_ne_one hpow
  have hneq : x ≠ r := by
    intro h
    apply h0
    rw [show y=x^j from rfl,h,Nat.cast_pow,ZMod.natCast_self,zero_pow hj.ne']
  have hx0 : (x : ZMod r) ≠ 0 := by
    intro hh
    apply h0
    rw [show y=x^j from rfl,Nat.cast_pow,hh,zero_pow hj.ne']
  have hx1 : (x : ZMod r) ≠ 1 := by
    intro hh
    apply hno
    rw [show y=x^j from rfl,Nat.cast_pow,hh,one_pow]
  have horder : orderOf (y : ZMod r) = q :=
    ((Nat.dvd_prime pq).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (fun he => hno (orderOf_eq_one_iff.mp he))
  have hqr : q ∣ r-1 := by
    rw [← horder]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  have hr2 : r ≠ 2 := by
    have hr' := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < r-1) hqr
    omega
  have hrn : r ∈ n.primeFactors := by
    have ht : ∏ i ∈ n.primeFactors, (i^n.factorization i).divisors.sum id = 2*n := by
      rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.sum_divisors hn.2.ne']
      exact Finset.prod_congr rfl fun i hi => sigma_pow (Nat.prime_of_mem_primeFactors hi)
    have hr2n : r ∣ 2*n :=
      (hrh.trans hf).trans ((Finset.dvd_prod_of_mem
        (fun i => (i^n.factorization i).divisors.sum id) hx).trans (dvd_of_eq ht))
    exact hr.mem_primeFactors ((hr.dvd_mul.mp hr2n).resolve_left
      (fun hd' => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd'))) hn.2.ne'
  have hgt : 1 < orderOf (x : ZMod r) := by
    have hdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
    have h2 := hr.two_le
    have hp := Nat.pos_of_dvd_of_pos hdiv (by omega : 0 < r-1)
    have hne := mt orderOf_eq_one_iff.mp hx1
    omega
  exact ⟨hrn,hqr,hneq.symm,hgt⟩


theorem extract {n k : ℕ} {s : Finset ℕ} (ho : Odd n) (hn : n.Perfect)
    (hk : 3 ≤ k) (hs : s ⊆ labels n) (hl : ∀ p ∈ s, k ≤ p) :
    ∃ (x : ℕ → ℕ) (a : Finset ℕ), a ⊆ s ∧ Set.InjOn x (a : Set ℕ) ∧
      Disjoint a (a.image x) ∧
      k^(s.card*(k-2)) ≤ (∏ p ∈ a, high n (x p) p)^4 ∧
      ∀ p ∈ a, x p ∈ n.primeFactors ∧ p ∣ x p-1 ∧ p ∣ n.factorization (x p)+1 ∧
        high n (x p) p ∣ ((x p)^n.factorization (x p)).divisors.sum id ∧
        ∀ r : ℕ, r.Prime → r ∣ high n (x p) p →
          r ∈ n.primeFactors ∧ p ∣ r-1 ∧ r ∉ a ∧ r ∉ a.image x ∧
          1 < orderOf (x p : ZMod r) := by
  classical
  have hq : ∀ p ∈ s, p ∈ n.primeFactors := fun _ h => (mem_labels.mp (hs h)).1
  let f : ℕ → ℕ := fun p =>
    if h : p ∈ s then Classical.choose (mem_labels.mp (hs h)).2 else 1
  have hf : ∀ p ∈ s, f p ∈ n.primeFactors ∧ p ∣ f p-1 ∧ p ∣ n.factorization (f p)+1 := by
    intro p h
    unfold f
    rw [dite_eq_left h]
    exact Classical.choose_spec (mem_labels.mp (hs h)).2
  have hx : ∀ i ∈ s, Nat.Prime i ∧ k ≤ i ∧ i < f i ∧ i ∣ f i-1 := by
    intro i hi
    obtain ⟨hi',hd,_⟩ := hf i hi
    exact ⟨Nat.prime_of_mem_primeFactors (hq i hi), hl i hi,
      smaller (Nat.prime_of_mem_primeFactors hi') hd,hd⟩
  obtain ⟨a,ha,hfree,hb⟩ := choose_set (by omega : 1 ≤ k) f s hx
  have hh : ∀ p ∈ a, ∀ i ∈ a, p ≠ i → ¬p ∣ f i-1 ∧ ¬p ∣ i-1 := by
    intro p hp i hi hn'
    exact ⟨fun h => hfree i hi p hp hn' (dvd_mul_of_dvd_left h _),
      fun h => hfree i hi p hp hn' (dvd_mul_of_dvd_right h _)⟩
  have hi : ∀ p ∈ a, p ∉ a.image f := by
    intro p hp hmem
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hmem
    have hlt := (hx i (ha hi)).2.2.1
    have hd := (hf i (ha hi)).2.1
    rw [e] at hlt hd
    exact (hh i hi p hp hlt.ne).2 hd
  refine ⟨f,a,ha,?_,Finset.disjoint_left.mpr hi,?_,?_⟩
  · intro i hia j hja hfe
    by_contra hne
    apply (hh i hia j hja hne).1
    rw [← hfe]
    exact (hf i (ha hia)).2.1
  · have hd : (∏ p ∈ a, f p)^(k-2) ≤ ∏ p ∈ a, high n (f p) p := by
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hpa => ?_
      obtain ⟨hp,ht,hm⟩ := hf p (ha hpa)
      exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
        (Nat.sub_le_sub_right (hl p (ha hpa)) 2)).trans (high_out ho hn hp (hq p (ha hpa)) ht hm).1
    rw [pow_mul]
    apply le_trans (Nat.pow_le_pow_left hb (k-2))
    rw [← pow_mul, mul_comm 4, pow_mul]
    exact Nat.pow_le_pow_left hd _
  · intro p hpa
    obtain ⟨hp,ht,hm⟩ := hf p (ha hpa)
    obtain ⟨_,hdiv,hout⟩ := high_out ho hn hp (hq p (ha hpa)) ht hm
    refine ⟨hp,ht,hm,hdiv,?_⟩
    intro r hr hd
    obtain ⟨hrn,hpr,hne,hord⟩ := hout r hr hd
    have hlt := smaller hr hpr
    refine ⟨hrn,hpr,?_,?_,hord⟩
    · exact fun hra => (hh p hpa r hra hlt.ne).2 hpr
    · intro hmem
      obtain ⟨i,hia,he⟩ := Finset.mem_image.mp hmem
      have hpi : p ≠ i := fun e => hne (e.symm ▸ he.symm)
      exact (hh p hpa i hia hpi).1 (by rw [he]; exact hpr)

#print axioms extract
#print axioms high_out

#print axioms choose_set
end OrderOneSelection

