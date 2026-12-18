import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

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

private theorem mem_compl {n p x : ℕ} (hx : x ∈ n.primeFactors)
    (hp : p.Prime) (h : p ≠ x) : x ∈ (ordCompl[p] n).primeFactors := by
  obtain ⟨px, hd, hn⟩ := Nat.mem_primeFactors.mp hx
  exact px.mem_primeFactors
    (Nat.dvd_ordCompl_of_dvd_not_dvd hd (fun dvd => h ((Nat.prime_dvd_prime_iff_eq hp px).mp dvd)))
    (Nat.ordCompl_pos p hn).ne'

theorem keep_witness {n p q : ℕ} (hp : p.Prime) (hpq : p ≤ q)
    (hw : witnessed n q) : witnessed (ordCompl[p] n) q := by
  obtain ⟨x, hx, hdiv, hm⟩ := hw
  have hpx := lt_of_le_of_lt hpq (smaller (Nat.prime_of_mem_primeFactors hx) hdiv)
  refine ⟨x, mem_compl hx hp hpx.ne, hdiv, ?_⟩
  rwa [Nat.factorization_ordCompl, Finsupp.erase_ne hpx.ne']

/-- Deleting the least label leaves exactly the other labels.
    No perfection assumption is used in this step. -/
theorem labels_after_min {n p : ℕ} (hp : p ∈ labels n)
    (hmin : ∀ q ∈ labels n, p ≤ q) :
    labels (ordCompl[p] n) = (labels n).erase p := by
  have hp' := (mem_labels.mp hp).1
  obtain ⟨pp, _, hn⟩ := Nat.mem_primeFactors.mp hp'
  have lift_mem : ∀ {x}, x ∈ (ordCompl[p] n).primeFactors → x ∈ n.primeFactors :=
    fun {_} hx => Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn hx
  have ne : ∀ {x}, x ∈ (ordCompl[p] n).primeFactors → x ≠ p := by
    intro x hx he
    subst x
    exact Nat.not_dvd_ordCompl pp hn (Nat.dvd_of_mem_primeFactors hx)
  ext q
  constructor
  · intro hq
    obtain ⟨hq', x, hx, hd, hm⟩ := mem_labels.mp hq
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (ne hx)] at hm
    exact Finset.mem_erase.mpr ⟨ne hq', mem_labels.mpr
      ⟨lift_mem hq', x, lift_mem hx, hd, hm⟩⟩
  · intro hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq', hw⟩ := mem_labels.mp hmem
    exact mem_labels.mpr ⟨mem_compl hq' pp hne.symm, keep_witness pp (hmin q hmem) hw⟩


/-- B is before cancelling a possible factor of two. We do not assume
    that it equals the divisor sum of the missing prime power. -/
def singleLeak (D p e B : ℕ) : Prop :=
  Odd D ∧ p.Prime ∧ Odd p ∧ ¬p ∣ D ∧ 0 < e ∧
  p ^ e < B ∧ B * (p - 1) < p ^ (e + 1) ∧ p ∣ B - 1 ∧ ¬p ∣ B ∧
  (∑ x ∈ D.divisors, x) * B = 2 * (p ^ e * D) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ B → r ∈ D.primeFactors ∧ ¬r ∣ p - 1) ∧
  witnessed D p ∧ ∀ q ∈ labels D, p < q

private theorem row_window {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    let B := (p ^ e).divisors.sum id
    p ^ e < B ∧ B * (p - 1) < p ^ (e + 1) ∧ p ∣ B - 1 ∧ ¬p ∣ B := by
  dsimp only
  rw [sigma_pow hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [geom_sum_succ']
    apply Nat.lt_add_of_pos_right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [geom_sum_succ]
    exact Nat.succ_pos _
  · have h := geom_sum_mul_add (p - 1) (e + 1)
    rw [Nat.sub_add_cancel hp.one_lt.le] at h
    exact Nat.lt_of_succ_le h.le
  · rw [geom_sum_succ, Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  · rw [geom_sum_succ, Nat.dvd_add_right (dvd_mul_right p _)]
    exact hp.not_dvd_one

theorem delete_min {n p : ℕ} (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ labels n) (hmin : ∀ q ∈ labels n, p ≤ q) :
    singleLeak (ordCompl[p] n) p (n.factorization p) ((ordProj[p] n).divisors.sum id) ∧
    (labels (ordCompl[p] n)).card + 1 = (labels n).card := by
  have hset := labels_after_min hp hmin
  obtain ⟨hp', hw⟩ := mem_labels.mp hp
  obtain ⟨pp, hd, hn0⟩ := Nat.mem_primeFactors.mp hp'
  have he : 0 < n.factorization p := (pp.dvd_iff_one_le_factorization hn0).mp hd
  obtain ⟨hlo, hhi, hmod, hnd⟩ := row_window pp he
  have hc := (Nat.coprime_ordCompl pp hn0).pow_left (n.factorization p)
  have hprod := hc.sum_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self, (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn] at hprod
  refine ⟨⟨ho.of_dvd_nat (Nat.ordCompl_dvd n p), pp, ho.of_dvd_nat hd,
    Nat.not_dvd_ordCompl pp hn0, he, hlo, hhi, hmod, hnd, ?_, ?_,
    keep_witness pp le_rfl hw, ?_⟩, ?_⟩
  · change (∑ x ∈ (ordCompl[p] n).divisors, x) * (∑ x ∈ (ordProj[p] n).divisors, x) =
      2 * (ordProj[p] n * ordCompl[p] n)
    rw [mul_comm _ (∑ x ∈ (ordProj[p] n).divisors, x), Nat.ordProj_mul_ordCompl_eq_self]
    exact hprod.symm
  · intro r hr hr2 hrB
    have hrn : r ∣ 2 * n := by
      rw [hprod]
      exact dvd_mul_of_dvd_left hrB _
    have hnr : r ∣ n := (hr.dvd_mul.mp hrn).resolve_left
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
    have hmem := hr.mem_primeFactors hnr hn0
    have hne : p ≠ r := by
      intro eq
      subst r
      exact hnd hrB
    refine ⟨mem_compl hmem pp hne, ?_⟩
    intro hsmall
    have hm : r ∣ n.factorization p + 1 :=
      (sigma_dvd_iff_index pp ((cast_one pp).mpr hsmall)).mp hrB
    have hlabel : r ∈ labels n := mem_labels.mpr ⟨hmem, p, hp', hsmall, hm⟩
    exact (smaller pp hsmall).not_ge (hmin r hlabel)
  · rw [hset]
    intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact lt_of_le_of_ne (hmin q hmem) hne.symm
  · rw [hset]
    exact Finset.card_erase_add_one hp

/-- Open arithmetic input. No cap is assumed elsewhere. -/
def SingleLeakCap : Prop :=
  ∃ K : ℕ, ∀ D p e B : ℕ, singleLeak D p e B → (labels D).card ≤ K

theorem reduction (h : SingleLeakCap) : (

by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
      n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
        0 < degree p q ∧ degree p q ≤ D ∧ choose p q
    ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets 1 n (fun _ _ => True)).card ≤ A
) := by
  classical
  obtain ⟨K, hK⟩ := h
  refine ⟨K + 1, ?_⟩
  intro n hodd hn
  refine (congrArg Finset.card (official_labels n)).le.trans ?_
  by_cases ht : (labels n).Nonempty
  · let p := (labels n).min' ht
    have hp : p ∈ labels n := Finset.min'_mem _ ht
    have hl : ∀ q ∈ labels n, p ≤ q := fun q hq => Finset.min'_le _ q hq
    obtain ⟨hc, hcard⟩ := delete_min hodd hn hp hl
    rw [← hcard]
    exact Nat.add_le_add_right (hK _ _ _ _ hc) 1
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    simp

end OrderOneReduction

#print axioms OrderOneReduction.delete_min
#print axioms OrderOneReduction.reduction


