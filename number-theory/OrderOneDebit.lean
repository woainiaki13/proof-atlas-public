import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OrderOneDebit
open Finset

private theorem small_prod {s : Finset ℕ} {F : ℕ} (hf : 0 < F) :
    (∏ r ∈ s, r^(F.factorization r)) ≤ F := by
  apply Nat.le_of_dvd hf
  have he : (∏ r ∈ s ∩ F.primeFactors, r^(F.factorization r)) =
      ∏ r ∈ s, r^(F.factorization r) := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro r hrs hn
    have hnr : r ∉ F.primeFactors := fun h => hn (Finset.mem_inter.mpr ⟨hrs,h⟩)
    have hz : F.factorization r = 0 := by
      by_contra h
      exact hnr (by simpa using (Finsupp.mem_support_iff.mpr h))
    rw [hz, pow_zero]
  rw [← he]
  exact (Finset.prod_dvd_prod_of_subset _ F.primeFactors (fun r => r^(F.factorization r))
    Finset.inter_subset_right).trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hf.ne').symm)

private theorem row_clip {s : Finset ℕ} {F H U b : ℕ} {f : ℕ → ℕ}
    (hH : 0 < H) (hf : ∀ i ∈ s, 0 < f i) (ht : (∏ i ∈ s, f i) ≤ F)
    (h1 : b ≤ H) (h2 : min H U * b ≤ F) (h3 : ∀ i ∈ s, b * f i ≤ F) :
    (min H U * b) * (∏ i ∈ s, f i) ≤ F * ∏ i ∈ s, min H (f i) := by
  by_cases h : ∀ i ∈ s, f i ≤ H
  · have he : (∏ i ∈ s, min H (f i)) = ∏ i ∈ s, f i :=
      Finset.prod_congr rfl (fun i hi => min_eq_right (h i hi))
    rw [he]
    exact Nat.mul_le_mul_right _ h2
  push Not at h
  obtain ⟨j,hj,hgt⟩ := h
  by_cases hh : ∀ i ∈ s.erase j, f i ≤ H
  · have he : (∏ i ∈ s.erase j, min H (f i)) = ∏ i ∈ s.erase j, f i :=
      Finset.prod_congr rfl (fun i hi => min_eq_right (hh i hi))
    rw [← Finset.mul_prod_erase s f hj, ← Finset.mul_prod_erase s (fun i => min H (f i)) hj,
        min_eq_left hgt.le, he]
    calc
      _ = min H U * (b * f j) * (∏ i ∈ s.erase j, f i) := by ring
      _ ≤ H * F * (∏ i ∈ s.erase j, f i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (min_le_left _ _) (h3 j hj))
      _ = _ := by ring
  push Not at hh
  obtain ⟨i,hi,hi'⟩ := hh
  have hprod : H ≤ ∏ k ∈ s.erase j, min H (f k) := by
    apply Nat.le_of_dvd (Finset.prod_pos fun k hk =>
      lt_min hH (hf k (Finset.mem_of_mem_erase hk)))
    have hd := Finset.dvd_prod_of_mem (fun k => min H (f k)) hi
    rwa [min_eq_left hi'.le] at hd
  rw [← Finset.mul_prod_erase s (fun k => min H (f k)) hj, min_eq_left hgt.le]
  calc
    _ ≤ H * H * F := Nat.mul_le_mul (Nat.mul_le_mul (min_le_left _ _) h1) ht
    _ = F * (H * H) := by ring
    _ ≤ _ := Nat.mul_le_mul_left F (Nat.mul_le_mul_left H hprod)


private theorem col_clip {s : Finset ℕ} {U H c : ℕ} {f g : ℕ → ℕ}
    (hc : c ∈ s) (ht : (∏ x ∈ s, f x) = U)
    (hg : ∀ x ∈ s, g x ≤ min H (f x)) :
    (∏ x ∈ s, g x) ≤ min H U * (if H < U then ∏ x ∈ s.erase c, g x else 1) := by
  by_cases h : H < U
  · rw [ite_eq_left h, min_eq_left h.le, ← Finset.mul_prod_erase s g hc]
    exact Nat.mul_le_mul_right _ ((hg c hc).trans (min_le_left _ _))
  · rw [ite_eq_right h, min_eq_right (le_of_not_gt h), mul_one]
    exact le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun i hi => (hg i hi).trans (min_le_right _ _))) ht.le

def row (n x : ℕ) := (x ^ n.factorization x).divisors.sum id
def cap (n r : ℕ) := r ^ n.factorization r
def pay (n x r : ℕ) := r ^ (row n x).factorization r

theorem clip_rows {n H : ℕ} (ho : Odd n) (hn : n.Perfect) (hH : 0 < H)
    (b c : ℕ → ℕ) (hc : ∀ r ∈ n.primeFactors, c r ∈ n.primeFactors)
    (g : ℕ → ℕ → ℕ) (hg : ∀ x ∈ n.primeFactors, ∀ r ∈ n.primeFactors, g x r ≤ min H (pay n x r))
    (hh : ∀ i ∈ n.primeFactors, (min H (cap n i) * b i) * (∏ r ∈ n.primeFactors, pay n i r) ≤
        row n i * ∏ r ∈ n.primeFactors, g i r) :
    (∏ x ∈ n.primeFactors, b x) ≤ 2 * ∏ r ∈ n.primeFactors,
      (if H < cap n r then ∏ x ∈ n.primeFactors.erase (c r), g x r else 1) := by
  let s := n.primeFactors
  have hn0 := hn.2.ne'
  have ht : ∏ i ∈ s, row n i = 2*n := by
    rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.sum_divisors hn0]
    apply Finset.prod_congr rfl
    intro i hi
    simpa [row, ArithmeticFunction.sigma_apply] using
      (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := n.factorization i)
        (Nat.prime_of_mem_primeFactors hi))
  have hf : ∀ i ∈ s, row n i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by rw [ht]; exact Nat.mul_ne_zero (by decide) hn0)
  have hr : ∀ r ∈ s, 0 < r := fun r h => (Nat.prime_of_mem_primeFactors h).pos
  have hcol : ∀ r ∈ s, (∏ i ∈ s, pay n i r) = cap n r := by
    intro r h
    have hne : r ≠ 2 := by
      have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
      intro he; subst r; exact (by decide : ¬ Odd 2) hodd
    unfold pay cap
    rw [Finset.prod_pow_eq_pow_sum, ← Nat.factorization_prod_apply hf, ht,
      Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hne, zero_add]
  let K := ∏ r ∈ s, min H (cap n r)
  let R := ∏ r ∈ s, (if H < cap n r then ∏ i ∈ s.erase (c r), g i r else 1)
  have hk : 0 < K := Finset.prod_pos (fun r h => lt_min hH (pow_pos (hr r h) _))
  have hk' : (∏ r ∈ s, cap n r) = n := (Nat.prod_primeFactors_pow_factorization hn0).symm
  have htot : (∏ i ∈ s, ∏ r ∈ s, pay n i r) = n := by
    rw [Finset.prod_comm]
    exact (Finset.prod_congr rfl hcol).trans hk'
  have htop : (∏ i ∈ s, ∏ r ∈ s, g i r) ≤ K * R := by
    rw [Finset.prod_comm]
    unfold K R
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun r h =>
      col_clip (hc r h) (hcol r h) (fun i hi => hg i hi r h)
  have hrow : (∏ i ∈ s, (min H (cap n i) * b i) * (∏ r ∈ s, pay n i r)) ≤
      ∏ i ∈ s, row n i * ∏ r ∈ s, g i r := by
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) hh
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, htot, Finset.prod_mul_distrib, ht] at hrow
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hk hn.2)
  calc
    _ = (K * ∏ x ∈ s, b x) * n := by change K*n*(∏ x ∈ s,b x) = _; ring
    _ ≤ 2*n*(K*R) := hrow.trans (Nat.mul_le_mul_left _ htop)
    _ = _ := by change _ = K*n*(2*R); ring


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




theorem exponent_eq {x q M : ℕ} (hx : x.Prime) (hq : q.Prime)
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
      rw [hK, mul_comm q, split hx.one_lt,
        Nat.factorization_mul (block_pos hk).ne' (block_pos hq.pos).ne',
        Nat.factorization_mul hk.ne' hq.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
        ih K hlt hk, factor_one hq hodd (pow_pos hx.pos K) (by rw [Nat.cast_pow,ho,one_pow]),
        hq.factorization, Finsupp.single_eq_same]
    · have hn : ¬ q ∣ block x M := by
        intro hh
        apply h
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ho] using cast_block hh
      rw [Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_eq_zero_of_not_dvd h]



private theorem clear_row {s a : Finset ℕ} {f g : ℕ → ℕ} {F H : ℕ}
    (ha : a ⊆ s) (hH : 0 < H) (hf : ∀ r ∈ s, 0 < f r)
    (ht : (∏ r ∈ s, f r) ≤ F) (hu : H * (∏ r ∈ a, f r) ≤ F)
    (he : ∀ r ∈ s \ a, g r = min H (f r)) :
    (H * (∏ r ∈ a, g r)) * (∏ r ∈ s, f r) ≤ F * ∏ r ∈ s, g r := by
  have hrest : H * (∏ r ∈ s, f r) ≤ F * ∏ r ∈ s \ a, min H (f r) := by
    by_cases hh : ∀ r ∈ s \ a, f r ≤ H
    · have eq : (∏ r ∈ s \ a, min H (f r)) = ∏ r ∈ s \ a, f r :=
        Finset.prod_congr rfl fun i hi => min_eq_right (hh i hi)
      rw [eq, ← Finset.prod_sdiff ha, mul_comm (∏ r ∈ s \ a, f r), ← mul_assoc]
      exact Nat.mul_le_mul_right _ hu
    push Not at hh
    obtain ⟨i,hi,hbig⟩ := hh
    have hm : H ≤ ∏ r ∈ s \ a, min H (f r) := by
      apply Nat.le_of_dvd (Finset.prod_pos fun r hr =>
        lt_min hH (hf r (Finset.mem_sdiff.mp hr).1))
      have hd := Finset.dvd_prod_of_mem (fun r => min H (f r)) hi
      rwa [min_eq_left hbig.le] at hd
    rw [mul_comm H]
    exact Nat.mul_le_mul ht hm
  rw [← Finset.prod_sdiff ha (f := g), Finset.prod_congr rfl he, ← mul_assoc,
      mul_right_comm H]
  exact Nat.mul_le_mul_right _ hrest

private theorem room {x a k : ℕ} (hk : 3 ≤ k) (hx : k ≤ x) (ha : k ≤ a+1) :
    k^(k-2)*(a+1) ≤ x^a := by
  let j := a+1-k
  have hj : a+1 = j+k := by unfold j; omega
  have h2 : j+1 ≤ k^j :=
    le_trans (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by omega) _)
  have h : a+1 ≤ k*k^j := by
    apply le_trans _ (Nat.mul_le_mul_left k h2)
    nlinarith
  refine le_trans (Nat.mul_le_mul_left (k^(k-2)) h) ?_
  rw [← pow_succ', ← pow_add, show k-2+(j+1)=a by omega]
  exact Nat.pow_le_pow_left hx _

def incomingSet (n k x : ℕ) :=
  n.primeFactors.filter fun q => k ≤ q ∧ q ∣ x-1 ∧ q ∣ n.factorization x+1



def keep (n k x r : ℕ) :=
  if r ∈ incomingSet n k x ∧ k^(k-2) < cap n r then 1
  else min (k^(k-2)) (pay n x r)

def fee (n k x : ℕ) := ∏ r ∈ incomingSet n k x, keep n k x r

private theorem clip_witnesses {n k x : ℕ} (ho : Odd n) (hk : 3 ≤ k)
    (hx : x ∈ n.primeFactors) :
    (min (k^(k-2)) (cap n x) * fee n k x) *
        (∏ r ∈ n.primeFactors, pay n x r) ≤
      row n x * ∏ r ∈ n.primeFactors, keep n k x r := by
  let H := k^(k-2)
  let a := incomingSet n k x
  have px := Nat.prime_of_mem_primeFactors hx
  have hH : 0 < H := pow_pos (by omega : 0 < k) _
  have he : row n x = block x (n.factorization x+1) := sigma_pow px
  have hu : cap n x ≤ row n x := by
    rw [he]
    exact Finset.single_le_sum (f := fun i : ℕ => x^i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hf : ∀ r ∈ n.primeFactors, 0 < pay n x r :=
    fun r hr => pow_pos (Nat.prime_of_mem_primeFactors hr).pos _
  have hp : 0 < row n x := by rw [he]; exact block_pos (Nat.succ_pos _)
  have ht : (∏ r ∈ n.primeFactors, pay n x r) ≤ row n x := small_prod hp
  by_cases ha : a.Nonempty
  · obtain ⟨q,hq⟩ := ha
    obtain ⟨_,hkq,hd,hm⟩ := Finset.mem_filter.mp hq
    have hxk := hkq.trans (smaller px hd).le
    have hak := hkq.trans (Nat.le_of_dvd (Nat.succ_pos _) hm)
    have hi : ∀ r ∈ a, pay n x r = r^((n.factorization x+1).factorization r) := by
      intro r hr
      obtain ⟨hr',_,hxr,_⟩ := Finset.mem_filter.mp hr
      unfold pay
      rw [he, exponent_eq px (Nat.prime_of_mem_primeFactors hr')
        (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr')) ((cast_one px).mpr hxr)
        (Nat.succ_pos _)]
    have hb : (∏ r ∈ a, pay n x r) ≤ n.factorization x+1 := by
      rw [Finset.prod_congr rfl hi]
      exact small_prod (Nat.succ_pos _)
    have hc : H * (∏ r ∈ a, pay n x r) ≤ row n x :=
      (Nat.mul_le_mul_left H hb).trans ((room hk hxk hak).trans hu)
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (min_le_left _ _))) ?_
    refine clear_row (Finset.filter_subset _ _) hH hf ht hc ?_
    intro r hr
    have hn : r ∉ incomingSet n k x := (Finset.mem_sdiff.mp hr).2
    simp [keep,hn]
  · have hz : incomingSet n k x = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    have heq : ∀ r, keep n k x r = min H (pay n x r) := by
      intro r
      simp [keep,hz,H]
    simp only [fee,hz,Finset.prod_empty,heq]
    apply row_clip hH hf ht (show 1 ≤ H from hH)
    · rw [mul_one]
      exact (min_le_right _ _).trans hu
    · intro i hi
      rw [one_mul]
      exact (Nat.le_of_dvd (Finset.prod_pos hf)
        (Finset.dvd_prod_of_mem (pay n x) hi)).trans ht


theorem debit {n k : ℕ} (ho : Odd n) (hn : n.Perfect) (hk : 3 ≤ k)
    (c : ℕ → ℕ) (hc : ∀ r ∈ n.primeFactors, c r ∈ n.primeFactors) :
    (∏ x ∈ n.primeFactors, fee n k x) ≤
      2 * ∏ r ∈ n.primeFactors,
        (if k^(k-2) < cap n r then ∏ i ∈ n.primeFactors.erase (c r), keep n k i r else 1) := by
  refine clip_rows ho hn (pow_pos (by omega) _) (fee n k) c hc (keep n k) ?_
    (fun _ h => clip_witnesses ho hk h)
  intro x hx r hr
  have hH : 0 < k^(k-2) := pow_pos (by omega) _
  have hp : 0 < pay n x r := pow_pos (Nat.prime_of_mem_primeFactors hr).pos _
  unfold keep
  split_ifs
  · exact le_min hH hp
  · exact le_rfl

def smallHeads (n k x : ℕ) :=
  (incomingSet n k x).filter fun r => cap n r ≤ k^(k-2)

private theorem lower_fee {n k x : ℕ} (ho : Odd n) (hk : 3 ≤ k)
    (hx : x ∈ n.primeFactors) : k^(smallHeads n k x).card ≤ fee n k x := by
  have he : fee n k x = ∏ r ∈ smallHeads n k x, keep n k x r := by
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro r hr hnr
    have hlt : k^(k-2) < cap n r :=
      lt_of_not_ge (fun h => hnr (Finset.mem_filter.mpr ⟨hr,h⟩))
    simp [keep,hr,hlt]
  rw [he, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  intro r hr
  obtain ⟨hr',hsmall⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrn,hkr,hxr,hd⟩ := Finset.mem_filter.mp hr'
  have px := Nat.prime_of_mem_primeFactors hx
  have pr := Nat.prime_of_mem_primeFactors hrn
  have hpay : pay n x r = r^((n.factorization x+1).factorization r) := by
    have heq : row n x = block x (n.factorization x+1) := sigma_pow px
    unfold pay
    rw [heq, exponent_eq px pr (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrn))
      ((cast_one px).mpr hxr) (Nat.succ_pos _)]
  unfold keep
  rw [ite_eq_right (by exact fun h => (not_lt.mpr hsmall) h.2), hpay]
  exact le_min (Nat.le_self_pow (by omega : k-2 ≠ 0) _) (hkr.trans
    (Nat.le_self_pow (pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd).ne' _))

theorem low_targets {n k : ℕ} (ho : Odd n) (hn : n.Perfect) (hk : 3 ≤ k)
    (c : ℕ → ℕ) (hc : ∀ r ∈ n.primeFactors, c r ∈ n.primeFactors) :
    k^((labels n).filter (fun q => k ≤ q ∧ cap n q ≤ k^(k-2))).card ≤
      2 * ∏ r ∈ n.primeFactors,
        (if k^(k-2) < cap n r then ∏ i ∈ n.primeFactors.erase (c r), keep n k i r else 1) := by
  have hsub : (labels n).filter (fun q => k ≤ q ∧ cap n q ≤ k^(k-2)) ⊆
      n.primeFactors.biUnion (smallHeads n k) := by
    intro q hq
    obtain ⟨hql,hkq,hsmall⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqn,x,hx,h1,h2⟩ := mem_labels.mp hql
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hqn,hkq,h1,h2⟩,hsmall⟩⟩
  have ht : (∏ x ∈ n.primeFactors, k^(smallHeads n k x).card) ≤
      ∏ x ∈ n.primeFactors, fee n k x :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ hx => lower_fee ho hk hx
  rw [Finset.prod_pow_eq_pow_sum] at ht
  exact le_trans (Nat.pow_le_pow_right (by omega : 0 < k)
    ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)) (ht.trans (debit ho hn hk c hc))

#print axioms low_targets
#print axioms debit
end OrderOneDebit

