import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OrderOneCut
open Finset

private theorem deficit {s : Finset ℕ} {u v : ℕ → ℕ} {H : ℕ}
    (hv : ∀ i ∈ s, v i + 1 = u i) (hh : ∀ i ∈ s, H ≤ u i) :
    H * (∏ i ∈ s, u i) ≤ H * (∏ i ∈ s, v i) + s.card * (∏ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hm : ∀ i ∈ t, i ∈ insert a t := fun _ h => Finset.mem_insert_of_mem h
    have hk := ih (fun i hi => hv i (hm i hi)) (fun i hi => hh i (hm i hi))
    have hua := hv a (Finset.mem_insert_self _ _)
    have hha := hh a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
    calc
      _ = v a * (H*(∏ i ∈ t, u i)) + H*(∏ i ∈ t, u i) := by rw [← hua]; ring
      _ ≤ v a * (H*(∏ i ∈ t, v i) + t.card*(∏ i ∈ t, u i)) + u a*(∏ i ∈ t, u i) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hk) (Nat.mul_le_mul_right _ hha)
      _ ≤ _ := by
        have h := Nat.mul_le_mul_right (t.card*(∏ i ∈ t, u i)) (show v a ≤ u a by omega)
        nlinarith only [h]

theorem integer_gap {s : Finset ℕ} {u v : ℕ → ℕ} {H D : ℕ}
    (hs : s.Nonempty) (hv : ∀ i ∈ s, v i + 1 = u i)
    (hh : ∀ i ∈ s, H ≤ u i) (hd : D ∣ ∏ i ∈ s, u i) (he : D ∣ ∏ i ∈ s, v i) :
    H * D ≤ s.card * ∏ i ∈ s, u i := by
  have hlt : (∏ i ∈ s, v i) < ∏ i ∈ s, u i := by
    by_cases hz : (∏ i ∈ s, v i) = 0
    · rw [hz]
      exact Finset.prod_pos fun i hi => by have := hv i hi; omega
    · have hp : ∀ i ∈ s, v i ≠ 0 := Finset.prod_ne_zero_iff.mp hz
      exact Finset.prod_lt_prod_of_nonempty₀ (fun i hi => Nat.pos_of_ne_zero (hp i hi))
        (fun i hi => by have := hv i hi; omega) hs
  have hsub := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hd he)
  have hl := Nat.mul_le_mul_left H hsub
  rw [Nat.mul_sub] at hl
  have := deficit hv hh
  omega

def row (n x : ℕ) := (x^n.factorization x).divisors.sum id
def base (n x : ℕ) := x^n.factorization x

private theorem eq_geom {n x : ℕ} (hx : x.Prime) :
    row n x = ∑ i ∈ Finset.range (n.factorization x+1), x^i := by
  simpa [row,ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := n.factorization x) hx)

private theorem equation {n x : ℕ} (hx : x.Prime) :
    row n x * (x-1)+1 = x^(n.factorization x+1) := by
  rw [eq_geom hx]
  simpa only [Nat.sub_add_cancel hx.one_lt.le] using geom_sum_mul_add (x-1) (n.factorization x+1)

private theorem pos_and_le {n x : ℕ} (hx : x.Prime) :
    0 < base n x ∧ base n x ≤ row n x := by
  rw [eq_geom hx]
  exact ⟨pow_pos hx.pos _, Finset.single_le_sum (f := fun i : ℕ => x^i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩

def external (n : ℕ) (s : Finset ℕ) :=
  (∏ i ∈ s, row n i) / Nat.gcd (∏ i ∈ s, row n i) (∏ i ∈ s, base n i)

theorem gap {n H : ℕ} {s : Finset ℕ} (hs : s.Nonempty) (hp : s ⊆ n.primeFactors)
    (hh : ∀ i ∈ s, H ≤ i^(n.factorization i+1)) :
    H ≤ s.card * (∏ i ∈ s, i) * external n s := by
  let F := ∏ i ∈ s, row n i
  let B := ∏ i ∈ s, base n i
  let D := Nat.gcd F B
  let u := fun i => i^(n.factorization i+1)
  let v := fun i => row n i*(i-1)
  have hl : ∀ i ∈ s, Nat.Prime i := fun _ hi => Nat.prime_of_mem_primeFactors (hp hi)
  have hu : (∏ i ∈ s, u i) = B*(∏ i ∈ s, i) := by
    simp only [u, pow_succ, Finset.prod_mul_distrib, B, base]
  have hd : D ∣ ∏ i ∈ s, u i := by
    rw [hu]
    exact (Nat.gcd_dvd_right F B).trans (dvd_mul_right _ _)
  have he : D ∣ ∏ i ∈ s, v i := by
    unfold v
    rw [Finset.prod_mul_distrib]
    exact (Nat.gcd_dvd_left F B).trans (dvd_mul_right _ _)
  have h := integer_gap hs (fun i hi => equation (n:=n) (hl i hi)) hh hd he
  have hbf : B ≤ F := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun i hi => (pos_and_le (hl i hi)).2)
  have hb : 0 < B := Finset.prod_pos fun i hi => (pos_and_le (hl i hi)).1
  have hD : 0 < D := Nat.gcd_pos_of_pos_right F hb
  have ht : external n s * D = F := Nat.div_mul_cancel (Nat.gcd_dvd_left F B)
  apply Nat.le_of_mul_le_mul_right _ hD
  rw [hu] at h
  calc
    _ ≤ s.card * (B * ∏ i ∈ s, i) := h
    _ ≤ s.card * (F * ∏ i ∈ s, i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbf)
    _ = _ := by rw [mul_assoc (s.card*(∏ i ∈ s, i)), ht]; ring


theorem exact_external {n : ℕ} {s : Finset ℕ}
    (ho : Odd n) (hn : n.Perfect) (hs : s ⊆ n.primeFactors) (r : ℕ) :
    (external n s).factorization r =
      if r ∈ s then 0 else ∑ x ∈ s, (row n x).factorization r := by
  let F := ∏ x ∈ s, row n x
  let B := ∏ x ∈ s, base n x
  have hps : ∀ x ∈ s, Nat.Prime x := fun _ h => Nat.prime_of_mem_primeFactors (hs h)
  have hb : ∀ x ∈ s, base n x ≠ 0 :=
    fun x hx => (pos_and_le (hps x hx)).1.ne'
  have hf : ∀ x ∈ s, row n x ≠ 0 := by
    intro x hx
    obtain ⟨h1,h2⟩ := pos_and_le (n:=n) (hps x hx)
    exact (h1.trans_le h2).ne'
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr hb
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hb' : B.factorization r = if r ∈ s then n.factorization r else 0 := by
    unfold B
    rw [Nat.factorization_prod_apply hb]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem r h]
      · unfold base
        rw [(hps r h).factorization_pow,Finsupp.single_eq_same]
      · intro i hi hne
        unfold base
        rw [(hps i hi).factorization_pow,Finsupp.single_eq_of_ne hne.symm]
    · apply Finset.sum_eq_zero
      intro i hi
      have hne : r ≠ i := fun e => h (e.symm ▸ hi)
      unfold base
      rw [(hps i hi).factorization_pow,Finsupp.single_eq_of_ne hne]
  change (F / Nat.gcd F B).factorization r = _
  rw [Nat.factorization_div (Nat.gcd_dvd_left F B), Nat.factorization_gcd hF hB,
    Finsupp.tsub_apply,Finsupp.inf_apply,hb']
  split_ifs with h
  · have ht : ∏ i ∈ n.primeFactors, row n i = 2*n := by
      rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.sum_divisors hn.2.ne']
      exact Finset.prod_congr rfl fun i hi => eq_geom (Nat.prime_of_mem_primeFactors hi)
    have hd : F ∣ 2*n :=
      (Finset.prod_dvd_prod_of_subset _ _ (row n) hs).trans (dvd_of_eq ht)
    have hl : F.factorization r ≤ (2*n).factorization r :=
      ((Nat.factorization_le_iff_dvd hF (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr hd) r
    have hne : r ≠ 2 := by
      have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hs h))
      intro he; subst r; exact (by decide : ¬ Odd 2) hodd
    rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
      Finsupp.single_eq_of_ne hne,zero_add] at hl
    rw [min_eq_left hl, Nat.sub_self]
  · rw [Nat.min_zero,Nat.sub_zero]
    exact Nat.factorization_prod_apply hf

theorem grouped {n q : ℕ} {s : Finset ℕ} (hp : s ⊆ n.primeFactors) (hs : s.Nonempty)
    (hq : q.Prime) (hsize : s.card ≤ q)
    (hw : ∀ x ∈ s, q ∣ x-1 ∧ q ∣ n.factorization x+1 ∧ x ≤ q^2) :
    q^(q-(2*s.card+1)) ≤ external n s := by
  have hmin : ∀ x ∈ s, q^q ≤ x^(n.factorization x+1) := by
    intro x hx
    obtain ⟨hd,hm,_⟩ := hw x hx
    have px := (Nat.prime_of_mem_primeFactors (hp hx)).two_le
    have hl := Nat.le_of_dvd (by omega : 0 < x-1) hd
    exact le_trans (Nat.pow_le_pow_left (by omega : q ≤ x) _)
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_dvd (Nat.succ_pos _) hm))
  have hl : (∏ x ∈ s, x) ≤ q^(2*s.card) := by
    rw [pow_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun x hx => (hw x hx).2.2
  have hi : q^q ≤ q^(2*s.card+1)*external n s := by
    rw [pow_succ']
    exact (gap hs hp hmin).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hsize hl))
  by_cases h : 2*s.card+1 ≤ q
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos hq.pos (2*s.card+1))
    rwa [← pow_add,Nat.add_sub_of_le h]
  · rw [Nat.sub_eq_zero_of_le (by omega : q ≤ 2*s.card+1), pow_zero]
    exact Nat.pos_of_ne_zero (by
      intro hz
      rw [hz,mul_zero] at hi
      exact (pow_pos hq.pos q).not_ge hi)

#print axioms exact_external
#print axioms grouped

#print axioms gap
end OrderOneCut

