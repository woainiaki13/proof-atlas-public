import Mathlib.NumberTheory.Divisors

/- The divisor-pair rule used in the wheel and prime sieve.
   This file does not evaluate or certify the Python enumeration. -/
set_option autoImplicit false
open Finset
namespace ProofAtlas.DivisorSieve

theorem paired_divisors {d m : ℕ} (hd : d ∣ m) (hsmall : d * d < m) :
    2 * d.divisors.card ≤ m.divisors.card := by
  have hm : 0 < m := Nat.zero_lt_of_lt hsmall
  have hdpos := Nat.pos_of_dvd_of_pos hd hm
  have dvd : ∀ a ∈ d.divisors, a ∣ m :=
    fun _ ha => Nat.dvd_trans (Nat.mem_divisors.mp ha).1 hd
  have large (a : ℕ) (ha : a ∈ d.divisors) : d < m / a := by
    by_contra! h
    have ha' := Nat.le_of_dvd hdpos (Nat.mem_divisors.mp ha).1
    exact hsmall.not_ge ((Nat.div_mul_cancel (dvd a ha)) ▸
      Nat.mul_le_mul h ha' : m ≤ d * d)
  have inj : Set.InjOn (fun a => m / a) ↑d.divisors := by
    intro a ha b hb hab
    change m / a = m / b at hab
    apply Nat.eq_of_mul_eq_mul_left (lt_trans hdpos (large a ha))
    calc
      m / a * a = m := Nat.div_mul_cancel (dvd a ha)
      _ = m / b * b := (Nat.div_mul_cancel (dvd b hb)).symm
      _ = m / a * b := by rw [hab]
  have disj : Disjoint d.divisors (d.divisors.image (fun a => m / a)) := by
    refine disjoint_left.mpr ?_
    intro x hx hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (large a ha).not_ge (Nat.le_of_dvd hdpos (Nat.mem_divisors.mp hx).1)
  have sub : d.divisors ∪ d.divisors.image (fun a => m / a) ⊆ m.divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, hm.ne'⟩
    rcases mem_union.mp hx with h | h
    · exact dvd x h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact Nat.div_dvd_of_dvd (dvd a ha)
  have h := card_le_card sub
  rwa [card_union_of_disjoint disj, card_image_of_injOn inj, ← two_mul] at h

theorem exclude {n k d : ℕ} (hk : k < n) (hd : d ∣ n - k)
    (hsmall : d * d < n - k) (hcount : k + 2 < 2 * d.divisors.card) :
    n + 2 < n - k + (n - k).divisors.card := by
  have h := hcount.trans_le (paired_divisors hd hsmall)
  omega

#print axioms paired_divisors
#print axioms exclude
end ProofAtlas.DivisorSieve
