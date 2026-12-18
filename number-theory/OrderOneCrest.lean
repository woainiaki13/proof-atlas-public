import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OrderOneCrest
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

private theorem combine {s : Finset ℕ} {f : ℕ → ℕ} {P : ℕ}
    (hp : ∀ q ∈ s, Nat.Prime q) (hd : ∀ q ∈ s, q^(f q) ∣ P) :
    (∏ q ∈ s, q^(f q)) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmem : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have haa := Finset.mem_insert_self a s
    have hc : Nat.Coprime (a^(f a)) (∏ i ∈ s, i^(f i)) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi =>
        Nat.coprime_pow_primes _ _ (hp a haa) (hp i (hmem i hi)) ?_
      exact fun he => ha (he.symm ▸ hi)
    rw [Finset.prod_insert ha]
    exact hc.mul_dvd_of_dvd_of_dvd (hd a haa)
      (ih (fun i hi => hp i (hmem i hi)) (fun i hi => hd i (hmem i hi)))




theorem threshold (s : Finset ℕ) (F P : ℕ → ℕ) (L : ℕ) (hl : 0 < L)
    (hp : ∀ x ∈ s, 0 < P x ∧ P x ≤ F x) :
    ∃ H : ℕ, 0 < H ∧ H ≤ L ∧ L * (∏ i ∈ s, P i) ≤ H * (∏ i ∈ s, F i) ∧
      ∀ i ∈ s, H ≤ F i → H ≤ P i := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    by_cases h : ∀ i ∈ s, L ≤ F i → L ≤ P i
    · exact ⟨L,hl,le_rfl,Nat.mul_le_mul_left L
        (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hp i hi).2),h⟩
    push Not at h
    obtain ⟨i,hi,hf,hlt⟩ := h
    obtain ⟨H,hH,hli,hbound,hclosed⟩ :=
      ih (s.erase i) (Finset.erase_ssubset hi) (P i) (hp i hi).1
        (fun j hj => hp j (Finset.mem_of_mem_erase hj))
    refine ⟨H,hH,hli.trans hlt.le,?_,?_⟩
    · rw [← Finset.mul_prod_erase s P hi, ← Finset.mul_prod_erase s F hi,
          mul_left_comm H]
      exact Nat.mul_le_mul hf hbound
    · intro j hj hfj
      by_cases he : j=i
      · exact he.symm ▸ hli
      exact hclosed j (Finset.mem_erase.mpr ⟨he,hj⟩) hfj

private theorem core {n H : ℕ} {s : Finset ℕ} (hs : s.Nonempty) (hp : s ⊆ n.primeFactors)
    (f : ℕ → ℕ) (hb : ∀ i ∈ s, f i ≤ n.factorization i)
    (hh : ∀ i ∈ s, H ≤ row n i)
    (hd : ∀ i ∈ s, ∃ j ∈ s, i^(f i) ∣ row n j) :
    H * (∏ i ∈ s, i^(f i)) ≤ s.card * (∏ i ∈ s, i) * (∏ i ∈ s, row n i) := by
  let u := fun i => i^(n.factorization i+1)
  let v := fun i => row n i*(i-1)
  have hpr : ∀ i ∈ s, Nat.Prime i := fun _ hi => Nat.prime_of_mem_primeFactors (hp hi)
  have hl : ∀ i ∈ s, H ≤ u i := by
    intro i hi
    have he := equation (n:=n) (hpr i hi)
    have hz := (hpr i hi).one_lt
    exact (hh i hi).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < i-1)).trans
      (by unfold u; omega))
  have hu : (∏ i ∈ s, i^f i) ∣ ∏ i ∈ s, u i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    exact pow_dvd_pow i ((hb i hi).trans (Nat.le_succ _))
  have hv : (∏ i ∈ s, i^f i) ∣ ∏ i ∈ s, v i := by
    apply combine hpr
    intro i hi
    obtain ⟨j,hj,hj'⟩ := hd i hi
    exact (dvd_mul_of_dvd_left hj' (j-1)).trans (Finset.dvd_prod_of_mem v hj)
  have h := integer_gap hs (fun i hi => equation (n:=n) (hpr i hi)) hl hu hv
  apply h.trans
  have he : (∏ i ∈ s, u i) = (∏ i ∈ s, i) * (∏ i ∈ s, base n i) := by
    simp only [u, pow_succ', Finset.prod_mul_distrib, base]
  rw [he,mul_assoc s.card]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (pos_and_le (hpr i hi)).2))


theorem largest {n : ℕ} {s : Finset ℕ} (hp : s ⊆ n.primeFactors)
    (f : ℕ → ℕ) (hb : ∀ i ∈ s, f i ≤ n.factorization i)
    (hd : ∀ i ∈ s, ∃ j ∈ s, i^(f i) ∣ row n j) {x : ℕ} (hx : x ∈ s) :
    row n x * (∏ i ∈ s, i^f i)^2 ≤
      s.card * (∏ i ∈ s, i) * (∏ i ∈ s, row n i)^2 := by
  let P := fun i : ℕ => i^f i
  let F := row n
  have hpr : ∀ i ∈ s, Nat.Prime i := fun _ hi => Nat.prime_of_mem_primeFactors (hp hi)
  have hv : ∀ i ∈ s, 0 < P i ∧ P i ≤ F i := by
    intro i hi
    have hi0 := (hpr i hi).pos
    exact ⟨pow_pos hi0 _, (Nat.pow_le_pow_right hi0 (hb i hi)).trans
      (pos_and_le (hpr i hi)).2⟩
  obtain ⟨H,h0,hxH,hprice,hcut⟩ :=
    threshold s F P (F x) ((hv x hx).1.trans_le (hv x hx).2) hv
  let t := s.filter fun i => H ≤ F i
  have ht : t ⊆ s := Finset.filter_subset _ _
  have ht0 : t.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,hxH⟩⟩
  have hd' : ∀ i ∈ t, ∃ j ∈ t, i^(f i) ∣ row n j := by
    intro i hi
    obtain ⟨j,hj,hdiv⟩ := hd i (ht hi)
    have hfj := (hv j hj).1.trans_le (hv j hj).2
    have hp' := hcut i (ht hi) (Finset.mem_filter.mp hi).2
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,hp'.trans (Nat.le_of_dvd hfj hdiv)⟩,hdiv⟩
  have hsmall : H * (∏ i ∈ t, P i) ≤
      t.card * (∏ i ∈ t, i) * (∏ i ∈ t, F i) :=
    core ht0 (ht.trans hp) f (fun i hi => hb i (ht hi))
      (fun _ hi => (Finset.mem_filter.mp hi).2) hd'
  have ht1 : t.card * (∏ i ∈ t, i) ≤ s.card * (∏ i ∈ s, i) := by
    exact Nat.mul_le_mul (Finset.card_le_card ht)
      (Nat.le_of_dvd (Finset.prod_pos fun i hi => (hpr i hi).pos)
        (Finset.prod_dvd_prod_of_subset _ _ (fun i => i) ht))
  have hrest : (∏ i ∈ s \ t, P i) ≤ (∏ i ∈ s \ t, F i) :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hv i (Finset.mem_sdiff.mp hi).1).2
  have hfull : H * (∏ i ∈ s, P i) ≤ s.card * (∏ i ∈ s, i) * (∏ i ∈ s, F i) := by
    rw [← Finset.prod_sdiff ht (f := P), ← Finset.prod_sdiff ht (f := F),
      mul_left_comm H, mul_left_comm (s.card * ∏ i ∈ s, i)]
    exact Nat.mul_le_mul hrest (hsmall.trans (Nat.mul_le_mul_right _ ht1))
  change F x * (∏ i ∈ s, P i)^2 ≤ s.card * (∏ i ∈ s, i) * (∏ i ∈ s, F i)^2
  rw [sq,sq,← mul_assoc,← mul_assoc (s.card * ∏ i ∈ s, i)]
  apply le_trans (Nat.mul_le_mul_right _ hprice)
  rw [mul_right_comm H]
  exact Nat.mul_le_mul_right _ hfull

#print axioms OrderOneCrest.threshold
#print axioms OrderOneCrest.largest
end OrderOneCrest
