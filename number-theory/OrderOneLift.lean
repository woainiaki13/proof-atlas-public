import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

namespace OrderOneLift

open Finset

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

private theorem cast_block {x m r : ℕ} (hd : r ∣ block x m) :
    (∑ i ∈ Finset.range m, (x : ZMod r)^i) = 0 := by
  simpa [block] using (ZMod.natCast_eq_zero_iff (block x m) r).mpr hd

private theorem head_dvd {x m r : ℕ} (hd : r ∣ block x m) :
    (x : ZMod r)^m = 1 := by
  rw [← sub_eq_zero, ← geom_sum_mul, cast_block hd, zero_mul]

private theorem lift_order {r q K j : ℕ} {y : ZMod r} (hq : q.Prime)
    (hd : q^j ∣ K) (h : q ∣ orderOf (y^K)) :
    q^(j+1) ∣ orderOf y := by
  induction j generalizing K y with
  | zero =>
    rw [pow_one]
    exact h.trans (orderOf_pow_dvd K)
  | succ j ih =>
    rw [pow_succ'] at hd
    obtain ⟨L,hL⟩ := hd
    rw [hL, mul_assoc, pow_mul] at h
    have hv := ih (dvd_mul_right _ _) h
    have hm : q ∣ orderOf y :=
      (dvd_pow_self q (Nat.succ_ne_zero j)).trans (hv.trans (orderOf_pow_dvd q))
    rw [orderOf_pow_of_dvd hq.ne_zero hm] at hv
    rw [pow_succ']
    exact (mul_dvd_mul_left q hv).trans (by rw [Nat.mul_div_cancel' hm])


def count (M : ℕ) (D : Finset ℕ) (x j p : ℕ) : ℕ :=
  if p ∈ D ∧ x ≤ p then if x = p then j else 0 else M.factorization p

def stage (M : ℕ) (D : Finset ℕ) (x j : ℕ) :=
  ∏ p ∈ M.primeFactors, p ^ count M D x j p

def piece (r M : ℕ) (D : Finset ℕ) (x j : ℕ) :=
  block (r ^ stage M D x j) x / x

variable {M x j p r y z i : ℕ} {D : Finset ℕ}

private theorem stage_pos (M : ℕ) (D : Finset ℕ) (x j : ℕ) :
    0 < stage M D x j :=
  Finset.prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _

private theorem stage_v (hx : x ∈ M.primeFactors) (p : ℕ) :
    (stage M D x j).factorization p = count M D x j p := by
  have h : ∀ q ∈ M.primeFactors, q ^ count M D x j q ≠ 0 :=
    fun _ hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  unfold stage
  rw [Nat.factorization_prod_apply h]
  by_cases hp : p ∈ M.primeFactors
  · rw [Finset.sum_eq_single_of_mem p hp]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow,Finsupp.single_eq_same]
    · intro q hq hne
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,
        Finsupp.single_eq_of_ne hne.symm]
  · rw [Finset.sum_eq_zero]
    · have hne : x ≠ p := fun e => hp (e ▸ hx)
      have hv : M.factorization p = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro hh
        exact hp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hh.ne')
      simp [count,hne,hv]
    · intro q hq
      have hne : p ≠ q := fun e => hp (e.symm ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,
        Finsupp.single_eq_of_ne hne]

private theorem step_v (hx : x ∈ M.primeFactors) (hs : x ∈ D) (p : ℕ) :
    (stage M D x j * x).factorization p = count M D x (j+1) p := by
  have px := Nat.prime_of_mem_primeFactors hx
  rw [Nat.factorization_mul (stage_pos _ _ _ _).ne' px.ne_zero, Finsupp.add_apply,
    stage_v hx,px.factorization]
  by_cases h : p = x
  · subst p
    simp [count,hs]
  · simp [count,Ne.symm h,Finsupp.single_eq_of_ne h]

theorem step_dvd (hx : x ∈ M.primeFactors) (hs : x ∈ D) (hj : j < M.factorization x) :
    stage M D x j * x ∣ M := by
  obtain ⟨px,_,hm⟩ := Nat.mem_primeFactors.mp hx
  apply (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (stage_pos _ _ _ _).ne' px.ne_zero) hm).mp
  intro p
  rw [step_v hx hs]
  unfold count
  split_ifs with h h'
  · subst p
    exact hj
  · exact Nat.zero_le _
  · exact le_rfl

private theorem earlier (hx : x ∈ M.primeFactors) (hs : x ∈ D)
    (hj : j < M.factorization x) (hz : z ∈ M.primeFactors)
    (hlt : x < z ∨ x = z ∧ j < i) :
    stage M D x j * x ∣ stage M D z i := by
  have hv := (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (stage_pos _ _ _ _).ne' (Nat.prime_of_mem_primeFactors hx).ne_zero)
    (Nat.mem_primeFactors.mp hx).2.2).mpr (step_dvd hx hs hj)
  apply (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (stage_pos _ _ _ _).ne' (Nat.prime_of_mem_primeFactors hx).ne_zero)
    (stage_pos _ _ _ _).ne').mp
  intro p
  rw [stage_v hz]
  by_cases h : p ∈ D ∧ z ≤ p
  · rw [step_v hx hs]
    have h' : p ∈ D ∧ x ≤ p := ⟨h.1,by omega⟩
    simp only [count,ite_eq_left h,ite_eq_left h']
    split_ifs <;> omega
  · rw [count,ite_eq_right h]
    exact hv p

private theorem before (hx : x ∈ M.primeFactors) (h : x ∣ block r M) :
    (r : ZMod x)^(stage M D x j) = 1 := by
  have px := Nat.prime_of_mem_primeFactors hx
  let : Fact x.Prime := ⟨px⟩
  have hm := (Nat.mem_primeFactors.mp hx).2.2
  have hp := head_dvd h
  have h0 : (r : ZMod x) ≠ 0 := by
    intro he
    rw [he,zero_pow hm] at hp
    exact zero_ne_one hp
  let d := orderOf (r : ZMod x)
  have hd : d ∣ M := orderOf_dvd_of_pow_eq_one hp
  have hl : d ∣ x-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm)).ne'
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply (Nat.factorization_le_iff_dvd hd0 (stage_pos _ _ _ _).ne').mp
  intro p
  rw [stage_v hx,count]
  by_cases hs : p ∈ D ∧ x ≤ p
  · have hnd : ¬ p ∣ d := fun ht =>
      (Nat.le_of_dvd (Nat.sub_pos_of_lt px.one_lt) (ht.trans hl)).not_gt
        (lt_of_lt_of_le (Nat.sub_lt px.pos Nat.one_pos) hs.2)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _
  · rw [ite_eq_right hs]
    exact (Nat.factorization_le_iff_dvd hd0 hm).mpr hd p


theorem step_eq (hx : x ∈ M.primeFactors) (h : x ∣ block r M) :
    x * piece r M D x j = block (r^stage M D x j) x := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff]
  simp [block,before (D:=D) (j:=j) hx h]

theorem piece_order (hr : 1 < r) (hx : x ∈ M.primeFactors) (ho : Odd x)
    (hs : x ∈ D) (h : x ∣ block r M)
    (py : y.Prime) (hy : y ∣ piece r M D x j) :
    y ≠ x ∧ (r : ZMod y)^(stage M D x j) ≠ 1 ∧
    (r : ZMod y)^(stage M D x j * x) = 1 ∧
    x^(j+1) ∣ orderOf (r : ZMod y) := by
  have px := Nat.prime_of_mem_primeFactors hx
  let u := stage M D x j
  have he := step_eq (D:=D) (j:=j) hx h
  have hn : y ≠ x := by
    intro hyx
    subst y
    apply geom_not_sq px ho (pow_pos (by omega : 0 < r) u)
        (by rw [Nat.cast_pow]; exact before hx h)
    change x^2 ∣ block (r^stage M D x j) x
    rw [← he,sq]
    exact Nat.mul_dvd_mul_left x hy
  have hg : y ∣ block (r^u) x := (dvd_mul_of_dvd_right hy x).trans (dvd_of_eq he)
  have hno : (r : ZMod y)^u ≠ 1 := by
    intro hh
    have hyx : y ∣ x := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [hh] using cast_block hg
    exact hn ((Nat.prime_dvd_prime_iff_eq py px).mp hyx)
  have hp : (r : ZMod y)^(u*x) = 1 := by
    rw [pow_mul,← Nat.cast_pow]
    exact head_dvd hg
  refine ⟨hn,hno,hp,?_⟩
  have hu : x^j ∣ u := by
    apply (px.pow_dvd_iff_le_factorization (stage_pos _ _ _ _).ne').mpr
    rw [stage_v hx]
    simp [count,hs]
  have hd : orderOf ((r : ZMod y)^u) ∣ x := by
    rw [pow_mul] at hp
    exact orderOf_dvd_of_pow_eq_one hp
  have hdx := ((Nat.dvd_prime px).mp hd).resolve_left
    (fun he' => hno (orderOf_eq_one_iff.mp he'))
  exact lift_order px hu (dvd_of_eq hdx.symm)

private theorem separate (hr : 1 < r)
    (hx : x ∈ M.primeFactors) (ho : Odd x) (hs : x ∈ D)
    (h : x ∣ block r M) (hj : j < M.factorization x)
    (hz : z ∈ M.primeFactors) (hoz : Odd z) (hsz : z ∈ D) (h' : z ∣ block r M)
    (py : y.Prime) (hy : y ∣ piece r M D x j) (hy' : y ∣ piece r M D z i)
    (hlt : x < z ∨ x = z ∧ j < i) : False := by
  have he := (piece_order hr hx ho hs h py hy).2.2.1
  exact (piece_order hr hz hoz hsz h' py hy').2.1 (orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one he).trans (earlier hx hs hj hz hlt)))

theorem unique_step (hr : 1 < r)
    (hx : x ∈ M.primeFactors) (ho : Odd x) (hs : x ∈ D)
    (h : x ∣ block r M) (hj : j < M.factorization x)
    (hz : z ∈ M.primeFactors) (hoz : Odd z) (hsz : z ∈ D)
    (h' : z ∣ block r M) (hi : i < M.factorization z)
    (py : y.Prime) (hy : y ∣ piece r M D x j) (hy' : y ∣ piece r M D z i) :
    x = z ∧ j = i := by
  have h1 := separate hr hx ho hs h hj hz hoz hsz h' py hy hy'
  have h2 := separate hr hz hoz hsz h' hi hx ho hs h py hy' hy
  obtain he|he|he := lt_trichotomy x z
  · exact (h1 (.inl he)).elim
  · refine ⟨he,le_antisymm (le_of_not_gt (fun hh => h2 (.inr ⟨he.symm,hh⟩)))
      (le_of_not_gt (fun hh => h1 (.inr ⟨he,hh⟩)))⟩
  · exact (h2 (.inl he)).elim


theorem exact_payment (hr : 1 < r)
    (hx : x ∈ M.primeFactors) (ho : Odd x) (hs : x ∈ D)
    (h : x ∣ block r M) (hj : j < M.factorization x)
    (py : y.Prime) (hy : y ∣ piece r M D x j) (hn : y ∉ D) :
    (block r M).factorization y = (piece r M D x j).factorization y := by
  let u := stage M D x j
  have px := Nat.prime_of_mem_primeFactors hx
  have hu : 0 < u := stage_pos _ _ _ _
  have hv := Nat.mul_pos hu px.pos
  have hg := step_eq (D:=D) (j:=j) hx h
  obtain ⟨hne,hno,hpow,_⟩ := piece_order hr hx ho hs h py hy
  obtain ⟨m,he⟩ := step_dvd hx hs hj
  have hm : 0 < m := by
    have hn' := (Nat.mem_primeFactors.mp hx).2.2
    exact Nat.pos_of_ne_zero (fun h0 => hn' (by rw [he,h0,mul_zero]))
  have hyn : ¬ y ∣ m := by
    intro hyd
    have ht : M.factorization y = (u*x).factorization y + m.factorization y := by
      calc
        M.factorization y = (u*x*m).factorization y :=
          congrArg (fun a : ℕ => a.factorization y) he
        _ = _ := by rw [Nat.factorization_mul hv.ne' hm.ne',Finsupp.add_apply]
    unfold u at ht
    rw [step_v hx hs] at ht
    simp only [count,hn,false_and,ite_false] at ht
    have := py.factorization_pos_of_dvd hm.ne' hyd
    omega
  have hlast : ¬ y ∣ block (r^(u*x)) m := by
    intro hd
    apply hyn
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [u,hpow] using cast_block hd
  have hfirst : ¬ y ∣ block r u := fun hd => hno (head_dvd hd)
  have hfac : block r M =
      block r u * (x * piece r M D x j) * block (r^(u*x)) m := by
    calc
      block r M = block r (u*x*m) := congrArg (block r) he
      _ = _ := by rw [split hr (u*x) m,split hr u x,hg]
  have hc : 0 < piece r M D x j := by
    have : 0 < x * piece r M D x j := by rw [hg]; exact block_pos px.pos
    exact Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at this; omega)
  rw [hfac,Nat.factorization_mul
    (Nat.mul_pos (block_pos hu) (Nat.mul_pos px.pos hc)).ne' (block_pos hm).ne',
    Nat.factorization_mul (block_pos hu).ne' (Nat.mul_pos px.pos hc).ne',
    Nat.factorization_mul px.ne_zero hc.ne', Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hlast,
    Nat.factorization_eq_zero_of_not_dvd hfirst,px.factorization,
    Finsupp.single_eq_of_ne hne,zero_add,zero_add,add_zero]

#print axioms unique_step
#print axioms piece_order
#print axioms exact_payment


theorem interference {s : Finset (ℕ × ℕ)} (hr : 1 < r)
    (hD : ∀ x ∈ D, x ∈ M.primeFactors ∧ Odd x ∧ x ∣ block r M)
    (hs : ∀ a ∈ s, a.1 ∈ D ∧ a.2 < M.factorization a.1 ∧
       ∃ y ∈ D, y ∣ piece r M D a.1 a.2) :
    ∃ f : (ℕ × ℕ) → ℕ, Set.InjOn f (s : Set (ℕ × ℕ)) ∧ s.image f ⊆ D ∧
        (∀ a ∈ s, a.1^(a.2+1) ∣ orderOf (r : ZMod (f a))) ∧
        (∏ a ∈ s, a.1^(a.2+1)) ∣ ∏ y ∈ D, orderOf (r : ZMod y) := by
  classical
  let f : (ℕ × ℕ) → ℕ := fun a =>
    if h : a ∈ s then Classical.choose (hs a h).2.2 else 1
  have hf : ∀ a ∈ s, f a ∈ D ∧ f a ∣ piece r M D a.1 a.2 := by
    intro a ha
    unfold f
    rw [dite_eq_left ha]
    exact Classical.choose_spec (hs a ha).2.2
  have hi : Set.InjOn f (s : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    obtain ⟨h1,h2,_⟩ := hs a ha
    obtain ⟨h3,h4,_⟩ := hs b hb
    obtain ⟨hx,hox,hx'⟩ := hD a.1 h1
    obtain ⟨hz,hoz,hz'⟩ := hD b.1 h3
    have py := Nat.prime_of_mem_primeFactors (hD _ (hf a ha).1).1
    have heq := unique_step hr hx hox h1 hx' h2 hz hoz h3 hz' h4
      py (hf a ha).2 (by rw [he]; exact (hf b hb).2)
    exact Prod.ext heq.1 heq.2
  have hsub : s.image f ⊆ D := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact (hf a ha).1
  have hd : ∀ a ∈ s, a.1^(a.2+1) ∣ orderOf (r : ZMod (f a)) := by
    intro a ha
    have h1 := (hs a ha).1
    obtain ⟨hx,hox,hx'⟩ := hD _ h1
    have py := Nat.prime_of_mem_primeFactors (hD _ (hf a ha).1).1
    exact (piece_order hr hx hox h1 hx' py (hf a ha).2).2.2.2
  refine ⟨f,hi,hsub,hd,?_⟩
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun y => orderOf (r : ZMod y)) hsub)
  rw [Finset.prod_image hi]
  exact Finset.prod_dvd_prod_of_dvd _ _ hd

#print axioms interference

end OrderOneLift
