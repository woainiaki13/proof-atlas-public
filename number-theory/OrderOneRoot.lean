import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic

namespace WeightedRow

open Finset

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def posRow (s : Finset ι) (b : ι → ι → K) (u : ι → K) (i : ι) : K :=
  ∑ j ∈ s, b i j * max (u j) 0

private theorem posRow_nonneg {s : Finset ι} {b : ι → ι → K} {u : ι → K} {i : ι}
    (hb : ∀ j ∈ s, 0 ≤ b i j) : 0 ≤ posRow s b u i :=
  sum_nonneg fun j hj => mul_nonneg (hb j hj) (le_max_right _ _)

private theorem posRow_sub (s : Finset ι) (b : ι → ι → K) (u : ι → K) (i : ι) :
    posRow s b u i - posRow s b (fun j => -u j) i = ∑ j ∈ s, b i j * u j := by
  unfold posRow
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_sub]
  congr 1
  rcases le_total 0 (u j) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

omit [IsStrictOrderedRing K] in
private theorem posRow_total {s : Finset ι} {b : ι → ι → K} {a : ι → K} (u : ι → K)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, b i j = a j) :
    ∑ i ∈ s, posRow s b u i = ∑ j ∈ s, a j * max (u j) 0 := by
  unfold posRow
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← sum_mul, hcol j hj]

theorem overlap {s : Finset ι} {b : ι → ι → K} {a g u : ι → K}
    (hcol : ∀ j ∈ s, ∑ i ∈ s, b i j = a j)
    (hg : ∀ i ∈ s, 0 ≤ g i)
    (hrow : ∀ i ∈ s, a i * u i ≤ (∑ j ∈ s, b i j * u j) + g i) :
    (∑ i ∈ s, min (posRow s b u i) (posRow s b (fun j => -u j) i)) ≤ ∑ i ∈ s, g i := by
  have hh : (∑ i ∈ s, (min (posRow s b u i) (posRow s b (fun j => -u j) i) +
      a i * max (u i) 0)) ≤ ∑ i ∈ s, (posRow s b u i + g i) := by
    apply sum_le_sum
    intro i hi
    rcases le_total (u i) 0 with h|h
    · rw [max_eq_right h, mul_zero, add_zero]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (hg i hi))
    · rw [max_eq_left h]
      have he := hrow i hi
      rw [← posRow_sub] at he
      have hm := min_le_right (posRow s b u i) (posRow s b (fun j => -u j) i)
      linarith only [he, hm]
  rw [sum_add_distrib, sum_add_distrib, posRow_total u hcol] at hh
  linarith only [hh]

private theorem posRow_le {s : Finset ι} {b : ι → ι → K} {a g u : ι → K}
    (hb : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ b i j)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, b i j = a j)
    (hg : ∀ i ∈ s, 0 ≤ g i)
    (hrow : ∀ i ∈ s, a i * u i ≤ (∑ j ∈ s, b i j * u j) + g i)
    {x : ι} (hx : x ∈ s) (hz : u x = 0) :
    posRow s b u x ≤ ∑ i ∈ s, g i := by
  let f := fun i => posRow s b u i + g i - a i * max (u i) 0
  have hf : ∀ i ∈ s, 0 ≤ f i := by
    intro i hi
    apply sub_nonneg.mpr
    rcases le_total (u i) 0 with h|h
    · rw [max_eq_right h, mul_zero]
      exact add_nonneg (posRow_nonneg (hb i hi)) (hg i hi)
    · rw [max_eq_left h]
      apply (hrow i hi).trans
      apply add_le_add_left
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hb i hi j hj)
  have h := single_le_sum hf hx
  unfold f at h
  rw [hz, max_self, mul_zero, sub_zero, sum_sub_distrib, sum_add_distrib,
    posRow_total u hcol] at h
  linarith only [h, hg x hx]

theorem subrow_le {s : Finset ι} {b : ι → ι → K} {a g u : ι → K}
    (hb : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ b i j)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, b i j = a j)
    (hg : ∀ i ∈ s, 0 ≤ g i)
    (hrow : ∀ i ∈ s, a i * u i ≤ (∑ j ∈ s, b i j * u j) + g i)
    {x : ι} (hx : x ∈ s) (hz : u x = 0)
    {c : ι → K} (hc : ∀ j ∈ s, 0 ≤ c j ∧ c j ≤ b x j) :
    (∑ j ∈ s, c j * u j) ≤ ∑ i ∈ s, g i := by
  apply le_trans _ (posRow_le hb hcol hg hrow hx hz)
  apply sum_le_sum
  intro j hj
  exact (mul_le_mul_of_nonneg_left (le_max_left (u j) 0) (hc j hj).1).trans
    (mul_le_mul_of_nonneg_right (hc j hj).2 (le_max_right _ _))

theorem low_mass_lt {s : Finset ι} {b : ι → ι → K} {a g h w : ι → K}
    (hb : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ b i j)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, b i j = a j)
    (hg : ∀ i ∈ s, 0 ≤ g i)
    (hbal : ∀ i ∈ s, ∑ j ∈ s, b i j * w j = a i * w i)
    (hlog : ∀ i ∈ s, ∑ j ∈ s, b i j * h j ≤ a i * h i + g i)
    {x : ι} (hx : x ∈ s) {t : K} (ht : 0 < t) (hz : t * w x = h x)
    {c : ι → K} (hc : ∀ j ∈ s, 0 ≤ c j ∧ c j ≤ b x j)
    (hsmall : (∑ j ∈ s, c j * h j) + (∑ i ∈ s, g i) < h x) :
    (∑ j ∈ s, c j * w j) < w x := by
  let u : ι → K := fun j => t * w j - h j
  have hun : u x = 0 := sub_eq_zero.mpr hz
  have huv : ∀ (d : ι → K), (∑ j ∈ s, d j * u j) =
      t * (∑ j ∈ s, d j * w j) - ∑ j ∈ s, d j * h j := by
    intro d
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold u
    ring
  have hu : ∀ i ∈ s, a i * u i ≤ (∑ j ∈ s, b i j * u j) + g i := by
    intro i hi
    rw [huv, hbal i hi]
    unfold u
    linarith only [hlog i hi]
  have hp := subrow_le hb hcol hg hu hx hun hc
  rw [huv] at hp
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [hz]
  linarith only [hp, hsmall]

theorem unique_common {s : Finset ι} {b : ι → ι → K} {a g u : ι → K}
    (hb : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ b i j)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, b i j = a j)
    (hg : ∀ i ∈ s, 0 ≤ g i)
    (hrow : ∀ i ∈ s, a i * u i ≤ (∑ j ∈ s, b i j * u j) + g i)
    {q r : ι} (hq : q ∈ s) (hr : r ∈ s)
    {d : K} (hd : 0 ≤ d) (huq : d ≤ -u q) (hur : d ≤ u r)
    (hbudget : (∑ i ∈ s, g i) < d + d)
    {x y : ι} (hx : x ∈ s) (hy : y ∈ s)
    (hxq : 1 ≤ b x q) (hxr : 1 ≤ b x r)
    (hyq : 1 ≤ b y q) (hyr : 1 ≤ b y r) : x = y := by
  classical
  let f := fun i => min (posRow s b u i) (posRow s b (fun j => -u j) i)
  have hf : ∀ i ∈ s, 0 ≤ f i := fun i hi =>
    le_min (posRow_nonneg (hb i hi)) (posRow_nonneg (hb i hi))
  have hp : ∀ i ∈ s, ∀ j ∈ s, ∀ v : ι → K, d ≤ v j → 1 ≤ b i j →
      d ≤ posRow s b v i := by
    intro i hi j hj v hu h
    have hm := hu.trans (le_max_left (v j) 0)
    calc
      d ≤ 1 * max (v j) 0 := by rw [one_mul]; exact hm
      _ ≤ b i j * max (v j) 0 := mul_le_mul_of_nonneg_right h (hd.trans hm)
      _ ≤ posRow s b v i := single_le_sum (f := fun l => b i l * max (v l) 0)
        (fun l hl => mul_nonneg (hb i hi l hl) (le_max_right _ _)) hj
  have hx' : d ≤ f x := le_min (hp x hx r hr u hur hxr)
    (hp x hx q hq (fun j => -u j) huq hxq)
  have hy' : d ≤ f y := le_min (hp y hy r hr u hur hyr)
    (hp y hy q hq (fun j => -u j) huq hyq)
  by_contra hxy
  have hyr' := mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  have her : f y ≤ ∑ i ∈ s.erase x, f i :=
    single_le_sum (fun i hi => hf i (mem_of_mem_erase hi)) hyr'
  have htot : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := overlap hcol hg hrow
  rw [← add_sum_erase s f hx] at htot
  exact hbudget.not_ge ((add_le_add hx' (hy'.trans her)).trans htot)

end WeightedRow

namespace OrderOneWeights

open Finset Matrix

theorem positive_weights {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℕ) (b : ι → ι → ℕ)
    (hcol : ∀ j, ∑ i, b i j = a j)
    (hexit : ∀ s : Finset ι, s.Nonempty → s ≠ univ →
      ∃ i ∈ s, ∃ j ∉ s, 0 < b i j) :
    ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧
      ∀ i, (∑ j, b i j * w j) = a i * w i := by
  classical
  let M : Matrix ι ι ℤ := Matrix.of fun i j =>
    (if i = j then (a i : ℤ) else 0) - b i j
  have hdet : M.det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact one_ne_zero (congrFun h i : (1 : ℤ) = 0)
    · funext j
      have hh : ∑ i, (b i j : ℤ) = (a j : ℤ) := by
        rw [← Nat.cast_sum, hcol]
      simp [Matrix.vecMul, dotProduct, M, sum_sub_distrib, hh]
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hvrow : ∀ i, (a i : ℤ) * v i = ∑ j, (b i j : ℤ) * v j := by
    intro i
    have h := congrFun hMv i
    simpa [Matrix.mulVec, dotProduct, M, sub_mul, sum_sub_distrib, ite_mul,
      sub_eq_zero] using h
  let w := fun i => (v i).natAbs
  have hle : ∀ i ∈ (univ : Finset ι), a i * w i ≤ ∑ j, b i j * w j := by
    intro i _
    have hh := Finset.abs_sum_le_sum_abs (fun j => (b i j : ℤ) * v j) univ
    rw [← hvrow i] at hh
    apply (Nat.cast_le (α := ℤ)).mp
    simpa [w, abs_mul] using hh
  have heq : ∑ i, a i * w i = ∑ i, ∑ j, b i j * w j := by
    rw [sum_comm (f := fun i j => b i j * w j)]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul, hcol]
  have hw : ∀ i, ∑ j, b i j * w j = a i * w i :=
    fun i => (((sum_eq_sum_iff_of_le hle).mp heq) i (mem_univ _)).symm
  refine ⟨w, ?_, hw⟩
  intro x
  by_contra hx
  let s := univ.filter fun i => w i = 0
  have hmem : ∀ i, i ∈ s ↔ w i = 0 := fun i => by simp [s]
  have hs : s.Nonempty := ⟨x, (hmem x).mpr (Nat.eq_zero_of_not_pos hx)⟩
  have hne : s ≠ univ := by
    intro he
    apply hv
    funext i
    exact Int.natAbs_eq_zero.mp ((hmem i).mp (he.symm ▸ mem_univ i))
  obtain ⟨i, hi, j, hj, hd⟩ := hexit s hs hne
  have hpos : 0 < b i j * w j :=
    Nat.mul_pos hd (Nat.pos_of_ne_zero ((hmem j).not.mp hj))
  have hpay := single_le_sum (f := fun k => b i k * w k)
    (fun k _ => Nat.zero_le _) (mem_univ j)
  rw [hw, (hmem i).mp hi, mul_zero] at hpay
  exact hpos.not_ge hpay

private theorem prime_subset_dvd {ι : Type*} (s : Finset ι) (p a : ι → ℕ) {z : ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hz : 0 < z)
    (hfull : ∀ j ∈ s, a j ≤ z.factorization (p j)) :
    (∏ i ∈ s, p i ^ a i) ∣ z := by
  classical
  have hp0 : ∀ i ∈ s, p i ^ a i ≠ 0 := fun i _ => pow_ne_zero _ (hp i).ne_zero
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hp0)
    hz.ne').mp
  intro r
  rw [Nat.factorization_prod_apply hp0]
  by_cases hr : ∃ j ∈ s, p j = r
  · obtain ⟨j, hj, rfl⟩ := hr
    rw [sum_eq_single_of_mem j hj]
    · rw [(hp j).factorization_pow, Finsupp.single_eq_same]
      exact hfull j hj
    · intro i _ hne
      rw [(hp i).factorization_pow, Finsupp.single_eq_of_ne (hinj.ne hne.symm)]
  · rw [sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hi
      have hne : r ≠ p i := fun h => hr ⟨i, hi, h.symm⟩
      rw [(hp i).factorization_pow, Finsupp.single_eq_of_ne hne]

private theorem subset_dvd {ι : Type*} (s : Finset ι) (p a F : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hF : ∀ i, 0 < F i)
    (hfull : ∀ j ∈ s, (∑ i ∈ s, (F i).factorization (p j)) = a j) :
    (∏ i ∈ s, p i ^ a i) ∣ ∏ i ∈ s, F i := by
  have hf0 : ∀ i ∈ s, F i ≠ 0 := fun i _ => (hF i).ne'
  apply prime_subset_dvd s p a hp hinj (prod_pos fun i _ => hF i)
  intro j hj
  rw [Nat.factorization_prod_apply hf0, hfull j hj]

theorem exits {ι : Type*} [Fintype ι] (p a F : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hF : ∀ i, p i ^ a i < F i)
    (htot : (∏ i, F i) = 2 * ∏ i, p i ^ a i)
    (hcol : ∀ j, ∑ i, (F i).factorization (p j) = a j)
    (s : Finset ι) (hs : s.Nonempty) (hne : s ≠ univ) :
    ∃ i ∈ s, ∃ j ∉ s, 0 < (F i).factorization (p j) := by
  classical
  by_contra hn
  have hsc : sᶜ.Nonempty := by
    by_contra hempty
    apply hne
    ext i
    simp only [mem_univ, iff_true]
    by_contra h
    exact hempty ⟨i, mem_compl.mpr h⟩
  let P := fun i => p i ^ a i
  have hp0 : ∀ i, 0 < P i := fun i => pow_pos (hp i).pos _
  have hf0 : ∀ i, 0 < F i := fun i => (hp0 i).trans (hF i)
  have hfull : ∀ j ∈ sᶜ, (∑ i ∈ sᶜ, (F i).factorization (p j)) = a j := by
    intro j hj
    rw [← hcol j, ← sum_add_sum_compl s]
    conv_rhs => lhs; rw [sum_eq_zero (fun i hi => Nat.eq_zero_of_not_pos
      (fun hd => hn ⟨i, hi, j, mem_compl.mp hj, hd⟩))]
    rw [zero_add]
  have hd := subset_dvd sᶜ p a F hp hinj hf0 hfull
  have hlo : (∏ i ∈ sᶜ, P i) < ∏ i ∈ sᶜ, F i :=
    prod_lt_prod_of_nonempty₀ (fun i _ => hp0 i) (fun i _ => hF i) hsc
  have hlt : (∏ i ∈ s, P i) < ∏ i ∈ s, F i :=
    prod_lt_prod_of_nonempty₀ (fun i _ => hp0 i) (fun i _ => hF i) hs
  change (∏ i, F i) = 2 * ∏ i, P i at htot
  rw [← prod_mul_prod_compl s F, ← prod_mul_prod_compl s P] at htot
  have hhi : (∏ i ∈ sᶜ, F i) < 2 * ∏ i ∈ sᶜ, P i := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (∏ i ∈ s, P i))
    rw [mul_left_comm _ 2, ← htot]
    exact Nat.mul_lt_mul_of_pos_right hlt (prod_pos (fun i _ => hf0 i))
  obtain ⟨k, hk⟩ := hd
  change (∏ i ∈ sᶜ, F i) = (∏ i ∈ sᶜ, P i) * k at hk
  rw [hk] at hlo hhi
  have hk1 : 1 < k := Nat.lt_of_mul_lt_mul_left (by simpa using hlo)
  rw [mul_comm 2] at hhi
  have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left hhi
  omega


def row (n x : ℕ) : ℕ := (x ^ n.factorization x).divisors.sum id

private theorem row_sum {n x : ℕ} (hx : x.Prime) :
    row n x = ∑ k ∈ Finset.range (n.factorization x + 1), x ^ k := by
  simpa [row, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := n.factorization x) hx)

private theorem row_gt {n x : ℕ} (hx : x ∈ n.primeFactors) :
    x ^ n.factorization x < row n x := by
  obtain ⟨px, hd, hn⟩ := Nat.mem_primeFactors.mp hx
  have he : 0 < n.factorization x := (px.dvd_iff_one_le_factorization hn).mp hd
  rw [row_sum px, geom_sum_succ']
  apply Nat.lt_add_of_pos_right
  obtain ⟨d, heq⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [heq, geom_sum_succ]
  exact Nat.succ_pos _

end OrderOneWeights

namespace OrderOneWeights

open Finset

private theorem log_prod_nat {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, 0 < p i) :
    Real.log ((∏ i, p i : ℕ) : ℝ) = ∑ i, Real.log (p i : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  intro i _
  exact (Nat.cast_pos.mpr (hp i) : (0 : ℝ) < p i).ne'

private theorem log_powers {ι : Type*} [Fintype ι] (p a : ι → ℕ) (hp : ∀ i, 0 < p i) :
    Real.log ((∏ i, p i ^ a i : ℕ) : ℝ) =
      ∑ i, (a i : ℝ) * Real.log (p i : ℝ) := by
  rw [log_prod_nat _ (fun i => pow_pos (hp i) _)]
  simp only [Nat.cast_pow, Real.log_pow]

private theorem log_valuation_le {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {z : ℕ} (hz : 0 < z) :
    (∑ i, (z.factorization (p i) : ℝ) * Real.log (p i : ℝ)) ≤ Real.log (z : ℝ) := by
  have hp0 : ∀ i, 0 < p i := fun i => (hp i).pos
  rw [← log_powers p (fun i => z.factorization (p i)) hp0]
  apply Real.log_le_log (Nat.cast_pos.mpr (prod_pos (fun i _ => pow_pos (hp0 i) _)))
  exact Nat.cast_le.mpr (Nat.le_of_dvd hz (prime_subset_dvd univ p _ hp hinj hz
    (fun _ _ => le_rfl)))

theorem weight_small_prod {ι : Type*} [Fintype ι]
    (p a F w : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hF : ∀ i, p i ^ a i < F i)
    (htot : (∏ i, F i) = 2 * ∏ i, p i ^ a i)
    (hcol : ∀ j, ∑ i, (F i).factorization (p j) = a j)
    (hw : ∀ i, 0 < w i)
    (hbal : ∀ i, ∑ j, (F i).factorization (p j) * w j = a i * w i)
    (x : ι) (c : ι → ℕ) (hc : ∀ j, c j ≤ (F x).factorization (p j))
    (hlt : 2 * ∏ j, p j ^ c j < p x) :
    ∑ j, c j * w j < w x := by
  let h := fun i => Real.log (p i : ℝ)
  let g := fun i => Real.log (F i : ℝ) - (a i : ℝ) * h i
  let b := fun i j => ((F i).factorization (p j) : ℝ)
  have hp0 : ∀ i, 0 < p i := fun i => (hp i).pos
  have hf0 : ∀ i, 0 < F i := fun i => (pow_pos (hp0 i) _).trans (hF i)
  have hsum : (∑ i, g i) = Real.log 2 := by
    unfold g h
    have hr : (0 : ℝ) < ((∏ i, p i ^ a i : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (prod_pos (fun i _ => pow_pos (hp0 i) _))
    rw [sum_sub_distrib, ← log_prod_nat F hf0, ← log_powers p a hp0, htot, Nat.cast_mul,
      Nat.cast_ofNat, Real.log_mul (by norm_num) hr.ne', add_sub_cancel_right]
  have hg : ∀ i ∈ univ, 0 ≤ g i := by
    intro i _
    apply sub_nonneg.mpr
    have he := Real.log_le_log
      (Nat.cast_pos.mpr (pow_pos (hp0 i) (a i))) (Nat.cast_le (α := ℝ) |>.mpr (hF i).le)
    rwa [Nat.cast_pow, Real.log_pow] at he
  have hlog : ∀ i ∈ univ, (∑ j, b i j * h j) ≤ (a i : ℝ) * h i + g i := by
    intro i _
    unfold g
    rw [add_sub_cancel]
    exact log_valuation_le p hp hinj (hf0 i)
  have hh : (∑ j, (c j : ℝ) * h j) + ∑ i, g i < h x := by
    have hpc := prod_pos (s := univ) (fun i _ => pow_pos (hp0 i) (c i))
    have hs := Real.log_lt_log
      (Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0 < 2) hpc)) (Nat.cast_lt (α := ℝ) |>.mpr hlt)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (Nat.cast_pos.mpr hpc).ne',
      log_powers p c hp0, add_comm] at hs
    rwa [hsum]
  have hw0 : (0 : ℝ) < w x := Nat.cast_pos.mpr (hw x)
  have ht : 0 < h x / w x :=
    div_pos (Real.log_pos (by exact_mod_cast (hp x).one_lt)) hw0
  have hco : ∀ j ∈ univ, (∑ i, b i j) = (a j : ℝ) := by
    intro j _
    unfold b
    rw [← Nat.cast_sum, hcol]
  have hba : ∀ i ∈ univ, (∑ j, b i j * (w j : ℝ)) = (a i : ℝ) * w i := by
    intro i _
    simp only [b, ← Nat.cast_mul, ← Nat.cast_sum, hbal]
  have hu : ∀ j ∈ univ, 0 ≤ (c j : ℝ) ∧ (c j : ℝ) ≤ b x j :=
    fun j _ => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hc j)⟩
  have hh' := WeightedRow.low_mass_lt (fun i _ j _ => Nat.cast_nonneg _)
    hco hg hba hlog (mem_univ x) ht (div_mul_cancel₀ _ hw0.ne') hu hh
  apply (Nat.cast_lt (α := ℝ)).mp
  simpa only [Nat.cast_sum, Nat.cast_mul] using hh'

end OrderOneWeights

namespace OrderOneWeights

open Finset

def lowUnit (n x q : ℕ) : ℕ := if q ∣ x - 1 ∧ q ∣ row n x then 1 else 0

private theorem low_unit_dvd {n x q : ℕ} (hx : x ∈ n.primeFactors)
    (hq : q.Prime) : lowUnit n x q ≤ (row n x).factorization q := by
  unfold lowUnit
  split
  · rename_i hh
    exact (hq.dvd_iff_one_le_factorization ((Nat.zero_le _).trans_lt (row_gt hx)).ne').mp hh.2
  · exact Nat.zero_le _

private theorem product_low {n : ℕ} (ho : Odd n) (x : n.primeFactors) :
    2 * (∏ j : n.primeFactors, (j : ℕ) ^ lowUnit n x j) < (x : ℕ) := by
  have px := Nat.prime_of_mem_primeFactors x.property
  obtain ⟨u, hu⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors x.property)
  have hpos := px.one_lt
  have hu0 : 0 < u := by omega
  have hd : (∏ j : n.primeFactors, (j : ℕ) ^ lowUnit n x j) ∣ u := by
    apply prime_subset_dvd univ (fun j : n.primeFactors => (j : ℕ))
      (fun j => lowUnit n x j) (fun j => Nat.prime_of_mem_primeFactors j.property)
      (fun _ _ h => Subtype.ext h) hu0
    intro j _
    have pj := Nat.prime_of_mem_primeFactors j.property
    unfold lowUnit
    split
    · rename_i hh
      apply (pj.dvd_iff_one_le_factorization hu0.ne').mp
      have hd2 := hh.1
      rw [hu, Nat.add_sub_cancel] at hd2
      apply (pj.dvd_mul.mp hd2).resolve_left
      intro he
      have hj2 := (Nat.prime_dvd_prime_iff_eq pj Nat.prime_two).mp he
      have hjodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors j.property)
      rw [hj2] at hjodd
      exact (by decide : ¬ Odd 2) hjodd
    · exact Nat.zero_le _
  have hle := Nat.le_of_dvd hu0 hd
  omega

theorem odd_perfect_weights {n : ℕ} (ho : Odd n) (hn : n.Perfect) :
    ∃ w : n.primeFactors → ℕ, (∀ i, 0 < w i) ∧
      (∀ i : n.primeFactors, (∑ j : n.primeFactors,
        (row n i).factorization j * w j) = n.factorization i * w i) ∧
      ∀ x : n.primeFactors, (∑ j : n.primeFactors, lowUnit n x j * w j) < w x := by
  classical
  have hn0 := hn.2.ne'
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    simp at hs
  obtain ⟨r, pr, hr⟩ := Nat.exists_prime_and_dvd hn1
  let : Nonempty n.primeFactors := ⟨⟨r, pr.mem_primeFactors hr hn0⟩⟩
  let p := fun i : n.primeFactors => i.val
  let F := fun i : n.primeFactors => row n i
  let a := fun i : n.primeFactors => n.factorization i
  have hp : ∀ i, (p i).Prime := fun i => Nat.prime_of_mem_primeFactors i.property
  have hF : ∀ i, p i ^ a i < F i := fun i => row_gt i.property
  have ht : ∏ i, F i = 2 * n := by
    unfold F
    rw [prod_coe_sort n.primeFactors (row n), ← hs, Nat.sum_divisors hn0]
    exact prod_congr rfl fun _ h => row_sum (Nat.prime_of_mem_primeFactors h)
  have htot : ∏ i, F i = 2 * ∏ i, p i ^ a i :=
    ht.trans (congrArg (2 * ·) (Nat.prod_primeFactors_coe_pow_factorization hn0))
  have hcol : ∀ j, ∑ i, (F i).factorization (p j) = a j := by
    intro j
    have hf : ∀ i ∈ univ, F i ≠ 0 := fun i _ =>
      ((Nat.zero_le _).trans_lt (hF i)).ne'
    have h2 : p j ≠ 2 := by
      have hodd : Odd (p j) := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors j.property)
      intro h
      rw [h] at hodd
      exact (by decide : ¬ Odd 2) hodd
    rw [← Nat.factorization_prod_apply hf, ht, Nat.factorization_mul (by decide) hn0,
      Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_of_ne h2, zero_add]
  obtain ⟨w, hw, hbal⟩ := positive_weights a (fun i j => (F i).factorization (p j)) hcol
    (exits p a F hp (fun _ _ h => Subtype.ext h) hF htot hcol)
  refine ⟨w, hw, hbal, ?_⟩
  intro x
  exact weight_small_prod p a F w hp (fun _ _ h => Subtype.ext h) hF htot hcol hw hbal x
    (fun j => lowUnit n x j) (fun j => low_unit_dvd x.property (hp j)) (product_low ho x)

end OrderOneWeights

namespace OrderOneWeights

open Finset

def paid {ι : Type*} [Fintype ι] (l : ι → ι → ℕ) (w : ι → ℕ) (x : ι) : ℕ :=
  ∑ j, l x j * w j

def rootCost {ι : Type*} [Fintype ι] (l : ι → ι → ℕ) (w : ι → ℕ) (x : ι) : ℕ :=
  if (∑ i, l i x) = 0 then paid l w x else 0

theorem count_edges {ι : Type*} [Fintype ι] (l : ι → ι → ℕ) (w : ι → ℕ)
    (d : ℕ) (h : ∀ i, paid l w i + d ≤ w i) :
    (∑ i, ∑ j, l i j) * d ≤ ∑ i, rootCost l w i := by
  have hline : ∀ i, paid l w i + (∑ j, l j i) * d ≤
      rootCost l w i + (∑ j, l j i) * w i := by
    intro i
    unfold rootCost
    by_cases hdeg : (∑ j, l j i) = 0
    · simp [hdeg]
    rw [ite_eq_right hdeg, zero_add]
    obtain ⟨k, he⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    rw [he, Nat.succ_mul, Nat.succ_mul]
    have hi := h i
    have hk := Nat.mul_le_mul_left k (show d ≤ w i by omega)
    omega
  have ht := sum_le_sum (s := univ) (fun i _ => hline i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul] at ht
  have he : (∑ i, (∑ j, l j i) * w i) = ∑ i, paid l w i := by
    simp only [sum_mul, paid]
    exact sum_comm
  rw [he, sum_comm (f := fun i j => l j i), add_comm (∑ i, paid l w i)] at ht
  exact Nat.le_of_add_le_add_right ht

def lowGraph (n : ℕ) (i j : n.primeFactors) : ℕ := lowUnit n i j

theorem targets_le_edges (n : ℕ) :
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
        targets 1 n (fun _ _ => True) : Finset ℕ).card ≤
      ∑ i : n.primeFactors, ∑ j : n.primeFactors, lowGraph n i j := by
  classical
  rw [sum_comm, card_filter]
  rw [← sum_coe_sort]
  apply sum_le_sum
  intro j _
  split
  · rename_i he
    obtain ⟨p, hp, hpos, hle, _⟩ := he
    obtain ⟨hp, _, hd⟩ := mem_filter.mp hp
    have heq : orderOf (p : ZMod (j : ℕ)) = 1 := Nat.le_antisymm hle hpos
    have hone := orderOf_eq_one_iff.mp heq
    have hge := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have hdiv : (j : ℕ) ∣ p - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hge, Nat.cast_one, hone, sub_self]
    let i : n.primeFactors := ⟨p, hp⟩
    have hz : lowGraph n i j = 1 := ite_eq_left ⟨hdiv, hd⟩
    rw [← hz]
    exact single_le_sum (f := fun x => lowGraph n x j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  · exact Nat.zero_le _

theorem target_root_bound {n : ℕ} (ho : Odd n) (hn : n.Perfect) :
    ∃ w : n.primeFactors → ℕ, (∀ i, 0 < w i) ∧
      (∀ i : n.primeFactors, (∑ j : n.primeFactors,
        (row n i).factorization j * w j) = n.factorization i * w i) ∧
      (∀ i, paid (lowGraph n) w i < w i) ∧
      ∀ d : ℕ, (∀ i, paid (lowGraph n) w i + d ≤ w i) →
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
        targets 1 n (fun _ _ => True) : Finset ℕ).card * d ≤ ∑ i, rootCost (lowGraph n) w i := by
  classical
  obtain ⟨w, hw0, hb, hw⟩ := odd_perfect_weights ho hn
  refine ⟨w, hw0, hb, hw, ?_⟩
  intro d hall
  exact (Nat.mul_le_mul_right _ (targets_le_edges n)).trans (count_edges _ _ _ hall)

end OrderOneWeights

#print axioms OrderOneWeights.target_root_bound
