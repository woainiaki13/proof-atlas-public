import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

#print axioms WeightedRow.overlap
#print axioms WeightedRow.low_mass_lt
#print axioms WeightedRow.unique_common

