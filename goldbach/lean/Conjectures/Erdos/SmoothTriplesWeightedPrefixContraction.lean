import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

private theorem contractFirst : (by
  classical
  exact
    let J : Finset ℕ := {1, 2, 3, 4, 6}
    let D : Finset ℕ := {2, 3}
    ∀ (W : ℤ) (U : ℕ → ℕ → ℤ), 0 < W → (∀ a ∈ J, ∀ d ∈ D, 0 ≤ U a d) →
    let H : ℤ := ∑ a ∈ J, ∑ d ∈ D, U a d
    ∀ (q : ℝ → ℝ) (z L X₀ : ℝ), 0 < X₀ → 0 ≤ L →
      (∀ X : ℝ, X₀ ≤ X → q X ≤ z + L) →
      (∀ X : ℝ, 18 * X₀ ≤ X →
        ((W : ℝ) + (H : ℝ)) * q X ≤ (W : ℝ) * z +
          (∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) * q (X / ((a * d : ℕ) : ℝ)))) →
      ∀ n : ℕ, ∀ X : ℝ, 18^n * X₀ ≤ X →
        q X ≤ z + ((H : ℝ) / ((W : ℝ) + (H : ℝ)))^n * L) := by
  intro J D W U hW hU H q z L X₀ hX₀ _ hbase hstep
  have hW' : 0 < (W : ℝ) := by exact_mod_cast hW
  have hH : 0 ≤ H := Finset.sum_nonneg fun a ha =>
    Finset.sum_nonneg fun d hd => hU a ha d hd
  have hH' : 0 ≤ (H : ℝ) := by exact_mod_cast hH
  have hpos : 0 < (W : ℝ) + (H : ℝ) := add_pos_of_pos_of_nonneg hW' hH'
  let r : ℝ := (H : ℝ) / ((W : ℝ) + (H : ℝ))
  have hr : ((W : ℝ) + (H : ℝ)) * r = (H : ℝ) := mul_div_cancel₀ _ hpos.ne'
  have had (a : ℕ) (ha : a ∈ J) (d : ℕ) (hd : d ∈ D) :
      0 < ((a*d : ℕ) : ℝ) ∧ ((a*d : ℕ) : ℝ) ≤ 18 := by
    simp only [J, D, Finset.mem_insert, Finset.mem_singleton] at ha hd
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num
  intro n
  induction n with
  | zero =>
    intro X hX
    simpa using hbase X (by simpa using hX)
  | succ n ih =>
    intro X hX
    have h18 : (1 : ℝ) ≤ 18^n := one_le_pow₀ (by norm_num)
    have hp : 0 ≤ 18^n * X₀ := mul_nonneg (le_trans zero_le_one h18) hX₀.le
    have hX' : 18 * (18^n * X₀) ≤ X := by
      rw [← mul_assoc, ← pow_succ']
      exact hX
    have hX'' : 18 * X₀ ≤ X := le_trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX₀.le h18) (by norm_num)) hX'
    have hsum :
        (∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) * q (X / ((a*d : ℕ) : ℝ))) ≤
          (H : ℝ) * (z + r^n * L) := by
      have hcast : (H : ℝ) = ∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) := by
        simp only [H, Int.cast_sum]
      rw [hcast, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hU a ha d hd)
      apply ih
      obtain ⟨h1, h2⟩ := had a ha d hd
      apply (le_div_iff₀ h1).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right h2 hp).trans hX'
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ ≤ (W : ℝ)*z + (H : ℝ)*(z+r^n*L) :=
        (hstep X hX'').trans (add_le_add_right hsum _)
      _ = ((W : ℝ)+(H : ℝ))*z + (((W : ℝ)+(H : ℝ))*r)*(r^n*L) := by rw [hr]; ring
      _ = ((W : ℝ)+(H : ℝ))*(z+r^(n+1)*L) := by rw [pow_succ']; ring

private theorem contractBound (S : ℝ → ℕ → Prop) [∀ X n, Decidable (S X n)] :
    let Q := fun X : ℝ =>
      (((Finset.Icc 2 (⌊X⌋₊ - 1)).filter fun m : ℕ =>
        S X (m-1) ∧ S X m ∧ S X (m+1)).card : ℝ) / X
    ∀ᶠ X : ℝ in Filter.atTop, Q X ≤ 1 := by
  intro Q
  apply Filter.eventually_atTop.mpr
  refine ⟨1, ?_⟩
  intro X hX
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hs : Finset.Icc 2 (⌊X⌋₊ - 1) ⊆ Finset.range ⌊X⌋₊ := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_range.mpr (by omega)
  dsimp only [Q]
  apply (div_le_iff₀ hx).mpr
  rw [one_mul]
  refine le_trans ?_ (Nat.floor_le hx.le)
  apply Nat.cast_le.mpr
  refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
  simpa only [Finset.card_range] using Finset.card_le_card hs

private theorem contractLast : (by
  classical
  exact
    let J : Finset ℕ := {1, 2, 3, 4, 6}
    let D : Finset ℕ := {2, 3}
    ∀ (W : ℤ) (U : ℕ → ℕ → ℤ), 0 < W → (∀ a ∈ J, ∀ d ∈ D, 0 ≤ U a d) →
    let H : ℤ := ∑ a ∈ J, ∑ d ∈ D, U a d
    ∀ (Q : ℝ → ℝ) (z : ℝ), (∀ᶠ X : ℝ in Filter.atTop, Q X ≤ 1) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in Filter.atTop,
        ((W : ℝ) + (H : ℝ)) * Q X ≤ (W : ℝ) * (z + δ) +
          (∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) * Q (X / ((a * d : ℕ) : ℝ)))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop, Q X ≤ z + ε) := by
  intro J D W U hW hU H Q z hbound hrec ε hε
  have hW' : 0 < (W : ℝ) := by exact_mod_cast hW
  have hH : 0 ≤ H := Finset.sum_nonneg fun a ha =>
    Finset.sum_nonneg fun d hd => hU a ha d hd
  have hH' : 0 ≤ (H : ℝ) := by exact_mod_cast hH
  let r : ℝ := (H : ℝ) / ((W : ℝ) + (H : ℝ))
  have hr : r < 1 := by
    apply (div_lt_iff₀ (add_pos_of_pos_of_nonneg hW' hH')).mpr
    rw [one_mul]
    exact lt_add_of_pos_left _ hW'
  let L : ℝ := 1 + |z|
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have he : 0 < ε / 2 := half_pos hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hL) hr
  have hn' : r^n * L < ε / 2 := (lt_div_iff₀ hL).mp hn
  obtain ⟨X₁, h₁⟩ := Filter.eventually_atTop.mp hbound
  obtain ⟨X₂, h₂⟩ := Filter.eventually_atTop.mp (hrec (ε/2) he)
  let X₀ := max 1 (max X₁ X₂)
  have hX₀ : 0 < X₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb (X : ℝ) (hX : X₀ ≤ X) : Q X ≤ z + ε/2 + L := by
    have h := h₁ X (le_trans (le_max_left X₁ X₂) (le_trans (le_max_right _ _) hX))
    dsimp only [L]
    linarith only [h, he, neg_le_abs z]
  apply Filter.eventually_atTop.mpr
  refine ⟨18^n*X₀, ?_⟩
  intro X hX
  have h : Q X ≤ z + ε/2 + r^n * L := by
    refine contractFirst W U hW hU Q (z + ε/2) L X₀ hX₀ hL.le hb ?_ n X hX
    intro Y hY
    have hl : X₀ ≤ 18 * X₀ := le_mul_of_one_le_left hX₀.le (by norm_num)
    exact h₂ Y ((le_max_right X₁ X₂).trans ((le_max_right _ _).trans (hl.trans hY)))
  linarith only [h, hn']




open Finset Filter

private theorem residueConst (a r : ℕ) (ha : 0 < a) (hr : r < 12) :
    Filter.Tendsto (fun X : ℝ => (((Finset.Icc 1 ⌊X / (a : ℝ)⌋₊).filter
      fun n : ℕ => n % 12 = r).card : ℝ) / X)
      Filter.atTop (nhds (1 / (12 * (a : ℝ)))) := by
  let count (N : ℕ) := ((Finset.Icc 1 N).filter fun n : ℕ => n % 12 = r).card
  have hcount (N : ℕ) : count N = (N + (12-r) % 12) / 12 := by
    induction N with
    | zero =>
      have hem : Finset.Icc (1 : ℕ) 0 = ∅ := Finset.Icc_eq_empty_of_lt (by decide)
      simp only [count, hem, Finset.filter_empty, Finset.card_empty]
      omega
    | succ N ih =>
      have heq : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) := by
        ext n
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hn : N+1 ∉ ((Finset.Icc 1 N).filter fun n : ℕ => n % 12 = r) := by simp
      dsimp only [count] at ih ⊢
      rw [heq, Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem hn, ih]
        omega
      · rw [ih]
        omega
  have hap : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  let c := 1 / (12 * (a : ℝ))
  have low : Filter.Tendsto (fun X : ℝ => c - X⁻¹) Filter.atTop (nhds c) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have high : Filter.Tendsto (fun X : ℝ => c + X⁻¹) Filter.atTop (nhds c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hmul (X : ℝ) : c * X = X / (a : ℝ) / 12 := by
    dsimp only [c]
    ring
  change Filter.Tendsto (fun X : ℝ => (count ⌊X / (a : ℝ)⌋₊ : ℝ) / X)
    Filter.atTop (nhds c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun X hX => ?_
    apply (le_div_iff₀ hX).mpr
    rw [sub_mul, hmul, inv_mul_cancel₀ hX.ne']
    have h₁ (N : ℕ) : N ≤ 12 * count N + 11 := by
      rw [hcount]
      omega
    have h₂ (N : ℕ) : (N : ℝ) ≤ 12 * (count N : ℝ) + 11 := by exact_mod_cast h₁ N
    linarith only [h₂ ⌊X / (a : ℝ)⌋₊, Nat.lt_floor_add_one (X / (a : ℝ))]
  · refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun X hX => ?_
    apply (div_le_iff₀ hX).mpr
    rw [add_mul, hmul, inv_mul_cancel₀ hX.ne']
    have h₁ (N : ℕ) : 12 * count N ≤ N + 11 := by
      rw [hcount]
      omega
    have h₂ (N : ℕ) : 12 * (count N : ℝ) ≤ (N : ℝ) + 11 := by exact_mod_cast h₁ N
    linarith only [h₂ ⌊X / (a : ℝ)⌋₊, Nat.floor_le (div_pos hX hap).le]

private theorem contractMain (s : ℝ) (x : ℝ → ℕ → ℤ) (C : ℕ → ℕ → ℤ)
    (A : ℕ → ℕ → ℕ → ℤ) : (by
  classical
  exact
    let J : Finset ℕ := {1, 2, 3, 4, 6}
    (∀ a : ℕ, 0 < a →
      let Y := fun X : ℝ => X / (a : ℝ)
      ∀ r h : ℕ, r < 12 → h ≤ 10 →
        Filter.Tendsto (fun X : ℝ =>
          ((∑ n ∈ Finset.Icc 1 ⌊Y X⌋₊,
            if n % 12 = r then x X n * x X (n - h) else 0 : ℤ) : ℝ) / X)
          Filter.atTop (nhds ((if h = 0 then s else s^2) / (12 * (a : ℝ))))) →
    let main : ℝ → ℤ := fun X =>
      let y := x X
      let I : ℕ → Finset ℕ := fun a => Finset.Icc 1 ⌊X / (a : ℝ)⌋₊
      ∑ a ∈ J, ∑ n ∈ I a,
        (C a (n % 12) + (∑ i ∈ Finset.range 11, A a (n % 12) i * y n * y (n - i)))
    let J₀ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, C a r)
    let J₁ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, A a r 0)
    let J₂ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) *
      (∑ r ∈ Finset.range 12, ∑ i ∈ Finset.Icc 1 10, A a r i)
    Filter.Tendsto (fun X : ℝ => ((main X : ℤ) : ℝ) / X) Filter.atTop
      (nhds (((J₀ : ℝ) + (J₁ : ℝ) * s + (J₂ : ℝ) * s^2) / 144))) := by
  classical
  intro J hh main J₀ J₁ J₂
  let I (a : ℕ) (X : ℝ) := Icc 1 ⌊X / (a : ℝ)⌋₊
  let R (a r : ℕ) (X : ℝ) := (I a X).filter (fun n => n % 12 = r)
  let pair (a r i : ℕ) (X : ℝ) := ∑ n ∈ R a r X, x X n * x X (n-i)
  let term (a r : ℕ) (X : ℝ) := C a r * ((R a r X).card : ℤ) +
    ∑ i ∈ range 11, A a r i * pair a r i X
  have decomp (X : ℝ) : main X = ∑ a ∈ J, ∑ r ∈ range 12, term a r X := by
    apply sum_congr rfl
    intro a _
    have hmap : ∀ n ∈ I a X, (fun n : ℕ => n % 12) n ∈ range 12 := fun n _ =>
      mem_range.mpr (Nat.mod_lt _ (by decide))
    rw [← sum_fiberwise_of_maps_to (g := fun n : ℕ => n % 12) hmap]
    apply sum_congr rfl
    intro r _
    calc
      _ = ∑ n ∈ R a r X, (C a r +
          ∑ i ∈ range 11, A a r i * x X n * x X (n-i)) := by
        apply sum_congr rfl
        intro n hn
        rw [(mem_filter.mp hn).2]
      _ = term a r X := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm _ (C a r), sum_comm]
        unfold term
        congr 1
        apply sum_congr rfl
        intro i _
        unfold pair
        rw [mul_sum]
        simp only [mul_assoc]
  let scale := fun a : ℕ => ((12 / a : ℕ) : ℝ)
  let val := fun a r => (C a r : ℝ) + (A a r 0 : ℝ) * s +
    (∑ i ∈ Icc 1 10, (A a r i : ℝ)) * s^2
  have localLim (a : ℕ) (ha : a ∈ J) (r : ℕ) (hr : r ∈ range 12) :
      Tendsto (fun X => (term a r X : ℝ) / X) atTop (nhds (scale a * val a r / 144)) := by
    have ha' : 0 < a := by
      simp only [J, mem_insert, mem_singleton] at ha
      omega
    have hs : scale a / 144 = 1 / (12 * (a : ℝ)) := by
      simp only [J, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num [scale]
    have hp (i : ℕ) (hi : i ∈ range 11) :
        Tendsto (fun X => (pair a r i X : ℝ) / X) atTop
          (nhds ((if i = 0 then s else s^2) / (12 * (a : ℝ)))) := by
      have h := hh a ha' r i (mem_range.mp hr) (Nat.le_of_lt_succ (mem_range.mp hi))
      simpa only [pair, R, I, sum_filter] using h
    have heq : scale a * val a r / 144 =
        (C a r : ℝ) * (1 / (12 * (a : ℝ))) +
        ∑ i ∈ range 11, (A a r i : ℝ) * ((if i = 0 then s else s^2) / (12 * (a : ℝ))) := by
      have hrange : range 11 = insert 0 (Icc 1 10) := by
        ext i
        simp only [mem_range, mem_insert, mem_Icc]
        omega
      rw [hrange, sum_insert (by simp), ite_eq_left rfl]
      have hh' : (∑ i ∈ Icc 1 10, (A a r i : ℝ) *
          ((if i = 0 then s else s^2) / (12 * (a : ℝ)))) =
          (∑ i ∈ Icc 1 10, (A a r i : ℝ)) * (s^2 / (12 * (a : ℝ))) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        rw [ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hi).1)]
      rw [hh', mul_comm (scale a), mul_div_assoc, hs]
      unfold val
      ring
    rw [heq]
    simp only [term, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum, add_div,
      sum_div, mul_div_assoc]
    apply Tendsto.add
    · exact (residueConst a r ha' (mem_range.mp hr)).const_mul _
    · exact tendsto_finsetSum _ fun i hi => (hp i hi).const_mul _
  have target : ((J₀ : ℝ) + (J₁ : ℝ) * s + (J₂ : ℝ) * s^2) / 144 =
      ∑ a ∈ J, ∑ r ∈ range 12, scale a * val a r / 144 := by
    simp only [J₀, J₁, J₂, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      sum_mul, mul_sum, ← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro r _
    unfold val scale
    rw [← sum_mul, ← mul_sum]
    ring
  rw [target]
  simp only [decomp, Int.cast_sum, sum_div]
  exact tendsto_finsetSum _ fun a ha => tendsto_finsetSum _ fun r hr => localLim a ha r hr




open Finset Filter

private theorem contractStep (J D : Finset ℕ)
    (hJ : ∀ a ∈ J, 0 < a) (hD : ∀ d ∈ D, 0 < d)
    (W H B : ℤ) (U : ℕ → ℕ → ℤ) (Q : ℝ → ℝ) (trip : ℝ → ℕ → ℤ)
    (main : ℝ → ℤ) (z : ℝ) (hW : 0 < W)
    (ht : ∀ a : ℕ, 0 < a → Tendsto (fun X : ℝ =>
      (trip X a : ℝ) / (X / (a : ℝ)) - Q (X / (a : ℝ))) atTop (nhds 0))
    (hm : Tendsto (fun X : ℝ => (main X : ℝ) / X) atTop (nhds z))
    (hin : ∀ᶠ X : ℝ in atTop,
      (W + H) * trip X 1 ≤ 10 * B + main X +
        (∑ a ∈ J, ∑ d ∈ D, U a d * ((a * d : ℕ) : ℤ) * trip X (a * d)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop,
      ((W : ℝ) + H) * Q X ≤ (W : ℝ) * (z / W + δ) +
        ∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) * Q (X / ((a * d : ℕ) : ℝ)) := by
  let err (a : ℕ) (X : ℝ) := (trip X a : ℝ) / (X / (a : ℝ)) - Q (X / (a : ℝ))
  let tot (X : ℝ) := ∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) * err (a * d) X
  have htend : Tendsto tot atTop (nhds 0) := by
    have h : Tendsto tot atTop (nhds (∑ _a ∈ J, ∑ _d ∈ D, (0 : ℝ))) := by
      refine tendsto_finsetSum J fun a ha => tendsto_finsetSum D fun d hd => ?_
      simpa only [mul_zero] using
        (ht (a * d) (Nat.mul_pos (hJ a ha) (hD d hd))).const_mul (U a d : ℝ)
    simpa using h
  have hc : Tendsto (fun X : ℝ => (10 * (B : ℝ)) / X) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht1 := (ht 1 Nat.one_pos).const_mul ((W : ℝ) + H)
  have he := (((hc.add hm).add htend).sub ht1)
  have hw : (0 : ℝ) < W := by exact_mod_cast hW
  have hle : 0 + z + 0 - ((W : ℝ) + H) * 0 < (W : ℝ) * (z / W + δ) := by
    rw [mul_add, mul_div_cancel₀ _ hw.ne']
    linarith [mul_pos hw hδ]
  filter_upwards [hin,he.eventually (gt_mem_nhds hle),eventually_gt_atTop (0 : ℝ)] with X hi heX hX
  change 10 * (B : ℝ) / X + (main X : ℝ) / X + tot X -
    ((W : ℝ) + H) * ((trip X 1 : ℝ) / (X / (1 : ℕ)) - Q (X / (1 : ℕ))) < _ at heX
  rw [Nat.cast_one,div_one] at heX
  have ha : ((W : ℝ) + H) * (trip X 1 : ℝ) ≤ 10 * B + (main X : ℝ) +
      ∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) * ((a * d : ℕ) : ℝ) * (trip X (a * d) : ℝ) := by
    exact_mod_cast hi
  have hsum : (∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) * ((a * d : ℕ) : ℝ) *
      (trip X (a * d) : ℝ)) / X = tot X +
        ∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) * Q (X / ((a * d : ℕ) : ℝ)) := by
    unfold tot
    rw [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold err
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hv := div_le_div_of_nonneg_right ha hX.le
  rw [add_div, add_div, hsum, mul_div_assoc] at hv
  linarith only [heX,hv]



theorem Conjectures.Erdos.SmoothTriplesWeightedPrefixContraction : (by
  classical
  exact
    let s : ℝ := 1 - Real.log 2
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let x : ℝ → ℕ → ℤ := fun X n => if 0 < n ∧ S X n then 1 else 0
    let Q := fun X : ℝ =>
      (((Finset.Icc 2 (⌊X⌋₊ - 1)).filter fun m : ℕ =>
        S X (m-1) ∧ S X m ∧ S X (m+1)).card : ℝ) / X
    let J : Finset ℕ := {1, 2, 3, 4, 6}
    let D : Finset ℕ := {2, 3}
    ∀ (W : ℤ) (U : ℕ → ℕ → ℤ), 0 < W → (∀ a ∈ J, ∀ d ∈ D, 0 ≤ U a d) →
    let H : ℤ := ∑ a ∈ J, ∑ d ∈ D, U a d
    (∀ (q : ℝ → ℝ) (z L X₀ : ℝ), 0 < X₀ → 0 ≤ L →
      (∀ X : ℝ, X₀ ≤ X → q X ≤ z + L) →
      (∀ X : ℝ, 18 * X₀ ≤ X →
        ((W : ℝ) + (H : ℝ)) * q X ≤ (W : ℝ) * z +
          (∑ a ∈ J, ∑ d ∈ D, (U a d : ℝ) * q (X / ((a * d : ℕ) : ℝ)))) →
      ∀ n : ℕ, ∀ X : ℝ, 18^n * X₀ ≤ X →
        q X ≤ z + ((H : ℝ) / ((W : ℝ) + (H : ℝ)))^n * L) ∧
    (∀ (B : ℤ) (C : ℕ → ℕ → ℤ) (A : ℕ → ℕ → ℕ → ℤ), 0 ≤ B →
      (∀ a : ℕ, 0 < a →
        let Y := fun X : ℝ => X / (a : ℝ)
        (∀ r h : ℕ, r < 12 → h ≤ 10 →
          Filter.Tendsto (fun X : ℝ =>
            ((∑ n ∈ Finset.Icc 1 ⌊Y X⌋₊,
              if n % 12 = r then x X n * x X (n - h) else 0 : ℤ) : ℝ) / X)
            Filter.atTop (nhds ((if h = 0 then s else s^2) / (12 * (a : ℝ))))) ∧
        Filter.Tendsto (fun X : ℝ =>
          ((∑ n ∈ Finset.Icc 1 ⌊Y X⌋₊,
            x X n * x X (n - 1) * x X (n - 2) : ℤ) : ℝ) / Y X - Q (Y X))
          Filter.atTop (nhds 0)) →
      (∀ᶠ X : ℝ in Filter.atTop,
        let y := x X
        let I : ℕ → Finset ℕ := fun a => Finset.Icc 1 ⌊X / (a : ℝ)⌋₊
        let trip : ℕ → ℤ := fun a =>
          ∑ n ∈ I a, y n * y (n - 1) * y (n - 2)
        let main : ℤ := ∑ a ∈ J, ∑ n ∈ I a,
          (C a (n % 12) + (∑ i ∈ Finset.range 11, A a (n % 12) i * y n * y (n - i)))
        (W + (∑ a ∈ J, ∑ d ∈ D, U a d)) * trip 1 ≤
          10 * B + main + (∑ a ∈ J, ∑ d ∈ D, U a d * ((a * d : ℕ) : ℤ) * trip (a * d))) →
      let J₀ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, C a r)
      let J₁ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, A a r 0)
      let J₂ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) *
        (∑ r ∈ Finset.range 12, ∑ i ∈ Finset.Icc 1 10, A a r i)
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop,
        Q X ≤ ((J₀ : ℝ) + (J₁ : ℝ) * s + (J₂ : ℝ) * s^2) / (144 * (W : ℝ)) + ε)) := by
  classical
  intro s S x Q J D W U hW hU H
  refine ⟨contractFirst W U hW hU, ?_⟩
  intro B C A _ hyp hineq J₀ J₁ J₂
  let main : ℝ → ℤ := fun X =>
    ∑ a ∈ J, ∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊,
      (C a (n % 12) + (∑ i ∈ Finset.range 11, A a (n % 12) i * x X n * x X (n - i)))
  let trip (X : ℝ) (a : ℕ) := ∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ)⌋₊,
    x X n * x X (n - 1) * x X (n - 2)
  have hJ : ∀ a ∈ J, 0 < a := by
    intro a ha
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  have hD : ∀ d ∈ D, 0 < d := by
    intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  have step := contractStep J D hJ hD W H B U Q trip main
    (((J₀ : ℝ) + (J₁ : ℝ) * s + (J₂ : ℝ) * s^2) / 144)
    hW (fun a ha => (hyp a ha).2) (contractMain s x C A (fun a ha => (hyp a ha).1)) hineq
  simpa only [div_mul_eq_div_div] using
    contractLast W U hW hU Q _ (contractBound S) step
