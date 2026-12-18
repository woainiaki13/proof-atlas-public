import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Order.Basic

open Finset

private theorem dozenDeviation (D : ℕ → ℤ) (hD : ∑ r ∈ range 12, D r = 0)
    (l u : ℕ) (h : l ≤ u) :
    (∑ n ∈ Icc (l+1) u, D (n % 12)) ≤ ∑ r ∈ range 12, max (D r) 0 := by
  let f (n : ℕ) := n % 12
  have hsub (a b : ℕ) : (Icc (a+1) b).image f ⊆ range 12 := by
    intro r hr
    obtain ⟨n, _, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  have hin (a b : ℕ) (hb : b ≤ a+12) : Set.InjOn f (Icc (a+1) b : Finset ℕ) := by
    intro i hi j hj he
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    dsimp only [f] at he
    omega
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hu : u ≤ l+12
    · have him := hin l u hu
      have eq : (∑ r ∈ (Icc (l+1) u).image f, D r) = ∑ n ∈ Icc (l+1) u, D (n % 12) :=
        Finset.sum_image him
      rw [← eq]
      exact (Finset.sum_le_sum (fun i _ => le_max_left (D i) 0)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (hsub l u) (fun i _ _ => le_max_right _ _))
    let a := u-12
    have ha : l ≤ a := by dsimp only [a]; omega
    have hau : u = a+12 := by dsimp only [a]; omega
    have him := hin a u hau.le
    have heq : (Icc (a+1) u).image f = range 12 := by
      apply Finset.eq_of_subset_of_card_le (hsub a u)
      rw [card_image_of_injOn him, Nat.card_Icc, card_range]
      omega
    have hblock : ∑ n ∈ Icc (a+1) u, D (n % 12) = 0 := by
      have eq : (∑ r ∈ (Icc (a+1) u).image f, D r) = ∑ n ∈ Icc (a+1) u, D (n % 12) :=
        Finset.sum_image him
      rw [← eq, heq, hD]
    have hunion : Icc (l+1) u = Icc (l+1) a ∪ Icc (a+1) u := by
      ext n
      simp only [mem_union, mem_Icc]
      omega
    have hdis : Disjoint (Icc (l+1) a) (Icc (a+1) u) := by
      apply Finset.disjoint_left.mpr
      intro n hn hn'
      have h₁ := (mem_Icc.mp hn).2
      have h₂ := (mem_Icc.mp hn').1
      omega
    rw [hunion, sum_union hdis, hblock, add_zero]
    exact ih a (by omega) ha

theorem Conjectures.Erdos.SmoothTriplesPeriodicBinaryPotentialBound : (by
  classical
  exact
    ∀ (E V : ℕ → (ℕ → ℤ) → ℤ) (μ : ℕ → ℤ) (C : ℤ), 0 ≤ C →
    (∀ (r : ℕ) (w : ℕ → ℤ), r < 12 → (∀ j, w j = 0 ∨ w j = 1) →
      |V r w| ≤ C ∧
      μ r ≤ E r w +
        V ((r + 1) % 12) (fun j => if j < 10 then w j else 0) -
        V r (fun j => if j < 10 then w (j + 1) else 0)) →
    ∀ (x : ℕ → ℤ), (∀ j, x j = 0 ∨ x j = 1) →
    ∀ (l u : ℕ), l ≤ u →
    let T : ℤ := ∑ n ∈ Finset.Icc (l + 1) u, E (n % 12) (fun j => x (n - j))
    let S : ℤ := ∑ r ∈ Finset.range 12, μ r
    let B : ℤ := ∑ r ∈ Finset.range 12, max (S - 12 * μ r) 0
    ((∑ n ∈ Finset.Icc (l + 1) u, μ (n % 12)) - 2 * C ≤ T) ∧
      ((u - l : ℕ) : ℤ) * S - B - 24 * C ≤ 12 * T) := by
  intro E V μ C _ h x hx l u hlu T S B
  let win (n j : ℕ) := if j < 10 then x (n-j) else 0
  let W (n : ℕ) := V ((n+1) % 12) (win n)
  let val (n : ℕ) := E (n % 12) (fun j => x (n-j))
  have hw (n : ℕ) : |W n| ≤ C := by
    apply (h _ (win n) (Nat.mod_lt _ (by decide)) ?_).1
    intro j
    dsimp only [win]
    split
    · exact hx _
    · exact Or.inl rfl
  have step (n : ℕ) : μ ((n+1) % 12) ≤ val (n+1) + W (n+1) - W n := by
    have hs := (h ((n+1) % 12) (fun j => x (n+1-j)) (Nat.mod_lt _ (by decide))
      (fun _ => hx _)).2
    rw [show ((n+1) % 12 + 1) % 12 = (n+1+1) % 12 by omega] at hs
    simp only [Nat.succ_sub_succ_eq_sub] at hs
    exact hs
  have telesc (k : ℕ) (hk : l ≤ k) :
      (∑ n ∈ Icc (l+1) k, μ (n % 12)) ≤ (∑ n ∈ Icc (l+1) k, val n) + W k - W l := by
    induction k, hk using Nat.le_induction with
    | base =>
      have hem : Icc (l+1) l = ∅ := Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self _)
      rw [hem, sum_empty, sum_empty]
      omega
    | succ k hk ih =>
      have heq : Icc (l+1) (k+1) = insert (k+1) (Icc (l+1) k) := by
        ext n
        simp only [mem_insert, mem_Icc]
        omega
      have hn : k+1 ∉ Icc (l+1) k := by simp
      rw [heq, sum_insert hn, sum_insert hn]
      have := step k
      omega
  have hfirst : (∑ n ∈ Icc (l+1) u, μ (n % 12)) - 2*C ≤ T := by
    change _ ≤ ∑ n ∈ Icc (l+1) u, val n
    have h₁ := (abs_le.mp (hw l)).1
    have h₂ := (abs_le.mp (hw u)).2
    have h₃ := telesc u hlu
    omega
  refine ⟨hfirst, ?_⟩
  let D (r : ℕ) := S - 12 * μ r
  have hD : ∑ r ∈ range 12, D r = 0 := by
    dsimp only [D]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
    exact sub_self _
  have hperiod := dozenDeviation D hD l u hlu
  change (∑ n ∈ Icc (l+1) u, (S - 12 * μ (n % 12))) ≤ B at hperiod
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.succ_sub_succ_eq_sub,
    ← Finset.mul_sum] at hperiod
  omega
