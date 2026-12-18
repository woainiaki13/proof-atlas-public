import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

theorem Conjectures.Erdos.E66TwoCellPrefixTransfer : (by
  classical
  exact ∀ (N M H Q K : ℕ), 0 < N → 0 < M → 0 < Q → H * M ≤ N →
    ∀ (P S C : Finset ℕ) (colors : ℕ → Finset ℕ) (t : ℕ → ℕ),
      (∀ a ∈ P, a < H) →
      (∀ i, colors i ⊆ C) →
      (∀ z : ℕ, (P.filter (fun a => a ≤ z ∧ (z - a) % Q ∈ C)).card ≤ K) →
      let cell := fun b : ℕ => (b - N) * M / N
      let Y := (Finset.Ico N (2 * N)).filter (fun b =>
        (b + t (cell b)) % Q ∈ colors (cell b))
      ∀ n : ℕ, ((P ∪ S).filter (fun a => a ≤ n ∧ n - a ∈ Y)).card ≤
        2 * K + S.card) := by
  intro N M H Q K hN _ _ hHM P S C colors t hP hC hK cell Y n
  let F (i : ℕ) := P.filter (fun a => a ≤ n + t i ∧ (n + t i - a) % Q ∈ C)
  have hF (i : ℕ) : (F i).card ≤ K := hK (n + t i)
  have hsub : ((P ∪ S).filter (fun a => a ≤ n ∧ n - a ∈ Y)) ⊆
      (F (cell n) ∪ F (cell n - 1)) ∪ S := by
    intro a ha
    obtain ⟨hPS, han, hy⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hPS with hp | hs
    · left
      have h₁ : cell (n-a) ≤ cell n := by
        exact Nat.div_le_div_right (Nat.mul_le_mul_right M (by omega : n-a-N ≤ n-N))
      have h₂ : cell n ≤ cell (n-a) + 1 := by
        dsimp only [cell]
        rw [← Nat.add_div_right _ hN]
        apply Nat.div_le_div_right
        have haH := hP a hp
        calc
          (n-N)*M ≤ (n-a-N+H)*M := Nat.mul_le_mul_right _ (by omega)
          _ = (n-a-N)*M + H*M := Nat.add_mul _ _ _
          _ ≤ (n-a-N)*M + N := Nat.add_le_add_left hHM _
      have hf : a ∈ F (cell (n-a)) := by
        refine Finset.mem_filter.mpr ⟨hp, by omega, ?_⟩
        rw [show n + t (cell (n-a)) - a = n - a + t (cell (n-a)) by omega]
        exact hC _ (Finset.mem_filter.mp hy).2
      apply Finset.mem_union.mpr
      rcases (by omega : cell (n-a) = cell n ∨ cell (n-a) = cell n - 1) with h | h
      · left
        rwa [h] at hf
      · right
        rwa [h] at hf
    · exact Or.inr hs
  have hcov := Finset.card_le_card hsub
  have hS := Finset.card_union_le (F (cell n) ∪ F (cell n - 1)) S
  have hpair := Finset.card_union_le (F (cell n)) (F (cell n - 1))
  have h₁ := hF (cell n)
  have h₂ := hF (cell n - 1)
  omega
