import Mathlib.Data.Finset.Lattice.Union

theorem Conjectures.Erdos.E1191ResidueJoin : (by
  classical
  exact ∀ (p U : ℕ) (S T : Finset ℕ),
    let sidon := fun A : Finset ℕ =>
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
        x < y → z < w → y - x = w - z → x = z ∧ y = w
    U < p → sidon S → sidon T →
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ U) →
    (∀ y ∈ T, p + U ≤ y % (4 * p) ∧ y % (4 * p) < 2 * p + U) →
    (∀ y ∈ T, ∀ z ∈ T, y < z → p ≤ z - y) →
    sidon (S ∪ T)) := by
  intro p U S T sidon hp hS hT hs ht hgap
  have big (a : ℕ) (ha : a ∈ T) : p + U ≤ a :=
    (ht a ha).1.trans (Nat.mod_le _ _)
  have cross {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ T)
      (hc : c ∈ T) (hd : d ∈ T) (h : b + c = d + a) : False := by
    have ha' := hs a ha
    have hb' := ht b hb
    have hc' := ht c hc
    have hd' := ht d hd
    let m := 4 * p
    have he : (b % m + c % m) % m = d % m + a := by
      rw [← Nat.add_mod, h, Nat.add_mod d a, Nat.mod_eq_of_lt (show a < m by unfold m; omega)]
      exact Nat.mod_eq_of_lt (by unfold m; omega)
    by_cases hlt : b % m + c % m < m
    · rw [Nat.mod_eq_of_lt hlt] at he
      unfold m at *
      omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt),
        Nat.mod_eq_of_lt (show b % m + c % m - m < m by unfold m; omega)] at he
      unfold m at *
      omega
  intro x hx y hy z hz w hw hxy hzw he
  have add : y + z = w + x := by omega
  have classify (a b : ℕ) (ha : a ∈ S ∪ T) (hb : b ∈ S ∪ T) (hab : a < b) :
      (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ b ∈ T) ∨ (a ∈ T ∧ b ∈ T) := by
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact .inl ⟨ha, hb⟩
      · exact .inr (.inl ⟨ha, hb⟩)
    · rcases Finset.mem_union.mp hb with hb | hb
      · have := big a ha
        have := hs b hb
        omega
      · exact .inr (.inr ⟨ha, hb⟩)
  rcases classify x y hx hy hxy with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
    rcases classify z w hz hw hzw with ⟨c,d⟩ | ⟨c,d⟩ | ⟨c,d⟩
  · exact hS x a y b z c w d hxy hzw he
  · have := hs y b
    have := hs z c
    have := big w d
    omega
  · have := hs y b
    have := hgap z c w d hzw
    omega
  · have := hs x a
    have := hs w d
    have := big y b
    omega
  · have := hs x a
    have := hs z c
    rcases lt_trichotomy y w with h | h | h
    · have := hgap y b w d h
      omega
    · omega
    · have := hgap w d y b h
      omega
  · exact (cross a b c d add).elim
  · have := hgap x a y b hxy
    have := hs w d
    omega
  · exact (cross c d a b add.symm).elim
  · exact hT x a y b z c w d hxy hzw he
