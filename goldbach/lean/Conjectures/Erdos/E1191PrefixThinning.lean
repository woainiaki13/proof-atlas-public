import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Init

theorem Conjectures.Erdos.E1191PrefixThinning : (by
  classical
  exact ∀ (L X d n : ℕ) (T : Finset ℕ) (g : ℕ → ℕ),
    let count := fun (A : Finset ℕ) (y : ℕ) => (A.filter (fun z => z ≤ y)).card
    L ≤ X → 0 < d → (∀ z ∈ T, z ≤ X) →
    n ≤ g L → g L ≤ n + count T L →
    (∀ x y : ℕ, L ≤ x → x ≤ y → y ≤ X → y ≤ x + d →
      g x ≤ g y ∧ g y ≤ g x + 1) →
    (∀ y : ℕ, L ≤ y → y ≤ X →
      ∃ x : ℕ, L ≤ x ∧ x ≤ y ∧ y < x + d ∧ (x = L ∨ x ∈ T)) →
    ∃ W : Finset ℕ, W ⊆ T ∧ ∀ y : ℕ, L ≤ y → y ≤ X →
      let r := n + count W y
      r ≤ g y ∧ g y ≤ r + 1 ∧ ((y = L ∨ y ∈ T) → r = g y)) := by
  classical
  intro L X d n T g count hLX hd _ hn hg hs hc
  have full (W : Finset ℕ) (m : ℕ) (hb : ∀ z ∈ W, z ≤ m) :
      count W m = W.card := by
    exact congrArg Finset.card (Finset.filter_eq_self.mpr hb)
  have aux : ∀ m : ℕ, L ≤ m → m ≤ X →
      ∃ W : Finset ℕ, W ⊆ T ∧ (∀ z ∈ W, z ≤ m) ∧ ∀ y : ℕ, L ≤ y → y ≤ m →
        n + count W y ≤ g y ∧ g y ≤ n + count W y + 1 ∧
        ((y = L ∨ y ∈ T) → n + count W y = g y) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have h : g L - n ≤ count T L := by omega
      obtain ⟨W, hw, hcard⟩ := Finset.exists_subset_card_eq
        (s := T.filter fun z => z ≤ L) h
      have hb : ∀ z ∈ W, z ≤ L := fun z hz => (Finset.mem_filter.mp (hw hz)).2
      refine ⟨W, fun z hz => (Finset.mem_filter.mp (hw hz)).1, hb, ?_⟩
      intro y hy hy'
      obtain rfl : y = L := by omega
      rw [full W _ hb]
      exact ⟨by omega, by omega, fun _ => by omega⟩
    | succ m hm ih =>
      intro hmx
      obtain ⟨W, hw, hb, hp⟩ := ih (by omega)
      have hlo := (hp m hm le_rfl).1
      rw [full W m hb] at hlo
      have hle := (hs m (m+1) hm (by omega) hmx (by omega)).1
      obtain ⟨x, hlx, hxm, hdx, hx⟩ := hc m hm (by omega)
      have hxg := (hp x hlx hxm).2.2 hx
      have hcx : count W x ≤ W.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hhi := (hs x (m+1) hlx (by omega) hmx (by omega)).2
      by_cases add : m+1 ∈ T ∧ n + W.card < g (m+1)
      · have hnot : m+1 ∉ W := fun h => by have := hb _ h; omega
        have hb' : ∀ z ∈ insert (m+1) W, z ≤ m+1 := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact le_rfl
          · exact Nat.le_succ_of_le (hb z hz)
        refine ⟨insert (m+1) W, Finset.insert_subset add.1 hw, hb', ?_⟩
        intro y hy hy'
        by_cases he : y = m+1
        · subst y
          rw [full _ _ hb', Finset.card_insert_of_notMem hnot]
          exact ⟨by omega, by omega, fun _ => by omega⟩
        · have he' : ¬ m + 1 ≤ y := by omega
          have eq : count (insert (m+1) W) y = count W y := by
            simp [count, Finset.filter_insert, he']
          rw [eq]
          exact hp y hy (by omega)
      · have hb' : ∀ z ∈ W, z ≤ m+1 := fun z hz => Nat.le_succ_of_le (hb z hz)
        refine ⟨W, hw, hb', ?_⟩
        intro y hy hy'
        by_cases he : y = m+1
        · subst y
          rw [full W _ hb']
          refine ⟨by omega, by omega, ?_⟩
          rintro (h | h)
          · omega
          · have h' : ¬ n + W.card < g (m+1) := fun ht => add ⟨h, ht⟩
            omega
        · exact hp y hy (by omega)
  obtain ⟨W, hw, _, hp⟩ := aux X hLX le_rfl
  exact ⟨W, hw, hp⟩
