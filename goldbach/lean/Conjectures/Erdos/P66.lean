import Conjectures.Erdos.P66.Distant

namespace Erdos66

open Finset Filter
open scoped Topology Classical

/-- Project an ordered pair with sum n onto its first summand.
The inverse takes a to (a, n-a), including the case a = n-a. -/
theorem count_by_first (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
    ((range (n+1)).filter (fun a ↦ a ∈ A ∧ n-a ∈ A)).card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [mem_filter, mem_antidiagonal] at h
    obtain ⟨rfl,ha,hb⟩ := h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right a b)),ha,by simpa using hb⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ g e
    simp only [mem_filter, mem_antidiagonal] at h g
    change a = c at e
    subst c
    exact Prod.ext rfl (Nat.add_left_cancel (h.1.trans g.1.symm))
  · intro a h
    obtain ⟨ha,ha',hb⟩ := mem_filter.mp h
    have le : a ≤ n := Nat.le_of_lt_succ (mem_range.mp ha)
    exact ⟨(a,n-a),mem_filter.mpr ⟨mem_antidiagonal.mpr (Nat.add_sub_of_le le),ha',hb⟩,rfl⟩

theorem range_result :
    ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧ Tendsto
      (fun n : ℕ => (((range (n+1)).filter (fun a => a ∈ A ∧ n-a ∈ A)).card : ℝ) / Real.log n)
      atTop (𝓝 c) := by
  obtain ⟨A,c,hc,h⟩ := erdos_66_expanded
  exact ⟨A,c,hc,by simpa only [count_by_first] using h⟩

end Erdos66

theorem Conjectures.Erdos.P66 : ((
open scoped Topology Classical in
∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧ Filter.Tendsto
  (fun n : ℕ => (((Finset.range (n+1)).filter (fun a => a ∈ A ∧ n-a ∈ A)).card : ℝ) / Real.log n)
  Filter.atTop (𝓝 c)
)) := by
  exact Erdos66.range_result
