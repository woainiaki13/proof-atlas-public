import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

open Filter

theorem Conjectures.Erdos.E1191SidonPrefixCompactness : (by
  classical
  exact ∀ demand : ℕ → ℕ,
    let sidon := fun (S : Set ℕ) =>
      ∀ a b c d : ℕ, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
        a < b → c < d → b + c = d + a → a = c ∧ b = d
    (∀ k : ℕ, ∃ j : ℕ, k ≤ demand j) →
      ((∀ J : ℕ, ∃ S : Finset ℕ,
          (∀ a ∈ S, 1 ≤ a ∧ a ≤ 2 ^ J) ∧ sidon (S : Set ℕ) ∧
            ∀ j : ℕ, j ≤ J → demand j ≤ (S.filter (fun a => a ≤ 2 ^ j)).card) ↔
        (∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 1 ≤ a) ∧ sidon A ∧
          ∀ j : ℕ, demand j ≤
            ((Finset.Icc 1 (2 ^ j)).filter (fun a : ℕ => a ∈ A)).card))) := by
  classical
  intro demand sidon hd
  constructor
  · intro h
    let S := fun j => (h j).choose
    have hs := fun j => (h j).choose_spec
    let F := Ultrafilter.of (atTop : Filter ℕ)
    let A : Set ℕ := {a | ∀ᶠ J in F, a ∈ S J}
    have memA (a : ℕ) (ha : a ∈ A) : ∀ᶠ J in F, a ∈ S J := ha
    have hc (j : ℕ) : demand j ≤ ((Finset.Icc 1 (2 ^ j)).filter (fun a : ℕ => a ∈ A)).card := by
      have hgood : ∀ᶠ J in F, ∀ a ∈ Finset.Icc 1 (2 ^ j), a ∈ S J → a ∈ A := by
        refine (eventually_all_finset _).mpr fun a _ => ?_
        by_cases ha : a ∈ A
        · exact Eventually.of_forall fun _ _ => ha
        · have hh : ∀ᶠ J in F, a ∉ S J := Ultrafilter.eventually_not.mpr ha
          exact hh.mono fun _ hn hm => (hn hm).elim
      have hge : ∀ᶠ J in F, j ≤ J :=
        (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
      obtain ⟨J, hj, hg⟩ := (hge.and hgood).exists
      refine ((hs J).2.2 j hj).trans (Finset.card_le_card ?_)
      intro a ha
      obtain ⟨ha, hu⟩ := Finset.mem_filter.mp ha
      have hi := Finset.mem_Icc.mpr ⟨((hs J).1 a ha).1, hu⟩
      exact Finset.mem_filter.mpr ⟨hi, hg a hi ha⟩
    refine ⟨A, ?_, ?_, ?_, hc⟩
    · intro hf
      obtain ⟨j, hj⟩ := hd (hf.toFinset.card + 1)
      apply Nat.not_succ_le_self hf.toFinset.card
      refine (hj.trans (hc j)).trans (Finset.card_le_card ?_)
      exact fun a ha => hf.mem_toFinset.mpr (Finset.mem_filter.mp ha).2
    · intro a ha
      obtain ⟨J, hJ⟩ := (memA a ha).exists
      exact ((hs J).1 a hJ).1
    · intro a b c d ha hb hc' hd' hab hcd he
      obtain ⟨J, h₁, h₂, h₃, h₄⟩ :=
        ((memA a ha).and ((memA b hb).and ((memA c hc').and (memA d hd')))).exists
      exact (hs J).2.1 a b c d h₁ h₂ h₃ h₄ hab hcd he
  · rintro ⟨A, _, _, hs, hc⟩ J
    refine ⟨(Finset.Icc 1 (2 ^ J)).filter (fun a : ℕ => a ∈ A), ?_, ?_, ?_⟩
    · exact fun a ha => Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    · exact fun a b c d ha hb hc' hd' => hs a b c d (Finset.mem_filter.mp ha).2
        (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc').2 (Finset.mem_filter.mp hd').2
    · intro j hj
      refine (hc j).trans (Finset.card_le_card ?_)
      intro a ha
      obtain ⟨hi, hA⟩ := Finset.mem_filter.mp ha
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hl, hu.trans (Nat.pow_le_pow_right (by decide) hj)⟩, hA⟩, hu⟩
