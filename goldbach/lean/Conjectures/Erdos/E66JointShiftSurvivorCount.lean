import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset


theorem Conjectures.Erdos.E66JointShiftSurvivorCount : (by
  classical
  exact ∀ (q m h : ℕ) (e : ℤ)
    (Z : Fin h → Finset (ZMod (q + 1)))
    (v : Fin h → Bool → Fin (m + 1) → ZMod (q + 1) → ℤ),
    let vectors := (Finset.univ : Finset (Fin (m + 1) → ZMod (q + 1)))
    let high := fun j s (r : Fin (m + 1) → ℤ) =>
      (∀ i, ∃ u, v j s i u = r i) ∧ e < ∑ i, r i
    let critical := fun j s r =>
      high j s r ∧ ∀ b, high j s b → (∀ i, b i ≤ r i) → b = r
    let blocked := fun (δ : Fin (m + 1) → ZMod (q + 1)) =>
      (Finset.univ : Finset (ZMod (q + 1))).filter (fun a =>
        ∃ j s r, critical j s r ∧ ∃ z ∈ Z j, ∃ x : ZMod (q + 1),
          a = z - x ∧ ∀ i, r i ≤ v j s i (x - δ i))
    (vectors.filter (fun t =>
      ∀ j s, ∀ z ∈ Z j, (∑ i, v j s i (z - t i)) ≤ e)).card =
      ∑ δ ∈ vectors.filter (fun δ => δ 0 = 0), ((q + 1) - (blocked δ).card)) := by
  classical
  intro q m h e Z v
  dsimp only
  let A := ZMod (q + 1)
  let T := Fin (m+1) → A
  let vectors := (Finset.univ : Finset T)
  let high := fun j s (r : Fin (m+1) → ℤ) =>
    (∀ i, ∃ u, v j s i u = r i) ∧ e < ∑ i, r i
  let critical := fun j s r =>
    high j s r ∧ ∀ b, high j s b → (∀ i, b i ≤ r i) → b = r
  let blocked := fun (δ : T) =>
    (Finset.univ : Finset A).filter (fun a =>
      ∃ j s r, critical j s r ∧ ∃ z ∈ Z j, ∃ x : A,
        a = z - x ∧ ∀ i, r i ≤ v j s i (x - δ i))
  let good := fun (t : T) => ∀ j s, ∀ z ∈ Z j, (∑ i, v j s i (z - t i)) ≤ e
  have hcrit : ∀ j s (r : Fin (m+1) → ℤ), high j s r →
      ∃ b, critical j s b ∧ ∀ i, b i ≤ r i := by
    intro j s r hr
    let W := (vectors.image (fun t : T => fun i => v j s i (t i))).filter
      (fun d => high j s d ∧ ∀ i, d i ≤ r i)
    have mem : ∀ d, high j s d → (∀ i, d i ≤ r i) → d ∈ W := by
      intro d hd he
      obtain ⟨t, ht⟩ := Classical.axiomOfChoice hd.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, funext ht⟩, hd, he⟩
    obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image W (fun d => ∑ i, d i)
      ⟨r, mem _ hr (fun _ => le_rfl)⟩
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hb
    refine ⟨b, ⟨h1, ?_⟩, h2⟩
    intro c hc hcb
    have hsum := hmin c (mem c hc (fun i => (hcb i).trans (h2 i)))
    funext i
    exact (hcb i).eq_or_lt.resolve_right fun hh => (not_lt_of_ge hsum)
      (Finset.sum_lt_sum (fun j _ => hcb j) ⟨i, Finset.mem_univ _, hh⟩)
  have hgood : ∀ (δ : T) (a : A), good (fun i => a + δ i) ↔ a ∉ blocked δ := by
    intro δ a
    constructor
    · intro ht ha
      obtain ⟨-, j, s, r, hr, z, hz, x, hx, hrx⟩ := Finset.mem_filter.mp ha
      apply (not_lt_of_ge (ht j s z hz))
      apply hr.1.2.trans_le
      apply Finset.sum_le_sum
      intro i _
      rw [hx, ← sub_sub, sub_sub_cancel]
      exact hrx i
    · intro ha j s z hz
      by_contra! h
      obtain ⟨r, hr, hrx⟩ := hcrit j s (fun i => v j s i (z - (a + δ i)))
        ⟨fun i => ⟨_, rfl⟩, h⟩
      apply ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, s, r, hr, z, hz, z-a, ?_, ?_⟩
      · rw [sub_sub_cancel]
      · intro i
        rw [sub_sub]
        exact hrx i
  let deltas := vectors.filter (fun δ => δ 0 = 0)
  let fibers := fun δ => (Finset.univ : Finset A) \ blocked δ
  have hcard : ∀ δ, (fibers δ).card = q+1 - (blocked δ).card := by
    intro δ
    rw [show fibers δ = Finset.univ \ blocked δ from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    exact congrArg (· - (blocked δ).card) (ZMod.card (q+1))
  change (vectors.filter good).card = ∑ δ ∈ deltas, (q+1 - (blocked δ).card)
  rw [← Finset.sum_congr (rfl : deltas = deltas) (fun δ _ => hcard δ), ← Finset.card_sigma]
  let F := fun t : T => (⟨(fun i => t i - t 0), t 0⟩ : Σ _ : T, A)
  have H : ∀ t : T, (fun i => (F t).2 + (F t).1 i) = t := by
    intro t
    funext i
    dsimp [F]
    rw [add_comm, sub_add_cancel]
  refine Finset.card_bij (fun t _ => F t) ?_ ?_ ?_
  · intro t ht
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_self _⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hgood _ _).mp ?_⟩⟩
    rw [H]
    exact (Finset.mem_filter.mp ht).2
  · intro t _ u _ he
    exact (H t).symm.trans ((congrArg (fun z : Σ _ : T, A => fun i => z.2 + z.1 i) he).trans (H u))
  · rintro ⟨δ, a⟩ hz
    obtain ⟨hδ, ha⟩ := Finset.mem_sigma.mp hz
    have h0 : δ 0 = 0 := (Finset.mem_filter.mp hδ).2
    refine ⟨fun i => a + δ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgood δ a).mpr
      (Finset.mem_sdiff.mp ha).2⟩, ?_⟩
    simp [F, h0, add_sub_cancel_left]
