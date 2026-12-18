import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KcNearPointInterval

open Finset

noncomputable section

def admissible (n q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical
  exact univ.filter fun c => IsUnit c ∧ IsUnit ((n : ZMod q) - c)

theorem admissible_card (n q : ℕ) [NeZero q] :
    (admissible n q).card = Nat.card {c : ZMod q // IsUnit c ∧ IsUnit ((n : ZMod q) - c)} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem admissible_le (n q : ℕ) [NeZero q] : (admissible n q).card ≤ q.totient := by
  classical
  rw [← ZMod.card_units_eq_totient, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun c : ZMod q => if h : IsUnit c then h.unit else 1) ?_ ?_
  · intro c hc
    exact Finset.mem_univ _
  · intro a ha b hb hab
    have h1 := (Finset.mem_filter.mp ha).2.1
    have h2 := (Finset.mem_filter.mp hb).2.1
    simp only [dite_eq_left h1, dite_eq_left h2] at hab
    exact congrArg Units.val hab

def wt (m : ℕ) : ℝ := if m.Prime then Real.log (m : ℝ) else 0

theorem nonunit_prime_weight_zero {z m : ℕ} (hz : z < m) (hm : ¬ m.Coprime (primorial z)) :
    wt m = 0 := by
  have hn : ¬ m.Prime := fun hp => hm (hp.coprime_iff_not_dvd.mpr (fun hd =>
    (not_le_of_gt hz) (hp.dvd_primorial_iff.mp hd)))
  simp [wt, hn]

def shift (sgn : Bool) (n t : ℕ) : ℕ := if sgn then n - t else n + t

theorem unit_shift {q n t : ℕ} [NeZero q] (sgn : Bool)
    (ht : sgn = true → t ≤ n) :
    IsUnit ((n : ZMod q) - (shift sgn n t : ZMod q)) ↔ t.Coprime q := by
  cases sgn
  · simp [shift, ZMod.isUnit_iff_coprime]
  · simp [shift, Nat.cast_sub (ht rfl), ZMod.isUnit_iff_coprime]

theorem sum_classes {q : ℕ} [NeZero q] (I : Finset ℕ) (s : Finset (ZMod q))
    (m : ℕ → ℕ) (f : ℕ → ℝ) :
    (∑ c ∈ s, ∑ t ∈ I.filter (fun t => (m t : ZMod q) = c), f t) =
      ∑ t ∈ I, if (m t : ZMod q) ∈ s then f t else 0 := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp

theorem class_sum_error {α : Type*} (s : Finset α) (F : α → ℝ) (L E : ℝ)
    (hF : ∀ c ∈ s, |F c - L| ≤ E) :
    |(∑ c ∈ s, F c) - (s.card : ℝ) * L| ≤ (s.card : ℝ) * E := by
  calc
    _ = |∑ c ∈ s, (F c - L)| := by simp [Finset.sum_sub_distrib]
    _ ≤ ∑ c ∈ s, |F c - L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ s, E := Finset.sum_le_sum hF
    _ = _ := by simp

theorem scaled_class_error {q n : ℕ} [NeZero q] (F : ZMod q → ℝ) (L E : ℝ)
    (hE : 0 ≤ E) (hF : ∀ c ∈ admissible n q, |F c - L / q.totient| ≤ E) :
    |(q : ℝ) / q.totient * (∑ c ∈ admissible n q, F c) -
      L * ((q : ℝ) / (q.totient : ℝ)^2 *
        (Nat.card {c : ZMod q // IsUnit c ∧ IsUnit ((n : ZMod q) - c)} : ℝ))| ≤ q * E := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hr : 0 ≤ (q : ℝ) / q.totient := by positivity
  have hs : ((admissible n q).card : ℝ) ≤ q.totient := by exact_mod_cast admissible_le n q
  rw [← admissible_card n q]
  have he : (q : ℝ) / q.totient * (∑ c ∈ admissible n q, F c) -
      L * ((q : ℝ) / (q.totient : ℝ)^2 * ((admissible n q).card : ℝ)) =
      (q : ℝ) / q.totient * ((∑ c ∈ admissible n q, F c) -
        ((admissible n q).card : ℝ) * (L / q.totient)) := by field_simp <;> ring
  rw [he, abs_mul, abs_of_nonneg hr]
  calc
    _ ≤ (q : ℝ) / q.totient * (((admissible n q).card : ℝ) * E) :=
      mul_le_mul_of_nonneg_left (class_sum_error _ _ _ _ hF) hr
    _ ≤ (q : ℝ) / q.totient * ((q.totient : ℝ) * E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hE) hr
    _ = _ := by field_simp

theorem wheel_transfer (z n : ℕ) (I : Finset ℕ) (s : Bool) (L E : ℝ)
    (ht : ∀ t ∈ I, s = true → t ≤ n) (hz : ∀ t ∈ I, z < shift s n t)
    (hE : 0 ≤ E) :
    let q := primorial z
    letI : NeZero q := ⟨primorial_ne_zero z⟩
    (∀ c ∈ admissible n q, |(∑ t ∈ I.filter (fun t => (shift s n t : ZMod q) = c),
        wt (shift s n t)) - L / q.totient| ≤ E) →
    |(∑ t ∈ I, (if t.Coprime q then (q : ℝ) / q.totient else 0) * wt (shift s n t)) -
      L * ((q : ℝ) / (q.totient : ℝ)^2 *
        (Nat.card {c : ZMod q // IsUnit c ∧ IsUnit ((n : ZMod q) - c)} : ℝ))| ≤ q * E := by
  classical
  intro q hF
  letI : NeZero q := ⟨primorial_ne_zero z⟩
  have ha : ∀ t ∈ I, (if t.Coprime q then (q : ℝ) / q.totient else 0) * wt (shift s n t) =
      ((q : ℝ) / q.totient) * (if (shift s n t : ZMod q) ∈ admissible n q then wt (shift s n t) else 0) := by
    intro t hti
    by_cases hu : (shift s n t).Coprime q
    · have hu' := (ZMod.isUnit_iff_coprime (shift s n t) q).mpr hu
      simp [admissible, hu', unit_shift s (ht t hti)]
      all_goals split_ifs <;> simp
    · have hw := nonunit_prime_weight_zero (hz t hti) hu
      simp [hw]
  rw [Finset.sum_congr rfl ha, ← Finset.mul_sum,
    ← sum_classes I (admissible n q) (shift s n) (fun t => wt (shift s n t))]
  exact scaled_class_error _ _ _ hE hF

def shiftedLo (s : Bool) (n a b : ℕ) : ℕ := if s then n - b - 1 else n + a

def shiftedHi (s : Bool) (n a b : ℕ) : ℕ := if s then n - a - 1 else n + b

theorem shift_ap_ioc (s : Bool) {n a b q : ℕ} (hab : a ≤ b) (hbn : b < n)
    (c : ZMod q) (f : ℕ → ℝ) :
    (∑ t ∈ (Finset.Ioc a b).filter (fun t => (shift s n t : ZMod q) = c), f (shift s n t)) =
    ∑ m ∈ (Finset.Ioc (shiftedLo s n a b) (shiftedHi s n a b)).filter
      (fun m : ℕ => (m : ZMod q) = c), f m := by
  classical
  refine Finset.sum_bij (fun t _ => shift s n t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hta, htb⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
    have hc := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ?_, hc⟩
    cases s <;> simp only [shiftedLo, shiftedHi, shift, Bool.false_eq_true, ↓reduceIte] <;> omega
  · intro t ht u hu he
    have ht' := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
    have hu' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
    cases s <;> simp only [shift, Bool.false_eq_true, ↓reduceIte] at he <;> omega
  · intro m hm
    have hm' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
    have hc := (Finset.mem_filter.mp hm).2
    cases s
    · have hmu : a < m - n ∧ m - n ≤ b := by
        simp only [shiftedLo, shiftedHi, Bool.false_eq_true, ↓reduceIte] at hm'
        omega
      have hrev : shift false n (m - n) = m := by
        simp only [shift, Bool.false_eq_true, ↓reduceIte]
        simp only [shiftedLo, shiftedHi, Bool.false_eq_true, ↓reduceIte] at hm'
        omega
      exact ⟨m - n, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hmu, by simpa only [hrev] using hc⟩, hrev⟩
    · have hmu : a < n - m ∧ n - m ≤ b := by
        simp only [shiftedLo, shiftedHi, ↓reduceIte] at hm'
        omega
      have hrev : shift true n (n - m) = m := by
        simp only [shift, ↓reduceIte]
        simp only [shiftedLo, shiftedHi, ↓reduceIte] at hm'
        omega
      exact ⟨n - m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hmu, by simpa only [hrev] using hc⟩, hrev⟩
  · intro t _
    rfl

end

end KcNearPointInterval
