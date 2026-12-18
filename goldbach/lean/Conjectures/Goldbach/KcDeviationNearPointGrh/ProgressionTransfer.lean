import Conjectures.Goldbach.KcDeviationNearPointGrh.IntervalBridge
import Conjectures.Goldbach.KcDeviationNearPointGrh.SharpProgression

namespace KcNearPointInterval

open Finset KcNearGrh
open Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.SingleN2sSelberg
open scoped Classical

noncomputable section

def realLow (s : Bool) (n : ℕ) (lo hi : ℝ) : ℝ := if s then n-hi else n+lo

def realHigh (s : Bool) (n : ℕ) (lo hi : ℝ) : ℝ := if s then n-lo else n+hi

def leftFlag (s lc rc : Bool) : Bool := if s then rc else lc

def rightFlag (s lc rc : Bool) : Bool := if s then lc else rc

def testRange (lo hi : ℝ) (lc rc : Bool) (x : ℝ) : Prop :=
  (if lc = true then lo ≤ x else lo < x) ∧ (if rc = true then x ≤ hi else x < hi)

theorem test_closed {lo hi x : ℝ} {lc rc : Bool} (h : testRange lo hi lc rc x) :
    lo ≤ x ∧ x ≤ hi := by
  unfold testRange at h
  obtain ⟨hl, hr⟩ := h
  exact ⟨by split at hl <;> linarith, by split at hr <;> linarith⟩

theorem test_shift_eq (s lc rc : Bool) (n : ℕ) (lo hi x : ℝ) :
    testRange lo hi lc rc x ↔ testRange (realLow s n lo hi) (realHigh s n lo hi)
        (leftFlag s lc rc) (rightFlag s lc rc) (if s then (n : ℝ) - x else (n : ℝ) + x) := by
  cases s <;> cases lc <;> cases rc <;>
    simp only [testRange, realLow, realHigh, leftFlag, rightFlag, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith

def originalInterval (h lo hi : ℝ) (lc rc : Bool) : Finset ℕ :=
  (Icc 1 ⌊h⌋₊).filter fun t : ℕ => inside lo hi lc rc t

theorem actual_row_sum (s lc rc : Bool) (q n : ℕ) [NeZero q]
    (M h lo hi : ℝ) (c : ZMod q) (hlo : 0 ≤ lo) (hhi : hi ≤ h)
    (hhn : h ≤ (n : ℝ)) (hcap : (n : ℝ) + h ≤ 4 * M) (hw : wt n = 0) :
    (∑ t ∈ (originalInterval h lo hi lc rc).filter (fun t => (shift s n t : ZMod q) = c),
      wt (shift s n t)) =
    ∑ m ∈ (Icc 0 ⌊4*M⌋₊).filter (fun m : ℕ => (m : ZMod q) = c ∧
        inside (realLow s n lo hi) (realHigh s n lo hi) (leftFlag s lc rc) (rightFlag s lc rc) m),
      primeWeight m := by
  classical
  have hcast (t : ℕ) (ht : s = true → t ≤ n) :
      ((shift s n t : ℕ) : ℝ) = (if s then (n:ℝ) - t else (n:ℝ) + t) := by
    cases s
    · simp [shift]
    · simp [shift, Nat.cast_sub (ht rfl)]
  refine Finset.sum_bij_ne_zero (fun t _ _ => shift s n t) ?_ ?_ ?_ ?_
  · intro t ht _
    obtain ⟨hi0, hc⟩ := Finset.mem_filter.mp ht
    obtain ⟨hI, htst⟩ := Finset.mem_filter.mp hi0
    change testRange lo hi lc rc (t : ℝ) at htst
    have hb := test_closed htst
    have htn : t ≤ n := by exact_mod_cast (hb.2.trans (hhi.trans hhn))
    have hm := (test_shift_eq s lc rc n lo hi t).mp htst
    rw [← hcast t (fun _ => htn)] at hm
    have h4 : (shift s n t : ℝ) ≤ 4 * M := by
      rw [hcast t (fun _ => htn)]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor h4⟩, hc, hm⟩
  · intro t ht _ u hu _ he
    have tt := test_closed (show testRange lo hi lc rc (t:ℝ) from
      (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2)
    have uu := test_closed (show testRange lo hi lc rc (u:ℝ) from
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2)
    have htn : t ≤ n := by exact_mod_cast (tt.2.trans (hhi.trans hhn))
    have hun : u ≤ n := by exact_mod_cast (uu.2.trans (hhi.trans hhn))
    cases s <;> simp only [shift, Bool.false_eq_true, ↓reduceIte] at he <;> omega
  · intro m hm hnz
    obtain ⟨hI, hc, htest⟩ := Finset.mem_filter.mp hm
    have hneq : m ≠ n := by
      intro e
      subst m
      exact hnz hw
    change testRange (realLow s n lo hi) (realHigh s n lo hi)
        (leftFlag s lc rc) (rightFlag s lc rc) (m : ℝ) at htest
    have hmb := test_closed htest
    have exists_t : ∃ t : ℕ, 1 ≤ t ∧ shift s n t = m ∧ (s = true → t ≤ n) := by
      cases s
      · simp only [realLow, realHigh, Bool.false_eq_true, ↓reduceIte] at hmb
        have hnm : n ≤ m := by exact_mod_cast (show (n : ℝ) ≤ m by linarith)
        exact ⟨m - n, by omega, by simp only [shift, Bool.false_eq_true, ↓reduceIte]; omega, by simp⟩
      · simp only [realLow, realHigh, ↓reduceIte] at hmb
        have hmn : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ n by linarith)
        exact ⟨n - m, by omega, by simp only [shift, Bool.false_eq_true, ↓reduceIte]; omega, fun _ => Nat.sub_le _ _⟩
    obtain ⟨t, hpos, hrev, htn⟩ := exists_t
    have hrc := hcast t htn
    rw [hrev] at hrc
    rw [hrc] at htest
    have htst := (test_shift_eq s lc rc n lo hi t).mpr htest
    have th := (test_closed htst).2.trans hhi
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpos, Nat.le_floor th⟩, htst⟩, by simpa [hrev] using hc⟩, ?_, hrev⟩
    rw [hrev]
    exact hnz
  · intro t _ _
    rfl

theorem pointwise_wheel_of_grh (hg : GRHProp) :
    ∃ D : ℝ, 0 < D ∧ ∀ (z n : ℕ) (M h lo hi δ : ℝ) (s lc rc : Bool),
      16 ≤ M → 0 ≤ h → h ≤ M/10 → M-h/4 ≤ (n : ℝ) → (n : ℝ) ≤ M+h →
      Even n → 0 ≤ lo → lo ≤ hi → hi ≤ h → 1/M ≤ δ → δ ≤ 1/100 →
      (primorial z : ℝ) ≤ M/8 →
      let q := primorial z
      |(∑ t ∈ originalInterval h lo hi lc rc, (if t.Coprime q then (q:ℝ)/q.totient else 0) *
        wt (shift s n t)) - (hi-lo) * ((q : ℝ)/(q.totient : ℝ)^2 *
          (Nat.card {c : ZMod q // IsUnit c ∧ IsUnit ((n : ZMod q) - c)} : ℝ))| ≤
        q * (D * Real.sqrt M * Real.log M * (1+(hi-lo)/(M*δ)) + D*M*δ) := by
  obtain ⟨D,hD,hap⟩ := sharp_prime_ap_window hg
  refine ⟨D,hD,?_⟩
  intro z n M h lo hi δ s lc rc hM hh hhM hn1 hn2 hev hlo hlh hhi hδ hδ' hqM q
  letI : NeZero q := ⟨primorial_ne_zero z⟩
  have hn_real : 2 < (n:ℝ) := by linarith
  have hn : 2 < n := by exact_mod_cast hn_real
  have hw : wt n = 0 := by
    have hp : ¬ n.Prime := fun hp => (Nat.ne_of_gt hn) (hp.even_iff.mp hev)
    simp [wt, hp]
  have hzn : z ≤ primorial z := le_primorial_self
  have hzr : (z:ℝ) ≤ primorial z := by exact_mod_cast hzn
  have hhn : h ≤ (n:ℝ) := by linarith
  have hcap : (n:ℝ)+h ≤ 4*M := by linarith
  have hMp : 0 < M := by linarith
  have hδp : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hE : 0 ≤ D * Real.sqrt M * Real.log M * (1+(hi-lo)/(M*δ)) + D*M*δ := by
    have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hlen : 0 ≤ hi-lo := by linarith
    positivity
  have hlow : 3*M/4 ≤ realLow s n lo hi := by
    cases s <;> simp [realLow] <;> linarith
  have hhigh : realHigh s n lo hi ≤ 3*M/2 := by
    cases s <;> simp [realHigh] <;> linarith
  have hlen : realHigh s n lo hi - realLow s n lo hi = hi-lo := by
    cases s <;> simp [realHigh, realLow] <;> ring
  refine wheel_transfer z n (originalInterval h lo hi lc rc) s (hi-lo) _ ?_ ?_ hE ?_
  · intro t ht _
    have htest : testRange lo hi lc rc (t:ℝ) := (Finset.mem_filter.mp ht).2
    exact_mod_cast (test_closed htest).2.trans (hhi.trans hhn)
  · intro t ht
    have htest : testRange lo hi lc rc (t:ℝ) := (Finset.mem_filter.mp ht).2
    have htr := test_closed htest
    cases s
    · simp only [shift, Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast (show (z:ℝ) < (n:ℝ) + t by linarith)
    · have htn : t ≤ n := by exact_mod_cast (htr.2.trans (hhi.trans hhn))
      have hr : (z:ℝ) < (shift true n t : ℝ) := by
        rw [show shift true n t = n - t by rfl, Nat.cast_sub htn]
        linarith
      exact_mod_cast hr
  · intro c hc
    have hu := (Finset.mem_filter.mp hc).2.1
    have hv : c.val.Coprime q := by
      apply (ZMod.isUnit_iff_coprime c.val q).mp
      simpa using hu
    have ha := hap q c.val hv M (realLow s n lo hi) (realHigh s n lo hi) δ
      (leftFlag s lc rc) (rightFlag s lc rc) hM hlow hhigh
      (by linarith) (by linarith) hδ hδ' hqM
    rw [hlen, ZMod.natCast_zmod_val] at ha
    rw [actual_row_sum s lc rc q n M h lo hi c hlo hhi hhn hcap hw]
    exact ha

end

end KcNearPointInterval
