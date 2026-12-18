import Conjectures.Goldbach.KcDeviationNearPointGrh.SingularBridge
import Conjectures.Goldbach.KcDeviationNearPointGrh.Reduction

namespace KcNearPointGrh

open KcNearPointWheel

noncomputable def exceeding {α : Type*} (I : Finset α) (f : α → ℝ) (a : ℝ) :
    Finset α := by
  classical
  exact I.filter fun x => a < f x

theorem finite_markov {α : Type*} (I : Finset α) (f : α → ℝ) {a : ℝ}
    (ha : 0 < a) (hf : ∀ x ∈ I, 0 ≤ f x) :
    ((exceeding I f a).card : ℝ) ≤ (∑ x ∈ I, f x) / a := by
  classical
  have hs : exceeding I f a ⊆ I := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  apply (le_div_iff₀ ha).2
  calc
    ((exceeding I f a).card : ℝ) * a = ∑ x ∈ exceeding I f a, a := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ exceeding I f a, f x := by
      apply Finset.sum_le_sum
      intro x hx
      exact (Finset.mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ I, f x := Finset.sum_le_sum_of_subset_of_nonneg hs fun x hx _ => hf x hx

theorem singular_tail_markov {I : Finset ℕ} {z : ℕ} {B : ℝ} (hz : 8 ≤ z)
    (hn : ∀ n ∈ I, 0 < n) (he : ∀ n ∈ I, Even n)
    (hmean : ∑ n ∈ I, S n * (sigmaZ z n + 1 / (z : ℝ)) ≤ B / (z : ℝ)) :
    ((exceeding I (fun n => |S n - SV z n|) ((z : ℝ) ^ (-(1 / 2 : ℝ)))).card : ℝ)
      ≤ 8 * B * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hzpos : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  let a := (z : ℝ) ^ (-(1 / 2 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos hzpos _
  have hright : a * a = (z : ℝ)⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_add hzpos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have horig : (∑ n ∈ I, |S n - SV z n|) ≤ 8 * B / (z : ℝ) := by
    calc
      (∑ n ∈ I, |S n - SV z n|) ≤ ∑ n ∈ I, 8 * (S n * (sigmaZ z n + 1 / (z : ℝ))) := by
        apply Finset.sum_le_sum
        intro n hnI
        have hsig : 0 ≤ sigmaZ z n := Finset.sum_nonneg fun _ _ => by positivity
        have hS : 0 ≤ S n := by
          rw [S_eq_two_C2_singular]
          exact mul_nonneg (mul_nonneg (by norm_num) C2_pos.le)
            (zero_le_one.trans (CentralSelberg.singular_one_le n))
        refine (abs_SV_sub_S_le hz (he n hnI) (hn n hnI)).1.trans ?_
        calc
          S n * (4 * sigmaZ z n + 8 / (z : ℝ))
              ≤ S n * (8 * sigmaZ z n + 8 / (z : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hS
          _ = 8 * (S n * (sigmaZ z n + 1 / (z : ℝ))) := by ring
      _ = 8 * (∑ n ∈ I, S n * (sigmaZ z n + 1 / (z : ℝ))) := by rw [Finset.mul_sum]
      _ ≤ 8 * B / (z : ℝ) := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hmean (by norm_num : (0 : ℝ) ≤ 8)
  refine (finite_markov I (fun n => |S n - SV z n|) ha fun n _ => abs_nonneg _).trans ?_
  have heq : (8 * B * a) * a = 8 * B / (z : ℝ) := by rw [mul_assoc, hright, div_eq_mul_inv]
  apply (div_le_iff₀ ha).2
  rw [heq]
  exact horig

theorem ordinary_singular_exceptions :
    ∃ M0 : ℝ, 16 ≤ M0 ∧ ∀ M h : ℝ, M0 ≤ M → Real.sqrt M ≤ h → h ≤ M / 10 →
      ∀ z : ℕ, 8 ≤ z → (z : ℝ) ≤ Real.log (3 * M) →
      let I := (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter Even
      ((exceeding I (fun n => |S n - SV z n|) ((z : ℝ) ^ (-(1 / 2 : ℝ)))).card : ℝ)
        ≤ 800 * Real.exp 18 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨M0, hM0, H⟩ := ordinary_singular_tail
  refine ⟨M0, hM0, ?_⟩
  intro M h hM hh hh' z hz hz'
  dsimp only
  let I := (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter Even
  have hn : ∀ n ∈ I, 0 < n := by
    intro n hn
    have hn' : Nat.ceil M ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hMc : 0 < Nat.ceil M := Nat.ceil_pos.mpr (by linarith)
    exact hMc.trans_le hn'
  have he : ∀ n ∈ I, Even n := fun n hn => (Finset.mem_filter.mp hn).2
  have hmarkov := singular_tail_markov hz hn he (H M h hM hh hh' z hz hz')
  convert hmarkov using 1; ring

end KcNearPointGrh
namespace KcNearPointGrh

open KcNearPointWheel

noncomputable def wheelSum (z n : ℕ) (T : Finset ℕ) (s : Bool) : ℝ :=
  ∑ t ∈ T, betaV z t * w (if s then n - t else n + t)

noncomputable def trueSum (n : ℕ) (T : Finset ℕ) (s : Bool) : ℝ :=
  ∑ t ∈ T, w t * w (if s then n - t else n + t)

noncomputable def targetEven (M h : ℝ) : Finset ℕ :=
  (Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter Even

noncomputable def wheelComparisonBad (M h A : ℝ) (z : ℕ) : Finset ℕ := by
  classical
  exact (targetEven M h).filter (fun n => ∃ (lo hi : ℝ) (lc rc s : Bool),
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
    let T := KcNearPointGRH.smallPrimes h lo hi lc rc
    A < |trueSum n T s - wheelSum z n T s|)

theorem ordinary_deviation_union {M h A P : ℝ} {z : ℕ}
    (hAP : ∀ n ∈ targetEven M h, ∀ (lo hi : ℝ) (lc rc s : Bool),
      0 ≤ lo → lo ≤ hi → hi ≤ h →
      |wheelSum z n (KcNearPointGRH.smallPrimes h lo hi lc rc) s - (hi - lo) * SV z n| ≤ P) :
    let a := (z : ℝ) ^ (-(1 / 2 : ℝ))
    ((KcNearPointGRH.integerExceptions M h (A + P + h * a)).card : ℝ) ≤
      (wheelComparisonBad M h A z).card +
        (exceeding (targetEven M h) (fun n => |S n - SV z n|) a).card := by
  classical
  dsimp only
  let a := (z : ℝ) ^ (-(1 / 2 : ℝ))
  let B := wheelComparisonBad M h A z
  let Q := exceeding (targetEven M h) (fun n => |S n - SV z n|) a
  change ((KcNearPointGRH.integerExceptions M h (A + P + h * a)).card : ℝ) ≤ B.card + Q.card
  have hsubset : KcNearPointGRH.integerExceptions M h (A + P + h * a) ⊆ B ∪ Q := by
    intro n hn
    simp only [KcNearPointGRH.integerExceptions, Finset.mem_filter] at hn
    have hnI : n ∈ targetEven M h := Finset.mem_filter.mpr ⟨hn.1, hn.2.1⟩
    by_contra hnot
    have hB : n ∉ B := fun hh => hnot (Finset.mem_union_left _ hh)
    have hQ : n ∉ Q := fun hh => hnot (Finset.mem_union_right _ hh)
    have hsing : |S n - SV z n| ≤ a :=
      le_of_not_gt fun hh => hQ (Finset.mem_filter.mpr ⟨hnI, hh⟩)
    obtain ⟨lo, hi, lc, rc, h0, hl, hh, hdev⟩ := hn.2.2
    let T := KcNearPointGRH.smallPrimes h lo hi lc rc
    have hlen0 : 0 ≤ hi - lo := sub_nonneg.mpr hl
    have hlen : hi - lo ≤ h := by linarith
    have ha0 : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hfinal (s : Bool) : |trueSum n T s - (hi - lo) * S n| ≤ A + P + h * a := by
      have hwb : |trueSum n T s - wheelSum z n T s| ≤ A :=
        le_of_not_gt fun hlt => hB (Finset.mem_filter.mpr
          ⟨hnI, ⟨lo, hi, lc, rc, s, h0, hl, hh, hlt⟩⟩)
      have hap := hAP n hnI lo hi lc rc s h0 hl hh
      change |wheelSum z n T s - (hi - lo) * SV z n| ≤ P at hap
      have htail : |(hi - lo) * (SV z n - S n)| ≤ h * a := by
        rw [abs_mul, abs_of_nonneg hlen0, abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left hsing hlen0).trans (mul_le_mul_of_nonneg_right hlen ha0)
      have heq : trueSum n T s - (hi - lo) * S n =
          ((trueSum n T s - wheelSum z n T s) +
            (wheelSum z n T s - (hi - lo) * SV z n)) + (hi - lo) * (SV z n - S n) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hwb hap)) htail)
    rcases hdev with hminus | hplus
    · exact (not_lt_of_ge (hfinal true)) hminus
    · exact (not_lt_of_ge (hfinal false)) hplus
  exact_mod_cast (Finset.card_le_card hsubset).trans (Finset.card_union_le B Q)


theorem ordinary_deviation_of_wheel :
    ∃ M0 : ℝ, 16 ≤ M0 ∧ ∀ M h : ℝ, M0 ≤ M → Real.sqrt M ≤ h → h ≤ M / 10 →
      ∀ z : ℕ, 8 ≤ z → (z : ℝ) ≤ Real.log (3 * M) → ∀ A P : ℝ,
      (∀ n ∈ targetEven M h, ∀ (lo hi : ℝ) (lc rc s : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
        |wheelSum z n (KcNearPointGRH.smallPrimes h lo hi lc rc) s - (hi - lo) * SV z n| ≤ P) →
      ((KcNearPointGRH.integerExceptions M h
        (A + P + h * (z : ℝ) ^ (-(1 / 2 : ℝ)))).card : ℝ) ≤
        (wheelComparisonBad M h A z).card + 800 * Real.exp 18 * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨M0, hM0, H⟩ := ordinary_singular_exceptions
  refine ⟨M0, hM0, ?_⟩
  intro M h hM hh hh' z hz hz' A P hAP
  refine (ordinary_deviation_union hAP).trans ?_
  apply add_le_add_right
  simpa only [targetEven] using H M h hM hh hh' z hz hz'

end KcNearPointGrh