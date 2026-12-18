import Conjectures.Goldbach.KcDeviationNearPointGrh.Reduction

namespace KcNearPointGRH

def WindowEstimate (c D M₀ : ℝ) : Prop :=
  ∀ (M h : ℝ), M₀ ≤ M → Real.sqrt M * Real.log M ≤ h → h ≤ M / 10 →
    Real.exp 64 ≤ scale M h →
    let z : ℝ := cutoff M h
    ((integerExceptions M h (D * h * z ^ (-c))).card : ℝ) ≤ D * z ^ (-c) * h

def ShiftEstimate (d : ℕ) (c D M₀ : ℝ) : Prop :=
  ∀ (M : ℕ), M₀ ≤ (M : ℝ) → Even M → ∀ h : ℝ,
    Real.sqrt (M : ℝ) * Real.log (M : ℝ) ≤ h → h ≤ (M : ℝ) / 10 →
    Real.exp 64 ≤ scale M h →
    let z : ℝ := cutoff M h
    let Y := shiftParameter d h
    ((primeExceptions d M h (D * h * z ^ (-c))).card : ℝ) ≤ D * z ^ (-c) * Y / Real.log Y

def CompletedEstimate (d : ℕ) (c C : ℝ) : Prop :=
  ∀ (M h : ℝ), C ≤ M → Real.sqrt M * Real.log M ≤ h → h ≤ M / 10 →
    ((integerExceptions M h (C * h * factor M h c)).card : ℝ) ≤ C * factor M h c * h ∧
    (∀ (M' : ℕ), C ≤ (M' : ℝ) → Even M' → ∀ h' : ℝ,
      Real.sqrt (M' : ℝ) * Real.log (M' : ℝ) ≤ h' → h' ≤ (M' : ℝ) / 10 →
      let Y := shiftParameter d h'
      ((primeExceptions d M' h' (C * h' * factor M' h' c)).card : ℝ) ≤
        C * factor M' h' c * Y / Real.log Y)

private theorem interval_bad_antitone {h A B : ℝ} {n m : ℕ}
    (hAB : A ≤ B) (hbad : badInterval h B n m) : badInterval h A n m := by
  obtain ⟨lo,hi,lc,rc,h0,h1,h2,hd⟩ := hbad
  exact ⟨lo,hi,lc,rc,h0,h1,h2,hd.imp (lt_of_le_of_lt hAB) (lt_of_le_of_lt hAB)⟩

private theorem window_bad_antitone {M h A B : ℝ} (hAB : A ≤ B) :
    integerExceptions M h B ⊆ integerExceptions M h A := by
  intro n hn
  simp only [integerExceptions, Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1, interval_bad_antitone hAB hn.2.2⟩

private theorem shift_bad_antitone {d M : ℕ} {h A B : ℝ} (hAB : A ≤ B) :
    primeExceptions d M h B ⊆ primeExceptions d M h A := by
  intro n hn
  simp only [primeExceptions, Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, interval_bad_antitone hAB hn.2⟩

private theorem scale_weight_monotone {c c₀ D₀ D z : ℝ} (hz : 1 ≤ z)
    (hc : c ≤ c₀) (hD₀ : 0 ≤ D₀) (hD : D₀ ≤ D) :
    D₀ * z ^ (-c₀) ≤ D * z ^ (-c) := by
  exact mul_le_mul hD (Real.rpow_le_rpow_of_exponent_le hz (neg_le_neg hc))
    (Real.rpow_nonneg (by linarith) _) (hD₀.trans hD)

private theorem cutoff_one_le {M h : ℝ} (hψ : Real.exp 64 ≤ scale M h) :
    (1 : ℝ) ≤ (cutoff M h : ℝ) := by
  have h8 : 8 ≤ cutoff M h := (wheel_cutoff hψ).1
  exact_mod_cast (show 1 ≤ cutoff M h by omega)

theorem assemble_mixed {d : ℕ} (hd : 0 < d) {cW cS DW DS MW MS : ℝ}
    (hcW : 0 < cW) (hcS : 0 < cS) (hDW : 0 ≤ DW) (hDS : 0 ≤ DS)
    (hWindow : WindowEstimate cW DW MW) (hShifts : ShiftEstimate d cS DS MS) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ CompletedEstimate d c C := by
  let c := min cW cS
  let D := max DW DS
  let A := (2 * (2 : ℝ) ^ ((d : ℝ) + 3)) ^ (2 : ℕ)
  let M₀ := max (max MW MS) (max (Real.exp 2) A)
  have hc : 0 < c := lt_min hcW hcS
  have hD : 0 ≤ D := hDW.trans (le_max_left _ _)
  have hMW : MW ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hMS : MS ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hMexp : Real.exp 2 ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hMA : A ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hM₀ : 0 ≤ M₀ := (Real.exp_pos _).le.trans hMexp
  have hh0 {M h : ℝ} (hM : M₀ ≤ M) (hh : Real.sqrt M * Real.log M ≤ h) : 0 ≤ h := by
    have hMp : 0 < M := (Real.exp_pos _).trans_le (hMexp.trans hM)
    have hlog : 2 ≤ Real.log M := (Real.le_log_iff_exp_le hMp).2 (hMexp.trans hM)
    exact (mul_nonneg (Real.sqrt_nonneg M) (by linarith)).trans hh
  have hW : WindowEstimate c D M₀ := by
    intro M h hM hh hh' hψ
    let z : ℝ := cutoff M h
    have hW' := hWindow M h (hMW.trans hM) hh hh' hψ
    have hle : DW * z ^ (-cW) ≤ D * z ^ (-c) :=
      scale_weight_monotone (cutoff_one_le hψ) (min_le_left _ _) hDW (le_max_left _ _)
    have hTh : DW * h * z ^ (-cW) ≤ D * h * z ^ (-c) := by
      simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hle (hh0 hM hh)
    have hs : ((integerExceptions M h (D * h * z ^ (-c))).card : ℝ) ≤
        (integerExceptions M h (DW * h * z ^ (-cW))).card := by
      exact_mod_cast Finset.card_le_card (window_bad_antitone hTh)
    exact hs.trans (hW'.trans (mul_le_mul_of_nonneg_right hle (hh0 hM hh)))
  have hS : ShiftEstimate d c D M₀ := by
    intro M hM he h hh hh' hψ
    let z : ℝ := cutoff M h
    let Y := shiftParameter d h
    have hY : 1 < Y := shift_parameter_gt_one hd (hMexp.trans hM) (hMA.trans hM) hh
    have hS' := hShifts M (hMS.trans hM) he h hh hh' hψ
    have hle : DS * z ^ (-cS) ≤ D * z ^ (-c) :=
      scale_weight_monotone (cutoff_one_le hψ) (min_le_right _ _) hDS (le_max_right _ _)
    have hTh : DS * h * z ^ (-cS) ≤ D * h * z ^ (-c) := by
      simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hle (hh0 hM hh)
    have hs : ((primeExceptions d M h (D * h * z ^ (-c))).card : ℝ) ≤
        (primeExceptions d M h (DS * h * z ^ (-cS))).card := by
      exact_mod_cast Finset.card_le_card (shift_bad_antitone hTh)
    have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ Y))
      (Real.log_pos hY).le
    exact hs.trans (hS'.trans hb)
  obtain ⟨C,hC,hFinal⟩ := assemble hd hc hD hM₀ hW hS
  exact ⟨c,C,hc,hC,hFinal⟩

end KcNearPointGRH
namespace KcNearPointGRH

theorem frozen_of_large_scale_estimates
    (hWindow : ∃ c D M₀ : ℝ, 0 < c ∧ 0 ≤ D ∧ WindowEstimate c D M₀)
    (hShifts : ∀ d : ℕ, 2 ≤ d → ∃ c D M₀ : ℝ, 0 < c ∧ 0 ≤ D ∧ ShiftEstimate d c D M₀) :
    (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ d : ℕ, 2 ≤ d → ∃ (c C : ℝ), 0 < c ∧ 1 ≤ C ∧ ∀ (M h : ℝ), C ≤ M → Real.sqrt M * Real.log M ≤ h → h ≤ M / 10 → let E := 1 / Real.log (2 + min (h / (Real.sqrt M * Real.log M)) (Real.log h)); let err := C * h * E ^ c; let frac := C * E ^ c; ((((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n : ℕ => Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > err ∨ |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > err)))).card : ℝ) ≤ frac * h ∧ (∀ (M' : ℕ), C ≤ (M' : ℝ) → Even M' → ∀ h' : ℝ, Real.sqrt (M' : ℝ) * Real.log (M' : ℝ) ≤ h' → h' ≤ (M' : ℝ) / 10 → let E' := 1 / Real.log (2 + min (h' / (Real.sqrt (M' : ℝ) * Real.log (M' : ℝ))) (Real.log h')); let err' := C * h' * E' ^ c; let frac' := C * E' ^ c; let Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h') ^ (1 / (d : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h' ∧ (let TS := ((Finset.Icc 1 (Nat.floor h')).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (let n : ℤ := (M' : ℤ) - 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat - t)) - (hi - lo) * S n.toNat| > err') ∨ (let n : ℤ := (M' : ℤ) + 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat + t)) - (hi - lo) * S n.toNat| > err')))).card : ℝ) ≤ frac' * Y / Real.log Y))) := by
  change ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ CompletedEstimate d c C
  intro d hd
  obtain ⟨cW,DW,MW,hcW,hDW,hW⟩ := hWindow
  obtain ⟨cS,DS,MS,hcS,hDS,hS⟩ := hShifts d hd
  exact assemble_mixed (by omega) hcW hcS hDW hDS hW hS

end KcNearPointGRH
