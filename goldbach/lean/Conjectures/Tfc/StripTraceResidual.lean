import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Tfc.StripTraceResidual : (by
    classical
    exact
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (A T : X ≃L[ℝ] X)
      (b ψ : X →L[ℝ] ℝ) (y v₀ v : X) (δ ν : ℝ),
    ‖T.toContinuousLinearMap - A.toContinuousLinearMap‖ ≤ δ → ‖v - v₀‖ ≤ ν →
    let C := ‖A.symm.toContinuousLinearMap‖;
    C * δ < 1 →
    let e := v₀ - A y;
    let h := ν + δ * ‖y‖;
    let σ := b y + ψ e;
    let E := ‖ψ‖ * h + (‖b - ψ.comp A.toContinuousLinearMap‖ + ‖ψ‖ * δ) *
      (C * (‖e‖ + h) / (1 - C * δ));
    |b (T.symm v) - σ| ≤ E) := by
  intro X _ _ A T b ψ y v₀ v δ ν hδ hν C hC e h σ E
  let x := T.symm v
  let w := x - y
  let D := T.toContinuousLinearMap - A.toContinuousLinearMap
  let B := b - ψ.comp A.toContinuousLinearMap
  have hd : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hc : 0 ≤ C := norm_nonneg _
  have hw : ‖A w - e‖ ≤ h + δ * ‖w‖ := by
    have hq : A w - e = (v - v₀) - D x := by
      change A (x - y) - (v₀ - A y) = (v - v₀) - (T x - A x)
      rw [map_sub, show T x = v from T.apply_symm_apply v]
      abel
    have hx : ‖x‖ ≤ ‖w‖ + ‖y‖ := by
      simpa only [w, sub_add_cancel] using norm_add_le w y
    rw [hq]
    calc
      _ ≤ ‖v - v₀‖ + ‖D x‖ := norm_sub_le _ _
      _ ≤ ν + δ * (‖w‖ + ‖y‖) := add_le_add hν
        ((D.le_opNorm x).trans (mul_le_mul hδ hx (norm_nonneg _) hd))
      _ = h + δ * ‖w‖ := by unfold h; ring
  have hw' : ‖w‖ ≤ C * (‖e‖ + h) / (1 - C * δ) := by
    have ha : ‖A w‖ ≤ h + δ * ‖w‖ + ‖e‖ := by
      simpa only [sub_add_cancel] using
        (norm_add_le (A w - e) e).trans (add_le_add hw (le_refl ‖e‖))
    have h₁ : ‖w‖ ≤ C * ‖A w‖ := by
      have h₀ : ‖A.symm (A w)‖ ≤ C * ‖A w‖ :=
        A.symm.toContinuousLinearMap.le_opNorm (A w)
      rwa [A.symm_apply_apply] at h₀
    apply (le_div_iff₀ (sub_pos.mpr hC)).mpr
    linarith only [h₁, mul_le_mul_of_nonneg_left ha hc]
  have he : b (T.symm v) - σ = B w + ψ (A w - e) := by
    change b x - (b y + ψ e) = (b w - ψ (A w)) + ψ (A w - e)
    rw [map_sub ψ (A w) e, show b w = b x - b y from map_sub b x y]
    ring
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖B w‖ + ‖ψ (A w - e)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖w‖ + ‖ψ‖ * (h + δ * ‖w‖) := add_le_add
      (B.le_opNorm _) ((ψ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
    _ = ‖ψ‖ * h + (‖B‖ + ‖ψ‖ * δ) * ‖w‖ := by ring
    _ ≤ E := add_le_add le_rfl (mul_le_mul_of_nonneg_left hw'
      (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hd)))
