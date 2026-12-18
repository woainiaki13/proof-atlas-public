import SeparatedGMM.GridTraining
import SeparatedGMM.HaarRotation

/-! # Screening with the actual saved center and scale history -/

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix
namespace SeparatedGMM.SavedPhase
open PhaseRecovery
variable {k d r m n : ℕ}

/-- Reproject previously saved centers into the current rotation's tag coordinates. -/
def centers (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d) (past : List (Estimate (Vec d))) :=
  fun i : Fin past.length => PhysicalSplit.panel Q dim (past.get i).center.ofLp

def scales (past : List (Estimate (Vec d))) := fun i : Fin past.length => (past.get i).scale

def mask (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d) (past : List (Estimate (Vec d))) (b C e : ℝ) :=
  PhysicalMask.Mask.fromSaved (centers Q dim past) (scales past) b C e

theorem tagContraction (Q : PhysicalSplit.Rotation d) (orth : Q*Qᵀ=1)
    (dim : (r+r)+m≤d) (x y : Vec d) :
    Screen.radius (PhysicalSplit.panel Q dim x.ofLp) (PhysicalSplit.panel Q dim y.ofLp) ≤ dist x y := by
  let w := y.ofLp-x.ofLp
  let f : Fin m ↪ Fin d := (Fin.natAddEmb (r+r)).trans (Fin.castLEEmb dim)
  have each (i : Fin m) : PhysicalSplit.panel Q dim y.ofLp i-PhysicalSplit.panel Q dim x.ofLp i =
      (Q*ᵥw) (f i) := by simp only [w,Matrix.mulVec_sub]; rfl
  have part : (∑ i : Fin m, (Q*ᵥw) (f i)^2) ≤ ∑ j : Fin d, (Q*ᵥw) j^2 := by
    rw [←Finset.sum_map Finset.univ f (fun j => (Q*ᵥw) j^2)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg _)
  have energy := HaarRotation.orthogonalEnergy Q orth w
  simp only [RotationTail.energy,Screen.sqDistance,Pi.zero_apply,sub_zero] at energy
  have same : Screen.sqDistance (PhysicalSplit.panel Q dim x.ofLp) (PhysicalSplit.panel Q dim y.ofLp) =
      ∑ i : Fin m, (Q*ᵥw) (f i)^2 := by simp only [Screen.sqDistance,each]
  rw [Screen.radius,same]
  apply (Real.sqrt_le_left dist_nonneg).2
  rw [dist_comm,dist_eq_norm,EuclideanSpace.norm_sq_eq]
  simpa [w,Real.norm_eq_abs,sq_abs] using part.trans_eq energy

def band (first e : ℝ) (j : ℕ) := first*(1+e)^j
def target (p : Parameters k d) (first e : ℝ) (j : ℕ) (i : Fin k) :=
  band first e j ≤ p.scale i ∧ (p.scale i:ℝ) ≤ band first e j*(1+e)

/-- A bracketed component below the current lower cutoff already had its target phase. -/
theorem earlier (p : Parameters k d) {first e C : ℝ} {j : ℕ}
    (positive : 0<first) (he : 0≤e) (hC : 0≤C) (i : Fin k) (bracket : first≤p.scale i)
    (low : (p.scale i:ℝ)<band first e j*(1-Screen.lowerSlack C*e)) :
    ∃ l<j, target p first e l i := by
  have hslack : 0≤Screen.lowerSlack C := by unfold Screen.lowerSlack Screen.activeSlack Screen.radiusSlack; positivity
  have hb : 0 ≤ band first e j := by unfold band; positivity
  have near := low.trans_le (mul_le_of_le_one_right hb (by nlinarith only [mul_nonneg hslack he] :
    1-Screen.lowerSlack C*e≤1))
  cases j with
  | zero => simp [band] at near; linarith
  | succ j => exact grid_coverage j first (1+e) _ bracket near.le

/-- On a valid prefix, the mask queried by the next phase satisfies its
complete physical screening contract, including coverage after activation. -/
theorem good (p : Parameters k d) (Q : PhysicalSplit.Rotation d) (orth : Q*Qᵀ=1) (dim : (r+r)+m≤d)
    (past : List (Estimate (Vec d))) (j : ℕ) {first C e a err : ℝ}
    (positive : 0<first) (hC : 0≤C) (he : 0<e) (he' : e≤1/2) (small : C*e≤1/4)
    (tagDim : Real.sqrt n ≤ 2*e*Real.sqrt m) (centerBudget : a≤C*Real.sqrt n) (scaleBudget : err≤C*e)
    (bracket : ∀ i, first≤p.scale i)
    (inv : Invariant (fun i => WithLp.toLp 2 (p.center i)) (fun i => (p.scale i:ℝ))
      (target p first e) a err j past) :
    (mask Q dim past (band first e j) C e).Good Q dim p n := by
  apply PhysicalMask.Mask.goodFromSaved _ _ _ _ _ _ orth hC (by unfold band; positivity) he he' small tagDim
  intro i low
  obtain ⟨x,hx,fit⟩ := inv.2 i (earlier p positive he.le hC i (bracket i) low)
  obtain ⟨f,rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨f,fit.2.trans (mul_le_mul_of_nonneg_right scaleBudget (p.scale i).coe_nonneg),?_⟩
  have h := (tagContraction Q orth dim (past.get f).center (WithLp.toLp 2 (p.center i))).trans fit.1
  apply h.trans
  calc _ ≤ C*Real.sqrt (n:ℝ)*(p.scale i:ℝ) := mul_le_mul_of_nonneg_right centerBudget (p.scale i).coe_nonneg
       _ = _ := by ring

end SeparatedGMM.SavedPhase
