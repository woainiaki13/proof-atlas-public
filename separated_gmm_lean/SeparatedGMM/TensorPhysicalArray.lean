import SeparatedGMM.TensorPacked
import SeparatedGMM.PhysicalGrid

/-! Exact real-array formulas used by the observable screen, scaled physical
training reader, and grid of compact test scores. The physical reader never
inspects either latent label in its coupled representation. -/
noncomputable section
namespace SeparatedGMM.TensorPhysicalArray
open PhysicalSplit PhysicalEdge Training Capture RecursiveTraining

def dot {n} (a b : Fin n → ℝ) := ∑ j, a j*b j

def rotated {d} (Q : Rotation d) (x : Point d) := fun i => dot (Q i) x

def panelRows {d r m} (h : (r+r)+m≤d) (y : Point d) : Point m :=
  fun i=>(y ((Fin.natAdd (r+r) i).castLE h))

def signalRows {d r m} (h : (r+r)+m≤d) (y : Point d) (i : Fin r) : ℂ :=
  ⟨y ((Fin.castAdd m (Fin.castAdd r i)).castLE h),y ((Fin.castAdd m (Fin.natAdd r i)).castLE h)⟩

def signalDiff {d r m} (h : (r+r)+m≤d) (a b : Point d) (i : Fin r) :=
  signalRows h a i - signalRows h b i

def radii {m H} (M : PhysicalMask.Mask m H) (f : Fin H) :=
  M.s f*Real.sqrt m*(1+Screen.radiusSlack M.C*M.e)

def pairLimit {m H} (M : PhysicalMask.Mask m H) := Real.sqrt 2*M.b*Real.sqrt m*(1+3*M.e)

def dist {m} (a b : Point m) := Real.sqrt (∑ i, (b i-a i)^2)

def mask {m H} (M : PhysicalMask.Mask m H) (a b : Point m) :=
  (List.finRange H).all (fun i=>decide (radii M i<dist (M.c i) a) && decide (radii M i<dist (M.c i) b))
    && decide (dist b a≤pairLimit M)

theorem maskEq {d r m H} (M : PhysicalMask.Mask m H) (Q : Rotation d) (h : (r+r)+m≤d) (row : Point d × Point d) :
    mask M (panelRows h (rotated Q row.1)) (panelRows h (rotated Q row.2))=M.screen Q h row := by
  apply Bool.eq_iff_iff.mpr
  rw [M.screenTrue]
  let a := panel Q h row.1
  let b := panel Q h row.2
  change mask M a b ↔ (a,b) ∈ M.passSet
  simp [mask,PhysicalMask.Mask.passSet,Screen.passes,Screen.deletionSet,List.all_eq_true,
    radii,pairLimit,dist,Screen.radius,Screen.sqDistance,forall_and,and_assoc]

def views {r} (S g : ℝ) (z : Fin r → ℂ) (aux : Point (r+r)) :
    (Fin r → ℂ) × (Fin r → ℂ) :=
  (fun i => (S⁻¹:ℝ) • (z i+g • (⟨aux (Fin.castAdd r i),aux (Fin.natAdd r i)⟩:ℂ)),
   fun i => (S⁻¹:ℝ) • (z i-g • (⟨aux (Fin.castAdd r i),aux (Fin.natAdd r i)⟩:ℂ)))

def atScale {d r m H J : ℕ} (M : PhysicalMask.Mask m H) (Q : Rotation d) (h : (r+r)+m≤d)
    (base : ℝ) (a : Fin (J+1)) (x y : Point d) (aux : Point (r+r)) : TrainingViews.View r :=
  let vx := rotated Q x
  let vy := rotated Q y
  if mask M (panelRows h vx) (panelRows h vy) then
    let q := views (grid base a) (Real.sqrt (PhysicalGrid.variance M:ℝ)) (signalDiff h vx vy) aux
    some (WithLp.toLp 2 q.1,WithLp.toLp 2 q.2)
  else none

theorem atScaleEq {k d r m H J : ℕ} (M : PhysicalMask.Mask m H) (Q : Rotation d) (h : (r+r)+m≤d)
    (base : ℝ) (a : Fin (J+1)) (row : PhysicalViews.Row k d r) :
    PhysicalGrid.atScale M Q h base a row=atScale M Q h base a row.1.1.2 row.1.2.2 row.2 := by
  unfold PhysicalGrid.atScale PhysicalViews.observe atScale
  dsimp only
  rw [maskEq M Q h (row.1.1.2,row.1.2.2)]
  rfl

def test {d r m H J n N : ℕ} {X : Type*} (c : Schedule) (read : Fin (J+1) → X → TrainingViews.View r)
    (Q : Rotation d) (h : (r+r)+m≤d) (M : PhysicalMask.Mask m H) (base : ℝ) (t : GridTraining.Tape X n N)
    (row : Point d × Point d) :=
  let vx := rotated Q row.1
  let vy := rotated Q row.2
  let z := signalDiff h vx vy
  mask M (panelRows h vx) (panelRows h vy) && decide (Real.sqrt (∑ i, ‖z i‖^2)≤normCut M.b d n) &&
    (List.finRange (J+1)).all (fun a =>
      decide ((∑ b, ‖TensorPacked.evaluate (TensorPacked.trained c (GridTraining.readTape (read a) t))
        (fun i=>(grid base a:ℂ)⁻¹*z i) b‖^2)<(1/4:ℝ)^n/4))

theorem testEq {d r m H J n N : ℕ} {X : Type*} (c : Schedule) (read : Fin (J+1) → X → TrainingViews.View r)
    (Q : Rotation d) (h : (r+r)+m≤d) (M : PhysicalMask.Mask m H) (base : ℝ) (t : GridTraining.Tape X n N)
    (row : Point d × Point d) :
    GridTraining.test c read Q h M base t row=test c read Q h M base t row := by
  unfold GridTraining.test test EdgePanel.boundedTest
  dsimp only
  rw [maskEq M Q h row]
  have norm : ‖observedSignal Q h row‖=Real.sqrt (∑ i,‖signalDiff h (rotated Q row.1) (rotated Q row.2) i‖^2) := by
    change ‖observedSignal Q h row‖=Real.sqrt (∑ i, ‖observedSignal Q h row i‖^2)
    rw [←EuclideanSpace.norm_sq_eq (observedSignal Q h row),Real.sqrt_sq (norm_nonneg _)]
  rw [norm]
  simp only [TensorPacked.scoreEq]
  rfl

end SeparatedGMM.TensorPhysicalArray
