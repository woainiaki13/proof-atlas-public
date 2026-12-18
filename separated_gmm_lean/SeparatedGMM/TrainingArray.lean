import SeparatedGMM.MachineFeatureEval
import SeparatedGMM.MachineBilinearCell

/-! Exact flat-array specification for training: previous compact coordinates
are tensored with the view, clipped radially, and used in the symmetric
empirical cross-Gram. Null observation rows contribute zero. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.TrainingArray
open RecursiveTraining Training JacobiLoop Capture TensorProgram TensorPacked

def ix {r h} (hd : 2≤r*h) : Idx (r*h-2) ≃ Fin (r*h) :=
  finSumFinEquiv.trans (finCongr (by omega))
def flattenFeature {r h} (w : Fin r → ℂ) (z : Fin h → ℂ) (i : Fin (r*h)) :=
  w (finProdFinEquiv.symm i).1*z (finProdFinEquiv.symm i).2

theorem compact {r j h} (f : Features r j h) (hd : 2≤r*h) (w : V (Fin r)) (i : Idx (r*h-2)) :
    compactFeature f hd w i=flattenFeature w (f.eval w) (ix hd i) := rfl

def magnitude {m} (x : Fin m → ℂ) := Real.sqrt (∑ i, ‖x i‖^2)
def gain {m} (H : ℝ) (v : Fin m → ℂ) := if magnitude v≤H then 1 else H/magnitude v

theorem gainEq {I m} [Fintype I] (e : I ≃ Fin m) (H : ℝ) (x : V I) (z : Fin m → ℂ)
    (same : ∀ i,x i=z (e i)) (i : I) : Clipping.clip H x i=(gain H z:ℝ) • z (e i) := by
  have norm : ‖x‖=magnitude z := by
    rw [magnitude,←e.sum_comp (fun a=>‖z a‖^2),←Real.sqrt_sq (norm_nonneg x),EuclideanSpace.norm_sq_eq]
    simp only [same]
  unfold Clipping.clip gain
  by_cases ok : magnitude z≤H
  · simp [norm,ok,same]
  · simp [norm,ok,same]

def gramValue (a b c d : ℂ) (g : ℝ) := g • (a*conj d+b*conj c)

def sampleEntry {r h} (H : ℝ) (v : V (Fin r) → Fin h → ℂ) (row : TrainingViews.View r) (i j : Fin (r*h)) : ℂ :=
  match row with
  | none=>0
  | some (w,z)=>
    let x := flattenFeature w (v w)
    let y := flattenFeature z (v z)
    gramValue (x i) (y i) (x j) (y j) ((1/2)*gain H x*gain H y)

theorem rowEq {r j h} (f : Features r j h) (hd : 2≤r*h) (H : ℝ) (row : TrainingViews.View r) (i j' : Idx (r*h-2)) :
    TrainingViews.featureGram (compactFeature f hd) H row (i,j')=sampleEntry H (fun w=>f.eval w) row (ix hd i) (ix hd j') := by
  rcases row with _|⟨w,z⟩
  · rfl
  let x := flattenFeature w (f.eval w)
  let y := flattenFeature z (f.eval z)
  have a := gainEq (ix hd) H (compactFeature f hd w) x (compact f hd w)
  have b := gainEq (ix hd) H (compactFeature f hd z) y (compact f hd z)
  change (1/2:ℝ) • (Clipping.clip H (compactFeature f hd w) i*conj (Clipping.clip H (compactFeature f hd z) j')+
    Clipping.clip H (compactFeature f hd z) i*conj (Clipping.clip H (compactFeature f hd w) j'))=gramValue _ _ _ _ _
  rw [a,b,a,b]
  change _=gramValue (x _) (y _) (x _) (y _) ((1/2)*gain H x*gain H y)
  simp [gramValue,Complex.real_smul]
  ring

theorem covarianceEq {r j h N} (f : Features r j h) (hd : 2≤r*h) (c : Schedule) (t : Batch r N) (i v : Idx (r*h-2)) :
    asMatrix (covariance f hd c t) i v=(N:ℝ)⁻¹ • ∑ a,sampleEntry c.clip (fun w=>f.eval w) (t a) (ix hd i) (ix hd v) := by
  change ((N:ℝ)⁻¹ • ∑ a,TrainingViews.featureGram (compactFeature f hd) c.clip (t a) : V (_ × _)) (i,v)=_
  let F := fun a=>TrainingViews.featureGram (compactFeature f hd) c.clip (t a)
  have ev : (∑ a,F a) (i,v)=∑ a,F a (i,v) :=
    map_sum (PiLp.proj (𝕜:=ℂ) 2 (fun _ : Idx (r*h-2) × Idx (r*h-2)=>ℂ) (i,v)) F Finset.univ
  simp only [PiLp.smul_apply]
  rw [show (∑ a,TrainingViews.featureGram (compactFeature f hd) c.clip (t a)) (i,v)=_ from ev]
  simp [F,rowEq]

theorem packedCoord {r h j N} (c : Schedule) (t : Fin j → Batch r N) (w : V (Fin r))
    (eq : h=(run c j t).1) (hi : h≤c.width+1) (z : Fin h) :
    evaluate (trained c t) w (z.castLE hi)=(run c j t).2.eval w (Fin.cast eq z) := by
  rw [MachineFeatureEval.trainedCoordinates]
  unfold pad
  split
  · rfl
  · rename_i hbad; exact False.elim (hbad (eq ▸ z.isLt))

end SeparatedGMM.TrainingArray
