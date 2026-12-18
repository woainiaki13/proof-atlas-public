import SeparatedGMM.Eigenbasis
import SeparatedGMM.Training
import SeparatedGMM.TensorTesting
import SeparatedGMM.TapeLayout

/-! Fixed-rotation splitting of a pair of independent spherical components.
The first 2r rotated coordinates are viewed as r complex coordinates. The next m
coordinates are available to the screen; all remaining coordinates can be discarded. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix
namespace SeparatedGMM.PhysicalSplit

variable {d r m : ℕ}
abbrev Rotation (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def rawSignal (Q : Rotation d) (h : (r+r)+m ≤ d) (x : Point d) : Point (r+r) :=
  fun i => (Q *ᵥ x) ((Fin.castAdd m i).castLE h)

def panel (Q : Rotation d) (h : (r+r)+m ≤ d) (x : Point d) : Point m :=
  fun j => (Q *ᵥ x) ((Fin.natAdd (r+r) j).castLE h)

def chart (r : ℕ) (y : Point (r+r)) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 (Training.complexCoords r y)

def signal (Q : Rotation d) (h : (r+r)+m ≤ d) (x : Point d) : EuclideanSpace ℂ (Fin r) :=
  chart r (rawSignal Q h x)

theorem chartRe (y : Point (r+r)) (i : Fin r) : (chart r y i).re = y (Fin.castAdd r i) := rfl
theorem chartIm (y : Point (r+r)) (i : Fin r) : (chart r y i).im = y (Fin.natAdd r i) := rfl

theorem chartNormSq (r : ℕ) (y : Point (r+r)) :
    ‖WithLp.toLp 2 (Training.complexCoords r y)‖^2 = Screen.sqDistance 0 y := by
  change ‖chart r y‖^2 = _
  rw [EuclideanSpace.norm_sq_eq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, chartRe, chartIm,
    Screen.sqDistance, Pi.zero_apply,sub_zero,Finset.sum_add_distrib]
  rw [Fin.sum_univ_add]; simp [sq]

theorem mchart (r : ℕ) : Measurable (chart r) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Training.complexCoords r).measurable

theorem mshift (u : EuclideanSpace ℂ (Fin r)) (s : ℝ) : Measurable (TensorTesting.shifted u s) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda; intro i
  exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))

theorem mrotate (Q : Rotation d) : Measurable (Q.mulVec) := by
  unfold Matrix.mulVec dotProduct; fun_prop

/-- Orthogonal invariance of one column follows from joint invariance of the
row-major Gaussian matrix even in dimension zero. -/
theorem standardRotation (Q : Rotation d) (hQ : Q*Qᵀ=1) :
    MeasurePreserving Q.mulVec (Screen.gaussianPanel d) (Screen.gaussianPanel d) := by
  let N := gaussianReal 0 1
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have eLaw := measurePreserving_funUnique N (Fin 1)
  have put := measurePreserving_pi (fun _ : Fin d => N) (fun _ => Eigenbasis.standardRow (Fin 1))
    (fun _ => eLaw.symm)
  have take := measurePreserving_pi (fun _ : Fin d => Eigenbasis.standardRow (Fin 1)) (fun _ => N)
    (fun _ => eLaw)
  exact take.comp ((Eigenbasis.orthogonalSketchLaw (κ:=Fin 1) Q hQ).comp put)

theorem descend {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X → Y} {g : Y → Z} {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    (h : MeasurePreserving f μ ν) (mg : Measurable g) (target : MeasurePreserving (g ∘ f) μ ρ) :
    MeasurePreserving g ν ρ := by
  refine ⟨mg,?_⟩
  rw [←h.map_eq,Measure.map_map mg h.measurable,target.map_eq]

/-- The screen and all real signal coordinates of one fixed labeled observation
have exactly the product of the indicated spherical distributions. -/
theorem endpointLaw (Q : Rotation d) (hQ : Q*Qᵀ=1) (h : (r+r)+m ≤ d)
    (μ : Point d) (σ : NNReal) :
    MeasurePreserving (fun x => (panel Q h x,rawSignal Q h x)) (Screen.spherical μ σ)
      ((Screen.spherical (panel Q h μ) σ).prod (Screen.spherical (rawSignal Q h μ) σ)) := by
  let G := gaussianReal 0 1
  have start := ((TapeLayout.splitLaw G (r+r) m).comp (FreshBatches.prefixLaw G h)).comp (standardRotation Q hQ)
  have swap := Measure.measurePreserving_swap (μ:=Screen.gaussianPanel (r+r)) (ν:=Screen.gaussianPanel m)
  have push := ((Screen.affinePreserving (panel Q h μ) σ).prod
    (Screen.affinePreserving (rawSignal Q h μ) σ)).comp (swap.comp start)
  apply descend (Screen.affinePreserving μ σ)
  · apply Measurable.prodMk
    · exact measurable_pi_lambda _ (fun _ => (measurable_pi_apply _).comp (mrotate Q))
    · exact measurable_pi_lambda _ (fun _ => (measurable_pi_apply _).comp (mrotate Q))
  · convert push using 1
    funext x
    have step : Q *ᵥ (μ+(σ:ℝ) • x) = Q *ᵥ μ + (σ:ℝ) • (Q *ᵥ x) := by
      rw [Matrix.mulVec_add,Matrix.mulVec_smul]
    apply Prod.ext
    · funext i
      exact congrFun step _
    · funext i
      exact congrFun step _

theorem regroup {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have inner := (measurePreserving_prodAssoc c b d).comp
    ((Measure.measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d))
  exact (measurePreserving_prodAssoc a c (b.prod d)).symm.comp
    (((MeasurePreserving.id a).prod (inner.comp (measurePreserving_prodAssoc b c d).symm)).comp
      (measurePreserving_prodAssoc a b (c.prod d)))

theorem chartShift (u v x : Point (r+r)) (t : NNReal) :
    chart r (fun i => (u-v) i + (t:ℝ)*x i) =
    TensorTesting.shifted (chart r u - chart r v) (t:ℝ) (Training.complexCoords r x) := by
  ext i
  apply Complex.ext
  · change _ = (_ + (t:ℂ)*_).re
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  · change _ = (_ + (t:ℂ)*_).im
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rfl

abbrev pairScale (σ τ : NNReal) : NNReal := NNReal.sqrt (σ^2+τ^2)

/-- The actual complex signal difference of two independent spherical observations
has a translated and scaled standard complex noise law. -/
theorem chartDifferenceLaw (a b : Point (r+r)) (σ τ : NNReal) :
    MeasurePreserving (fun p : Point (r+r) × Point (r+r) => chart r p.1-chart r p.2)
      ((Screen.spherical a σ).prod (Screen.spherical b τ))
      ((Holomorphic.noise r).map (TensorTesting.shifted (chart r a-chart r b) (pairScale σ τ))) := by
  let δ := pairScale σ τ
  let Δ := chart r a-chart r b
  have diff : MeasurePreserving (fun p : Point (r+r) × Point (r+r) => p.1-p.2)
      ((Screen.spherical a σ).prod (Screen.spherical b τ)) (Screen.spherical (a-b) δ) := by
    simpa only [Screen.spherical,δ,pairScale,NNReal.sq_sqrt, Pi.sub_apply] using Screen.pairDifference a b σ τ
  have shift : MeasurePreserving (TensorTesting.shifted Δ (δ:ℝ)) (Holomorphic.noise r)
      ((Holomorphic.noise r).map (TensorTesting.shifted Δ δ)) := ⟨mshift _ _,rfl⟩
  have send : MeasurePreserving (chart r) (Screen.spherical (a-b) δ)
      ((Holomorphic.noise r).map (TensorTesting.shifted Δ δ)) := by
    apply descend (Screen.affinePreserving (a-b) δ) (mchart r)
    convert shift.comp (Training.complexCoordsPreserves r) using 1
    funext x
    exact chartShift a b x δ
  exact send.comp diff

/-- For a fixed labeled pair, the entire screen endpoint pair is independent of
the complex signal difference, with exact shifted Gaussian law at its true pair scale. -/
theorem pairLaw (Q : Rotation d) (hQ : Q*Qᵀ=1) (h : (r+r)+m ≤ d)
    (μ ν : Point d) (σ τ : NNReal) :
    MeasurePreserving (fun p : Point d × Point d =>
      ((panel Q h p.1,panel Q h p.2),signal Q h p.1-signal Q h p.2))
      ((Screen.spherical μ σ).prod (Screen.spherical ν τ))
      (((Screen.spherical (panel Q h μ) σ).prod (Screen.spherical (panel Q h ν) τ)).prod
        ((Holomorphic.noise r).map (TensorTesting.shifted (signal Q h μ-signal Q h ν) (pairScale σ τ)))) := by
  let s := (endpointLaw Q hQ h μ σ).prod (endpointLaw Q hQ h ν τ)
  let f := regroup (Screen.spherical (panel Q h μ) σ) (Screen.spherical (rawSignal Q h μ) σ)
    (Screen.spherical (panel Q h ν) τ) (Screen.spherical (rawSignal Q h ν) τ)
  exact ((MeasurePreserving.id _).prod (chartDifferenceLaw (rawSignal Q h μ) (rawSignal Q h ν) σ τ)).comp (f.comp s)

/-- Fresh screen endpoints have their projected spherical product law. -/
theorem panelPairLaw (Q : Rotation d) (hQ : Q*Qᵀ=1) (h : (r+r)+m ≤ d)
    (μ ν : Point d) (σ τ : NNReal) :
    MeasurePreserving (fun p : Point d × Point d => (panel Q h p.1,panel Q h p.2))
      ((Screen.spherical μ σ).prod (Screen.spherical ν τ))
      ((Screen.spherical (panel Q h μ) σ).prod (Screen.spherical (panel Q h ν) τ)) := by
  letI : IsProbabilityMeasure ((Holomorphic.noise r).map
      (TensorTesting.shifted (signal Q h μ-signal Q h ν) (pairScale σ τ))) :=
    Measure.isProbabilityMeasure_map (mshift _ _).aemeasurable
  exact (measurePreserving_fst ..).comp (pairLaw Q hQ h μ ν σ τ)

/-- The marginal of the physical signal entering the tensor test. -/
theorem signalDifferenceLaw (Q : Rotation d) (hQ : Q*Qᵀ=1) (h : (r+r)+m ≤ d)
    (μ ν : Point d) (σ τ : NNReal) :
    MeasurePreserving (fun p : Point d × Point d => signal Q h p.1-signal Q h p.2)
      ((Screen.spherical μ σ).prod (Screen.spherical ν τ))
      ((Holomorphic.noise r).map (TensorTesting.shifted (signal Q h μ-signal Q h ν) (pairScale σ τ))) :=
  (measurePreserving_snd ..).comp (pairLaw Q hQ h μ ν σ τ)

end SeparatedGMM.PhysicalSplit
