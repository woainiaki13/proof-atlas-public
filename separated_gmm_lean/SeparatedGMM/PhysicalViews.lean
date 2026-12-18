import SeparatedGMM.TrainingViews
import SeparatedGMM.GridTraining

/-! Compare the actual pair of observable perturbed signal vectors, before any
tensor feature is chosen, with the innovation tape used in recursive training. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SeparatedGMM.PhysicalViews
open GaussianOperator Training TrainingViews PhysicalSplit
variable {r d m : ℕ}

/-- Input z is the observed complex signal difference. The independent noise
coordinates are read from the auxiliary Gaussian tape. -/
def perturb (S g : ℝ) (t : V (Fin r) × Point (r+r)) :=
  (S⁻¹ • (t.1 + g • chart r t.2), S⁻¹ • (t.1 - g • chart r t.2))

theorem mperturb (S g : ℝ) : Measurable (perturb (r:=r) S g) := by
  exact ((measurable_fst.add (((mchart r).comp measurable_snd).const_smul g)).const_smul S⁻¹).prodMk
    ((measurable_fst.sub (((mchart r).comp measurable_snd).const_smul g)).const_smul S⁻¹)

private theorem chartLin (a b : ℝ) (x y : Point (r+r)) :
    chart r (fun i => a*x i+b*y i) = a • chart r x + b • chart r y := by
  ext i
  apply Complex.ext <;> simp [chartRe,chartIm,PiLp.add_apply,PiLp.smul_apply,Complex.real_smul]

private theorem affineShift (Δ : V (Fin r)) (g : ℝ) (x : Point (r+r)) :
    TrainingViews.shift Δ (g:ℂ) x = Δ + g • chart r x := by rfl

/-- Complete law of a retained view pair. The claim is before clipping and
projection, so the same law applies to every adaptively learned frame. -/
theorem perturbLaw (Δ : V (Fin r)) (t v : NNReal) (S : ℝ) (hs : 0 < (t:ℝ)+v) :
    let c := Real.sqrt ((t:ℝ)+v)
    let a := Real.sqrt (t:ℝ)/c
    let b := Real.sqrt (v:ℝ)/c
    let u := S⁻¹ • Δ
    let scale := ((S⁻¹*c:ℝ):ℂ)
    let ρ := a^2-b^2
    let β := 2*a*b
    let source := ((Holomorphic.noise r).map (TensorTesting.shifted Δ (Real.sqrt (t:ℝ)))).prod (γ (Fin (r+r)))
    source.map (perturb S (Real.sqrt (v:ℝ))) =
      (Training.pairLaw (r+r)).map (fun z => (TrainingViews.shift u scale z.1, TrainingViews.shift u scale (second ρ β z))) := by
  intro c a b u scale ρ β source
  let g := Real.sqrt (v:ℝ)
  let τ := Real.sqrt (t:ℝ)
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have norms := Coupling.varianceWeights (t:ℝ) (v:ℝ) t.coe_nonneg v.coe_nonneg hs
  let h₁ : MeasurePreserving (TensorTesting.shifted Δ τ) (Holomorphic.noise r)
      ((Holomorphic.noise r).map (TensorTesting.shifted Δ τ)) := ⟨PhysicalSplit.mshift ..,rfl⟩
  have inlaw := (h₁.comp (complexCoordsPreserves r)).prod (MeasurePreserving.id (γ (Fin (r+r))))
  let D := fun z : Pair (r+r) => (fun i => a*z.1 i+b*z.2 i, fun i => a*z.1 i-b*z.2 i)
  let Vw := fun z : Pair (r+r) => (TrainingViews.shift u scale z.1,TrainingViews.shift u scale z.2)
  have mv : Measurable Vw := ((TrainingViews.mshift ..).comp measurable_fst).prodMk
    ((TrainingViews.mshift ..).comp measurable_snd)
  have md : Measurable D := by dsimp [D]; fun_prop
  have mn : Measurable (fun z : Pair (r+r) => (z.1,second ρ β z)) :=
    measurable_fst.prodMk (Training.measurableSecond ..)
  have law : (Training.pairLaw (r+r)).map D = (Training.pairLaw (r+r)).map (fun z : Pair (r+r) => (z.1,second ρ β z)) :=
    Coupling.sumDifferenceLaw a b norms.1
  have eq : (perturb S g ∘ Prod.map (TensorTesting.shifted Δ τ ∘ complexCoords r) id) = Vw ∘ D := by
    funext z
    have ca : (S⁻¹*c)*a = S⁻¹*τ := by dsimp [a,τ]; field_simp
    have cb : (S⁻¹*c)*b = S⁻¹*g := by dsimp [b,g]; field_simp
    change (S⁻¹ • ((Δ + τ • chart r z.1) + g • chart r z.2),
      S⁻¹ • ((Δ + τ • chart r z.1) - g • chart r z.2)) =
      (TrainingViews.shift u scale (fun i => a*z.1 i+b*z.2 i),
       TrainingViews.shift u scale (fun i => a*z.1 i-b*z.2 i))
    simp only [u,scale,affineShift,chartLin,sub_eq_add_neg,←neg_mul,←neg_smul,
      smul_add,smul_smul,ca,cb,mul_neg,add_assoc]
  change source.map (perturb S g) = _
  rw [show source = (Training.pairLaw (r+r)).map (Prod.map (TensorTesting.shifted Δ τ ∘ complexCoords r) id) from inlaw.map_eq.symm,
    Measure.map_map (mperturb S g) inlaw.measurable,eq,←Measure.map_map mv md,law,Measure.map_map mv mn]
  rfl


open Set PhysicalEdge
open scoped ENNReal Matrix

/-- A signal may be replaced by an independent innovation after retaining the
entire screening statistic, provided the two statistics have product law. -/
theorem resample {X A Z G U W : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableSpace G] [MeasurableSpace U] [MeasurableSpace W]
    {ξ : Measure X} {α : Measure A} {ζ : Measure Z} (η : Measure G) (ν : Measure U)
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure α] [IsProbabilityMeasure ζ]
    [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    (screen : X → A) (signal : X → Z) (f : Z × G → W) (g : U → W)
    (split : MeasurePreserving (fun x => (screen x,signal x)) ξ (α.prod ζ))
    (hf : Measurable f) (hg : Measurable g) (eq : (ζ.prod η).map f = ν.map g) :
    (ξ.prod η).map (fun t => (screen t.1,f (signal t.1,t.2))) =
    (ξ.prod ν).map (fun t => (screen t.1,g t.2)) := by
  have left := ((MeasurePreserving.id α).prod (show MeasurePreserving f (ζ.prod η) (ν.map g) from
    ⟨hf,eq⟩)).comp ((measurePreserving_prodAssoc α ζ η).comp (split.prod (MeasurePreserving.id η)))
  have right := ((show MeasurePreserving Prod.fst (α.prod ζ) α from MeasureTheory.measurePreserving_fst).comp split).prod
    (show MeasurePreserving g ν (ν.map g) from ⟨hg,rfl⟩)
  exact left.map_eq.trans right.map_eq.symm

variable {k H : ℕ}
abbrev TagPair (k d : ℕ) := EdgePanel.Tagged k d × EdgePanel.Tagged k d
abbrev Row (k d r : ℕ) := TagPair k d × Point (r+r)

def raw {k d : ℕ} (x : TagPair k d) : Point d × Point d := (x.1.2,x.2.2)
def labels {k d : ℕ} (x : TagPair k d) : Fin k × Fin k := (x.1.1,x.2.1)
def withLabels (q : Fin k × Fin k) (x : Point d × Point d) : TagPair k d := ((q.1,x.1),(q.2,x.2))
theorem mraw : Measurable (@raw k d) := (measurable_snd.comp measurable_fst).prodMk
  (measurable_snd.comp measurable_snd)
theorem mlabels : Measurable (@labels k d) := (measurable_fst.comp measurable_fst).prodMk
  (measurable_fst.comp measurable_snd)
theorem mwithLabels (q : Fin k × Fin k) : Measurable (withLabels (d:=d) q) :=
  (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)

/-- Two raw tagged draws are the finite mixture of their labeled component-pair laws. -/
theorem decompose (p : Parameters k d) :
    taggedPair p = Measure.sum (fun q : Fin k × Fin k =>
      ((p.weight q.1:ℝ≥0∞)*(p.weight q.2:ℝ≥0∞)) •
        (componentPair p q.1 q.2).map (withLabels q)) := by
  let c := ScalePilot.component p
  let l (i : Fin k) := (p.weight i:ℝ≥0∞) • (c i).map (Prod.mk i)
  have mt (i : Fin k) : Measurable (Prod.mk i : Point d → EdgePanel.Tagged k d) :=
    measurable_const.prodMk measurable_id
  have inst (i : Fin k) : IsProbabilityMeasure ((c i).map (Prod.mk i)) :=
    Measure.isProbabilityMeasure_map (mt i).aemeasurable
  have eq : Latent.oneDraw p = Measure.sum l := (Measure.sum_fintype _).symm
  rw [taggedPair,eq,Measure.prod_sum]
  congr 1
  funext q
  simp only [l,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  rw [Measure.map_prod_map _ _ (mt _) (mt _),mul_comm (p.weight q.2:ℝ≥0∞)]
  rfl

/-- Componentwise replacement on a raw labeled pair and an independent draw,
followed by mixing using the actual ordered weights. -/
theorem replaceMixture {G U W : Type*} [MeasurableSpace G] [MeasurableSpace U] [MeasurableSpace W]
    (p : Parameters k d) (η : Measure G) (ν : Measure U) [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    (f : TagPair k d × G → W) (g : TagPair k d × U → W) (hf : Measurable f) (hg : Measurable g)
    (eq : ∀ q : Fin k × Fin k,
      ((componentPair p q.1 q.2).prod η).map (f ∘ Prod.map (withLabels q) id) =
      ((componentPair p q.1 q.2).prod ν).map (g ∘ Prod.map (withLabels q) id)) :
    ((taggedPair p).prod η).map f = ((taggedPair p).prod ν).map g := by
  rw [decompose,Measure.prod_sum_left,Measure.prod_sum_left,Measure.map_sum hf.aemeasurable,
    Measure.map_sum hg.aemeasurable]
  congr 1
  funext q
  simp only [Measure.prod_smul_left,Measure.map_smul]
  congr 1
  have pair : MeasurePreserving (withLabels q) (componentPair p q.1 q.2)
      ((componentPair p q.1 q.2).map (withLabels q)) := ⟨mwithLabels q,rfl⟩
  have ll := pair.prod (MeasurePreserving.id η)
  have rr := pair.prod (MeasurePreserving.id ν)
  rw [←ll.map_eq,←rr.map_eq,Measure.map_map hf ll.measurable,Measure.map_map hg rr.measurable]
  exact eq q

abbrev RowLaw (p : Parameters k d) (r : ℕ) := (taggedPair p).prod (γ (Fin (r+r)))

def Atom (p : Parameters k d) (M : PhysicalMask.Mask m H) :=
  {q : Fin k × Fin k // M.admissible p q.1 q.2}
instance (p : Parameters k d) (M : PhysicalMask.Mask m H) : Fintype (Atom p M) := by
  classical
  exact inferInstanceAs (Fintype {q : Fin k × Fin k // M.admissible p q.1 q.2})
instance (p : Parameters k d) (M : PhysicalMask.Mask m H) : MeasurableSpace (Option (Atom p M)) := ⊤
instance (p : Parameters k d) (M : PhysicalMask.Mask m H) : MeasurableSingletonClass (Option (Atom p M)) :=
  ⟨fun _ => trivial⟩

def chooseAtom (p : Parameters k d) (M : PhysicalMask.Mask m H)
    (q : Fin k × Fin k) : Option (Atom p M) := by
  classical exact if h : M.admissible p q.1 q.2 then some ⟨q,h⟩ else none

def accepted (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m ≤ d)
    (x : TagPair k d) : Option (Atom p M) :=
  if M.screen Q dim (raw x) then chooseAtom p M (labels x) else none

theorem maccepted (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m ≤ d) :
    Measurable (accepted p M Q dim) :=
  Measurable.ite (((M.screenMeasurable Q dim).comp mraw) (measurableSet_singleton true))
    ((show Measurable (chooseAtom p M) from Measurable.of_discrete).comp mlabels) measurable_const

def atomLaw (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m ≤ d) :=
  (taggedPair p).map (accepted p M Q dim)
instance (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m ≤ d) :
    IsProbabilityMeasure (atomLaw p M Q dim) :=
  Measure.isProbabilityMeasure_map (maccepted ..).aemeasurable

theorem atomMass (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m ≤ d)
    (i j : Fin k) (a : M.admissible p i j) :
    (atomLaw p M Q dim).real {some (⟨(i,j),a⟩ : Atom p M)} =
    (p.weight i:ℝ)*(p.weight j:ℝ)*M.acceptance Q dim p i j := by
  classical
  unfold atomLaw
  rw [measureReal_def,Measure.map_apply (maccepted ..) (measurableSet_singleton _)]
  have eq : (accepted p M Q dim) ⁻¹' {some (⟨(i,j),a⟩ : Atom p M)} =
      {z | z.1.1=i ∧ z.2.1=j ∧ M.screen Q dim (z.1.2,z.2.2)=true} := by
    ext z
    rcases z with ⟨⟨i',x⟩,j',y⟩
    change (if M.screen Q dim (x,y)=true then chooseAtom p M (i',j') else none) =
      some (⟨(i,j),a⟩ : Atom p M) ↔ i'=i ∧ j'=j ∧ M.screen Q dim (x,y)=true
    by_cases e : M.screen Q dim (x,y)=true
    · rw [if_pos e]
      by_cases h : M.admissible p i' j'
      · rw [chooseAtom,dif_pos h,Option.some.injEq]
        change ((⟨(i',j'),h⟩ : {q : Fin k × Fin k // M.admissible p q.1 q.2})=⟨(i,j),a⟩) ↔ _
        simp only [Subtype.mk.injEq,Prod.mk.injEq,e,and_true]
      · rw [chooseAtom,dif_neg h]
        constructor
        · intro eq; cases eq
        · rintro ⟨rfl,rfl,_⟩; exact False.elim (h a)
    · rw [if_neg e]; simp [e, -PhysicalMask.Mask.screenTrue]
  rw [eq]; exact M.taggedAcceptance Q dim p i j

def pairVar (p : Parameters k d) (q : Fin k × Fin k) : NNReal := p.scale q.1^2+p.scale q.2^2
def root (t v : NNReal) : ℝ := Real.sqrt ((t:ℝ)+v)
def aa (t v : NNReal) : ℝ := Real.sqrt (t:ℝ)/root t v
def bb (t v : NNReal) : ℝ := Real.sqrt (v:ℝ)/root t v
def corr (t v : NNReal) := aa t v^2-bb t v^2
def beta (t v : NNReal) := 2*aa t v*bb t v
def loc (p : Parameters k d) (Q : Rotation d) (dim : (r+r)+m≤d) (S : ℝ) (q : Fin k × Fin k) :=
  S⁻¹ • meanDiff p Q dim q.1 q.2
def amp (S : ℝ) (t v : NNReal) : ℂ := ((S⁻¹*root t v:ℝ):ℂ)

def observe (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d) (S g : ℝ)
    (x : Row k d r) : View r :=
  if M.screen Q dim (raw x.1) then some (perturb S g (observedSignal Q dim (raw x.1),x.2)) else none

theorem mobserve (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d) (S g : ℝ) :
    Measurable (observe (k:=k) M Q dim S g) := by
  have sig : Measurable (signal Q dim) := by
    apply (mchart r).comp
    exact measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp (mrotate Q)
  have diff := (sig.comp measurable_fst).sub (sig.comp measurable_snd)
  exact Measurable.ite ((((M.screenMeasurable Q dim).comp mraw).comp measurable_fst) (measurableSet_singleton true))
    ((msome r).comp ((mperturb ..).comp (((diff.comp mraw).comp measurable_fst).prodMk measurable_snd))) measurable_const

def ideal (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d)
    (S g : ℝ) (x : Row k d r) : View r := by
  classical exact if M.admissible p (labels x.1).1 (labels x.1).2 then observe M Q dim S g x else none

def leak (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d) : Set (Row k d r) :=
  {x | ¬ M.admissible p (labels x.1).1 (labels x.1).2 ∧ M.screen Q dim (raw x.1)=true}

theorem mad (p : Parameters k d) (M : PhysicalMask.Mask m H) :
    MeasurableSet {x : TagPair k d | M.admissible p (labels x).1 (labels x).2} :=
  mlabels ((Set.toFinite {q : Fin k × Fin k | M.admissible p q.1 q.2}).measurableSet)

theorem mideal (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d)
    (S g : ℝ) : Measurable (ideal p M Q dim S g) :=
  Measurable.ite (measurable_fst (mad p M)) (mobserve ..) measurable_const

theorem mleak (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d) :
    MeasurableSet (leak p M Q dim) :=
  measurable_fst ((mad p M).compl.inter (((M.screenMeasurable Q dim).comp mraw) (measurableSet_singleton true)))

theorem agree (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d)
    (x : Row k d r) (ok : x ∉ leak p M Q dim) (S g : ℝ) :
    observe M Q dim S g x = ideal p M Q dim S g x := by
  classical
  by_cases a : M.admissible p (labels x.1).1 (labels x.1).2
  · simp [ideal,a]
  · have h : M.screen Q dim (raw x.1) ≠ true := fun e => ok ⟨a,e⟩
    simp [ideal,a,observe,h]

def innovationView (Δ : PhysicalEdge.V r) (t v : NNReal) (S : ℝ) (x : Pair (r+r)) :=
  (TrainingViews.shift (S⁻¹ • Δ) (amp S t v) x.1,
   TrainingViews.shift (S⁻¹ • Δ) (amp S t v) (second (corr t v) (beta t v) x))

theorem minnovationView (Δ : PhysicalEdge.V r) (t v : NNReal) (S : ℝ) :
    Measurable (innovationView Δ t v S) :=
  ((TrainingViews.mshift ..).comp measurable_fst).prodMk
    ((TrainingViews.mshift ..).comp (Training.measurableSecond ..))

/-- For a fixed ordered pair of labels, the physical and resampled paired views
have the same joint law with all the screening coordinates, even at zero acceptance. -/
theorem screenedComponent (p : Parameters k d) (Q : Rotation d) (dim : (r+r)+m≤d) (hQ : Q*Qᵀ=1)
    (q : Fin k × Fin k) (v : NNReal) (S : ℝ) :
    let tags := fun x : Point d × Point d => (panel Q dim x.1,panel Q dim x.2)
    let Δ := meanDiff p Q dim q.1 q.2
    let t := pairVar p q
    ((componentPair p q.1 q.2).prod (γ (Fin (r+r)))).map
      (fun x => (tags x.1,perturb S (Real.sqrt (v:ℝ)) (observedSignal Q dim x.1,x.2))) =
    ((componentPair p q.1 q.2).prod (Training.pairLaw (r+r))).map
      (fun x => (tags x.1,innovationView Δ t v S x.2)) := by
  intro tags Δ t
  let ζ := (Holomorphic.noise r).map (TensorTesting.shifted Δ (Real.sqrt (t:ℝ)))
  letI : IsProbabilityMeasure ζ := Measure.isProbabilityMeasure_map (PhysicalSplit.mshift ..).aemeasurable
  have split := PhysicalSplit.pairLaw Q hQ dim (p.center q.1) (p.center q.2) (p.scale q.1) (p.scale q.2)
  have rootτ : (pairScale (p.scale q.1) (p.scale q.2):ℝ) = Real.sqrt (t:ℝ) := Real.coe_sqrt
  rw [rootτ] at split
  apply resample (ζ:=ζ) _ _ tags (observedSignal Q dim) (perturb S (Real.sqrt (v:ℝ)))
    (innovationView Δ t v S) split (mperturb ..) (minnovationView ..)
  have ht : 0 < (t:ℝ) := by
    dsimp [t,pairVar]
    exact add_pos (sq_pos_of_pos (by exact_mod_cast p.positive q.1)) (sq_pos_of_pos (by exact_mod_cast p.positive q.2))
  exact perturbLaw Δ t v S (add_pos_of_pos_of_nonneg ht v.coe_nonneg)

/-- Fresh physical rows have exactly the ideal innovation law after the
analysis-only inadmissible-label guard, including the mass of all rejected rows. -/
theorem idealPush (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d)
    (dim : (r+r)+m≤d) (hQ : Q*Qᵀ=1) (v : NNReal) (S : ℝ) :
    MeasurePreserving (ideal p M Q dim S (Real.sqrt (v:ℝ))) (RowLaw p r)
      (viewLaw (atomLaw p M Q dim) (fun q => loc p Q dim S q.val)
        (fun q => amp S (pairVar p q.val) v) (fun q => corr (pairVar p q.val) v)
        (fun q => beta (pairVar p q.val) v)) := by
  classical
  let W := views (fun q : Atom p M => loc p Q dim S q.val) (fun q => amp S (pairVar p q.val) v)
    (fun q => corr (pairVar p q.val) v) (fun q => beta (pairVar p q.val) v)
  have mw : Measurable W := mviews .. 
  have cp := (show MeasurePreserving (accepted p M Q dim) (taggedPair p) (atomLaw p M Q dim) from
    ⟨maccepted ..,rfl⟩).prod (MeasurePreserving.id (Training.pairLaw (r+r)))
  refine ⟨mideal ..,?_⟩
  change _ = ((atomLaw p M Q dim).prod _).map W
  rw [←cp.map_eq,Measure.map_map mw cp.measurable]
  apply replaceMixture _ _ _ _ _ (mideal ..) (mw.comp cp.measurable)
  intro q
  let gate (x : (Point m × Point m) × (PhysicalEdge.V r × PhysicalEdge.V r)) : View r :=
    if M.admissible p q.1 q.2 ∧ x.1 ∈ M.passSet then some x.2 else none
  have mg : Measurable gate := Measurable.ite
    ((MeasurableSet.const _).inter (measurable_fst M.measurablePassSet))
    ((msome r).comp measurable_snd) measurable_const
  have joint := congrArg (Measure.map gate) (screenedComponent p Q dim hQ q v S)
  let tags (x : Point d × Point d) := (panel Q dim x.1,panel Q dim x.2)
  have mt : Measurable tags := (PhysicalSplit.panelPairLaw Q hQ dim (p.center q.1) (p.center q.2)
    (p.scale q.1) (p.scale q.2)).measurable
  have ms := (PhysicalSplit.signalDifferenceLaw Q hQ dim (p.center q.1) (p.center q.2)
    (p.scale q.1) (p.scale q.2)).measurable
  let A (x : (Point d × Point d) × Point (r+r)) := (tags x.1,perturb S (Real.sqrt (v:ℝ)) (observedSignal Q dim x.1,x.2))
  let B (x : (Point d × Point d) × Pair (r+r)) := (tags x.1,innovationView (meanDiff p Q dim q.1 q.2) (pairVar p q) v S x.2)
  have mA : Measurable A := (mt.comp measurable_fst).prodMk
    ((mperturb S (Real.sqrt (v:ℝ))).comp ((ms.comp measurable_fst).prodMk measurable_snd))
  have mB : Measurable B := (mt.comp measurable_fst).prodMk
    ((minnovationView (meanDiff p Q dim q.1 q.2) (pairVar p q) v S).comp measurable_snd)
  change (((componentPair p q.1 q.2).prod _).map A).map gate = (((componentPair p q.1 q.2).prod _).map B).map gate at joint
  rw [Measure.map_map mg mA,Measure.map_map mg mB] at joint
  convert joint using 2
  · funext x
    by_cases ad : M.admissible p q.1 q.2 <;> by_cases ok : tags x.1 ∈ M.passSet <;>
      simp [A,Prod.map,ideal,observe,gate,labels,withLabels,raw,ad,tags] at ok ⊢
  · funext x
    by_cases ad : M.admissible p q.1 q.2 <;> by_cases ok : tags x.1 ∈ M.passSet <;>
      simp [Function.comp_def,B,Prod.map,accepted,chooseAtom,gate,W,views,innovationView,labels,withLabels,raw,ad,tags,loc] at ok ⊢

/-- The actual leakage of a row is bounded by the component Gaussian tail;
no count of label pairs multiplies its bound. -/
theorem leakBound (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d)
    (dim : (r+r)+m≤d) {n : ℕ} (good : M.Good Q dim p n) :
    (RowLaw p r).real (leak p M Q dim) ≤ Real.exp (-(m:ℝ)*M.e^2/16) := by
  classical
  let D : Set (TagPair k d) := {x | ¬M.admissible p (labels x).1 (labels x).2 ∧ M.screen Q dim (raw x)=true}
  have md : MeasurableSet D :=
    (mad p M).compl.inter (((M.screenMeasurable Q dim).comp mraw) (measurableSet_singleton true))
  have fst : MeasurePreserving Prod.fst (RowLaw p r) (taggedPair p) := MeasureTheory.measurePreserving_fst
  change (RowLaw p r).real (Prod.fst ⁻¹' D) ≤ _
  rw [fst.measureReal_preimage md.nullMeasurableSet]
  let e := Real.exp (-(m:ℝ)*M.e^2/16)
  have per (q : Fin k × Fin k) : (componentPair p q.1 q.2).real ((withLabels q) ⁻¹' D) ≤ e := by
    by_cases ad : M.admissible p q.1 q.2
    · have empty : (withLabels q) ⁻¹' D = ∅ := by ext x; simp [D,withLabels,labels,ad]
      simp [empty,e,(Real.exp_pos _).le]
    · have eq : (withLabels q) ⁻¹' D = {x | M.screen Q dim x=true} := by ext x; simp [D,withLabels,raw,labels,ad]
      rw [eq]; exact M.outsideAccept Q dim p n good _ _ ad
  have wt : ∑ i, (p.weight i:ℝ) = 1 := by exact_mod_cast p.total
  rw [measureReal_def,decompose,Measure.sum_apply _ md,tsum_fintype]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.map_apply (mwithLabels _) md]
  rw [ENNReal.toReal_sum (fun _ _ => by finiteness),Fintype.sum_prod_type]
  simp only [ENNReal.toReal_mul,ENNReal.coe_toReal]
  calc
    _ ≤ ∑ i, ∑ j, (p.weight i:ℝ)*(p.weight j:ℝ)*e := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (per (i,j)) (by positivity)
    _ = _ := by simp only [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,wt,one_mul,e]

end SeparatedGMM.PhysicalViews
