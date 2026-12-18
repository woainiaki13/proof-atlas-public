import SeparatedGMM.TrainingFrames
import SeparatedGMM.TrainingViews

/-! The observed compact training recursion for one phase and one nominal signal scale. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace SeparatedGMM.RecursiveTraining
open Training Capture JacobiLoop
universe u
variable {r j h m N : ℕ}
abbrev Batch (r N : ℕ) := Fin N → TrainingViews.View r

structure Schedule where
  width : ℕ
  sweeps : ℕ
  clip : ℝ
  threshold : ℝ

def covariance (f : Features r j h) (hd : 2 ≤ r*h) (c : Schedule) (t : Batch r N) :=
  Empirical.batchMean (TrainingViews.featureGram (compactFeature f hd) c.clip) t

def solve (f : Features r j h) (hd : 2 ≤ r*h) (c : Schedule) (t : Batch r N) :=
  JacobiLoop.output (asMatrix (covariance f hd c t))
    (TrainingViews.physicalHermitian (compactFeature f hd) c.clip t) c.sweeps

def assemble (f : Features r j h) (hd : 2 ≤ r*h) (c : Schedule)
    (B : OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2)))) (s : Finset (Fin (2+(r*h-2)))) :
    State r (j+1) :=
  if s.card ≤ c.width then ⟨s.card,nextFeatures f hd B s⟩ else ⟨0,nullFeatures r (j+1)⟩

/-- A failed width check returns an empty frame. An empty frame is absorbing.
At nominal signal dimension at least two, these are the only fallback cases. -/
def step (c : Schedule) (s : State r j) (t : Batch r N) : State r (j+1) :=
  if hd : 2 ≤ r*s.1 then
    let B := solve s.2 hd c t
    assemble s.2 hd c B.1 (selected B.2 c.threshold)
  else ⟨0,nullFeatures r (j+1)⟩

theorem widthStep (c : Schedule) (s : State r j) (t : Batch r N) : (step c s t).1 ≤ c.width := by
  unfold step
  split
  · dsimp only
    unfold assemble
    split <;> simp_all
  · simp

def run (c : Schedule) : (j : ℕ) → (Fin j → Batch r N) → State r j
  | 0,_ => ⟨1,baseFeatures r⟩
  | j+1,t => step c (run c j (fun i => t i.castSucc)) (t (Fin.last j))

private theorem fiberReduce {Ω : Type u} [MeasurableSpace Ω] (s : Ω → State r j) (hs : BorelState s)
    {Z : Type*} [MeasurableSpace Z] (F : (h : ℕ) → Features r j h → Ω → Z)
    (each : ∀ h, ∀ (Γ : Type u) [MeasurableSpace Γ] (ω : Γ → Ω) (_ : Measurable ω)
        (f : Γ → Features r j h), BorelOp (fun x => (f x).frame) →
        Measurable (fun x => F h (f x) (ω x))) :
    Measurable (fun x => F (s x).1 (s x).2 x) := by
  apply glue (fun x => (s x).1) hs.fst
  intro h
  let f (x : {ω // (s ω).1=h}) : Features r j h := x.property ▸ (s x.val).2
  have same (x : {ω // (s ω).1=h}) : (f x).frame = fixedFrame s h x := by
    have castFrame (s : State r j) (H : s.1=h) :
        (H ▸ s.2 : Features r j h).frame = (H ▸ s.2.frame : Frame r j h) := by cases H; rfl
    exact castFrame (s x.val) x.property
  have hf : BorelOp (fun x => (f x).frame) := by simpa only [same] using fixedMeas s hs h
  have eq (z : State r j) (H : z.1=h) (ω : Ω) :
      F z.1 z.2 ω = F h (H ▸ z.2) ω := by cases H; rfl
  convert each h _ Subtype.val measurable_subtype_coe f hf using 1
  funext x
  exact eq (s x.val) x.property x.val

private theorem powerMeas (r n : ℕ) : Measurable (tensorPower n : V (Fin r) → TensorSpace r n) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  intro w
  exact Finset.measurable_prod _ (fun i _ => (PiLp.continuous_apply 2 _ (w i)).measurable)

private theorem featureJoint {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Features r j h)
    (hf : BorelOp (fun x => (f x).frame)) (hd : 2 ≤ r*h) :
    Measurable (Function.uncurry fun x => compactFeature (f x) hd) := by
  let e := fun x : Ω × V (Fin r) => inherited (f x.1).frame hd
  have he : BorelOp e := fun i l => (inheritedMeas (fun x => (f x).frame) hf hd i l).comp measurable_fst
  have m := adjointEval e he (fun x => tensorPower (j+1) x.2) ((powerMeas r (j+1)).comp measurable_snd)
  convert m using 1
  funext x
  exact compactRepresents (f x.1) hd x.2

private theorem statJoint {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Features r j h)
    (hf : BorelOp (fun x => (f x).frame)) (hd : 2 ≤ r*h) (c : Schedule) :
    Measurable (Function.uncurry fun ω => TrainingViews.featureGram (compactFeature (f ω) hd) c.clip) :=
  TrainingViews.jointFeatureGram _ (featureJoint f hf hd) _

private theorem covarianceMeas {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Features r j h)
    (hf : BorelOp (fun x => (f x).frame)) (hd : 2 ≤ r*h) (c : Schedule)
    (t : Ω → Batch r N) (ht : Measurable t) : Measurable (fun ω => covariance (f ω) hd c (t ω)) := by
  exact (Finset.measurable_sum _ (fun i _ => (statJoint f hf hd c).comp
    (measurable_id.prodMk ((measurable_pi_apply i).comp ht)))).const_smul ((N:ℝ)⁻¹)

local instance matSpace (m : ℕ) : MeasurableSpace (Mat m) :=
  inferInstanceAs (MeasurableSpace (Idx m → Idx m → ℂ))

private theorem jacobiMeas {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Features r j h)
    (hf : BorelOp (fun x => (f x).frame)) (hd : 2 ≤ r*h) (c : Schedule)
    (t : Ω → Batch r N) (ht : Measurable t) :
    let R := fun ω => solve (f ω) hd c (t ω)
    (∀ i l, Measurable (fun ω => (R ω).1 i l)) ∧ (∀ i, Measurable (fun ω => (R ω).2 i)) := by
  intro R
  have A : Measurable (fun ω => asMatrix (covariance (f ω) hd c (t ω))) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun l =>
       (PiLp.continuous_apply 2 _ (i,l)).measurable.comp (covarianceMeas f hf hd c t ht)))
  have state := (runMeas ((r*h-2+2)*(r*h-2+1)*c.sweeps)).comp A
  constructor
  · intro i l
    simp only [R,solve,JacobiLoop.output,columnBasis,Module.Basis.coe_toOrthonormalBasis,coe_basisOfOrthonormalOfCardEqFinrank]
    exact (measurable_pi_apply i).comp ((measurable_pi_apply l).comp state.snd)
  · intro i
    exact Complex.continuous_re.measurable.comp ((measurable_pi_apply i).comp ((measurable_pi_apply i).comp state.fst))

local instance setsSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance setsPoint (n : ℕ) : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ => trivial⟩

private theorem selectedMeas {Ω : Type*} [MeasurableSpace Ω] (a : Ω → Idx m → ℝ)
    (ha : ∀ i, Measurable fun ω => a ω i) (θ : ℝ) : Measurable (fun ω => selected (a ω) θ) := by
  let g (ω : Ω) (i : Fin (2+m)) := decide (θ < a ω (finSumFinEquiv.symm i))
  have hm : Measurable g := by
    apply measurable_pi_lambda
    intro i
    have hv := measurableSet_lt (measurable_const (a:=θ)) (ha (finSumFinEquiv.symm i))
    exact Measurable.ite hv (measurable_const (a:=true)) (measurable_const (a:=false))
  let pick (v : Fin (2+m) → Bool) := Finset.univ.filter (fun i => v i=true)
  convert (measurable_of_finite pick).comp hm using 1
  funext ω
  ext i
  simp [selected,pick,g]

private theorem assemMeas {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Features r j h)
    (hf : BorelOp (fun x => (f x).frame)) (hd : 2 ≤ r*h) (c : Schedule)
    (B : Ω → OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2))))
    (hB : ∀ i l, Measurable (fun ω => B ω i l)) (s : Finset (Fin (2+(r*h-2)))) :
    BorelState (fun ω => assemble (f ω) hd c (B ω) s) := by
  by_cases fit : s.card ≤ c.width
  · have whole : (fun ω => assemble (f ω) hd c (B ω) s) =
        fun ω => (⟨s.card,nextFeatures (f ω) hd (B ω) s⟩ : State r (j+1)) := by
      funext ω; exact if_pos fit
    rw [whole]
    unfold BorelState
    simp only [encode]
    apply measurable_const.prodMk
    apply measurable_pi_lambda
    intro k
    apply measurable_pi_lambda
    intro w
    by_cases hk : k<s.card
    · simp only [padded,dif_pos hk]
      let i : Fin s.card := ⟨k,hk⟩
      have col : Measurable (fun ω => B ω (name s i)) :=
        (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ (fun l => hB _ l))
      have hm := operatorEval (fun ω => inherited (f ω).frame hd) (inheritedMeas _ hf hd)
        (fun ω => B ω (name s i)) col
      change Measurable (fun ω => inherited (f ω).frame hd (packed (B ω) s (std i)) w)
      simp only [packedColumn]
      exact (PiLp.continuous_apply 2 _ w).measurable.comp hm
    · simp only [padded,dif_neg hk]; exact measurable_const
  · simpa only [BorelState,assemble,if_neg fit] using
      (measurable_const (a:=encode (⟨0,nullFeatures r (j+1)⟩ : State r (j+1))) :
        Measurable (fun _ : Ω => _))

theorem stepMeas {Ω : Type*} [MeasurableSpace Ω] (s : Ω → State r j) (hs : BorelState s)
    (c : Schedule) (t : Ω → Batch r N) (ht : Measurable t) :
    BorelState (fun ω => step c (s ω) (t ω)) := by
  apply fiberReduce s hs (fun h f ω => encode (step c (⟨h,f⟩ : State r j) (t ω)))
  intro h Γ _ g hg f hf
  by_cases hd : 2 ≤ r*h
  · simp only [step,dif_pos hd]
    let t' := t ∘ g
    let B := fun x => (solve (f x) hd c (t' x)).1
    let S := fun x => selected (solve (f x) hd c (t' x)).2 c.threshold
    have hm := jacobiMeas f hf hd c t' (ht.comp hg)
    have hS := selectedMeas (fun ω => (solve (f ω) hd c (t' ω)).2) hm.2 c.threshold
    apply glue S hS
    intro sel
    have hfixed (x : {x // S x = sel}) : S x.val = sel := x.property
    change Measurable (fun x : {x // S x = sel} => encode (assemble (f x.val) hd c (B x.val) (S x.val)))
    simp_rw [hfixed]
    have frameChart : BorelOp (fun x : {x // S x=sel} => (f x.val).frame) :=
      fun i l => (hf i l).comp measurable_subtype_coe
    exact assemMeas (fun x : {x // S x=sel} => f x.val) frameChart hd c
      (fun x => B x.val) (fun i l => (hm.1 i l).comp measurable_subtype_coe) sel
  · simp only [step,dif_neg hd]; exact measurable_const

theorem runMeasurable (c : Schedule) (j : ℕ) : BorelState (run (r:=r) (N:=N) c j) := by
  induction j with
  | zero => exact (measurable_const (a:=encode (⟨1,baseFeatures r⟩ : State r 0)))
  | succ j ih =>
    let prev := fun t : Fin (j+1) → Batch r N => fun i : Fin j => t i.castSucc
    have mp : Measurable prev := measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc)
    exact stepMeas (fun t => run c j (prev t)) (ih.comp mp) c
      (fun t => t (Fin.last j)) (measurable_pi_apply _)



/-- The error certificate is used only in the proof. On the empty branch no
covariance is required. Its integral is taken under the fixed phase law. -/
def deviation (ν : Measure (TrainingViews.View r)) (c : Schedule) (s : State r j) (t : Batch r N) : ℝ :=
  if hd : 2 ≤ r*s.1 then
    ‖covariance s.2 hd c t - ∫ v, TrainingViews.featureGram (compactFeature s.2 hd) c.clip v ∂ν‖
  else 0

theorem deviationMeas {Ω : Type*} [MeasurableSpace Ω] (ν : Measure (TrainingViews.View r))
    [IsProbabilityMeasure ν] (c : Schedule) (s : Ω → State r j) (hs : BorelState s)
    (t : Ω → Batch r N) (ht : Measurable t) : Measurable (fun ω => deviation ν c (s ω) (t ω)) := by
  apply fiberReduce s hs (fun h f ω => deviation ν c (⟨h,f⟩ : State r j) (t ω))
  intro h Γ _ ω hω f hf
  by_cases hd : 2 ≤ r*h
  · simp only [deviation,dif_pos hd]
    have hmean := (statJoint f hf hd c).stronglyMeasurable.integral_prod_right' (ν:=ν)
    exact ((covarianceMeas f hf hd c (t ∘ ω) (ht.comp hω)).sub hmean.measurable).norm
  · simp only [deviation,dif_neg hd]; exact measurable_const

private theorem compactEq (f : Features r j h) (hd : 2 ≤ r*h) :
    compactFeature f hd = TrainingViews.feature (inherited f.frame hd) := funext (compactRepresents f hd)

theorem freshDeviation (ν : Measure (TrainingViews.View r)) [IsProbabilityMeasure ν]
    (c : Schedule) (hH : 0 ≤ c.clip) (hθ : 0 < c.threshold) (hN : 0 < N) (s : State r j) :
    (Empirical.batchLaw ν N).real {t | c.threshold/4 ≤ deviation ν c s t} ≤
      16*c.clip^4/(N*c.threshold^2) := by
  by_cases hd : 2 ≤ r*s.1
  · have mf : Measurable (compactFeature s.2 hd) := compactEq s.2 hd ▸ (TrainingViews.mfeature _)
    have bounds := TrainingViews.gramConcentration ν hN _ mf hH (by positivity : 0 < c.threshold/4)
    simp only [deviation,dif_pos hd,covariance]
    exact bounds.trans_eq (by ring_nf)
  · have eq : {t : Batch r N | c.threshold/4 ≤ deviation ν c s t} = ∅ := by
      ext t; simp [deviation,hd,show ¬ c.threshold/4 ≤ 0 by linarith]
    rw [eq,measureReal_empty]; positivity

def prefixPath (c : Schedule) {n : ℕ} (t : Fin n → Batch r N) (j : ℕ) : State r j :=
  run c j (fun i => if p : i.val<n then t ⟨i.val,p⟩ else fun _ => none)

theorem prefixAgrees (c : Schedule) {n : ℕ} (t : Fin n → Batch r N) (h : j ≤ n) :
    prefixPath c t j = run c j (FreshBatches.pastTape h t) := by
  unfold prefixPath
  apply congrArg
  funext i
  exact dif_pos (i.isLt.trans_le h)

theorem prefixNext (c : Schedule) {n : ℕ} (t : Fin n → Batch r N) (i : Fin n) :
    prefixPath c t (i.val+1) = step c (prefixPath c t i.val) (t i) := by
  change step c _ _ = _
  congr 1
  exact dif_pos i.isLt

def failure (ν : Measure (TrainingViews.View r)) (c : Schedule) (n N : ℕ) :
    Set (Fin n → Batch r N) := {t | ∃ i : Fin n, c.threshold/4 ≤ deviation ν c (prefixPath c t i.val) (t i)}

theorem measurableFailure (ν : Measure (TrainingViews.View r)) [IsProbabilityMeasure ν] (c : Schedule) (n N : ℕ) :
    MeasurableSet (failure ν c n N) := by
  change MeasurableSet {t | ∃ i : Fin n, _}
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro i
  have hm := FreshBatches.prefixLaw (Empirical.batchLaw ν N) (Nat.le_of_lt i.isLt)
  have hs : BorelState (fun t : Fin n → Batch r N => prefixPath c t i.val) := by
    simp_rw [prefixAgrees c _ (Nat.le_of_lt i.isLt)]
    exact (runMeasurable c i.val).comp hm.measurable
  exact measurableSet_le measurable_const (deviationMeas ν c _ hs _ (measurable_pi_apply i))

/-- Bound all adaptive deviations on one iid tape of physical batches. Each
fiber integrates over the next raw batch at the realized preceding state. -/
theorem failureBound (ν : Measure (TrainingViews.View r)) [IsProbabilityMeasure ν] (c : Schedule)
    (hH : 0 ≤ c.clip) (hθ : 0 < c.threshold) (hN : 0<N) (n : ℕ) :
    (Empirical.batchLaw (Empirical.batchLaw ν N) n).real (failure ν c n N) ≤
      n*(16*c.clip^4/(N*c.threshold^2)) := by
  let μ := Empirical.batchLaw ν N
  let δ : ℝ := 16*c.clip^4/(N*c.threshold^2)
  let bad (i : Fin n) := {x : (Fin i.val → Batch r N) × Batch r N |
    c.threshold/4 ≤ deviation ν c (run c i.val x.1) x.2}
  have mb (i : Fin n) : MeasurableSet (bad i) :=
    measurableSet_le measurable_const (deviationMeas ν c _ ((runMeasurable c i.val).comp measurable_fst) _ measurable_snd)
  have bound (i : Fin n) (prev : Fin i.val → Batch r N) : μ (Prod.mk prev ⁻¹' bad i) ≤ ENNReal.ofReal δ := by
    have hp := freshDeviation ν c hH hθ hN (run c i.val prev)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (show 0 ≤ δ by dsimp [δ]; positivity)).2 hp
  have Q := FreshBatches.adaptiveFailure μ n (fun _ => Set.univ) bad
    (fun _ => MeasurableSet.univ) mb (fun _ => ENNReal.ofReal δ) (fun i prev _ => bound i prev)
  have eq : failure ν c n N = {x | ∃ i : Fin n,
      FreshBatches.pastTape (Nat.le_of_lt i.isLt) x ∈ (Set.univ : Set (Fin i.val → Batch r N))
      ∧ (FreshBatches.pastTape (Nat.le_of_lt i.isLt) x,x i) ∈ bad i} := by
    ext t
    simp only [failure,Set.mem_setOf_eq,Set.mem_univ,true_and,bad]
    exact exists_congr (fun i => by rw [prefixAgrees c _ (Nat.le_of_lt i.isLt)])
  rw [eq]
  calc _ ≤ (∑ _ : Fin n, ENNReal.ofReal δ).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)) Q
       _ = _ := by simp [ENNReal.toReal_mul,δ,ENNReal.toReal_ofReal (by positivity : 0 ≤ 16*c.clip^4/((N:ℝ)*c.threshold^2))]


def space (s : State r j) : Submodule ℂ (TensorSpace r j) := LinearMap.range s.2.frame.toLinearMap

theorem widthSpace (s : State r j) : Module.finrank ℂ (space s) = s.1 := by
  rw [space,LinearMap.finrank_range_of_inj s.2.frame.injective]
  simp [V]

/-- Deterministic numerical inequalities at one phase and nominal signal scale.
The width and coordinate budget are public and uniform across previous histories. -/
structure Design {κ : Type*} [Fintype κ] (r n : ℕ) (c : Schedule) (ρ b : κ → ℝ) where
  degree : ℕ
  ceiling : ℝ
  low : ℝ
  size : ℝ
  signal : 2 ≤ r
  levels : 0<n
  width : 1≤c.width
  theta_pos : 0<c.threshold
  clip_pos : 0<c.clip
  q_nonneg : 0≤ceiling
  q_le_one : ceiling≤1
  orth (i) : ρ i^2+b i^2=1
  corr_nonneg (i) : 0≤ρ i
  corr_le (i) : ρ i ≤ ceiling
  rankBudget : 2*(Fintype.card κ*(r+r+degree).choose degree)≤c.width
  traceBudget : ceiling^(degree+1)*c.clip^2 ≤ c.width*c.threshold/100
  low_pos : 0<low
  thresholdBudget : 3*c.threshold/2 ≤ low*(clippingTolerance n)^2
  size_pos : 0<size
  dimension : (r:ℝ)*c.width ≤ size^2
  clipping : size*5^n/c.clip ≤ clippingTolerance n
  rotation : c.clip^4 ≤ (2:ℝ)^c.sweeps*(c.threshold/4)^2

variable {κ : Type*} [Fintype κ] [MeasurableSpace (Option κ)] [MeasurableSingletonClass (Option κ)]
variable {n : ℕ} {c : Schedule} {ρ b : κ → ℝ}

private theorem tol_nonneg (n : ℕ) : 0 ≤ clippingTolerance n := by unfold clippingTolerance; positivity

def matched (μ : Measure (Option κ)) (u : κ → V (Fin r)) (scale : κ → ℂ)
    (low : ℝ) (n : ℕ) (i : κ) := low ≤ μ.real {some i} ∧ 1≤‖u i‖ ∧ ‖u i‖≤2 ∧ 20*n*‖scale i‖^2≤1

set_option maxHeartbeats 1200000 in
private theorem localTransition (D : Design r n c ρ b) (μ : Measure (Option κ)) [IsProbabilityMeasure μ]
    (u : κ → V (Fin r)) (scale : κ → ℂ) (hN : 0<N)
    (s : State r j) (t : Batch r N) (hj : j<n) (hprev : s.1≤c.width)
    (acc : deviation (TrainingViews.viewLaw μ u scale ρ b) c s t ≤ c.threshold/4) :
    space (step c s t) ≤ liftedSpace (space s) ∧
    ∀ i, matched μ u scale D.low n i →
      ‖tensorExtend (u i) ((space s).starProjection (tensorPower j (u i))) -
        (space (step c s t)).starProjection (tensorPower (j+1) (u i))‖ ≤ 2*clippingTolerance n := by
  rcases s with ⟨h,f⟩
  by_cases hd : 2 ≤ r*h
  · let e := inherited f.frame hd
    let Z := solve f hd c t
    let K := Jacobi.retained Z.1 Z.2 c.threshold
    let old := LinearMap.range f.frame.toLinearMap
    have hh : h ≤ c.width := hprev
    have hc : (Fintype.card (Idx (r*h-2)) : ℝ) ≤ D.size^2 := by
      have hdim : Fintype.card (Idx (r*h-2)) = r*h := by simp [Idx]; omega
      rw [hdim,Nat.cast_mul]
      apply le_trans _ D.dimension
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)
    have Q := TrainingViews.singleStep μ hN old e (inheritedRange f.frame hd) u scale ρ b
      D.theta_pos D.clip_pos D.q_nonneg D.q_le_one D.orth D.corr_nonneg D.corr_le D.rankBudget D.traceBudget
      D.low_pos (tol_nonneg n) D.thresholdBudget hj D.size_pos hc D.clipping D.rotation t
    have ha : ‖covariance f hd c t - ∫ v, TrainingViews.featureGram (compactFeature f hd) c.clip v
        ∂TrainingViews.viewLaw μ u scale ρ b‖ ≤ c.threshold/4 := by
      simpa only [deviation,dif_pos hd] using acc
    rw [covariance,compactEq] at ha
    obtain ⟨hr,hcap⟩ := Q ha
    let empirical := Empirical.batchMean (TrainingViews.featureGram (TrainingViews.feature e) c.clip) t
    let Z' := JacobiLoop.output (asMatrix empirical) (TrainingViews.physicalHermitian (TrainingViews.feature e) c.clip t) c.sweeps
    have same : Z = Z' := congrArg (fun g : V (Fin r) → V (Idx (r*h-2)) =>
      JacobiLoop.output (asMatrix (Empirical.batchMean (TrainingViews.featureGram g c.clip) t))
        (TrainingViews.physicalHermitian g c.clip t) c.sweeps) (compactEq f hd)
    change Module.finrank ℂ (Jacobi.retained Z'.1 Z'.2 c.threshold) ≤ c.width at hr
    have rank : Module.finrank ℂ K ≤ c.width := by dsimp only [K]; rw [same]; exact hr
    have fit : (selected Z.2 c.threshold).card ≤ c.width := (selectedCount Z.2 c.threshold Z.1).le.trans rank
    have new : space (step c ⟨h,f⟩ t) = K.map e.toLinearMap := by
      have eq : step c (⟨h,f⟩ : State r j) t = ⟨(selected Z.2 c.threshold).card,
          nextFeatures f hd Z.1 (selected Z.2 c.threshold)⟩ := by
        simp only [step,dif_pos hd]; exact if_pos fit
      rw [eq]; exact nextRange f hd Z.1 Z.2 _
    rw [new]
    constructor
    · change K.map e.toLinearMap ≤ liftedSpace old
      rw [←inheritedRange f.frame hd]; rintro v ⟨y,_,rfl⟩; exact ⟨y,rfl⟩
    · rintro i ⟨hm,hlo,hhi,hv⟩
      change ‖tensorExtend (u i) (old.starProjection (tensorPower j (u i))) -
        ((Jacobi.retained Z.1 Z.2 c.threshold).map e.toLinearMap).starProjection (tensorPower (j+1) (u i))‖ ≤ _
      rw [same]
      exact hcap i hm hlo hhi hv
  · have hz : h=0 := by
      by_contra hn
      have hh : r*1 ≤ r*h := Nat.mul_le_mul_left r (Nat.one_le_iff_ne_zero.mpr hn)
      simp only [Nat.mul_one] at hh; exact hd (D.signal.trans hh)
    subst h
    have old : space (⟨0,f⟩ : State r j) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rw [widthSpace]
    have new : space (step c (⟨0,f⟩ : State r j) t) = ⊥ := by
      have eq : step c (⟨0,f⟩ : State r j) t = ⟨0,nullFeatures r (j+1)⟩ := dif_neg hd
      rw [eq]; exact emptyRange r (j+1)
    rw [new,old]
    refine ⟨bot_le,?_⟩
    intro i _
    have hzero : tensorExtend (u i) (0 : TensorSpace r j) = 0 := by ext t; simp [tensorExtend]
    simp [hzero,tol_nonneg]

set_option maxHeartbeats 900000 in
/-- On a measurable event of failure at most n·16H⁴/(Nθ²), the observable
finite tape produces simultaneous rank bounds and full tensor capture for all
matched components. All n levels use the previous computed thresholded basis. -/
theorem trainAll (D : Design r n c ρ b) (μ : Measure (Option κ)) [IsProbabilityMeasure μ]
    (u : κ → V (Fin r)) (scale : κ → ℂ) (hN : 0<N) :
    let ν := TrainingViews.viewLaw μ u scale ρ b
    ∃ G : Set (Fin n → Batch r N), MeasurableSet G ∧
      (Empirical.batchLaw (Empirical.batchLaw ν N) n).real Gᶜ ≤ n*(16*c.clip^4/(N*c.threshold^2)) ∧
      ∀ t ∈ G, (∀ j ≤ n, Module.finrank ℂ (space (prefixPath c t j)) ≤ c.width) ∧
        ∀ j ≤ n, ∀ i, matched μ u scale D.low n i →
          ‖tensorPower j (u i) - (space (prefixPath c t j)).starProjection (tensorPower j (u i))‖^2 ≤
            (1/200:ℝ)^j*(‖u i‖^2)^j := by
  intro ν
  refine ⟨(failure ν c n N)ᶜ,(measurableFailure ν c n N).compl,?_,?_⟩
  · simpa using failureBound ν c D.clip_pos.le D.theta_pos hN n
  · intro t ht
    let H := fun j => space (prefixPath c t j)
    have widths (j) (hj : j≤n) : (prefixPath c t j).1 ≤ c.width := by
      cases j with
      | zero => exact D.width
      | succ j => rw [prefixNext c t (⟨j,hj⟩ : Fin n)]; exact widthStep ..
    have transition (j : ℕ) (hj : j<n) :
        H (j+1) ≤ liftedSpace (H j) ∧ ∀ i, matched μ u scale D.low n i →
        ‖tensorExtend (u i) ((H j).starProjection (tensorPower j (u i))) -
            (H (j+1)).starProjection (tensorPower (j+1) (u i))‖ ≤ 2*clippingTolerance n := by
      let idx : Fin n := ⟨j,hj⟩
      have good : deviation ν c (prefixPath c t j) (t idx) ≤ c.threshold/4 :=
        le_of_lt (lt_of_not_ge (fun hb => ht ⟨idx,hb⟩))
      have A := localTransition D μ u scale hN (prefixPath c t j) (t idx) hj (widths j hj.le) good
      have heq : H (j+1) = space (step c (prefixPath c t j) (t idx)) :=
        congrArg space (prefixNext c t idx)
      rw [heq]
      exact A
    constructor
    · intro j hj; rw [widthSpace]; exact widths j hj
    · intro l hl i matched'
      have start : tensorPower 0 (u i) ∈ H 0 := by
        change _ ∈ LinearMap.range (initial r).toLinearMap
        rw [initialRange]; exact Submodule.mem_top
      by_cases hz : l=0
      · subst l
        change ‖tensorPower 0 (u i) - (H 0).starProjection (tensorPower 0 (u i))‖^2 ≤ _
        rw [(H 0).starProjection_eq_self_iff.mpr start]; simp
      · have hpos : 0<l := Nat.pos_of_ne_zero hz
        have htolerance : clippingTolerance n ≤ clippingTolerance l := by
          unfold clippingTolerance
          apply div_le_div₀ (Real.sqrt_nonneg _)
          · exact Real.sqrt_le_sqrt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl)
          · positivity
          · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hl)) (by norm_num)
        exact tensorCapture hpos (u i) matched'.2.1 H start
          (fun j hj => (transition j (hj.trans_le hl)).1)
          (fun j hj => ((transition j (hj.trans_le hl)).2 i matched').trans
            (mul_le_mul_of_nonneg_left htolerance (by norm_num)))

/-- In particular, the tested final space is the space stored by the
actual trainer on its entire tape. -/
theorem train (D : Design r n c ρ b) (μ : Measure (Option κ)) [IsProbabilityMeasure μ]
    (u : κ → V (Fin r)) (scale : κ → ℂ) (hN : 0<N) :
    let ν := TrainingViews.viewLaw μ u scale ρ b
    ∃ G : Set (Fin n → Batch r N), MeasurableSet G ∧
      (Empirical.batchLaw (Empirical.batchLaw ν N) n).real Gᶜ ≤ n*(16*c.clip^4/(N*c.threshold^2)) ∧
      ∀ t ∈ G, (∀ j ≤ n, Module.finrank ℂ (space (prefixPath c t j)) ≤ c.width) ∧
        ∀ i, matched μ u scale D.low n i →
          ‖tensorPower n (u i) - (space (run c n t)).starProjection (tensorPower n (u i))‖^2 ≤
            (1/200:ℝ)^n*(‖u i‖^2)^n := by
  intro ν
  obtain ⟨G,mG,fail,allgood⟩ := trainAll D μ u scale hN
  refine ⟨G,mG,fail,?_⟩
  intro t ht
  obtain ⟨hwidth,hcap⟩ := allgood t ht
  refine ⟨hwidth,?_⟩
  have last : prefixPath c t n = run c n t := prefixAgrees c t (le_refl _)
  simpa only [last] using hcap n le_rfl


/-- The basis obtained from the stored columns, indexed by the actual retained count. -/
def storedBasis (s : State r j) : OrthonormalBasis (Fin s.1) ℂ (space s) :=
  std.map s.2.frame.equivRange

/-- Observable tensor test score, evaluated through the compact recursion. -/
def score (s : State r j) (w : V (Fin r)) : ℝ := ‖s.2.eval w‖^2

theorem scoreProjection (s : State r j) (w : V (Fin r)) :
    score s w = ‖(space s).starProjection (tensorPower j w)‖^2 := by
  rw [score, s.2.represents, ← s.2.frame.norm_map (s.2.frame.toContinuousLinearMap.adjoint (tensorPower j w)),
    Training.embedAdjoint]
  rfl

theorem scoreMeas {Ω : Type*} [MeasurableSpace Ω] (s : Ω → State r j) (hs : BorelState s)
    (w : Ω → V (Fin r)) (hw : Measurable w) : Measurable (fun ω => score (s ω) (w ω)) := by
  apply fiberReduce s hs (fun h f ω => score (⟨h,f⟩ : State r j) (w ω))
  intro h Γ _ ω hω f hf
  simp only [score,Features.represents]
  exact ((adjointEval _ hf _ ((powerMeas r j).comp (hw.comp hω))).norm).pow_const _

/-- Apply the trained learner directly to an iid tape of a raw observable
experiment whose one-row readout is the masked physical view law. -/
theorem rawTrain {X : Type*} [MeasurableSpace X] (ξ : Measure X) [IsProbabilityMeasure ξ]
    (D : Design r n c ρ b) (μ : Measure (Option κ)) [IsProbabilityMeasure μ]
    (u : κ → V (Fin r)) (scale : κ → ℂ) (hN : 0<N) (read : X → TrainingViews.View r)
    (law : MeasurePreserving read ξ (TrainingViews.viewLaw μ u scale ρ b)) :
    let panel := fun (x : Fin n → Fin N → X) j i => read (x j i)
    ∃ G : Set (Fin n → Fin N → X), MeasurableSet G ∧
      (Empirical.batchLaw (Empirical.batchLaw ξ N) n).real Gᶜ ≤ n*(16*c.clip^4/(N*c.threshold^2)) ∧
      ∀ x ∈ G, (∀ j ≤ n, Module.finrank ℂ (space (prefixPath c (panel x) j)) ≤ c.width) ∧
        ∀ j ≤ n, ∀ i, matched μ u scale D.low n i →
          ‖tensorPower j (u i) - (space (prefixPath c (panel x) j)).starProjection (tensorPower j (u i))‖^2 ≤
            (1/200:ℝ)^j*(‖u i‖^2)^j := by
  intro panel
  let ν := TrainingViews.viewLaw μ u scale ρ b
  have level := measurePreserving_pi (fun _ : Fin N => ξ) (fun _ => ν) (fun _ => law)
  have full : MeasurePreserving panel (Empirical.batchLaw (Empirical.batchLaw ξ N) n)
      (Empirical.batchLaw (Empirical.batchLaw ν N) n) :=
    measurePreserving_pi (fun _ : Fin n => Empirical.batchLaw ξ N) (fun _ => Empirical.batchLaw ν N)
      (fun _ => level)
  obtain ⟨G,hG,bound,good⟩ := trainAll D μ u scale hN
  exact ⟨panel ⁻¹' G,full.measurable hG,(full.measureReal_preimage hG.compl.nullMeasurableSet).le.trans bound,
    fun x hx => good (panel x) hx⟩

end SeparatedGMM.RecursiveTraining
