import SeparatedGMM.TrainingSchedule
import SeparatedGMM.PhysicalTestFamily

/-! # Training and testing on the full finite grid with a fixed previous phase -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SeparatedGMM.GridTraining
open RecursiveTraining Capture

abbrev Tape (X : Type*) (n N : ℕ) := Fin n → Fin N → X
abbrev law {X : Type*} [MeasurableSpace X] (ξ : Measure X) (n N : ℕ) :=
  Empirical.batchLaw (Empirical.batchLaw ξ N) n

def readTape {X : Type*} {n N r : ℕ} (read : X → TrainingViews.View r)
    (t : Tape X n N) : Fin n → Batch r N := fun j i => read (t j i)

theorem readMeasurable {X : Type*} [MeasurableSpace X] {n N r : ℕ}
    (read : X → TrainingViews.View r) (m : Measurable read) : Measurable (readTape (n:=n) (N:=N) read) :=
  measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun i => m.comp ((measurable_pi_apply i).comp (measurable_pi_apply j))))

def spaces {X : Type*} {J n N r : ℕ} (c : Schedule) (read : Fin (J+1) → X → TrainingViews.View r)
    (t : Tape X n N) (a : Fin (J+1)) := space (run c n (readTape (read a) t))

/-- The varying-rank frame returned by the trainer has Borel ambient projection columns. -/
theorem stateProjection {Ω : Type*} [MeasurableSpace Ω] {r n : ℕ}
    (s : Ω → State r n) (hs : BorelState s) (v : TensorSpace r n) :
    Measurable (fun ω => (space (s ω)).starProjection v) := by
  apply glue (fun ω => (s ω).1) hs.fst
  intro h
  let f := fixedFrame s h
  have b := fixedMeas s hs h
  have m := operatorEval f b (fun x => (f x).toContinuousLinearMap.adjoint v)
    (adjointEval f b (fun _ => v) measurable_const)
  convert m using 1
  funext x
  rw [Training.embedAdjoint]
  change (LinearMap.range (s x.val).2.frame.toLinearMap).starProjection v =
    (LinearMap.range (fixedFrame s h x).toLinearMap).starProjection v
  have eq (z : State r n) (H : z.1=h) : LinearMap.range z.2.frame.toLinearMap =
      LinearMap.range (H ▸ z.2.frame : Frame r n h).toLinearMap := by cases H; rfl
  exact congrArg (fun K : Submodule ℂ (TensorSpace r n) => K.starProjection v) (eq (s x.val) x.property)

theorem columns {X : Type*} [MeasurableSpace X] {n N r J : ℕ} (c : Schedule)
    (read : Fin (J+1) → X → TrainingViews.View r) (mr : ∀ a, Measurable (read a)) (a : Fin (J+1))
    (v : TensorSpace r n) :
    Measurable (fun t : Tape X n N => (spaces c read t a).starProjection v) :=
  stateProjection _ ((runMeasurable c n).comp (readMeasurable (read a) (mr a))) v

/-- Ideal retained atoms may be indexed by the admissible-label subtype. The
observable readout and its exceptional leakage event are supplied independently. -/
structure Model {κ X : Type*} [Fintype κ] [MeasurableSpace (Option κ)] [MeasurableSingletonClass (Option κ)]
    [MeasurableSpace X] (ξ : Measure X) (μ : Measure (Option κ)) (J n r : ℕ) (c : Schedule)
    (read : Fin (J+1) → X → TrainingViews.View r) where
  mean : Fin (J+1) → κ → PhysicalEdge.V r
  scale : Fin (J+1) → κ → ℂ
  corr : κ → ℝ
  innovation : κ → ℝ
  design : Design r n c corr innovation
  ideal : Fin (J+1) → X → TrainingViews.View r
  push (a) : MeasurePreserving (ideal a) ξ (TrainingViews.viewLaw μ (mean a) (scale a) corr innovation)
  measurableRead (a) : Measurable (read a)
  leak : Set X
  measurableLeak : MeasurableSet leak
  agree (x) : x ∉ leak → ∀ a, read a x = ideal a x

private theorem rowFailures {X : Type*} [MeasurableSpace X] (ξ : Measure X) [IsProbabilityMeasure ξ]
    (n N : ℕ) (bad : Set X) (mb : MeasurableSet bad) :
    let F := ⋃ z : Fin n × Fin N, {t : Tape X n N | t z.1 z.2 ∈ bad}
    MeasurableSet F ∧ (law ξ n N).real F ≤ (n:ℝ)*N*ξ.real bad := by
  intro F
  let get (z : Fin n × Fin N) (t : Tape X n N) := t z.1 z.2
  have mp (z) : MeasurePreserving (get z) (law ξ n N) ξ :=
    (measurePreserving_eval (fun _ : Fin N => ξ) z.2).comp
      (measurePreserving_eval (fun _ : Fin n => Empirical.batchLaw ξ N) z.1)
  refine ⟨MeasurableSet.iUnion (fun z => (mp z).measurable mb),?_⟩
  apply (measureReal_iUnion_fintype_le (μ:=law ξ n N) (fun z => (get z) ⁻¹' bad)).trans
  simp only [fun z => (mp z).measureReal_preimage mb.nullMeasurableSet]
  simp

variable {κ X : Type*} [Fintype κ] [MeasurableSpace (Option κ)] [MeasurableSingletonClass (Option κ)]
  [MeasurableSpace X] {ξ : Measure X} [IsProbabilityMeasure ξ] {μ : Measure (Option κ)} [IsProbabilityMeasure μ]
  {J n r N : ℕ} {c : Schedule} {read : Fin (J+1) → X → TrainingViews.View r}

def error (J n N : ℕ) (c : Schedule) (leak : ℝ) : ℝ :=
  ((J+1:ℕ):ℝ)*(n*(16*c.clip^4/(N*c.threshold^2))) + (n:ℝ)*N*leak

/-- At all nominal scales simultaneously, the frames computed from the actual readout
capture every matched atom. Dependence among scale readouts on the same row is allowed. -/
theorem grid (M : Model ξ μ J n r c read) (hN : 0<N) :
    ∃ G : Set (Tape X n N), MeasurableSet G ∧
      (law ξ n N).real Gᶜ ≤ error J n N c (ξ.real M.leak) ∧
      ∀ t ∈ G, (∀ a, Module.finrank ℂ (spaces c read t a) ≤ c.width) ∧
        ∀ a i, matched μ (M.mean a) (M.scale a) M.design.low n i →
          ‖tensorPower n (M.mean a i) - (spaces c read t a).starProjection (tensorPower n (M.mean a i))‖^2 ≤
            (1/200:ℝ)^n*(‖M.mean a i‖^2)^n := by
  classical
  choose S mS hS cap using fun a => rawTrain ξ M.design μ (M.mean a) (M.scale a) hN (M.ideal a) (M.push a)
  let F := ⋃ z : Fin n × Fin N, {t : Tape X n N | t z.1 z.2 ∈ M.leak}
  have row := rowFailures ξ n N M.leak M.measurableLeak
  let bad := (⋃ a, (S a)ᶜ) ∪ F
  have bound : (law ξ n N).real (⋃ a, (S a)ᶜ) ≤ ((J+1:ℕ):ℝ)*(n*(16*c.clip^4/(N*c.threshold^2))) := by
    apply (measureReal_iUnion_fintype_le (μ:=law ξ n N) _).trans
    exact (Finset.sum_le_sum (fun a _ => hS a)).trans_eq (by simp)
  refine ⟨badᶜ,((MeasurableSet.iUnion (fun a => (mS a).compl)).union row.1).compl,?_,?_⟩
  · rw [compl_compl]
    exact (measureReal_union_le _ _).trans (add_le_add bound row.2)
  intro t ht
  have ok (a) : t ∈ S a := by
    by_contra! hn; exact ht (Or.inl (mem_iUnion.mpr ⟨a,hn⟩))
  have eq (a) : readTape (read a) t = readTape (M.ideal a) t := by
    funext j i
    exact M.agree _ (fun e => ht (Or.inr (mem_iUnion.mpr ⟨(j,i),e⟩))) a
  have last (a) : prefixPath c (readTape (M.ideal a) t) n = run c n (readTape (read a) t) := by
    rw [eq a]; exact prefixAgrees c _ (le_refl _)
  constructor
  · intro a
    change Module.finrank ℂ (space (run c n (readTape (read a) t))) ≤ _
    rw [←last a]
    exact (cap a t (ok a)).1 n le_rfl
  · intro a i hm
    change ‖_ - (space (run c n (readTape (read a) t))).starProjection _‖^2 ≤ _
    rw [←last a]
    exact (cap a t (ok a)).2 n le_rfl i hm


/-- Relation between the accepted-atom model and true ordered component
labels, including the precise heavy-pair cutoff used by the fresh-edge bound. -/
structure Calibration {k d m H : ℕ} (M : Model ξ μ J n r c read) (p : Parameters k d)
    (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d) (mask : PhysicalMask.Mask m H)
    (S₀ w α : ℝ) where
  atom (i j : Fin k) (ad : mask.admissible p i j) : κ
  mass (i j ad) : μ.real {some (atom i j ad)} = (p.weight i:ℝ)*p.weight j*mask.acceptance Q dim p i j
  mean (a i j ad) : M.mean a (atom i j ad) =
    PhysicalEdge.scale (PhysicalEdge.grid S₀ a) (PhysicalEdge.meanDiff p Q dim i j)
  variance (a i j ad) : 20*n*‖M.scale a (atom i j ad)‖^2 ≤ 1
  lower : M.design.low ≤ w^2*α

/-- The phase geometry is frozen before training, so it involves neither the
newly trained frames nor any assumption about their residuals. -/
structure Geometry {k d r m H : ℕ} (p : Parameters k d) (Q : PhysicalSplit.Rotation d)
    (dim : (r+r)+m≤d) (mask : PhysicalMask.Mask m H) (S₀ α riskBudget : ℝ) (J n width : ℕ) : Prop where
  good : mask.Good Q dim p n
  small : mask.e ≤ 1/32
  positive : 0<S₀
  top : 32*mask.b*(Real.sqrt d+Real.sqrt n) ≤ S₀*2^J
  lowerGrid (i j : Fin k) : i≠j → mask.admissible p i j → S₀ ≤ ‖PhysicalEdge.meanDiff p Q dim i j‖
  numeric : PhysicalEdge.risk H m J n width mask.e α (PhysicalEdge.stdCap mask.b mask.e/S₀) ≤ riskBudget

variable {k d m H : ℕ} {p : Parameters k d} {Q : PhysicalSplit.Rotation d}
  {dim : (r+r)+m≤d} {mask : PhysicalMask.Mask m H} {S₀ w α riskBudget : ℝ}

theorem trainedAt (M : Model ξ μ J n r c read) (C : Calibration M p Q dim mask S₀ w α)
    (P : Geometry p Q dim mask S₀ α riskBudget J n c.width) (hN : 0<N) :
    ∃ G : Set (Tape X n N), MeasurableSet G ∧
      (law ξ n N).real Gᶜ ≤ error J n N c (ξ.real M.leak) ∧
      ∀ t ∈ G, PhysicalEdge.TrainedAt p Q dim mask S₀ (spaces c read t) w α riskBudget c.width := by
  obtain ⟨G,mG,prob,captured⟩ := grid M hN
  refine ⟨G,mG,prob,?_⟩
  intro t ht
  obtain ⟨widths,cap⟩ := captured t ht
  refine ⟨P.good,P.small,P.positive,P.top,P.lowerGrid,widths,?_,P.numeric⟩
  intro i j _ ad mass a u hu hv
  let tag := C.atom i j ad
  have eq : M.mean a tag = u := C.mean a i j ad
  have wh : M.design.low ≤ μ.real {some tag} := (C.lower.trans mass).trans_eq (C.mass i j ad).symm
  have hmatch : matched μ (M.mean a) (M.scale a) M.design.low n tag :=
    ⟨wh,eq ▸ hu,eq ▸ hv,C.variance a i j ad⟩
  simpa only [eq] using cap a tag hmatch

/-- The actual pair test evaluates the compact features saved at the end of
each scale's recursion. The full tensor ambient basis is used only in its proof. -/
def test (c : Schedule) (read : Fin (J+1) → X → TrainingViews.View r)
    (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d) (mask : PhysicalMask.Mask m H) (S₀ : ℝ)
    (t : Tape X n N) : EdgePanel.Test d :=
  let sig := PhysicalEdge.observedSignal Q dim
  EdgePanel.boundedTest (mask.screen Q dim) (fun z => ‖sig z‖) (PhysicalEdge.normCut mask.b d n)
    (fun a z => RecursiveTraining.score (run c n (readTape (read a) t)) (PhysicalEdge.scale (PhysicalEdge.grid S₀ a) (sig z)))
    ((1/4:ℝ)^n/4)

omit [MeasurableSpace X] in
theorem testFamily (c : Schedule) (read : Fin (J+1) → X → TrainingViews.View r)
    (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d) (mask : PhysicalMask.Mask m H) (S₀ : ℝ) :
    test (n:=n) (N:=N) c read Q dim mask S₀ =
    PhysicalEdge.family (fun _ => Q) dim (fun _ => mask) (fun _ => S₀) (spaces c read) := by
  funext t
  simp only [test,PhysicalEdge.family,PhysicalEdge.test,PhysicalEdge.score,RecursiveTraining.scoreProjection,spaces]

theorem testMeasurable (c : Schedule) (read : Fin (J+1) → X → TrainingViews.View r)
    (mr : ∀ a, Measurable (read a)) (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (mask : PhysicalMask.Mask m H) (S₀ : ℝ) :
    Measurable (Function.uncurry (test (n:=n) (N:=N) c read Q dim mask S₀)) := by
  rw [testFamily]
  exact PhysicalEdge.familyMeasurable _ _ _ _ _ (fun _ _ => measurable_const) (fun _ _ => measurable_const)
    (fun _ => measurable_const) measurable_const measurable_const measurable_const measurable_const
    (fun a j => columns c read mr a _)

/-- The same fresh tagged panel is tested at every pair of vertices. Conditional
on the previous phase, the complete error includes ideal training errors, leaked
training rows, and the pair/occupancy/mean/scale errors of the one actual panel. -/
theorem panel (M : Model ξ μ J n r c read) (C : Calibration M p Q dim mask S₀ w α)
    (P : Geometry p Q dim mask S₀ α riskBudget J n c.width) (hN : 0<N)
    {T h : ℕ} {a u ε : ℝ} (hw : 0≤w) (hα : 0≤α) (hwt : ∀ i, w ≤ p.weight i)
    (hh : 0<h) (hd : d≤h) (ha : 0≤a) (hu : 0≤u) (sched : 4*(Real.log (T+1:ℝ)+u+1) ≤ a^2)
    (hp : 0<ε) (hε : ε≤1) (hr : 0≤riskBudget) :
    ((law ξ n N).prod (Sampling.tape (Latent.oneDraw p) T)).real (HistoryPanels.failure p
      (test c read Q dim mask S₀) (fun _ => mask.target p) T h a ε) ≤
      error J n N c (ξ.real M.leak) + ((T:ℝ)^2*riskBudget + k*Real.exp ((h:ℝ)-T*w/2) +
        (T+1:ℝ)*Real.exp (-u) + T*(2*Real.exp (-(d:ℝ)*ε^2/16))) := by
  rw [testFamily]
  obtain ⟨G,mG,bound,cert⟩ := trainedAt M C P hN
  exact PhysicalEdge.trainedPanel (law ξ n N) p (fun _ => Q) dim (fun _ => mask) (fun _ => S₀)
    (spaces c read) (fun _ _ => measurable_const) (fun _ _ => measurable_const) (fun _ => measurable_const)
    measurable_const measurable_const measurable_const measurable_const
    (fun a _ => columns c read M.measurableRead a _) hw hα hwt hh hd ha hu sched hp hε hr G mG bound cert


/-- A block of independent rows, one per grid scale, is also a valid single
row of the shared-input theorem. This implements a disjoint-tape allocation. -/
def disjoint (M : Model ξ μ J n r c read) :
    Model (Empirical.batchLaw ξ (J+1)) μ J n r c (fun a (x : Fin (J+1) → X) => read a (x a)) where
  mean := M.mean
  scale := M.scale
  corr := M.corr
  innovation := M.innovation
  design := M.design
  ideal a x := M.ideal a (x a)
  push a := (M.push a).comp (measurePreserving_eval (fun _ : Fin (J+1) => ξ) a)
  measurableRead a := (M.measurableRead a).comp (measurable_pi_apply a)
  leak := ⋃ a : Fin (J+1), {x : Fin (J+1) → X | x a ∈ M.leak}
  measurableLeak := MeasurableSet.iUnion (fun a => (measurable_pi_apply a) M.measurableLeak)
  agree x h a := M.agree (x a) (fun bad => h (mem_iUnion.mpr ⟨a,bad⟩)) a

def disjointCalibration (M : Model ξ μ J n r c read) (C : Calibration M p Q dim mask S₀ w α) :
    Calibration (disjoint M) p Q dim mask S₀ w α :=
  ⟨C.atom,C.mass,C.mean,C.variance,C.lower⟩

omit [IsProbabilityMeasure μ] in
theorem disjointLeak (M : Model ξ μ J n r c read) :
    (Empirical.batchLaw ξ (J+1)).real (disjoint M).leak ≤ ((J+1:ℕ):ℝ)*ξ.real M.leak := by
  apply (measureReal_iUnion_fintype_le (μ:=Empirical.batchLaw ξ (J+1)) _).trans
  have mass (a : Fin (J+1)) : (Empirical.batchLaw ξ (J+1)).real {x | x a ∈ M.leak} = ξ.real M.leak :=
    (measurePreserving_eval (fun _ : Fin (J+1) => ξ) a).measureReal_preimage M.measurableLeak.nullMeasurableSet
  simp only [mass]
  simp

/-- In the disjoint-tape version, each bad raw row costs its leakage probability
once. There are (J+1)nN such rows over the grid. -/
theorem disjointPanel (M : Model ξ μ J n r c read) (C : Calibration M p Q dim mask S₀ w α)
    (P : Geometry p Q dim mask S₀ α riskBudget J n c.width) (hN : 0<N)
    {T h : ℕ} {a u ε : ℝ} (hw : 0≤w) (hα : 0≤α) (hwt : ∀ i, w ≤ p.weight i)
    (hh : 0<h) (hd : d≤h) (ha : 0≤a) (hu : 0≤u) (sched : 4*(Real.log (T+1:ℝ)+u+1) ≤ a^2)
    (hp : 0<ε) (hε : ε≤1) (hr : 0≤riskBudget) :
    ((law (Empirical.batchLaw ξ (J+1)) n N).prod (Sampling.tape (Latent.oneDraw p) T)).real
      (HistoryPanels.failure p (test c (fun a (x : Fin (J+1) → X) => read a (x a)) Q dim mask S₀)
        (fun _ => mask.target p) T h a ε) ≤
      error J n N c (((J+1:ℕ):ℝ)*ξ.real M.leak) + ((T:ℝ)^2*riskBudget + k*Real.exp ((h:ℝ)-T*w/2) +
        (T+1:ℝ)*Real.exp (-u) + T*(2*Real.exp (-(d:ℝ)*ε^2/16))) := by
  apply (panel (disjoint M) (disjointCalibration M C) P hN hw hα hwt hh hd ha hu sched hp hε hr).trans
  exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left (disjointLeak M) (by positivity)) _) _

/-- The same dyadic accuracy schedule as in the test forces the matched-training
variance condition at every grid scale. Here t and v are the signal and
perturbation coordinate variances; nonnegative correlation guarantees v ≤ t. -/
theorem trainingVariance {b e B : ℝ} {n J : ℕ} (hb : 0<b) (hB : 0<B) (large : 512≤B^2)
    (hn : 0<n) (he : 0≤e) (he' : e≤1/32) (t v : NNReal)
    (hv : v ≤ t) (ht : Real.sqrt (t:ℝ) ≤ PhysicalEdge.stdCap b e) (a : Fin (J+1)) :
    let S := PhysicalEdge.grid (B*b*Real.sqrt (n:ℝ)) a
    20*n*‖((S⁻¹*Real.sqrt ((t:ℝ)+v):ℝ):ℂ)‖^2 ≤ 1 := by
  intro S
  let cap := PhysicalEdge.stdCap b e
  let base := B*b*Real.sqrt (n:ℝ)
  have pos : 0<base := by dsimp [base]; positivity
  have cp : 0≤cap := (Real.sqrt_nonneg _).trans ht
  have bs : base≤S := by
    change base ≤ base*2^a.val
    exact le_mul_of_one_le_right pos.le (one_le_pow₀ (by norm_num))
  have s : 0<S := pos.trans_le bs
  have hcap := PhysicalEdge.stdCapRatioSq hb hB hn he he'
  change (cap/base)^2 ≤ 4/(B^2*n) at hcap
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have tcap : (t:ℝ)≤cap^2 := by
    have z := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    simpa [Real.sq_sqrt] using z
  have vv : (v:ℝ)≤t := hv
  have vart : (t:ℝ)+v≤2*cap^2 := by linarith only [vv,tcap]
  have mono := div_le_div_of_nonneg_left (show 0≤2*cap^2 by positivity) (sq_pos_of_pos pos)
    (pow_le_pow_left₀ pos.le bs 2)
  have small : ((t:ℝ)+v)/S^2 ≤ 2*(4/(B^2*n)) := calc
    _ ≤ (2*cap^2)/S^2 := div_le_div_of_nonneg_right vart (sq_nonneg _)
    _ ≤ 2*cap^2/base^2 := mono
    _ = 2*(cap/base)^2 := by ring
    _ ≤ _ := by gcongr
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,inv_pow,Real.sq_sqrt (by positivity),←div_eq_inv_mul]
  apply (mul_le_mul_of_nonneg_left small (by positivity : 0≤20*(n:ℝ))).trans
  field_simp
  nlinarith only [large,np]

end SeparatedGMM.GridTraining
