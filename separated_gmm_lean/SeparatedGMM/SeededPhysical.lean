import SeparatedGMM.SeededBands
import SeparatedGMM.PhysicalGrid

/-! # A numerical high-dimensional coarse-recovery theorem on the physical experiment -/
noncomputable section
set_option synthInstance.maxSize 512
open MeasureTheory Set
open scoped Matrix BigOperators
namespace SeparatedGMM.SeededPhysical
open PhaseRecovery SavedExperiment SeededBands
variable {k d r m n J N T s R sep A E l h : ℕ} {B low e C w α risk rankRate a ε err u D : ℝ}
variable {I : Type*} [MeasurableSpace I]

def setup (Q : I → ℕ → PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (k n A E l : ℕ) (low B C e : ℝ) : Setup I d r m :=
  ⟨TrainingSchedule.schedule A E n l r k low,Q,dim,C,e,B*Real.sqrt n,Real.sqrt 2*(1-Screen.lowerSlack C*e)⟩

def prototype (m : ℕ) (C e : ℝ) : PhysicalMask.Mask m 0 :=
  ⟨Fin.elim0,Fin.elim0,1,C,e⟩

/-- A graph scan appends at most the number of vertices on every input. -/
theorem entriesCount {t : ℕ} (P : Panel (Vec d) t) (rad : ℝ) (h : ℕ) : (entries P rad h).length ≤ t := by
  let part (i : Fin t) := if i ∈ keys P.graph h then [saved P rad i] else []
  have bounded (i : Fin t) : (part i).length ≤ 1 := by dsimp [part]; split <;> simp
  have scan {q : ℕ} (f : Fin q → List (Estimate (Vec d))) (hf : ∀ i, (f i).length≤1) :
      (List.ofFn f).flatten.length≤q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.ofFn_succ,List.flatten_cons,List.length_append]
      have t := ih (fun i => f i.succ) (fun i => hf i.succ)
      have z := hf 0
      omega
  exact scan part bounded

theorem historyCount {t : ℕ} (reader : ℕ → List (Estimate (Vec d)) → Panel (Vec d) t)
    (rad : ℝ) (h j : ℕ) : (history reader rad h j).length ≤ j*t := by
  induction j with
  | zero => simp [history]
  | succ j ih =>
    rw [history,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add ih (entriesCount ..)

/-- The active record budget for the next screen is determined on every tape
without any assumption that the observed graphs were pure. -/
theorem activeCount {t : ℕ} (read : ℕ → List (Estimate (Vec d)) → Panel (Vec d) t) (rad b C e : ℝ) (h j : ℕ) :
    let F := history read rad h j
    Fintype.card (PhysicalMask.Mask.activeIndex (SavedPhase.scales F) b C e) ≤ j*t := by
  intro F
  exact (Fintype.card_subtype_le _).trans (by simpa using historyCount read rad h j)

/-- Numerical hypotheses for the screened-grid/witness analysis. The shape
`Sizes` is evaluated just once on a dummy mask with public C,e. -/
structure Budgets (k d r m n J N T h s R sep A E l L : ℕ) (low B C e w α risk rankRate a ε err u : ℝ) : Prop where
  sizes : PhysicalGrid.Sizes (prototype m C e) k r n A E l low
  levelsRows : 0<N
  width_pos : 0<e
  width_small : e≤1/32
  fitWidth : C*e≤1/4
  tagDim : Real.sqrt n ≤ 2*e*Real.sqrt m
  meanBound : a≤C*Real.sqrt n
  scaleBound : err≤C*e
  multiplier : 0<B
  large : 512≤B^2
  expRank : 32*Real.exp (rankRate+3)≤B^2
  rank : (TrainingSchedule.width n l r k E:ℝ)≤Real.exp (rankRate*n)
  firstGrid : B*Real.sqrt n≤sep*Real.sqrt (Real.log ((s:ℝ)*R))/6
  lastGrid : 32*(Real.sqrt d+Real.sqrt n)≤(B*Real.sqrt n)*2^J
  mass : 0≤w
  rare_pos : 0≤α
  heavy : low≤w^2*α
  pairRisk : 0<risk
  rare : α≤risk
  tensorError : Real.log (16*((J:ℝ)+1)/risk)≤n
  maskError : Real.log (4*(2*(L*T:ℕ)+1:ℝ)/risk)≤m*e^2/16
  groups : 0<h
  countDim : d≤h
  mean_pos : 0≤a
  tail_pos : 0≤u
  subsetMeans : 4*(Real.log (T+1:ℝ)+u+1)≤a^2
  radial_pos : 0<ε
  radial_small : ε≤1

/-- The cost on one fixed eligible phase history, before multiplying by the
number of phases. -/
def cost (k d m n J N T h : ℕ) (c : RecursiveTraining.Schedule) (e w risk ε u : ℝ) : ℝ :=
  GridTraining.error J n N c (Real.exp (-(m:ℝ)*e^2/16)) +
  ((T:ℝ)^2*risk+k*Real.exp ((h:ℝ)-T*w/2)+(T+1:ℝ)*Real.exp (-u)+T*(2*Real.exp (-(d:ℝ)*ε^2/16)))

theorem costPositive {L : ℕ} (H : Budgets k d r m n J N T h s R sep A E l L low B C e w α risk rankRate a ε err u) :
    0≤cost k d m n J N T h (TrainingSchedule.schedule A E n l r k low) e w risk ε u := by
  unfold cost GridTraining.error
  have hp := H.pairRisk.le
  positivity

/-- A correct projected separation together with public arithmetic bounds
supplies every deterministic premise for the actual tensor pair test. -/
theorem geometry {Hc L : ℕ} (p : Parameters k d) (hp : p.Promised s R sep)
    (Q : PhysicalSplit.Rotation d) (dim : (r+r)+m≤d) (M : PhysicalMask.Mask m Hc)
    (H : Budgets k d r m n J N T h s R sep A E l L low B C e w α risk rankRate a ε err u)
    (mC : M.C=C) (me : M.e=e) (fit : M.Good Q dim p n) (hH : Hc≤L*T)
    (rotation : ∀ i j, i≠j → Parameters.dist₂ (p.center i) (p.center j)/3 ≤ ‖PhysicalEdge.meanDiff p Q dim i j‖) :
    GridTraining.Geometry p Q dim M (B*M.b*Real.sqrt n) α risk J n (TrainingSchedule.width n l r k E) := by
  have hh : M.e≤1/32 := me ▸ H.width_small
  have comp : Screen.lowerSlack M.C*M.e ≤ 1/2 := by rw [mC,me]; exact H.sizes.slim
  have scaleChoice : B*M.b*Real.sqrt n ≤ sep*M.b*Real.sqrt (Real.log ((s:ℝ)*R))/6 := by
    nlinarith only [mul_le_mul_of_nonneg_left H.firstGrid fit.hb.le]
  refine ⟨fit,hh,by have := H.multiplier; have := fit.hb; have := H.sizes.levels; positivity,?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left H.lastGrid fit.hb.le]
  · exact PhysicalEdge.admissibleSeparation p hp Q dim M fit.hb.le comp rotation scaleChoice
  · rw [me]
    apply PhysicalEdge.riskAtTolerance H.sizes.levels fit.hb H.multiplier H.large H.expRank H.width_pos.le H.width_small
      H.rank H.pairRisk H.rare H.tensorError
    apply le_trans _ H.maskError
    apply Real.log_le_log (by have := H.pairRisk; positivity)
    have pos := H.pairRisk.le
    gcongr


private theorem noiseEq {Hc : ℕ} (M : PhysicalMask.Mask m Hc) (hb : 0<M.b)
    (narrow : Screen.lowerSlack M.C*M.e≤1/2) :
    M.b*(Real.sqrt 2*(1-Screen.lowerSlack M.C*M.e)) = Real.sqrt (PhysicalGrid.variance M:ℝ) := by
  have pos : 0≤M.b*(Real.sqrt 2*(1-Screen.lowerSlack M.C*M.e)) :=
    mul_nonneg hb.le (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
  conv_lhs => rw [←Real.sqrt_sq pos]
  congr 1
  change _ = 2*M.b^2*(1-Screen.lowerSlack M.C*M.e)^2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

omit [MeasurableSpace I] in
/-- The observable decision in one genuinely fresh phase packet, on every
eligible saved history and good fixed rotation. No statistical premise is
imposed on the history-dependent training output. -/
theorem fixedPhase (p : Parameters k d) (hp : p.Promised s R sep) (hk : 0<k)
    (Q : I → ℕ → PhysicalSplit.Rotation d) (dim : (r+r)+m≤d) (first : I → ℝ)
    {L : ℕ} (H : Budgets k d r m n J N T h s R sep A E l L low B C e w α risk rankRate a ε err u)
    (weights : ∀ i, w≤p.weight i) (j : Fin L) (x : I × (Fin j.val → Packet k d r n N T))
    (orth : Q x.1 j*(Q x.1 j)ᵀ=1)
    (rotation : ∀ i v, i≠v → Parameters.dist₂ (p.center i) (p.center v)/3 ≤ ‖PhysicalEdge.meanDiff p (Q x.1 j) dim i v‖) :
    let plan := setup Q dim k n A E l low B C e
    eligible (J:=J) p plan first a err (Real.sqrt d) h j x →
    (packetLaw p (PhysicalViews.RowLaw p r) n N T).real {pkt | fails (J:=J) p plan first a ε h j x pkt} ≤
      cost k d m n J N T h plan.c e w risk ε u := by
  intro plan valid
  let F := savedPrefix (J:=J) plan x.1 x.2 (first x.1) (Real.sqrt d) h j
  let band := SavedPhase.band (first x.1) e j
  let M := SavedPhase.mask (Q x.1 j) dim F band C e
  have me : M.e=e := rfl
  have mC : M.C=C := rfl
  have fit : M.Good (Q x.1 j) dim p n := eligibleMaskGood p plan first a err h j x hk orth
    (show 0≤C by linarith only [show 1≤C from H.sizes.fitConstant]) H.width_pos (show e≤1/2 by linarith only [H.width_small]) H.fitWidth
    H.tagDim H.meanBound H.scaleBound valid
  have sizes : PhysicalGrid.Sizes M k r n A E l low :=
    ⟨H.sizes.signal,H.sizes.levels,H.sizes.logBin,H.sizes.logDegree,H.sizes.dimension,H.sizes.components,
      H.sizes.mass,H.sizes.massBudget,H.sizes.fitConstant,H.sizes.slim,H.sizes.decay⟩
  have count : Fintype.card (PhysicalMask.Mask.activeIndex (SavedPhase.scales F) band C e) ≤ L*T :=
    (activeCount (reader (J:=J) plan x.1 x.2 (first x.1)) (Real.sqrt d) band C e h j).trans (Nat.mul_le_mul_right _ j.isLt.le)
  have geo := geometry p hp (Q x.1 j) dim M H mC me fit count rotation
  let S := B*M.b*Real.sqrt n
  let datas := PhysicalGrid.atScale (k:=k) (J:=J) M (Q x.1 j) dim S
  obtain ⟨G,mG,hG,pairs⟩ := PhysicalGrid.edges p M (Q x.1 j) dim fit sizes H.multiplier H.large H.width_small H.levelsRows
    H.mass H.rare_pos weights H.heavy geo
  have q := HistoryPanels.trainedPanel (GridTraining.law (PhysicalViews.RowLaw p r) n N) p
    (GridTraining.test plan.c datas (Q x.1 j) dim M S) (fun _ => M.target p)
    (GridTraining.testMeasurable _ _ (fun _ => PhysicalViews.mobserve ..) _ _ _ _) (fun i => by
      by_cases z : M.target p i <;> simp [z]) T h w weights H.groups H.countDim H.mean_pos H.tail_pos H.subsetMeans
    H.radial_pos H.radial_small H.pairRisk.le G mG hG pairs
  have base : band*plan.initialMultiplier=S := by change M.b*(B*Real.sqrt n) = _; dsimp [S]; ring
  have noise : band*plan.noiseMultiplier=Real.sqrt (PhysicalGrid.variance M:ℝ) := noiseEq M fit.hb sizes.slim
  rw [failureEq]
  change (packetLaw p (PhysicalViews.RowLaw p r) n N T).real (HistoryPanels.failure p
    (GridTraining.test plan.c (fun i => PhysicalViews.observe M (Q x.1 j) dim (PhysicalEdge.grid (band*plan.initialMultiplier) i)
      (band*plan.noiseMultiplier)) (Q x.1 j) dim M (band*plan.initialMultiplier)) (fun _ => M.target p) T h a ε) ≤ _
  rw [base,noise]; exact q


private theorem distance (x y : Point d) : Parameters.dist₂ x y =
    dist (WithLp.toLp 2 x : Vec d) (WithLp.toLp 2 y) := by
  rw [dist_eq_norm,←Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
  simp [Parameters.dist₂,Real.norm_eq_abs,sq_abs]

/-- Global projected high-dimensional initialization, from the raw pilot and
fresh paired Gaussian perturbation and graph observations in each band. The
cost of a bad rotation seed is charged once. Everything besides the projection
quality of that seed and its sampling law is a public numerical inequality. -/
theorem recovery (p : Parameters k d) (hp : p.Promised s R sep)
    (π : Measure I) [IsProbabilityMeasure π] (raw : I → GlobalBands.Raw k d)
    (rp : MeasurePreserving raw π (Measure.pi (fun _ : Fin (3400*k+3400*k) => p.law)))
    (Q : I → ℕ → PhysicalSplit.Rotation d) (dim : (r+r)+m≤d)
    (mQ : ∀ z i j, Measurable (fun x => Q x z i j)) (safe : Set I) (msafe : MeasurableSet safe)
    {seedRisk : ℝ} (rotationRisk : π.real safeᶜ≤seedRisk)
    (orth : ∀ x ∈ safe, ∀ j, Q x j*(Q x j)ᵀ=1)
    (rot : ∀ x ∈ safe, ∀ j i v, i≠v → Parameters.dist₂ (p.center i) (p.center v)/3 ≤
      ‖PhysicalEdge.meanDiff p (Q x j) dim i v‖)
    (hk : 0<k) (hd : 0<d) (hR : 1≤R) (he : 0≤e) (hw : 1≤Real.sqrt d*e)
    (weight : w≤1/(s:ℝ)) (hsum : a+Real.sqrt d*ε≤err*Real.sqrt d)
    (hD : 4*a≤D) (herr : err≤1/2) (merge : 2*a+2*D<sep*Real.sqrt (Real.log ((s:ℝ)*R))) :
    let L := GlobalBands.lastPhase k d R e he hw+1
    let plan := setup Q dim k n A E l low B C e
    let ν := packetLaw p (PhysicalViews.RowLaw p r) n N T
    Budgets k d r m n J N T h s R sep A E l L low B C e w α risk rankRate a ε err u →
      (π.prod (Sampling.tape ν L)).real {z |
        let data := savedPrefix (J:=J) plan z.1 z.2 (GlobalBands.first k d R hk (raw z.1)) (Real.sqrt d) h L
        ¬∃ τ : Fin (finalKeys data D).card ≃ Fin k, ∀ j, Fits (fun i => WithLp.toLp 2 (p.center i))
          (fun i => (p.scale i:ℝ)) a err (representatives data D j) (τ j)}
      ≤ seedRisk+1/100+L*cost k d m n J N T h plan.c e w risk ε u := by
  intro L plan ν H
  let first := fun z => GlobalBands.first k d R hk (raw z)
  let phaseCost := cost k d m n J N T h plan.c e w risk ε u
  have sep' (i j : Fin k) (ne : i≠j) :
      (2*a+2*D)*max (p.scale i:ℝ) (p.scale j:ℝ) < dist (WithLp.toLp 2 (p.center i) : Vec d) (WithLp.toLp 2 (p.center j)) := by
    have maxp : 0<max (p.scale i:ℝ) (p.scale j:ℝ) := (show 0<(p.scale i:ℝ) from p.positive i).trans_le (le_max_left ..)
    have strict := mul_lt_mul_of_pos_right merge maxp
    calc
      _ < _ := strict
      _ = sep*max (p.scale i:ℝ) (p.scale j:ℝ)*Real.sqrt (Real.log ((s:ℝ)*R)) := by ring
      _ ≤ Parameters.dist₂ (p.center i) (p.center j) := hp.2.2 i j ne
      _ = _ := distance _ _
  obtain ⟨i,_,imin⟩ := Finset.exists_min_image Finset.univ (fun j : Fin k => (p.scale j:ℝ))
    ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have who := SeededBands.recoveryOn (J:=J) p π (PhysicalViews.RowLaw p r) hk hd hR H.groups raw rp plan mQ
    safe msafe rotationRisk (show 0<(p.scale i:ℝ) from p.positive i) (fun j => imin j (Finset.mem_univ _))
    (fun j => hp.2.1 j i) (le_refl _) he hw H.mean_pos hsum hD herr sep' (fun _ => phaseCost)
    (fun _ => costPositive H) (fun j x hx eligible =>
      fixedPhase p hp hk Q dim first H (fun i => weight.trans (hp.1 i)) j x (orth x.1 hx j) (rot x.1 hx j) eligible)
  apply who.trans
  change seedRisk+1/100+(∑ _ : Fin L,phaseCost) ≤ seedRisk+1/100+L*phaseCost
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]


/-- Pilot vector observations and an independent d²-scalar tape for the single
rotation reused at every band. -/
abbrev Seed (k d : ℕ) := GlobalBands.Raw k d × (Fin (d*d) → ℝ)
def seedLaw (p : Parameters k d) : Measure (Seed k d) :=
  (Sampling.tape p.law (3400*k+3400*k)).prod (Sampling.tape (ProbabilityTheory.gaussianReal 0 1) (d*d))
instance (p : Parameters k d) : IsProbabilityMeasure (seedLaw p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))
local instance (d : ℕ) : MeasurableSpace (HaarGS.Mat d) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))
def seedQ (z : Seed k d) (_ : ℕ) := HaarGS.fromTape d z.2

/-- Actual Gaussian QR fixes one rotation on the original pilot/noise input.
The finite tape law, orthogonality, projected separation and their exceptional
probability are proved here without requiring a rotation as an external witness. -/
theorem gaussian (p : Parameters k d) (hp : p.Promised s R sep)
    (hk : 0<k) (hd : 8≤d) (hR : 1≤R) (he : 0≤e) (hw : 1≤Real.sqrt d*e)
    (weight : w≤1/(s:ℝ)) (hsum : a+Real.sqrt d*ε≤err*Real.sqrt d)
    (hD : 4*a≤D) (herr : err≤1/2) (merge : 2*a+2*D<sep*Real.sqrt (Real.log ((s:ℝ)*R))) :
    let r := d/4
    let m := HaarRotation.screeningDim d
    let L := GlobalBands.lastPhase k d R e he hw+1
    let plan := setup (@seedQ k d) (HaarRotation.splitSize d) k n A E l low B C e
    let ν := packetLaw p (PhysicalViews.RowLaw p r) n N T
    Budgets k d r m n J N T h s R sep A E l L low B C e w α risk rankRate a ε err u →
      ((seedLaw p).prod (Sampling.tape ν L)).real {z |
        let data := savedPrefix (J:=J) plan z.1 z.2 (GlobalBands.first k d R hk z.1.1) (Real.sqrt d) h L
        ¬∃ τ : Fin (finalKeys data D).card ≃ Fin k, ∀ j, Fits (fun i => WithLp.toLp 2 (p.center i))
          (fun i => (p.scale i:ℝ)) a err (representatives data D j) (τ j)}
      ≤ (k:ℝ)^2*(2*Real.exp (-(d:ℝ)/432))+1/100+L*cost k d m n J N T h plan.c e w risk ε u := by
  intro r m L plan ν H
  let aux := Sampling.tape (ProbabilityTheory.gaussianReal 0 1) (d*d)
  let safe := {x : Seed k d | x.2 ∉ HaarRotation.tapeBad p.center}
  have ms : MeasurableSet safe := measurable_snd (HaarRotation.tapeBadMeasurable p.center).compl
  have raw : MeasurePreserving (Prod.fst : Seed k d → _) (seedLaw p) (Measure.pi (fun _ : Fin (3400*k+3400*k) => p.law)) :=
    measurePreserving_fst
  have noise : MeasurePreserving (Prod.snd : Seed k d → _) (seedLaw p) aux := measurePreserving_snd
  have hrisk : (seedLaw p).real safeᶜ ≤ (k:ℝ)^2*(2*Real.exp (-(d:ℝ)/432)) := by
    rw [show safeᶜ=Prod.snd ⁻¹' (HaarRotation.tapeBad p.center) by ext; simp [safe]]
    exact (noise.measureReal_preimage (HaarRotation.tapeBadMeasurable p.center).nullMeasurableSet).le.trans
      (HaarRotation.tapeRotation hd p.center)
  have mQ (z : ℕ) (i j : Fin d) : Measurable (fun x : Seed k d => seedQ x z i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((HaarGS.fromTapeLaw d).measurable.comp measurable_snd))
  exact recovery p hp (seedLaw p) Prod.fst raw seedQ (HaarRotation.splitSize d) mQ safe ms hrisk
    (fun x hx _ => (HaarRotation.goodTape p.center x.2 hx).1)
    (fun x hx _ i j _ => (HaarRotation.goodTape p.center x.2 hx).2 i j)
    hk (by omega) hR he hw weight hsum hD herr merge H

end SeparatedGMM.SeededPhysical
