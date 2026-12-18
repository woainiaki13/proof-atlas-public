import SeparatedGMM.IdealPlane
import SeparatedGMM.ProjectedCoarse

/-! Full-dimensional, original-tape initializer on either side of the dimension
cutoff, with a single Gaussian simulation and one fresh original-space pilot. -/
noncomputable section
set_option synthInstance.maxSize 1300
open MeasureTheory ProbabilityTheory Set Matrix
namespace SeparatedGMM.FullInitialization
open PhysicalLayout AffineFit BasinInitialization ProjectedCoarse
variable {k d s R p : ℕ}

abbrev Panel (d : ℕ) (A : Stage k p) := (Fin A.raw → Point d) × (Fin A.scalars → ℝ)
def batch (d : ℕ) (A : Stage k p) : Layout d (Panel d A) := pair (draws d A.raw) (normals d A.scalars)
def projectBatch (U : Plane d p) (A : Stage k p) (x : Panel d A) :=
  (fun j => project U.2 U.1 (x.1 j),x.2)
def centers (U : Plane d p) (A : Stage k p) (x : Panel d A) :=
  fun i => BasinNearest.back (Matrix.of U.2) U.1 (A.read (projectBatch U A x) i)

theorem projectLaw (U : Plane d p) (orth : (Matrix.of U.2)*(Matrix.of U.2)ᵀ=1) (P : Parameters k d) (A : Stage k p) :
    MeasurePreserving (projectBatch U A) ((batch d A).law P.law)
      ((Sampling.tape (projectedParameters U.2 U.1 P).law A.raw).prod (Sampling.tape (gaussianReal 0 1) A.scalars)) := by
  exact (measurePreserving_pi _ _ (fun _ : Fin A.raw => mixtureProjection _ orth _ P)).prod (MeasurePreserving.id _)

theorem centersMeasurable {Ω : Type*} [MeasurableSpace Ω] (A : Stage k p) (U : Ω → Plane d p)
    (mu : Measurable U) (X : Ω → Panel d A) (mx : Measurable X) : Measurable (fun w => centers (U w) A (X w)) := by
  have mp : Measurable (fun w => projectBatch (U w) A (X w)) := by
    apply Measurable.prodMk _ (measurable_snd.comp mx)
    apply measurable_pi_lambda; intro j
    apply measurable_pi_lambda; intro i
    change Measurable (fun w => ∑ l,(U w).2 i l*((X w).1 j l-(U w).1 l))
    exact Finset.measurable_sum _ (fun l _ => ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp
      (measurable_snd.comp mu))).mul (((measurable_pi_apply l).comp ((measurable_pi_apply j).comp (measurable_fst.comp mx))).sub
      ((measurable_pi_apply l).comp (measurable_fst.comp mu))))
  have meas := A.mread.comp mp
  apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
  change Measurable (fun w => (U w).1 j+∑ l,(U w).2 l j*A.read (projectBatch (U w) A (X w)) i l)
  exact ((measurable_pi_apply j).comp (measurable_fst.comp mu)).add (Finset.measurable_sum _ (fun l _ =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply l).comp (measurable_snd.comp mu))).mul
    ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp meas))))

private theorem measurableRough {Ω : Type*} [MeasurableSpace Ω] (P : Parameters k d)
    (c : Ω → Fin k → Point d) (mc : Measurable c) : MeasurableSet {w | ∃ τ, BasinNearest.Rough P (c w) τ} := by
  rw [setOf_exists]; apply MeasurableSet.iUnion; intro τ
  unfold BasinNearest.Rough
  rw [setOf_forall]; apply MeasurableSet.iInter; intro i
  rw [setOf_forall]; apply MeasurableSet.iInter; intro j
  by_cases h : i=j
  · subst j; simp
  · have m : MeasurableSet {w | dist (AffineSampling.vec (P.center i)) (AffineSampling.vec (c w (τ i))) ≤
        dist (AffineSampling.vec (P.center i)) (AffineSampling.vec (P.center j))/16} :=
      measurableSet_le (measurable_const.dist ((AffineSampling.mvec d).comp ((measurable_pi_apply (τ i)).comp mc))) measurable_const
    exact m.congr (by ext; simp [h])

abbrev Prefix (k d s R : ℕ) (A : Stage k (min d k)) :=
  IdealPlane.Input k d s R × Panel d A
def prefixLayout (k d s R : ℕ) (A : Stage k (min d k)) : Layout d (Prefix k d s R A) :=
  pair (IdealPlane.layout k d s R) (batch d A)

def fitted (k d s R : ℕ) (A : Stage k (min d k)) (w : Prefix k d s R A) := IdealPlane.plane k d s R w.1
def coarse (k d s R : ℕ) (A : Stage k (min d k)) (w : Prefix k d s R A) := centers (fitted k d s R A w) A w.2

def Good (P : Parameters k d) (s R : ℕ) (hk : 0<k) (A : Stage k (min d k)) (w : Prefix k d s R A) :=
  quality (fitted k d s R A w) P (P.scale (leastIndex P hk)) ∧ ∃ τ, BasinNearest.Rough P (coarse k d s R A w) τ

theorem goodMeasurable (P : Parameters k d) (s R : ℕ) (hk : 0<k) (A : Stage k (min d k)) :
    MeasurableSet {w | Good P s R hk A w} := by
  have mf : Measurable (fitted k d s R A) := (IdealPlane.measurablePlane ..).comp measurable_fst
  exact (mf (LowReadout.measurableQuality P _)).inter (measurableRough P _
    (centersMeasurable A _ mf Prod.snd measurable_snd))

private theorem residual (P : Parameters k d) (hk : 0<k) (U : Plane d p)
    (q : quality U P (P.scale (leastIndex P hk))) (i : Fin k) : error U.2 U.1 (P.center i)≤(P.scale i:ℝ)/100 :=
  (q i).trans (div_le_div_of_nonneg_right (show (P.scale (leastIndex P hk):ℝ)≤P.scale i from leastIndex_spec P hk i) (by norm_num))

theorem prefixRisk (P : Parameters k d) (hk : 3≤k) (hd : 0<d) (ks : k≤s) (hr : 1≤R)
    (prom : P.Promised s R fullSep) :
    let A := stage k (min d k) s R hk ks hr
    ((prefixLayout k d s R A).law P.law).real {w | ¬Good P s R (by omega) A w} ≤341/10000 := by
  intro A
  let ι := IdealPlane.layout k d s R
  let q := min d k
  let U := IdealPlane.plane k d s R
  let F := {x | quality (U x) P (P.scale (leastIndex P (by omega)))}
  let bad := {w | ¬Good P s R (by omega) A w}
  have fixed : ∀ x∈F, ((batch d A).law P.law).real (Prod.mk x ⁻¹' bad)≤3/100 := by
    intro x hx
    let Q := projectedParameters (U x).2 (U x).1 P
    have orth := IdealPlane.orth k d s R x
    have hp := projectedPromise (U x) P (by omega) (by omega) hr hx orth prom
    have pb := publicRisk Q hk ks hr (Nat.min_le_right ..) (show 0<q by dsimp [q]; omega) hp
    let ev := {z | ¬LowReadout.matched Q A.a (A.read z)}
    have mEv : MeasurableSet ev := (A.mread (LowReadout.matchedMeasurable Q A.a)).compl
    have inc : Prod.mk x ⁻¹' bad ⊆ projectBatch (U x) A ⁻¹' ev := by
      intro t h hit
      obtain ⟨π,cap⟩ := hit
      have rr := BasinNearest.roughOfProjected P (Matrix.of (U x).2) orth (U x).1
        (A.read (projectBatch (U x) A t)) π (residual P (by omega) _ hx) cap (margin (p:=q) P hk ks hr prom)
      exact h ⟨hx,π,rr.2⟩
    exact (measureReal_mono inc).trans (((projectLaw (U x) orth P A).measureReal_preimage mEv.nullMeasurableSet).le.trans pb)
  have mF : MeasurableSet F := (IdealPlane.measurablePlane ..) (LowReadout.measurableQuality P _)
  have h := HistoryPanels.integrateTraining (ι.law P.law) ((batch d A).law P.law) bad
    (goodMeasurable P s R (by omega) A).compl F mF (by norm_num)
    (IdealPlane.risk P (by omega) (by omega) hr prom) fixed
  exact h.trans_eq (by norm_num)

abbrev Tape (k d s R : ℕ) (A : Stage k (min d k)) := Prefix k d s R A × (Fin (pilotSize k s (min d k)) → Point d)
def layout (k d s R : ℕ) (A : Stage k (min d k)) : Layout d (Tape k d s R A) :=
  pair (prefixLayout k d s R A) (draws d (pilotSize k s (min d k)))
def estimateFrom (k d s R : ℕ) (hk : 3≤k) (ks : k≤s) (A : Stage k (min d k))
    (z : Tape k d s R A) : Parameters k d := estimate (Matrix.of (fitted k d s R A z.1).2)
      (fitted k d s R A z.1).1 (by omega) (pilotPositive (by omega) (by omega)) (coarse k d s R A z.1) z.2

theorem estimateMeasurable (k d s R : ℕ) (hk : 3≤k) (ks : k≤s) (A : Stage k (min d k)) :
    BorelParameters (estimateFrom k d s R hk ks A) := by
  let f := fitted k d s R A
  have mf : Measurable f := (IdealPlane.measurablePlane ..).comp measurable_fst
  have mc := centersMeasurable A f mf (Prod.snd : Prefix k d s R A → _) measurable_snd
  exact measurableEstimate (fun z : Tape k d s R A => Matrix.of (f z.1).2) (fun z => (f z.1).1)
    (show 0<k by omega) (pilotPositive (by omega) (by omega)) (fun z => coarse k d s R A z.1) Prod.snd
    (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((measurable_snd.comp mf).comp measurable_fst)))
    ((measurable_fst.comp mf).comp measurable_fst) (fun i => ((measurable_pi_apply i).comp mc).comp measurable_fst) measurable_snd

theorem idealRisk (P : Parameters k d) (hk : 3≤k) (hd : 0<d) (ks : k≤s) (hr : 1≤R)
    (prom : P.Promised s R fullSep) :
    let A := stage k (min d k) s R hk ks hr
    ((layout k d s R A).law P.law).real {w | ¬∃ τ, Basin P (estimateFrom k d s R hk ks A w) τ} ≤441/10000 := by
  intro A
  let f := fitted k d s R A
  let c := coarse k d s R A
  have mf : Measurable f := (IdealPlane.measurablePlane ..).comp measurable_fst
  have mc : Measurable c := centersMeasurable A f mf Prod.snd measurable_snd
  have big : 32≤fullSep := (show 32≤8192 by decide).trans sepLarge
  have h := afterHistory ((prefixLayout k d s R A).law P.law) P f c mf mc {w | Good P s R (by omega) A w}
    (goodMeasurable P s R (by omega) A) (prefixRisk P hk hd ks hr prom) hk ks (Nat.min_le_right ..) hd hr big prom
    (fun w _ => IdealPlane.orth k d s R w.1) (fun _ hw => hw.2) (fun _ hw => residual P (by omega) _ hw.1)
  exact h.trans_eq (by norm_num)

def budget (A k d s R : ℕ) (hk : 3≤k) (ks : k≤s) (hr : 1≤R) :=
  let L := layout k d s R (stage k (min d k) s R hk ks hr)
  L.raw+simSize A k d R L.scalars
def read (A k d s R : ℕ) (hk : 3≤k) (hd : 0<d) (ks : k≤s) (hr : 1≤R)
    (h : History d (budget A k d s R hk ks hr)) : Parameters k d :=
  let B := stage k (min d k) s R hk ks hr
  estimateFrom k d s R hk ks B (physical (layout k d s R B) A k R (by omega) hd h)

theorem readMeasurable (A s R : ℕ) (P : Parameters k d) (hk : 3≤k) (hd : 0<d) (ks : k≤s) (hr : 1≤R) :
    BorelParameters (read A k d s R hk hd ks hr) := by
  let B := stage k (min d k) s R hk ks hr
  let L := layout k d s R B
  have m := physicalMeasurable P L A R (by omega) hd
  have q := estimateMeasurable k d s R hk ks B
  exact ⟨fun i => (q.weight i).comp m,fun i => (q.center i).comp m,fun i => (q.scale i).comp m⟩

theorem physicalBasin :
    ∃ A : ℕ, 1≤A ∧ ∀ {k d s R : ℕ} (P : Parameters k d) (hk : 3≤k) (hd : 0<d) (ks : k≤s) (hr : 1≤R),
      P.Promised s R fullSep →
      (historyLaw P (budget A k d s R hk ks hr)).real {h | ¬∃ τ, Basin P (read A k d s R hk hd ks hr h) τ} ≤541/10000 := by
  obtain ⟨A,hA,bnd⟩ := PhysicalLayout.transfer
  refine ⟨A,hA,?_⟩
  intro k d s R P hk hd ks hr hp
  let B := stage k (min d k) s R hk ks hr
  let L := layout k d s R B
  have mbad : MeasurableSet {w | ¬∃ τ, Basin P (estimateFrom k d s R hk ks B w) τ} := by
    apply MeasurableSet.compl
    change MeasurableSet {w | ∃ τ, Basin P (estimateFrom k d s R hk ks B w) τ}
    rw [setOf_exists]; exact MeasurableSet.iUnion (fun τ => measurableBasin P _ (estimateMeasurable k d s R hk ks B) τ)
  have h := bnd P (by omega) hd (by omega) hr hp L _ mbad
  exact h.trans ((add_le_add_right (idealRisk P hk hd ks hr hp) _).trans_eq (by norm_num))

end SeparatedGMM.FullInitialization
