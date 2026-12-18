import SeparatedGMM.AffineHistory

/-! Exact compilation of independent bounded array/product layouts to two
flat finite streams: raw observations and jointly simulated Gaussian scalars. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SeparatedGMM.PhysicalLayout

private theorem pairShuffle {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun t : (A × B) × (C × D) => ((t.1.1,t.2.1),(t.1.2,t.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  let s := (measurePreserving_prodAssoc b c d).symm
  let u := (Measure.measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d)
  let v := measurePreserving_prodAssoc c b d
  exact (measurePreserving_prodAssoc a c (b.prod d)).symm.comp
    (((MeasurePreserving.id a).prod (v.comp (u.comp s))).comp (measurePreserving_prodAssoc a b (c.prod d)))

structure Layout (d : ℕ) (Y : Type*) [MeasurableSpace Y] where
  raw : ℕ
  scalars : ℕ
  decode : (Fin raw → Point d) × (Fin scalars → ℝ) → Y
  law : Measure (Point d) → Measure Y
  prob (μ : Measure (Point d)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ)
  exactLaw (μ : Measure (Point d)) [IsProbabilityMeasure μ] : MeasurePreserving decode
    ((Sampling.tape μ raw).prod (Sampling.tape (gaussianReal 0 1) scalars)) (law μ)

variable {d : ℕ} {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
instance (L : Layout d Y) (μ : Measure (Point d)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (L.law μ) := L.prob μ

def draws (d n : ℕ) : Layout d (Fin n → Point d) where
  raw := n
  scalars := 0
  decode := Prod.fst
  law := fun μ => Sampling.tape μ n
  prob _ := inferInstance
  exactLaw _ := measurePreserving_fst

def normals (d n : ℕ) : Layout d (Fin n → ℝ) where
  raw := 0
  scalars := n
  decode := Prod.snd
  law := fun _ => Sampling.tape (gaussianReal 0 1) n
  prob _ := inferInstance
  exactLaw _ := measurePreserving_snd

def draw (d : ℕ) : Layout d (Point d) where
  raw := 1
  scalars := 0
  decode := fun t => t.1 0
  law := fun μ => μ
  prob _ := inferInstance
  exactLaw μ := (measurePreserving_eval (fun _ : Fin 1 => μ) 0).comp measurePreserving_fst

def pair (a : Layout d Y) (b : Layout d Z) : Layout d (Y × Z) where
  raw := a.raw+b.raw
  scalars := a.scalars+b.scalars
  law := fun μ => (a.law μ).prod (b.law μ)
  prob _ := inferInstance
  decode := fun t =>
    let x := TapeLayout.split a.raw b.raw t.1
    let g := TapeLayout.split a.scalars b.scalars t.2
    (a.decode (x.1,g.1), b.decode (x.2,g.2))
  exactLaw μ := ((a.exactLaw μ).prod (b.exactLaw μ)).comp ((pairShuffle _ _ _ _).comp
    ((TapeLayout.splitLaw μ a.raw b.raw).prod (TapeLayout.splitLaw (gaussianReal 0 1) a.scalars b.scalars)))

def array (n : ℕ) (a : Layout d Y) : Layout d (Fin n → Y) where
  raw := n*a.raw
  scalars := n*a.scalars
  law := fun μ => Sampling.tape (a.law μ) n
  prob _ := inferInstance
  decode := fun t i => a.decode (TapeLayout.blocks a.raw n t.1 i,TapeLayout.blocks a.scalars n t.2 i)
  exactLaw μ := by
    intro inst
    let join := (measurePreserving_arrowProdEquivProdArrow (Fin a.raw → Point d) (Fin a.scalars → ℝ) (Fin n)
      (fun _ => Sampling.tape μ a.raw) (fun _ => Sampling.tape (gaussianReal 0 1) a.scalars)).symm
    exact (measurePreserving_pi _ _ (fun _ : Fin n => a.exactLaw μ)).comp
      (join.comp ((TapeLayout.blocksLaw μ a.raw n).prod (TapeLayout.blocksLaw (gaussianReal 0 1) a.scalars n)))

abbrev simSize (A k _d R q : ℕ) := TapeLayout.nObs k q (GaussianTape.rejectCount k q)+
  TapeLayout.nBits q (GaussianTape.rootCount A k R q)

def physical (L : Layout d Y) (A k R : ℕ) (hk : 0<k) (hd : 0<d)
    (h : History d (L.raw+simSize A k d R L.scalars)) : Y :=
  let t := AffineFit.partition L.raw (simSize A k d R L.scalars) h
  L.decode (t.1,TapeLayout.simulate k d R L.scalars A hk hd t.2)

theorem physicalMeasurable {k : ℕ} (P : Parameters k d) (L : Layout d Y) (A R : ℕ)
    (hk : 0<k) (hd : 0<d) : Measurable (physical L A k R hk hd) := by
  let q := L.scalars
  have ms : Measurable (TapeLayout.simulate k d R q A hk hd) :=
    (GaussianTape.outputMeasurable hk (⟨0,hd⟩ : Fin d) _ _ _ _ _).comp
      (TapeLayout.layoutLaw P _ _ _ (Nat.le_add_right ..) (Nat.le_add_left ..)).measurable
  exact (L.exactLaw P.law).measurable.comp ((measurable_id.prodMap ms).comp (AffineFit.partitionLaw P L.raw _).measurable)

theorem transfer :
    ∃ A : ℕ, 1≤A ∧ ∀ {k d s R C : ℕ} (P : Parameters k d) (hk : 0<k) (hd : 0<d),
      0<s → 1≤R → P.Promised s R C → ∀ {Y : Type} [MeasurableSpace Y] (L : Layout d Y)
      (S : Set Y), MeasurableSet S →
      (historyLaw P _).real (physical L A k R hk hd ⁻¹' S) ≤ (L.law P.law).real S + 1/100 := by
  obtain ⟨A,hA,bnd⟩ := TapeLayout.canonicalNormalTape
  refine ⟨A,hA,?_⟩
  intro k d s R C P hk hd hs hR prom Y _ L S mS
  let q := L.scalars
  let sim := TapeLayout.simulate k d R q A hk hd
  let O := Sampling.tape P.law L.raw
  let H := historyLaw P (simSize A k d R q)
  let G := Sampling.tape (gaussianReal 0 1) q
  have ms : Measurable sim := (GaussianTape.outputMeasurable hk (⟨0,hd⟩ : Fin d) _ _ _ _ _).comp
    (TapeLayout.layoutLaw P _ _ _ (Nat.le_add_right ..) (Nat.le_add_left ..)).measurable
  haveI : IsProbabilityMeasure (H.map sim) := Measure.isProbabilityMeasure_map ms.aemeasurable
  have bg : SimulatorTransfer.EventBound (H.map sim) G (ENNReal.ofReal (1/100)) := by
    intro V mV
    have h := (abs_le.mp (bnd P hk hd hs hR prom q V mV)).2
    rw [Measure.map_apply ms mV,←ofReal_measureReal,←ofReal_measureReal (μ:=G),
      ←ENNReal.ofReal_add measureReal_nonneg (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by change H.real (sim ⁻¹' V)-G.real V≤1/100 at h; linarith)
  have mE := (L.exactLaw P.law).measurable mS
  have simLaw := ((MeasurePreserving.id O).prod (show MeasurePreserving sim H (H.map sim) from ⟨ms,rfl⟩)).comp
    (AffineFit.partitionLaw P L.raw _)
  have h := SimulatorTransfer.fixedLeft O (H.map sim) G bg (L.decode ⁻¹' S) mE
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_measureReal,ENNReal.ofReal_add measureReal_nonneg (by norm_num),ofReal_measureReal]
  exact ((simLaw.measure_preimage mE.nullMeasurableSet).trans_le h).trans_eq
    (congrArg (fun x => x+ENNReal.ofReal (1/100)) ((L.exactLaw P.law).measure_preimage mS.nullMeasurableSet))

end SeparatedGMM.PhysicalLayout
