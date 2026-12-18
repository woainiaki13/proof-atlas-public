import SeparatedGMM.PhysicalGrid

/-! The conditional pair risk on every possible training tape and the joint
failure probability for an independent fresh pair. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace SeparatedGMM.PhysicalGrid
open PhysicalViews PhysicalSplit PhysicalEdge

/-- A fresh tagged pair is tested with the grid learned from the first coordinate. -/
def jointBad {Ω : Type*} {k d : ℕ} (test : Ω → EdgePanel.Test d) (target : Fin k → Prop) :
    Set (Ω × (EdgePanel.Tagged k d × EdgePanel.Tagged k d)) :=
  {z | z.2 ∈ EdgePanel.badPair (test z.1) target}

theorem jointBad_measurable {Ω : Type*} [MeasurableSpace Ω] {k d : ℕ}
    (test : Ω → EdgePanel.Test d) (ht : Measurable (Function.uncurry test)) (target : Fin k → Prop) :
    MeasurableSet (jointBad test target) := by
  let Z := Ω × (EdgePanel.Tagged k d × EdgePanel.Tagged k d)
  have a : Measurable (fun z : Z => z.2.1.1) := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have b : Measurable (fun z : Z => z.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have val : Measurable (fun z : Z => test z.1 (z.2.1.2,z.2.2.2)) :=
    ht.comp (measurable_fst.prodMk ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have eq := measurableSet_eq_fun_of_countable a b
  have yes := a ((Set.toFinite {i | target i}).measurableSet)
  exact (eq.compl.inter (val (measurableSet_singleton true))).union
    (eq.inter (yes.inter (val (measurableSet_singleton false))))

/-- The fresh-pair estimate is ε on the certified training tapes. On every other
tape it is bounded by one, and their entire probability is charged once when
the training sample and the fresh pair are drawn independently. -/
theorem edgesEveryTape {k d m H r n J : ℕ}
    (p : Parameters k d) (M : PhysicalMask.Mask m H) (Q : Rotation d) (dim : (r+r)+m≤d)
    {A E h N : ℕ} {low B w α ε : ℝ} (fit : M.Good Q dim p n) (sizes : Sizes M k r n A E h low)
    (hB : 0<B) (large : 512≤B^2) (he : M.e≤1/32) (Npos : 0<N)
    (hw : 0≤w) (hα : 0≤α) (weights : ∀ i, w≤p.weight i) (heavy : low≤w^2*α)
    (geo : GridTraining.Geometry p Q dim M (B*M.b*Real.sqrt n) α ε J n (TrainingSchedule.width n h r k E)) :
    let c := TrainingSchedule.schedule A E n h r k low
    let base := B*M.b*Real.sqrt n
    let read := atScale (k:=k) (J:=J) M Q dim base
    let μ := GridTraining.law (RowLaw p r) n N
    let δ := GridTraining.error J n N c (Real.exp (-(m:ℝ)*M.e^2/16))
    let test := GridTraining.test (n:=n) (N:=N) c read Q dim M base
    ∃ G : Set (GridTraining.Tape (Row k d r) n N), MeasurableSet G ∧ μ.real Gᶜ ≤ δ ∧
      (∀ t, (taggedPair p).real (EdgePanel.badPair (test t) (M.target p)) ≤ if t∈G then ε else 1) ∧
      (μ.prod (taggedPair p)).real (jointBad test (M.target p)) ≤ δ+ε := by
  intro c base read μ δ test
  obtain ⟨G,mg,mass,good⟩ := edges p M Q dim fit sizes hB large he Npos hw hα weights heavy geo
  refine ⟨G,mg,mass,?_,?_⟩
  · intro t
    by_cases ht : t∈G
    · simpa only [if_pos ht] using good t ht
    · rw [if_neg ht]
      simpa using (measureReal_mono (μ:=taggedPair p) (Set.subset_univ (EdgePanel.badPair (test t) (M.target p))))
  · have testMeas : Measurable (Function.uncurry test) :=
      GridTraining.testMeasurable c read (fun _=>mobserve ..) Q dim M base
    have nonneg : 0≤ε := hα.trans ((le_max_left ..).trans ((le_max_right ..).trans geo.numeric))
    exact HistoryPanels.integrateTraining μ (taggedPair p) _ (jointBad_measurable test testMeas _) G mg nonneg mass good

end SeparatedGMM.PhysicalGrid
