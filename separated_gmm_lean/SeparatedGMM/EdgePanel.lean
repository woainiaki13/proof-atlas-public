import SeparatedGMM.PhaseRecovery

/-! Transfer a test's two-draw error probability to the graph and saved-record
conditions on a fresh panel. The graph tests each unordered pair in sampling
order. Its data input contains just the observed points. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace SeparatedGMM.EdgePanel
open PhaseRecovery

variable {k d m : ℕ}
abbrev Tagged (k d : ℕ) := Fin k × Point d
abbrev Test (d : ℕ) := Point d × Point d → Bool

/-- After checking the observable screen and the norm cutoff, scan the finite
grid of trained tensor scores. Equality at the tensor threshold declares far. -/
def boundedTest {J : ℕ} (screen : Test d) (signalNorm : Point d × Point d → ℝ)
    (normCut : ℝ) (score : Fin J → Point d × Point d → ℝ) (threshold : ℝ) : Test d :=
  fun x => screen x && decide (signalNorm x ≤ normCut) &&
    (List.finRange J).all (fun i => decide (score i x < threshold))

theorem boundedTest_near {J : ℕ} (screen : Test d) (signalNorm : Point d × Point d → ℝ)
    (normCut : ℝ) (score : Fin J → Point d × Point d → ℝ) (threshold : ℝ) (x : Point d × Point d) :
    boundedTest screen signalNorm normCut score threshold x = true ↔
      (screen x=true ∧ signalNorm x≤normCut) ∧ ∀ i, score i x < threshold := by
  simp [boundedTest,List.all_eq_true]

theorem boundedTestMeasurable {J : ℕ} (screen : Test d) (hs : Measurable screen)
    (signalNorm : Point d × Point d → ℝ) (hn : Measurable signalNorm) (normCut : ℝ)
    (score : Fin J → Point d × Point d → ℝ) (hf : ∀ i, Measurable (score i)) (threshold : ℝ) :
    Measurable (boundedTest screen signalNorm normCut score threshold) := by
  let F := boundedTest screen signalNorm normCut score threshold
  have ev : {x | F x=true} =
      ((screen ⁻¹' {true} ∩ {x | signalNorm x ≤ normCut}) ∩
        ⋂ i, {x | score i x < threshold}) := by
    ext x
    simpa only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_setOf_eq,
      Set.mem_iInter] using boundedTest_near screen signalNorm normCut score threshold x
  have pos : MeasurableSet {x | F x=true} := by
    rw [ev]
    exact ((hs (measurableSet_singleton true)).inter (measurableSet_le hn measurable_const)).inter
      (MeasurableSet.iInter (fun i => measurableSet_lt (hf i) measurable_const))
  apply measurable_to_countable'
  intro flag
  cases flag
  · apply pos.compl.congr
    ext x
    change (¬ F x=true) ↔ F x=false
    cases F x <;> simp
  · exact pos

/-- Taking two distinct coordinates from an iid panel has the ordinary product
law, including when other pair evaluations on the panel have a common vertex. -/
theorem distinctPairLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (i j : Fin m) (hij : i ≠ j) :
    MeasurePreserving (fun t : Fin m → X => (t i,t j)) (Measure.pi (fun _ => μ)) (μ.prod μ) := by
  let ν := Measure.pi (fun _ : Fin m => μ)
  have ind : iIndepFun (fun l (t : Fin m → X) => t l) ν :=
    iIndepFun_pi (μ:=fun _ : Fin m => μ) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hi := measurePreserving_eval (fun _ : Fin m => μ) i
  have hj := measurePreserving_eval (fun _ : Fin m => μ) j
  refine ⟨hi.measurable.prodMk hj.measurable, ?_⟩
  have h := (indepFun_iff_map_prod_eq_prod_map_map hi.measurable.aemeasurable hj.measurable.aemeasurable).mp
    (ind.indepFun hij)
  exact h.trans (congrArg₂ Measure.prod hi.map_eq hj.map_eq)

/-- A true result means that the observed pair is declared near. The earlier sample
is passed first, so an unordered graph is defined even for an ordered test. -/
def graph (test : Test d) (Y : Fin m → Point d) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ test (Y (min i j),Y (max i j)) = true
  symm := by intro i j h; exact ⟨h.1.symm,by simpa only [min_comm j i,max_comm j i] using h.2⟩
  loopless := by intro i h; exact h.1 rfl

def panel (test : Test d) (Y : Fin m → Vec d) : Panel (Vec d) m where
  sample := Y
  graph := graph test (fun i => WithLp.ofLp (Y i))
  test := fun i j => inferInstanceAs (Decidable (i ≠ j ∧
    test (WithLp.ofLp (Y (min i j)), WithLp.ofLp (Y (max i j))) = true))

/-- In the analysis, an error is either a near edge across different labels or
a far declaration between two members of one current target label. -/
def badPair (test : Test d) (target : Fin k → Prop) : Set (Tagged k d × Tagged k d) :=
  {z | (z.1.1 ≠ z.2.1 ∧ test (z.1.2,z.2.2)=true) ∨
    (z.1.1=z.2.1 ∧ target z.1.1 ∧ test (z.1.2,z.2.2)=false)}

theorem measurableBadPair (test : Test d) (ht : Measurable test) (target : Fin k → Prop) :
    MeasurableSet (badPair test target) := by
  have lab : Measurable (fun z : Tagged k d × Tagged k d => z.1.1) := measurable_fst.comp measurable_fst
  have other : Measurable (fun z : Tagged k d × Tagged k d => z.2.1) := measurable_fst.comp measurable_snd
  have val : Measurable (fun z : Tagged k d × Tagged k d => test (z.1.2,z.2.2)) :=
    ht.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have heq := measurableSet_eq_fun_of_countable lab other
  have tar := lab ((Set.toFinite {i | target i}).measurableSet)
  exact (heq.compl.inter (val (measurableSet_singleton true))).union
    (heq.inter (tar.inter (val (measurableSet_singleton false))))

/-- The tagged two-draw error integrates the component-pair error using the true
raw weights. Failure of the screen for a target-label pair and acceptance for
distinct labels are included in this common event. -/
theorem badPairMixture (p : Parameters k d) (test : Test d) (ht : Measurable test)
    (target : Fin k → Prop) :
    ((Latent.oneDraw p).prod (Latent.oneDraw p)).real (badPair test target) =
      ∑ i, ∑ j, (p.weight i : ℝ)*(p.weight j : ℝ)*
        ((Screen.spherical (p.center i) (p.scale i)).prod (Screen.spherical (p.center j) (p.scale j))).real
          {x | ((i,x.1),(j,x.2)) ∈ badPair test target} := by
  let c (i) := Screen.spherical (p.center i) (p.scale i)
  let μ (i : Fin k) := (c i).map (Prod.mk i)
  let l (i : Fin k) := (p.weight i : ℝ≥0∞) • μ i
  have tag (i : Fin k) : Measurable (Prod.mk i : Point d → Tagged k d) := measurable_const.prodMk measurable_id
  have eq : Latent.oneDraw p = Measure.sum l := (Measure.sum_fintype _).symm
  have hm := measurableBadPair test ht target
  have instanceμ (i : Fin k) : IsProbabilityMeasure (μ i) := Measure.isProbabilityMeasure_map (tag i).aemeasurable
  have fibre (i j : Fin k) : (μ i).prod (μ j) (badPair test target) =
      (c i).prod (c j) {x | ((i,x.1),(j,x.2)) ∈ badPair test target} := by
    rw [show (μ i).prod (μ j) = ((c i).prod (c j)).map (Prod.map (Prod.mk i) (Prod.mk j)) from
      Measure.map_prod_map _ _ (tag i) (tag j),Measure.map_apply ((tag i).prodMap (tag j)) hm]
    rfl
  change (((Latent.oneDraw p).prod (Latent.oneDraw p)) _).toReal = _
  rw [eq,Measure.prod_sum]
  simp only [Measure.sum_apply _ hm,tsum_fintype,l,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,smul_eq_mul,fibre]
  rw [ENNReal.toReal_sum (fun _ _ => by finiteness),Fintype.sum_prod_type]
  simp [c,ENNReal.toReal_mul,measureReal_def,mul_assoc,mul_left_comm]

def correctEdges (G : SimpleGraph (Fin m)) (label : Fin m → Fin k) (target : Fin k → Prop) : Prop :=
  (∀ i j, G.Adj i j → label i = label j) ∧
    ∀ l, target l → ∀ i j, label i=l → label j=l → i ≠ j → G.Adj i j

private theorem edgesOfPairs (test : Test d) (target : Fin k → Prop) (z : Fin m → Tagged k d)
    (pair : ∀ i j, i < j → (z i,z j) ∉ badPair test target) :
    correctEdges (graph test (fun i => (z i).2)) (fun i => (z i).1) target := by
  let G := graph test (fun i => (z i).2)
  have forward (i j : Fin m) (h : i < j) :
      (G.Adj i j → (z i).1=(z j).1) ∧
      ((z i).1=(z j).1 → target (z i).1 → G.Adj i j) := by
    have ok := pair i j h
    have adj : G.Adj i j ↔ test ((z i).2,(z j).2) = true := by
      change (i ≠ j ∧ test (_,_) = true) ↔ _
      simp [h.ne,min_eq_left h.le,max_eq_right h.le]
    constructor
    · intro near
      by_contra diff
      exact ok (Or.inl ⟨diff,adj.mp near⟩)
    · intro same tar
      apply adj.mpr
      cases hv : test ((z i).2,(z j).2) with
      | false => exact False.elim (ok (Or.inr ⟨same,tar,hv⟩))
      | true => rfl
  constructor
  · intro i j has
    rcases lt_trichotomy i j with less | rfl | more
    · exact (forward i j less).1 has
    · rfl
    · exact ((forward j i more).1 (G.symm has)).symm
  · intro l tar i j hi hj ne
    have eq := hi.trans hj.symm
    rcases lt_or_gt_of_ne ne with less | more
    · exact (forward i j less).2 eq (by simpa only [show (z i).1=l from hi] using tar)
    · exact G.symm ((forward j i more).2 eq.symm (by simpa only [show (z j).1=l from hj] using tar))

/-- A two-draw estimate suffices on a shared panel. Only each individual
two-coordinate marginal is used; whole-panel goodness need not be conditioned
on any edge decision. -/
theorem panelEdgeFailure {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : Parameters k d) (z : Ω → Fin m → Tagged k d)
    (law : ∀ i j, i ≠ j → MeasurePreserving (fun t => (z t i,z t j)) ν
        ((Latent.oneDraw p).prod (Latent.oneDraw p)))
    (test : Test d) (ht : Measurable test) (target : Fin k → Prop) :
    ν.real {t | ¬ correctEdges (graph test (fun i => (z t i).2)) (fun i => (z t i).1) target} ≤
      (m:ℝ)^2 * ((Latent.oneDraw p).prod (Latent.oneDraw p)).real (badPair test target) := by
  let B (q : Fin m × Fin m) : Set Ω :=
    if q.1 < q.2 then {t | (z t q.1,z t q.2) ∈ badPair test target} else ∅
  have sub : {t | ¬ correctEdges (graph test (fun i => (z t i).2)) (fun i => (z t i).1) target}
      ⊆ ⋃ q, B q := by
    intro t notGood
    by_contra avoid
    apply notGood
    apply edgesOfPairs
    intro i j lt bad
    exact avoid (Set.mem_iUnion.mpr ⟨(i,j),by simpa only [B,if_pos lt] using bad⟩)
  apply (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  let err := ((Latent.oneDraw p).prod (Latent.oneDraw p)).real (badPair test target)
  calc
    _ ≤ ∑ _ : Fin m × Fin m, err := by
      apply Finset.sum_le_sum
      intro q _
      by_cases lt : q.1 < q.2
      · simp only [B,if_pos lt]
        exact (congrArg ENNReal.toReal ((law q.1 q.2 lt.ne).measure_preimage
          (measurableBadPair test ht target).nullMeasurableSet)).le
      · simp [B,lt,err,measureReal_nonneg]
    _ = _ := by simp [pow_two,Nat.cast_mul,err]

/-- The shared-panel edge error bound directly on iid tagged mixture observations. -/
theorem iidEdgeFailure (p : Parameters k d) (m : ℕ) (test : Test d) (ht : Measurable test)
    (target : Fin k → Prop) :
    (Measure.pi (fun _ : Fin m => Latent.oneDraw p)).real
      {z | ¬ correctEdges (graph test (fun i => (z i).2)) (fun i => (z i).1) target} ≤
      (m:ℝ)^2 * ((Latent.oneDraw p).prod (Latent.oneDraw p)).real (badPair test target) :=
  panelEdgeFailure _ p id (fun i j h => distinctPairLaw _ i j h) test ht target

/-- Under the true mixture, a fresh panel simultaneously has a pure near-edge
graph, a clique and enough observations for every target, and the required
subset-mean and point-radius controls. The test is applied only to the points. -/
theorem mixturePanelGood (p : Parameters k d) (m h : ℕ) (test : Test d) (ht : Measurable test)
    (target : Fin k → Prop) (w : ℝ) (hw : ∀ i, w ≤ p.weight i) (hh : 0<h) (hd : d≤h)
    {a u ε : ℝ} (ha : 0≤a) (hu : 0≤u) (sched : 4*(Real.log (m+1:ℝ)+u+1) ≤ a^2)
    (hp : 0<ε) (he : ε≤1) :
    let μ := fun i => (WithLp.toLp 2 (p.center i) : Vec d)
    let σ := fun i => (p.scale i : ℝ)
    let law := (Measure.pi (fun _ : Fin m => labelLaw p)).prod
      (Measure.pi (fun _ : Fin m => Screen.gaussianPanel d))
    law.real {t | ¬PanelGood μ σ (panel test (panelPoint μ σ t.1 t.2)) t.1 target h
      (Real.sqrt d) a (Real.sqrt d*ε)} ≤
      (m:ℝ)^2 * ((Latent.oneDraw p).prod (Latent.oneDraw p)).real (badPair test target) +
      (k:ℝ)*Real.exp ((h:ℝ)-(m:ℝ)*w/2) + ((m:ℝ)+1)*Real.exp (-u) +
      (m:ℝ)*(2*Real.exp (-(d:ℝ)*ε^2/16)) := by
  intro μ σ ν
  have H := mixturePanelFailure p m h (panel test) (fun _ => rfl) target w hw hh hd ha hu sched hp he
  let z := fun (t : (Fin m → Fin k) × (Fin m → Point d)) j => makeLabeled p (t.1 j,t.2 j)
  have pair (i j : Fin m) (hij : i≠j) : MeasurePreserving (fun t => (z t i,z t j)) ν
      ((Latent.oneDraw p).prod (Latent.oneDraw p)) :=
    (distinctPairLaw (Latent.oneDraw p) i j hij).comp (coupledPanelLaw p m)
  have edge := panelEdgeFailure ν p z pair test ht target
  exact H.trans (add_le_add_right (add_le_add_right (add_le_add_right edge _) _) _)


/-- All five panel conclusions under the original iid tagged observations.
Recoverability of the label and Gaussian innovation makes the analysis change
of coordinates a measurable embedding. The graph itself reads only the points. -/
theorem iidPanelGood (p : Parameters k d) (m h : ℕ) (test : Test d) (ht : Measurable test)
    (target : Fin k → Prop) (w : ℝ) (hw : ∀ i, w ≤ p.weight i) (hh : 0<h) (hd : d≤h)
    {a u ε : ℝ} (ha : 0≤a) (hu : 0≤u) (sched : 4*(Real.log (m+1:ℝ)+u+1) ≤ a^2)
    (hp : 0<ε) (he : ε≤1) :
    let μ := fun i => (WithLp.toLp 2 (p.center i) : Vec d)
    let σ := fun i => (p.scale i : ℝ)
    (Measure.pi (fun _ : Fin m => Latent.oneDraw p)).real
      {t | ¬PanelGood μ σ (panel test (fun j => WithLp.toLp 2 (t j).2)) (fun j => (t j).1) target h
        (Real.sqrt d) a (Real.sqrt d*ε)} ≤
      (m:ℝ)^2 * ((Latent.oneDraw p).prod (Latent.oneDraw p)).real (badPair test target) +
      (k:ℝ)*Real.exp ((h:ℝ)-(m:ℝ)*w/2) + ((m:ℝ)+1)*Real.exp (-u) +
      (m:ℝ)*(2*Real.exp (-(d:ℝ)*ε^2/16)) := by
  intro μ σ
  let f (t : (Fin m → Fin k) × (Fin m → Point d)) (j : Fin m) := makeLabeled p (t.1 j,t.2 j)
  let S : Set (Fin m → Tagged k d) := {t | ¬PanelGood μ σ
    (panel test (fun j => WithLp.toLp 2 (t j).2)) (fun j => (t j).1) target h
    (Real.sqrt d) a (Real.sqrt d*ε)}
  have inj : Function.Injective f := by
    rintro ⟨l,g⟩ ⟨l',g'⟩ hx
    have eq : l = l' := funext fun j => congrArg Prod.fst (congrFun hx j)
    subst l'
    congr 1
    funext j v
    have hv := congrFun (congrArg Prod.snd (congrFun hx j)) v
    change p.center (l j) v + (p.scale (l j):ℝ)*g j v = p.center (l j) v + (p.scale (l j):ℝ)*g' j v at hv
    have nonzero : (p.scale (l j) : ℝ) ≠ 0 := by exact_mod_cast (p.positive (l j)).ne'
    exact mul_left_cancel₀ nonzero (add_left_cancel hv)
  have law := coupledPanelLaw p m
  have emb : MeasurableEmbedding f := law.measurable.measurableEmbedding inj
  have eq := congrArg ENNReal.toReal (law.measure_preimage_emb emb S)
  change ((Measure.pi (fun _ : Fin m => Latent.oneDraw p)) S).toReal ≤ _
  rw [←eq]
  exact mixturePanelGood p m h test ht target w hw hh hd ha hu sched hp he

end SeparatedGMM.EdgePanel
