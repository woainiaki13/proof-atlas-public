import SeparatedGMM.SavedPhase

/-! # Borel dependence of a variable-length list of saved graph estimates -/

noncomputable section
open MeasureTheory Set
namespace SeparatedGMM.SavedRecords
open PhaseRecovery
variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def cell (l : List (Estimate (Vec d))) (j : ℕ) : Estimate (Vec d) := l[j]?.getD ⟨0,0⟩
def encode (l : List (Estimate (Vec d))) : ℕ × (ℕ → Vec d × ℝ) :=
  (l.length,fun j => ((cell l j).center,(cell l j).scale))
def Borel (F : Ω → List (Estimate (Vec d))) := Measurable (fun x => encode (F x))

theorem length {F : Ω → List (Estimate (Vec d))} (hf : Borel F) : Measurable (fun x => (F x).length) := hf.fst
theorem center {F : Ω → List (Estimate (Vec d))} (hf : Borel F) (i : ℕ) :
    Measurable (fun x => (cell (F x) i).center) := ((measurable_pi_apply i).comp hf.snd).fst
theorem scale {F : Ω → List (Estimate (Vec d))} (hf : Borel F) (i : ℕ) :
    Measurable (fun x => (cell (F x) i).scale) := ((measurable_pi_apply i).comp hf.snd).snd

theorem nil : Borel (fun _ : Ω => ([] : List (Estimate (Vec d)))) := measurable_const

theorem singleton (f : Ω → Estimate (Vec d)) (mc : Measurable (fun x => (f x).center))
    (ms : Measurable (fun x => (f x).scale)) : Borel (fun x => [f x]) := by
  apply measurable_const.prodMk
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact mc.prodMk ms
  | succ j => simp only [cell,List.getElem?_cons_succ,List.getElem?_nil,Option.getD_none]; exact measurable_const

theorem append (F G : Ω → List (Estimate (Vec d))) (hf : Borel F) (hg : Borel G) :
    Borel (fun x => F x ++ G x) := by
  have len : Measurable (fun x => (F x ++ G x).length) := by
    simp only [List.length_append]; exact (length hf).add (length hg)
  apply len.prodMk
  apply measurable_pi_lambda
  intro i
  apply RecursiveTraining.glue (fun x => (F x).length) (length hf)
  intro k
  have hk (x : {ω // (F ω).length=k}) : (F x.val).length=k := x.property
  simp only [cell,List.getElem?_append,hk]
  by_cases hi : i<k
  · simp only [if_pos hi]
    exact (((measurable_pi_apply i).comp hf.snd).comp measurable_subtype_coe)
  · simp only [if_neg hi]
    exact (((measurable_pi_apply (i-k)).comp hg.snd).comp measurable_subtype_coe)

theorem flattenFn {H : ℕ} (f : Fin H → Ω → List (Estimate (Vec d))) (mf : ∀ i, Borel (f i)) :
    Borel (fun x => (List.ofFn (fun i => f i x)).flatten) := by
  induction H with
  | zero => simpa using (nil (d:=d) (Ω:=Ω))
  | succ H ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    exact append _ _ (mf 0) (ih (fun i => f i.succ) (fun i => mf i.succ))

local instance : MeasurableSpace (SimpleGraph (Fin m)) := ⊤
local instance : MeasurableSingletonClass (SimpleGraph (Fin m)) := ⟨fun _ => trivial⟩

theorem graph (P : Ω → Panel (Vec d) m) (madj : ∀ i j, MeasurableSet {x | (P x).graph.Adj i j}) :
    Measurable (fun x => (P x).graph) := by
  apply measurable_to_countable'
  intro G
  let E (i j : Fin m) := {x | (P x).graph.Adj i j ↔ G.Adj i j}
  have me (i j) : MeasurableSet (E i j) := by
    by_cases h : G.Adj i j
    · simpa [E,h] using madj i j
    · exact (madj i j).compl.congr (by ext x; simp [E,h])
  apply (MeasurableSet.iInter (fun i => MeasurableSet.iInter (me i))).congr
  ext x
  simp only [mem_iInter,mem_preimage,mem_singleton_iff,E,mem_setOf_eq]
  exact ⟨fun h => SimpleGraph.ext (funext (fun i => funext (fun j => propext (h i j)))),
    fun h => h ▸ (fun _ _ => Iff.rfl)⟩

theorem entries (P : Ω → Panel (Vec d) m) (rad : ℝ) (h : ℕ)
    (samples : ∀ i, Measurable (fun x => (P x).sample i))
    (adj : ∀ i j, MeasurableSet {x | (P x).graph.Adj i j}) :
    Borel (fun x => PhaseRecovery.entries (P x) rad h) := by
  classical
  let G := fun x => (P x).graph
  have mg := graph P adj
  apply flattenFn
  intro i
  have pick : MeasurableSet {x | i ∈ keys (P x).graph h} := by
    apply (mg ((Set.toFinite {g : SimpleGraph (Fin m) | i ∈ keys g h}).measurableSet)).congr
    ext x
    simp only [Set.mem_preimage,Set.mem_setOf_eq]
    have irrelevance (u v : DecidableRel (P x).graph.Adj) :
        (i ∈ @keys _ _ _ (P x).graph u h) ↔ (i ∈ @keys _ _ _ (P x).graph v h) := by
      rw [Subsingleton.elim u v]
    exact irrelevance _ _
  let avg := fun x => groupMean (P x).sample (component (P x).graph i)
  have ma : Measurable avg := by
    apply RecursiveTraining.glue G mg
    intro g
    have same (x : {x // G x=g}) : (P x.val).graph=g := x.property
    simp only [avg,same,groupMean]
    exact (Finset.measurable_sum _ (fun j _ => (samples j).comp measurable_subtype_coe)).const_smul _
  have single := singleton (fun x => saved (P x) rad i) ma (((samples i).dist ma).div_const rad)
  change Measurable (fun x => encode (if i ∈ keys (P x).graph h then [saved (P x) rad i] else []))
  rw [show (fun x => encode (if i ∈ keys (P x).graph h then [saved (P x) rad i] else [])) =
    (fun x => if i ∈ keys (P x).graph h then encode [saved (P x) rad i] else encode []) from
    funext (fun x => by split <;> rfl)]
  exact Measurable.ite pick single (nil (d:=d) (Ω:=Ω))

/-- Every finite prefix produced by the original graph-scan recursion is Borel.
The hypothesis on reading a new panel permits any Borel saved prefix. -/
theorem history (reader : Ω → ℕ → List (Estimate (Vec d)) → Panel (Vec d) m) (rad : ℝ) (h : ℕ)
    (depends : ∀ i (F : Ω → List (Estimate (Vec d))), Borel F →
      (∀ j, Measurable (fun x => (reader x i (F x)).sample j)) ∧
      (∀ u v, MeasurableSet {x | (reader x i (F x)).graph.Adj u v})) (j : ℕ) :
    Borel (fun x => PhaseRecovery.history (reader x) rad h j) := by
  induction j with
  | zero => exact nil
  | succ j ih =>
    exact append _ _ ih (entries _ _ _ (depends j _ ih).1 (depends j _ ih).2)


private theorem allM {ι : Type*} [Countable ι] {P : ι → Ω → Prop}
    (m : ∀ i, MeasurableSet {w | P i w}) : MeasurableSet {w | ∀ i, P i w} := by
  exact (MeasurableSet.iInter m).congr (by ext; simp)
private theorem exM {ι : Type*} [Countable ι] {P : ι → Ω → Prop}
    (m : ∀ i, MeasurableSet {w | P i w}) : MeasurableSet {w | ∃ i, P i w} := by
  exact (MeasurableSet.iUnion m).congr (by ext; simp)
private theorem impM {P Q : Ω → Prop} (hp : MeasurableSet {w | P w}) (hq : MeasurableSet {w | Q w}) :
    MeasurableSet {w | P w → Q w} := (hp.compl.union hq).congr (by ext; simp [imp_iff_not_or])
private theorem constM (P : Prop) : MeasurableSet {_w : Ω | P} := by by_cases h : P <;> simp [h]

theorem invariant {k : ℕ} (p : Parameters k d) (F : Ω → List (Estimate (Vec d))) (hf : Borel F)
    (target : Ω → ℕ → Fin k → Prop) (mt : ∀ l i, MeasurableSet {x | target x l i})
    (a e : ℝ) (j : ℕ) :
    MeasurableSet {x | Invariant (fun i => WithLp.toLp 2 (p.center i)) (fun i => (p.scale i:ℝ))
      (target x) a e j (F x)} := by
  let fits (x : Ω) (l : ℕ) (i : Fin k) := Fits (fun z => WithLp.toLp 2 (p.center z))
    (fun z => (p.scale z:ℝ)) a e (cell (F x) l) i
  have fit (l i) : MeasurableSet {x | fits x l i} := (measurableSet_le
    ((center hf l).dist measurable_const) measurable_const).inter
      (measurableSet_le (((scale hf l).sub measurable_const).abs) measurable_const)
  have ins (x : Ω) (l : ℕ) (h : l < (F x).length) : cell (F x) l = (F x).get ⟨l,h⟩ := by
    simp [cell,List.getElem?_eq_getElem h]
  have inside (l : ℕ) : MeasurableSet {x | l<(F x).length} := measurableSet_lt measurable_const (length hf)
  have claims := (allM (fun l => impM (inside l) (exM (fun i => fit l i)))).inter
    (allM (fun i => impM (exM (fun l => (constM (Ω:=Ω) (l<j)).inter (mt l i)))
      (exM (fun l => (inside l).inter (fit l i)))))
  apply claims.congr
  ext x
  change ( (∀ l, l<(F x).length → ∃ i, fits x l i) ∧
    ∀ i, (∃ l, l<j ∧ target x l i) → ∃ l, l<(F x).length ∧ fits x l i) ↔ _
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro v hv
      obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hv
      simpa only [fits,ins x l l.isLt] using a l l.isLt
    · intro i ht
      obtain ⟨l,hl,cap⟩ := b i ht
      exact ⟨_,List.get_mem _ ⟨l,hl⟩,by simpa only [fits,ins x l hl] using cap⟩
  · rintro ⟨a,b⟩
    constructor
    · intro l hl
      simpa only [fits,ins x l hl] using a _ (List.get_mem _ ⟨l,hl⟩)
    · intro i ht
      obtain ⟨v,hv,fit'⟩ := b i ht
      obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hv
      exact ⟨l,l.isLt,by simpa only [fits,ins x l l.isLt] using fit'⟩

/-- The activation screen is jointly Borel in all previously saved entries,
the varying rotation and band, and two new observations. -/
theorem screen {r t : ℕ} (Q : Ω → PhysicalSplit.Rotation d) (dim : (r+r)+t≤d)
    (F : Ω → List (Estimate (Vec d))) (hf : Borel F) (b C e : Ω → ℝ)
    (mQ : ∀ i j, Measurable (fun x => Q x i j)) (mb : Measurable b) (mC : Measurable C) (me : Measurable e) :
    Measurable (Function.uncurry (fun x =>
      (SavedPhase.mask (Q x) dim (F x) (b x) (C x) (e x)).screen (Q x) dim)) := by
  let fix (l : ℕ) (w : Ω) : PhysicalMask.Mask t l := ⟨fun i =>
    PhysicalSplit.panel (Q w) dim (cell (F w) i).center.ofLp,fun i => (cell (F w) i).scale,b w,C w,e w⟩
  have mfix (l : ℕ) : Measurable (Function.uncurry (fun w =>
    (PhysicalMask.Mask.fromSaved (fix l w).c (fix l w).s (b w) (C w) (e w)).screen (Q w) dim)) := by
    apply PhysicalMask.Mask.fromSavedScreenFamilyMeasurable (fix l) Q dim mQ _ (fun i => scale hf i) mb mC me
    intro j i
    dsimp only [fix,PhysicalSplit.panel,Matrix.mulVec,dotProduct]
    exact Finset.measurable_sum _ (fun u _ => (mQ _ _).mul ((PiLp.continuous_apply 2 _ u).measurable.comp (center hf j)))
  have eq (w : Ω) (l : ℕ) (h : (F w).length=l) :
      (SavedPhase.mask (Q w) dim (F w) (b w) (C w) (e w)).screen (Q w) dim =
      (PhysicalMask.Mask.fromSaved (fix l w).c (fix l w).s (b w) (C w) (e w)).screen (Q w) dim := by
    subst l
    have a (i : Fin (F w).length) : cell (F w) i = (F w).get i := by simp [cell]
    have cs : (fix (F w).length w).c = SavedPhase.centers (Q w) dim (F w) := by funext i; simp [fix,SavedPhase.centers,a]
    have ss : (fix (F w).length w).s = SavedPhase.scales (F w) := by funext i; simp [fix,SavedPhase.scales,a]
    rw [cs,ss]; rfl
  apply RecursiveTraining.glue (fun x : Ω × (Point d × Point d) => (F x.1).length) ((length hf).comp measurable_fst)
  intro l
  convert (mfix l).comp measurable_subtype_coe using 1
  funext x
  exact congrFun (eq x.val.1 l x.property) x.val.2

end SeparatedGMM.SavedRecords
