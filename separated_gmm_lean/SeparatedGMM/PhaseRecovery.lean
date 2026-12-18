import SeparatedGMM.Capture
import SeparatedGMM.Adaptive
import SeparatedGMM.Latent
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

/-! Observable phase histories and duplicate removal in §§4 and 6. -/
namespace SeparatedGMM.PhaseRecovery

open scoped BigOperators

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each iteration scans all vertices and neighbors. The code never enumerates walks. -/
def flood (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 =>
    let prev := flood x n
    prev ∪ Finset.univ.filter (fun y => ∃ z ∈ prev, G.Adj y z)

theorem mem_flood (x y : V) (n : ℕ) :
    y ∈ flood G x n ↔ ∃ w : G.Walk y x, w.length ≤ n := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro h
      have hy : y = x := by simpa [flood] using h
      subst y
      exact ⟨.nil,by simp⟩
    · rintro ⟨w,hw⟩
      cases w <;> simp_all [flood]
  | succ n ih =>
    simp only [flood, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h|⟨z,hz,hy⟩)
      · obtain ⟨w,hw⟩ := (ih y).mp h
        exact ⟨w,by omega⟩
      · obtain ⟨w,hw⟩ := (ih z).mp hz
        exact ⟨.cons hy w,by simp; omega⟩
    · rintro ⟨w,hw⟩
      cases w with
      | nil => exact Or.inl ((ih _).mpr ⟨.nil,by simp⟩)
      | cons h w => exact Or.inr ⟨_, (ih _).mpr ⟨w,by simpa using hw⟩,h⟩

def component (x : V) := flood G x (Fintype.card V)

theorem mem_component (x y : V) : y ∈ component G x ↔ G.Reachable y x := by
  rw [component, mem_flood]
  constructor
  · rintro ⟨w,_⟩; exact ⟨w⟩
  · intro h
    obtain ⟨w,hw⟩ := h.exists_isPath
    exact ⟨w,hw.length_lt.le⟩

theorem component_self (x : V) : x ∈ component G x :=
  (mem_component _ _ _).mpr (SimpleGraph.Reachable.refl _)

theorem component_same {x y : V} (h : y ∈ component G x) : component G y = component G x := by
  have hy := (mem_component _ _ _).mp h
  ext z
  simpa only [mem_component] using
    (show G.Reachable z y ↔ G.Reachable z x from ⟨fun hz => hz.trans hy, fun hz => hz.trans hy.symm⟩)

end Graph

section Keys
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def pivot (x : V) := (component G x).min' ⟨x,component_self _ x⟩

theorem pivot_mem (x : V) : pivot G x ∈ component G x := Finset.min'_mem _ _

theorem pivot_same {x y : V} (h : y ∈ component G x) : pivot G y = pivot G x := by
  simp only [pivot,component_same G h]

def keys (h : ℕ) := Finset.univ.filter (fun x => pivot G x = x ∧ h ≤ (component G x).card)

@[simp] theorem mem_keys (h : ℕ) (x : V) :
    x ∈ keys G h ↔ pivot G x = x ∧ h ≤ (component G x).card := by simp [keys]

theorem eligible_key {x : V} {h : ℕ} (hc : h ≤ (component G x).card) :
    pivot G x ∈ keys G h := by
  have hh := pivot_mem G x
  exact (mem_keys _ _ _).mpr ⟨pivot_same G hh,by rwa [component_same G hh]⟩
end Keys

section Panels
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

structure Estimate (E : Type*) where
  center : E
  scale : ℝ

structure Panel (E : Type*) (m : ℕ) where
  sample : Fin m → E
  graph : SimpleGraph (Fin m)
  test : DecidableRel graph.Adj

attribute [instance] Panel.test

noncomputable def groupMean (X : Fin m → E) (U : Finset (Fin m)) : E :=
  ((U.card : ℝ)⁻¹) • ∑ j ∈ U, X j

noncomputable def saved (P : Panel E m) (rad : ℝ) (x : Fin m) : Estimate E :=
  let c := groupMean P.sample (component P.graph x)
  ⟨c,dist (P.sample x) c/rad⟩

/-- Scan the panel in index order and keep the first member of each large component. -/
noncomputable def entries (P : Panel E m) (rad : ℝ) (h : ℕ) : List (Estimate E) :=
  (List.ofFn (fun x : Fin m => if x ∈ keys P.graph h then [saved P rad x] else [])).flatten

theorem mem_entries (P : Panel E m) (rad : ℝ) (h : ℕ) (a : Estimate E) :
    a ∈ entries P rad h ↔ ∃ x ∈ keys P.graph h, saved P rad x = a := by
  classical
  simp only [entries, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,hx⟩
    split at hx <;> simp_all
    exact ⟨x,by assumption,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,rfl⟩,by simp [hx]⟩

variable {L : Type*} [DecidableEq L] (μ : L → E) (σ : L → ℝ)

/-- The center and scale errors in the saved-history invariant. Here `a` is the
center tolerance in component standard deviations and `e` the relative scale tolerance. -/
def Fits (a e : ℝ) (x : Estimate E) (i : L) : Prop :=
  dist x.center (μ i) ≤ a * σ i ∧ |x.scale - σ i| ≤ e * σ i

structure PanelGood (P : Panel E m) (label : Fin m → L) (target : L → Prop)
    (h : ℕ) (rad a b : ℝ) : Prop where
  pure : ∀ ⦃x y⦄, P.graph.Adj x y → label x = label y
  clique : ∀ i, target i → ∀ ⦃x y⦄, label x = i → label y = i → x ≠ y → P.graph.Adj x y
  count : ∀ i, target i → h ≤ (Finset.univ.filter (fun x => label x = i)).card
  means : ∀ i (U : Finset (Fin m)), h ≤ U.card → (∀ j ∈ U, label j = i) →
    dist (groupMean P.sample U) (μ i) ≤ a * σ i
  radii : ∀ j, |dist (P.sample j) (μ (label j)) - rad * σ (label j)| ≤ b * σ (label j)

theorem saved_fits (P : Panel E m) (label : Fin m → L) (target : L → Prop)
    {h : ℕ} {rad a b e : ℝ} (hr : 0 < rad) (hσ : ∀ i, 0 ≤ σ i)
    (herr : a+b ≤ e*rad) (H : PanelGood μ σ P label target h rad a b)
    {x : Fin m} (hx : x ∈ keys P.graph h) : Fits μ σ a e (saved P rad x) (label x) := by
  let c := groupMean P.sample (component P.graph x)
  have mean : dist c (μ (label x)) ≤ a * σ (label x) := H.means _ _
    ((mem_keys _ _ _).mp hx).2 (fun j hj => Capture.labelEqOfReachable _ label H.pure
      ((mem_component _ _ _).mp hj))
  refine ⟨mean,?_⟩
  change |dist (P.sample x) c / rad - σ (label x)| ≤ e*σ (label x)
  have r := H.radii x
  have low := dist_triangle (P.sample x) c (μ (label x))
  have up := dist_triangle (P.sample x) (μ (label x)) c
  rw [dist_comm (μ (label x)) c] at up
  have hh := mul_le_mul_of_nonneg_right herr (hσ (label x))
  rw [abs_le] at r ⊢
  constructor
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ hr).mpr
    nlinarith only [low,mean,r.1,hh]
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hr).mpr
    nlinarith only [up,mean,r.2,hh]

theorem target_key (P : Panel E m) (label : Fin m → L) (target : L → Prop)
    {h : ℕ} {rad a b : ℝ} (hh : 0 < h) (H : PanelGood μ σ P label target h rad a b)
    (i : L) (hi : target i) : ∃ x ∈ keys P.graph h, label x = i := by
  let fiber := Finset.univ.filter (fun x => label x = i)
  have large := H.count i hi
  obtain ⟨y,hy⟩ : fiber.Nonempty := Finset.card_pos.mp (hh.trans_le large)
  have hl : label y=i := (Finset.mem_filter.mp hy).2
  have eq : component P.graph y = fiber := by
    ext w
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,mem_component]
    constructor
    · exact fun h => (Capture.labelEqOfReachable _ label H.pure h).trans hl
    · intro hw
      by_cases he : w=y
      · subst w; exact .refl _
      · exact (H.clique i hi hw hl he).reachable
  have eligible := eligible_key P.graph (x:=y) (h:=h) (eq.symm ▸ large)
  refine ⟨_,eligible,?_⟩
  exact (Capture.labelEqOfReachable _ label H.pure
    ((mem_component _ _ _).mp (pivot_mem P.graph y))).trans hl

/-- Only the previously saved, observable records are passed into the next panel test. -/
noncomputable def history (readPanel : ℕ → List (Estimate E) → Panel E m)
    (rad : ℝ) (h : ℕ) : ℕ → List (Estimate E)
  | 0 => []
  | n+1 =>
    let previous := history readPanel rad h n
    previous ++ entries (readPanel n previous) rad h

def Invariant (target : ℕ → L → Prop) (a e : ℝ) (n : ℕ) (past : List (Estimate E)) :=
  (∀ x ∈ past, ∃ i, Fits μ σ a e x i) ∧
  ∀ i, (∃ j < n, target j i) → ∃ x ∈ past, Fits μ σ a e x i

/-- Starting from no centers, keep all previous successful phases valid and cover every
scale that has had its target phase. Panel assumptions are needed only on valid histories. -/
theorem history_invariant (readPanel : ℕ → List (Estimate E) → Panel E m)
    (label : ℕ → Fin m → L) (target : ℕ → L → Prop)
    {h J : ℕ} {rad a b e : ℝ} (hh : 0 < h) (hr : 0 < rad)
    (hσ : ∀ i, 0 ≤ σ i) (herr : a+b ≤ e*rad)
    (H : ∀ j < J, let prev := history readPanel rad h j
      Invariant μ σ target a e j prev →
      PanelGood μ σ (readPanel j prev) (label j) (target j) h rad a b) :
    Invariant μ σ target a e J (history readPanel rad h J) := by
  induction J with
  | zero =>
    constructor
    · simp [history]
    · rintro i ⟨j,hj,_⟩; omega
  | succ J ih =>
    have prev := ih (fun j hj => H j (by omega))
    have step := H J (by omega) prev
    let P := readPanel J (history readPanel rad h J)
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with old | new
      · exact prev.1 _ old
      · rcases (mem_entries P rad h x).mp new with ⟨j,hj,rfl⟩
        exact ⟨_,saved_fits μ σ P _ _ hr hσ herr step hj⟩
    · rintro i ⟨j,hj,hi⟩
      by_cases eq : j=J
      · subst j
        obtain ⟨x,hx,hl⟩ := target_key μ σ P _ _ hh step i hi
        refine ⟨saved P rad x,List.mem_append_right _ ((mem_entries _ _ _ _).mpr ⟨_,hx,rfl⟩),?_⟩
        exact hl ▸ saved_fits μ σ P _ _ hr hσ herr step hx
      · obtain ⟨x,hx,hi⟩ := prev.2 i ⟨j,by omega,hi⟩
        exact ⟨x,List.mem_append_left _ hx,hi⟩

/-- Consecutive closed geometric intervals cover the bracket, including both endpoints. -/
theorem grid_coverage (J : ℕ) (lo step s : ℝ) (hs : lo ≤ s)
    (htop : s ≤ lo*step^(J+1)) :
    ∃ j < J+1, lo*step^j ≤ s ∧ s ≤ (lo*step^j)*step := by
  induction J with
  | zero => exact ⟨0,by omega,by simpa using hs,by simpa using htop⟩
  | succ J ih =>
    by_cases prev : s ≤ lo*step^(J+1)
    · obtain ⟨j,hj,hl,hu⟩ := ih prev
      exact ⟨j,by omega,hl,hu⟩
    · exact ⟨J+1,by omega,le_of_lt (lt_of_not_ge prev),by simpa [pow_succ,mul_assoc] using htop⟩

def near (D : ℝ) (x y : Estimate E) : Prop :=
  dist x.center y.center ≤ D * max x.scale y.scale

omit [NormedSpace ℝ E] in
theorem near_iff {a e D : ℝ} (ha : 0 ≤ a) (hD : 4*a ≤ D) (he : e ≤ 1/2)
    (hs : ∀ i, 0 ≤ σ i)
    (sep : ∀ i j, i ≠ j → (2*a+2*D)*max (σ i) (σ j) < dist (μ i) (μ j))
    {x y : Estimate E} {i j : L} (fx : Fits μ σ a e x i) (fy : Fits μ σ a e y j) :
    near D x y ↔ i=j := by
  have hd : 0 ≤ D := by linarith
  have bounds {b u : ℝ} (hu : 0 ≤ u) (h : |b-u| ≤ e*u) : u/2 ≤ b ∧ b ≤ 2*u := by
    have h' := abs_le.mp h
    have := mul_le_mul_of_nonneg_right he hu
    constructor <;> linarith
  have hx := bounds (hs i) fx.2
  have hy := bounds (hs j) fy.2
  constructor
  · intro h
    by_contra hn
    have upper := dist_triangle4 (μ i) x.center y.center (μ j)
    rw [dist_comm (μ i) x.center] at upper
    have mx := le_max_left (σ i) (σ j)
    have my := le_max_right (σ i) (σ j)
    have scale : max x.scale y.scale ≤ 2*max (σ i) (σ j) :=
      max_le (by linarith) (by linarith)
    have hdist := le_trans h (mul_le_mul_of_nonneg_left scale hd)
    have xx := fx.1.trans (mul_le_mul_of_nonneg_left mx ha)
    have yy := fy.1.trans (mul_le_mul_of_nonneg_left my ha)
    nlinarith only [upper,xx,yy,hdist,sep _ _ hn]
  · rintro rfl
    unfold near
    have upper := dist_triangle x.center (μ i) y.center
    rw [dist_comm (μ i) y.center] at upper
    have lb := mul_le_mul_of_nonneg_left (hx.1.trans (le_max_left x.scale y.scale)) hd
    have ht := mul_le_mul_of_nonneg_right hD (hs i)
    nlinarith only [upper,fx.1,fy.1,lb,ht]

def mergeGraph (data : List (Estimate E)) (D : ℝ) : SimpleGraph (Fin data.length) where
  Adj x y := x ≠ y ∧ near D (data.get x) (data.get y)
  symm := by intro x y h; exact ⟨h.1.symm,by simpa [near,dist_comm,max_comm] using h.2⟩
  loopless := by intro x h; exact h.1 rfl

noncomputable instance (data : List (Estimate E)) (D : ℝ) :
    DecidableRel (mergeGraph data D).Adj := fun x y => inferInstanceAs
      (Decidable (x ≠ y ∧ dist (data.get x).center (data.get y).center ≤ D * max (data.get x).scale (data.get y).scale))

noncomputable def finalKeys (data : List (Estimate E)) (D : ℝ) :=
  keys (mergeGraph data D) 1

/-- The returned representatives are in order of their first original saved index. -/
noncomputable def representatives (data : List (Estimate E)) (D : ℝ) :
    Fin (finalKeys data D).card → Estimate E :=
  fun j => data.get (((finalKeys data D).orderIsoOfFin rfl j).val)

omit [NormedSpace ℝ E] in
/-- Sound and covered saved records yield exactly one representative per label, selected
by the observable geometric rule. The matching is a single bijection for both parameters. -/
theorem merge_recovery (data : List (Estimate E)) {a e D : ℝ} (ha : 0 ≤ a)
    (hD : 4*a ≤ D) (he : e ≤ 1/2) (hs : ∀ i, 0 ≤ σ i)
    (sep : ∀ i j, i ≠ j → (2*a+2*D)*max (σ i) (σ j) < dist (μ i) (μ j))
    (sound : ∀ x ∈ data, ∃ i, Fits μ σ a e x i)
    (cover : ∀ i, ∃ x ∈ data, Fits μ σ a e x i) :
    ∃ matchLabel : Fin (finalKeys data D).card ≃ L, ∀ j,
      Fits μ σ a e (representatives data D j) (matchLabel j) := by
  classical
  let G := mergeGraph data D
  let label (x : Fin data.length) := Classical.choose (sound _ (List.get_mem data x))
  have fit (x : Fin data.length) : Fits μ σ a e (data.get x) (label x) :=
    Classical.choose_spec (sound _ (List.get_mem data x))
  have pair (x y : Fin data.length) := near_iff μ σ ha hD he hs sep (fit x) (fit y)
  have pure : ∀ ⦃x y⦄, G.Adj x y → label x = label y := fun {x y} h => (pair x y).mp h.2
  have onto (i : L) : ∃ v : Fin data.length, label v = i := by
    obtain ⟨x,hx,hfit⟩ := cover i
    obtain ⟨v,hv⟩ := List.mem_iff_get.mp hx
    exact ⟨v,(near_iff μ σ ha hD he hs sep (fit v) (hv ▸ hfit)).mp ((pair v v).mpr rfl)⟩
  let f : ↥(finalKeys data D) → L := fun x => label x.val
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have adj : G.Adj y.val x.val := ⟨Ne.symm ne,(pair _ _).mpr eq.symm⟩
    have conn := (mem_component G _ _).mpr adj.reachable
    have piv := pivot_same G conn
    exact ne (by simpa only [((mem_keys G 1 _).mp x.property).1,((mem_keys G 1 _).mp y.property).1] using piv.symm)
  have sur : Function.Surjective f := by
    intro i
    obtain ⟨v,hv⟩ := onto i
    have el := eligible_key G (x:=v) (h:=1)
      (Finset.card_pos.mpr ⟨v,component_self G v⟩)
    refine ⟨⟨_,el⟩,?_⟩
    exact (Capture.labelEqOfReachable _ label pure
      ((mem_component _ _ _).mp (pivot_mem G v))).trans hv
  let matchLabel := ((finalKeys data D).orderIsoOfFin rfl).toEquiv.trans (Equiv.ofBijective f ⟨inj,sur⟩)
  exact ⟨matchLabel,fun j => fit _⟩

/-- Global deterministic high-dimensional phase assembly under the good panel events:
build the history from empty, merge the centers, and return a matched representative for
every true label. There is no inductive history-coverage or final matching hypothesis. -/
theorem highDimensionalRecovery (readPanel : ℕ → List (Estimate E) → Panel E m)
    (label : ℕ → Fin m → L) {J h : ℕ} {rad a b e D lo factor : ℝ}
    (hh : 0 < h) (hr : 0 < rad) (ha : 0 ≤ a) (hs : ∀ i, 0 ≤ σ i)
    (herr : a+b ≤ e*rad) (hD : 4*a ≤ D) (he : e ≤ 1/2)
    (bracket : ∀ i, lo ≤ σ i ∧ σ i ≤ lo * factor^(J+1))
    (sep : ∀ i j, i ≠ j → (2*a+2*D)*max (σ i) (σ j) < dist (μ i) (μ j))
    (H : ∀ j < J+1, let prev := history readPanel rad h j
      let target := fun (t : ℕ) (i : L) => lo*factor^t ≤ σ i ∧ σ i ≤ (lo*factor^t)*factor
      Invariant μ σ target a e j prev →
      PanelGood μ σ (readPanel j prev) (label j) (target j) h rad a b) :
    let past := history readPanel rad h (J+1)
    ∃ matchLabel : Fin (finalKeys past D).card ≃ L, ∀ j,
      Fits μ σ a e (representatives past D j) (matchLabel j) := by
  let target := fun (t : ℕ) (i : L) => lo*factor^t ≤ σ i ∧ σ i ≤ (lo*factor^t)*factor
  have inv := history_invariant μ σ readPanel label target hh hr hs herr H
  exact merge_recovery μ σ _ ha hD he hs sep inv.1
    (fun i => inv.2 i (grid_coverage J lo factor (σ i) (bracket i).1 (bracket i).2))

/-- On a random tape the panel error only contributes when the prior saved history really
satisfies the invariant. Neither the phases nor their pairwise tests must be independent.
The event bounds below still need to be instantiated for the data-driven tensor test. -/
theorem recoveryFailure {Ω : Type*} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν]
    (readPanel : Ω → ℕ → List (Estimate E) → Panel E m) (label : Ω → ℕ → Fin m → L)
    {J h : ℕ} {rad a b e D lo factor : ℝ}
    (hh : 0 < h) (hr : 0 < rad) (ha : 0 ≤ a) (hs : ∀ i, 0 ≤ σ i)
    (herr : a+b ≤ e*rad) (hD : 4*a ≤ D) (he : e ≤ 1/2)
    (bracket : ∀ i, lo ≤ σ i ∧ σ i ≤ lo * factor^(J+1))
    (sep : ∀ i j, i ≠ j → (2*a+2*D)*max (σ i) (σ j) < dist (μ i) (μ j))
    (err : Fin (J+1) → ℝ)
    (bounds : ∀ j : Fin (J+1), ν.real {ω |
      let prev := history (readPanel ω) rad h j
      let target := fun (t : ℕ) (i : L) => lo*factor^t ≤ σ i ∧ σ i ≤ (lo*factor^t)*factor
      Invariant μ σ target a e j prev ∧
      ¬ PanelGood μ σ (readPanel ω j prev) (label ω j) (target j) h rad a b} ≤ err j) :
    ν.real {ω | let past := history (readPanel ω) rad h (J+1)
      ¬ ∃ matchLabel : Fin (finalKeys past D).card ≃ L, ∀ j,
        Fits μ σ a e (representatives past D j) (matchLabel j)} ≤ ∑ j, err j := by
  classical
  let target := fun (t : ℕ) (i : L) => lo*factor^t ≤ σ i ∧ σ i ≤ (lo*factor^t)*factor
  let bad (j : Fin (J+1)) := {ω | let prev := history (readPanel ω) rad h j
      Invariant μ σ target a e j prev ∧
      ¬ PanelGood μ σ (readPanel ω j prev) (label ω j) (target j) h rad a b}
  apply le_trans (MeasureTheory.measureReal_mono (μ := ν) (s₂ := ⋃ j, bad j) ?_)
  · exact (MeasureTheory.measureReal_iUnion_fintype_le bad).trans
      (Finset.sum_le_sum (fun j _ => bounds j))
  · intro ω fail
    by_contra hn
    apply fail
    apply highDimensionalRecovery μ σ (readPanel ω) (label ω) hh hr ha hs herr hD he bracket sep
    intro j hj
    dsimp only
    intro prior
    by_contra current
    exact hn (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,prior,current⟩)

end Panels

section GaussianPanel
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {d m : ℕ} {L : Type*}
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem rawNormSq (x : Fin d → ℝ) :
    ‖(WithLp.toLp 2 x : Vec d)‖ ^ 2 = Screen.sqDistance 0 x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Screen.sqDistance,Real.norm_eq_abs]

/-- The same iid standard Gaussian panel realizes a fixed planted label assignment,
even when the means and variances all differ. -/
noncomputable def panelPoint (μ : L → Vec d) (σ : L → ℝ) (label : Fin m → L)
    (g : Fin m → Fin d → ℝ) (j : Fin m) : Vec d :=
  μ (label j) + σ (label j) • WithLp.toLp 2 (g j)

/-- For every fixed label sequence, the realized Euclidean panel has precisely the
product of the corresponding spherical Gaussian component laws. -/
theorem panelPointLaw (μ : L → Vec d) (σ : L → NNReal) (label : Fin m → L) :
    MeasurePreserving (fun (g : Fin m → Fin d → ℝ) j l =>
      panelPoint μ (fun i => (σ i : ℝ)) label g j l)
      (Measure.pi (fun _ : Fin m => Screen.gaussianPanel d))
      (Measure.pi (fun j => Screen.spherical (μ (label j)) (σ (label j)))) := by
  apply measurePreserving_pi (fun _ : Fin m => Screen.gaussianPanel d)
    (fun j => Screen.spherical (μ (label j)) (σ (label j)))
    (f:=fun j (y : Fin d → ℝ) l => μ (label j) l + (σ (label j) : ℝ)*y l)
  exact fun j => Screen.affinePreserving (μ (label j)) (σ (label j))

private theorem pureMean (μ : L → Vec d) (σ : L → ℝ) (label : Fin m → L)
    (g : Fin m → Fin d → ℝ) (i : L) (U : Finset (Fin m)) (hc : 0 < U.card)
    (pure : ∀ j ∈ U, label j = i) :
    groupMean (panelPoint μ σ label g) U =
    μ i + σ i • groupMean (fun j => (WithLp.toLp 2 (g j) : Vec d)) U := by
  have hc' : (U.card : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold groupMean
  rw [Finset.sum_congr rfl (g := fun j => μ i + σ i • WithLp.toLp 2 (g j)) (fun j hj => by
    simp [panelPoint,pure j hj])]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.smul_sum, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hc',one_smul,smul_comm]

private theorem scaledMean (g : Fin m → Fin d → ℝ) (U : Finset (Fin m)) (hc : 0 < U.card) :
    Real.sqrt U.card • groupMean (fun j => (WithLp.toLp 2 (g j) : Vec d)) U =
    (WithLp.toLp 2 (fun i => (∑ j ∈ U, g j i)/Real.sqrt U.card) : Vec d) := by
  have hc' : (0:ℝ) < U.card := by exact_mod_cast hc
  have hs := Real.sqrt_pos.mpr hc'
  have hsq := Real.sq_sqrt hc'.le
  ext i
  simp only [groupMean,PiLp.smul_apply, smul_eq_mul,PiLp.toLp_apply]
  have coord := map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) (fun j => (WithLp.toLp 2 (g j) : Vec d)) U
  change (∑ x ∈ U, (WithLp.toLp 2 (g x) : Vec d)) i = ∑ j ∈ U, g j i at coord
  rw [coord]
  field_simp
  nlinarith only [congrArg (fun r : ℝ => r * (∑ j ∈ U, g j i)) hsq]

/-- Uniform finite-sample bound for the actual empirical centroids of pure groups at
the fixed cardinality h, including components chosen after seeing the graph. -/
theorem purePanelMeanTail (μ : L → Vec d) (σ : L → ℝ) (label : Fin m → L)
    (hs : ∀ i, 0 < σ i) {h : ℕ} (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a) :
    (Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)).real
      {g | ∃ (i : L) (U : Finset (Fin m)), U.card = h ∧ (∀ j ∈ U, label j = i) ∧
        a * σ i < dist (groupMean (panelPoint μ σ label g) U) (μ i)} ≤
      m.choose h * Real.exp ((d:ℝ)/2*Real.log 2 - (h:ℝ)*a^2/4) := by
  apply le_trans (measureReal_mono (μ := Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)) ?_)
    (Adaptive.allSubsets d m h hh ((h:ℝ)*a^2))
  rintro g ⟨i,U,hcard,hpure,err⟩
  have hc : 0 < U.card := by simpa only [hcard] using hh
  refine ⟨U,hcard,?_⟩
  rw [pureMean μ σ label g i U hc hpure,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos (hs i),mul_comm a] at err
  have ht := (mul_lt_mul_iff_right₀ (hs i)).mp err
  rw [← rawNormSq, ← scaledMean g U hc, norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),hcard]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ht.le 2) (Nat.cast_nonneg _)
private theorem chooseTail {m l d : ℕ} (hl : 0 < l) (hd : d ≤ l) {u a : ℝ}
    (hu : 0 ≤ u) (ha : 4*(Real.log (m+1:ℝ)+u+1) ≤ a^2) :
    (m.choose l : ℝ) * Real.exp ((d:ℝ)/2*Real.log 2 - (l:ℝ)*a^2/4) ≤ Real.exp (-u) := by
  have comb : (m.choose l : ℝ) ≤ ((m:ℝ)+1)^l := by
    have c : (m.choose l : ℝ) ≤ (m:ℝ)^l := by exact_mod_cast Nat.choose_le_pow m l
    exact c.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
  have ep : ((m:ℝ)+1)^l = Real.exp ((l:ℝ)*Real.log (m+1:ℝ)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  have hd' : (d:ℝ) ≤ l := by exact_mod_cast hd
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have log2 : Real.log 2 ≤ 2 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have dm := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg d (α:=ℝ))
  have ua := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg l (α:=ℝ))
  have ul := mul_le_mul_of_nonneg_right hl' hu
  refine (mul_le_mul_of_nonneg_right comb (Real.exp_pos _).le).trans ?_
  rw [ep,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith only [hd',dm,ua,ul])

/-- Taking one union over all permitted cardinalities gives an explicit uniform bound.
For `m` panel points one may take `u=log(100 J (m+1))`. -/
theorem allPurePanelMeans (μ : L → Vec d) (σ : L → ℝ) (label : Fin m → L)
    (hs : ∀ i, 0 < σ i) {h : ℕ} (hh : 0 < h) (hd : d ≤ h) {a u : ℝ} (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hsched : 4*(Real.log (m+1:ℝ)+u+1) ≤ a^2) :
    (Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)).real
      {g | ∃ (i : L) (U : Finset (Fin m)), h ≤ U.card ∧ (∀ j ∈ U, label j = i) ∧
        a * σ i < dist (groupMean (panelPoint μ σ label g) U) (μ i)} ≤
      ((m:ℝ)+1)*Real.exp (-u) := by
  classical
  let ν := Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)
  let B (l : Fin (m+1)) := {g | h ≤ l.val ∧ ∃ (i : L) (U : Finset (Fin m)),
    U.card=l.val ∧ (∀ j ∈ U, label j=i) ∧ a*σ i < dist (groupMean (panelPoint μ σ label g) U) (μ i)}
  have hb (l : Fin (m+1)) : ν.real (B l) ≤ Real.exp (-u) := by
    by_cases hc : h ≤ l.val
    · have inc : B l ⊆ {g | ∃ (i : L) (U : Finset (Fin m)), U.card=l.val ∧
          (∀ j ∈ U, label j=i) ∧ a*σ i < dist (groupMean (panelPoint μ σ label g) U) (μ i)} := fun _ hx => hx.2
      exact (measureReal_mono inc).trans ((purePanelMeanTail μ σ label hs (hh.trans_le hc) ha).trans
        (chooseTail (hh.trans_le hc) (hd.trans hc) hu hsched))
    · have empty : B l = ∅ := by ext; simp [B,hc]
      rw [empty,measureReal_empty]; exact (Real.exp_pos _).le
  apply (measureReal_mono (μ:=ν) (s₂:=⋃ l, B l) ?_).trans
    ((measureReal_iUnion_fintype_le B).trans ((Finset.sum_le_sum fun l _ => hb l).trans ?_))
  · rintro g ⟨i,U,hcard,hpure,hbad⟩
    have hmax : U.card ≤ m := by simpa using U.card_le_univ
    exact Set.mem_iUnion.mpr ⟨⟨U.card,by omega⟩,hcard,i,U,rfl,hpure,hbad⟩
  · simp

private theorem norm_window_tail (d : ℕ) {ε : ℝ} (hp : 0 < ε) (he : ε ≤ 1) :
    (Screen.gaussianPanel d).real {g | Real.sqrt d * ε < |‖(WithLp.toLp 2 g : Vec d)‖ - Real.sqrt d|} ≤
      2*Real.exp (-(d:ℝ)*ε^2/16) := by
  let A := {g | Screen.sqDistance (0 : Fin d → ℝ) g ≤ (d:ℝ)*(1-ε)}
  let B := {g | (d:ℝ)*(1+ε) ≤ Screen.sqDistance (0 : Fin d → ℝ) g}
  have q := Real.sq_sqrt (Nat.cast_nonneg d (α:=ℝ))
  refine (measureReal_mono (μ:=Screen.gaussianPanel d) (s₂:=A ∪ B) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add (Screen.shiftedLowerTail 0 hp)
      (Screen.centralUpperTail d hp he)).trans_eq (by ring)))
  intro g err
  let x := ‖(WithLp.toLp 2 g : Vec d)‖
  change Real.sqrt d*ε < |x-Real.sqrt d| at err
  have hsq : x^2 = Screen.sqDistance 0 g := rawNormSq g
  by_cases hsmall : x ≤ Real.sqrt d
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr hsmall)] at err
    have xle : x ≤ Real.sqrt d*(1-ε) := by nlinarith only [err]
    have xx := pow_le_pow_left₀ (norm_nonneg _) xle 2
    rw [mul_pow,q] at xx
    have coeff : (1-ε)^2 ≤ 1-ε := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr he)]
    change Screen.sqDistance 0 g ≤ _
    rw [← hsq]
    exact xx.trans (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _))
  · right
    rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hsmall))] at err
    have xge : Real.sqrt d*(1+ε) ≤ x := by nlinarith only [err]
    have xx := pow_le_pow_left₀ (by positivity) xge 2
    rw [mul_pow,q] at xx
    have coeff : 1+ε ≤ (1+ε)^2 := by nlinarith [sq_nonneg ε]
    change _ ≤ Screen.sqDistance 0 g
    rw [← hsq]
    exact (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _)).trans xx

/-- Simultaneous bound for every individual panel point used as the scale anchor.
This event holds before a connected component or its first index is chosen. -/
theorem allPanelRadii (μ : L → Vec d) (σ : L → ℝ) (label : Fin m → L)
    (hs : ∀ i, 0 < σ i) {ε : ℝ} (hp : 0 < ε) (he : ε ≤ 1) :
    (Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)).real {g | ∃ j,
      (Real.sqrt d*ε)*σ (label j) <
        |dist (panelPoint μ σ label g j) (μ (label j))-Real.sqrt d*σ (label j)|} ≤
      (m:ℝ)* (2*Real.exp (-(d:ℝ)*ε^2/16)) := by
  let ν := Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)
  let B := {g | Real.sqrt d*ε < |‖(WithLp.toLp 2 g : Vec d)‖ - Real.sqrt d|}
  have hm : MeasurableSet B := by
    unfold B
    simp only [EuclideanSpace.norm_eq,PiLp.toLp_apply,Real.norm_eq_abs]
    apply measurableSet_lt measurable_const
    fun_prop
  have hb (j : Fin m) : ν.real (Function.eval j ⁻¹' B) ≤ 2*Real.exp (-(d:ℝ)*ε^2/16) := by
    have eq := (measurePreserving_eval (fun _ : Fin m => Screen.gaussianPanel d) j).measure_preimage hm.nullMeasurableSet
    change (ν (Function.eval j ⁻¹' B)).toReal ≤ _
    rw [eq]
    exact norm_window_tail d hp he
  refine (measureReal_mono (μ:=ν) (s₂:=⋃ j : Fin m, Function.eval j ⁻¹' B) ?_).trans
    ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ => hb j).trans_eq (by simp)))
  rintro g ⟨j,hbad⟩
  refine Set.mem_iUnion.mpr ⟨j,?_⟩
  change Real.sqrt d*ε < |‖(WithLp.toLp 2 (g j) : Vec d)‖ - Real.sqrt d|
  rw [panelPoint,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hs _),
    mul_comm (Real.sqrt d) (σ _),← mul_sub,abs_mul,abs_of_pos (hs _),mul_comm _ (σ _)] at hbad
  exact (mul_lt_mul_iff_right₀ (hs _)).mp hbad

/-- Conditional on the planted labels and their count event, the only remaining
algorithm-dependent probability term is a graph error. The panel moments are paid for
on the original Gaussian panel, even if the graph depends on all of those points. -/
theorem panelGoodFailure [DecidableEq L] (μ : L → Vec d) (σ : L → ℝ)
    (label : Fin m → L) (target : L → Prop) (hs : ∀ i, 0 < σ i)
    (P : (Fin m → Fin d → ℝ) → Panel (Vec d) m)
    (hX : ∀ g, (P g).sample = panelPoint μ σ label g)
    {h : ℕ} (hh : 0 < h) (hd : d ≤ h) (cnt : ∀ i, target i →
      h ≤ (Finset.univ.filter (fun x => label x=i)).card)
    {a u ε : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hsched : 4*(Real.log (m+1:ℝ)+u+1) ≤ a^2)
    (hp : 0 < ε) (he : ε ≤ 1) :
    let ν := Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)
    let edgeFail := {g | ¬ ((∀ x y, (P g).graph.Adj x y → label x=label y) ∧
      ∀ i, target i → ∀ x y, label x=i → label y=i → x≠y → (P g).graph.Adj x y)}
    ν.real {g | ¬ PanelGood μ σ (P g) label target h (Real.sqrt d) a (Real.sqrt d*ε)} ≤
      ν.real edgeFail + ((m:ℝ)+1)*Real.exp (-u) + (m:ℝ)*(2*Real.exp (-(d:ℝ)*ε^2/16)) := by
  classical
  dsimp only
  let ν := Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)
  let edges := {g | ¬ ((∀ x y, (P g).graph.Adj x y → label x=label y) ∧
      ∀ i, target i → ∀ x y, label x=i → label y=i → x≠y → (P g).graph.Adj x y)}
  let means := {g | ∃ (i : L) (U : Finset (Fin m)), h ≤ U.card ∧ (∀ j ∈ U, label j = i) ∧
        a * σ i < dist (groupMean (panelPoint μ σ label g) U) (μ i)}
  let radii := {g | ∃ j, (Real.sqrt d*ε)*σ (label j) <
        |dist (panelPoint μ σ label g j) (μ (label j))-Real.sqrt d*σ (label j)|}
  apply (measureReal_mono (μ:=ν) (s₂:=(edges ∪ means) ∪ radii) ?_).trans
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add_left (allPurePanelMeans μ σ label hs hh hd ha hu hsched) _))
        (allPanelRadii μ σ label hs hp he)))
  intro g fail
  by_contra good
  have hgood := not_or.mp good
  have hg := not_or.mp hgood.1
  have hE := not_not.mp hg.1
  apply fail
  refine ⟨fun {x y} => hE.1 x y, fun i hi {x y} => hE.2 i hi x y,cnt,?_,?_⟩
  · intro i U hcard hpure
    rw [hX g]
    exact le_of_not_gt fun hbad => hg.2 ⟨i,U,hcard,hpure,hbad⟩
  · intro j
    rw [hX g]
    exact le_of_not_gt fun hbad => hgood.2 ⟨j,hbad⟩

end GaussianPanel

open MeasureTheory
section Count
variable {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L] [DecidableEq L]
private noncomputable def labelScore (i j : L) : ℝ := if j=i then Real.exp (-1) else 1

private theorem labelScoreMean (ν : Measure L) [IsProbabilityMeasure ν] (i : L) :
    (∫ j, labelScore i j ∂ν) = 1 + ν.real {i}*(Real.exp (-1)-1) := by
  have eq : labelScore i = fun j => 1 + ({i} : Set L).indicator (fun _ => Real.exp (-1)-1) j := by
    funext j
    by_cases h : j=i <;> simp [labelScore,Set.indicator,h]
  rw [eq,integral_add (integrable_const _) ((integrable_const _).indicator (measurableSet_singleton _)),
    integral_indicator_const _ (measurableSet_singleton _),integral_const]
  simp [smul_eq_mul]

omit [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem transform_eq (i : L) {m : ℕ} (x : Fin m → L) :
    (∏ j, labelScore i (x j)) =
      Real.exp (-((Finset.univ.filter (fun j => x j=i)).card : ℝ)) := by
  simp only [labelScore,Finset.prod_ite,Finset.prod_const,one_pow,mul_one,← Real.exp_nat_mul]
  congr 1; ring

/-- Binomial lower tail from the product law of fresh iid labels. This proof integrates
the negative exponential of the label count, including when some components are rare. -/
theorem labelCountTail (ν : Measure L) [IsProbabilityMeasure ν] (i : L) (m h : ℕ) :
    (Measure.pi (fun _ : Fin m => ν)).real
      {x | (Finset.univ.filter (fun j => x j=i)).card < h} ≤
      Real.exp ((h:ℝ)-(m:ℝ)*ν.real {i}/2) := by
  let law := Measure.pi (fun _ : Fin m => ν)
  let F (x : Fin m → L) := ∏ j, labelScore i (x j)
  have mf : (∫ x, F x ∂law) = (1+ν.real {i}*(Real.exp (-1)-1))^m := by
    rw [show (∫ x, F x ∂law)=(∫ y, labelScore i y ∂ν)^(Fintype.card (Fin m)) from
      integral_fintype_prod_eq_pow (labelScore i), labelScoreMean]
    simp
  have p1 : ν.real {i} ≤ 1 := by
    simpa only [measureReal_univ_eq_one] using (measureReal_mono (μ:=ν) (Set.subset_univ ({i}:Set L)))
  have pp : 0 ≤ ν.real {i} := measureReal_nonneg
  have pos : 0 < 1+ν.real {i}*(Real.exp (-1)-1) := by
    by_cases hz : ν.real {i} = 0
    · simp [hz]
    · nlinarith only [p1,mul_pos (lt_of_le_of_ne pp (Ne.symm hz)) (Real.exp_pos (-1))]
  have integr : Integrable F law := Integrable.of_integral_ne_zero (mf.trans_ne (pow_pos pos _).ne')
  have nonneg : ∀ x, 0 ≤ F x := fun x => by rw [show F x = _ from transform_eq i x]; exact (Real.exp_pos _).le
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all law nonneg) integr (Real.exp (-(h:ℝ)))
  have eb : Real.exp (-1:ℝ) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [Real.add_one_le_exp (1:ℝ)]
  have base : 1+ν.real {i}*(Real.exp (-1)-1) ≤ Real.exp (-(ν.real {i})/2) := by
    have m := mul_le_mul_of_nonneg_left eb pp
    nlinarith only [m,Real.add_one_le_exp (-(ν.real {i})/2)]
  have expb := pow_le_pow_left₀ pos.le base m
  rw [← Real.exp_nat_mul] at expb
  rw [mf] at mark
  have inc : {x : Fin m → L | (Finset.univ.filter (fun j => x j=i)).card < h} ⊆
      {x : Fin m → L | Real.exp (-(h:ℝ)) ≤ F x} := by
    intro x hx
    change Real.exp (-(h:ℝ)) ≤ ∏ j, labelScore i (x j)
    rw [transform_eq,Real.exp_le_exp]
    apply neg_le_neg
    exact_mod_cast (Nat.le_of_lt hx)
  calc
    _ ≤ law.real {x : Fin m → L | Real.exp (-(h:ℝ)) ≤ F x} := measureReal_mono inc
    _ ≤ Real.exp ((m:ℝ)*(-(ν.real {i})/2)) / Real.exp (-(h:ℝ)) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using mark.trans expb)
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

/-- All labels have enough points for this phase with the following single failure
bound. Taking m of order s times h gives a failure probability exponential in h. -/
theorem allLabelCounts [Fintype L] (ν : Measure L) [IsProbabilityMeasure ν]
    (p : ℝ) (hmass : ∀ i, p ≤ ν.real {i}) (m h : ℕ) :
    (Measure.pi (fun _ : Fin m => ν)).real
      {x | ∃ i, (Finset.univ.filter (fun j => x j=i)).card < h} ≤
      (Fintype.card L : ℝ)*Real.exp ((h:ℝ)-(m:ℝ)*p/2) := by
  let A (i : L) := {x : Fin m → L | (Finset.univ.filter (fun j => x j=i)).card < h}
  have eq : {x : Fin m → L | ∃ i, (Finset.univ.filter (fun j => x j=i)).card < h} = ⋃ i, A i := by
    ext; simp [A]
  rw [eq]
  apply (measureReal_iUnion_fintype_le A).trans
  have step (i : L) : (Measure.pi (fun _ : Fin m => ν)).real (A i) ≤ Real.exp ((h:ℝ)-(m:ℝ)*p/2) :=
    (labelCountTail ν i m h).trans (Real.exp_le_exp.mpr (by
      have z := mul_le_mul_of_nonneg_left (hmass i) (Nat.cast_nonneg m (α:=ℝ))
      linarith only [z]))
  exact (Finset.sum_le_sum (fun i _ => step i)).trans_eq (by simp)
end Count

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
variable {k d m : ℕ}

def labelLaw (p : Parameters k d) : Measure (Fin k) :=
  ∑ i, (p.weight i : ℝ≥0∞) • Measure.dirac i

instance (p : Parameters k d) : IsProbabilityMeasure (labelLaw p) := by
  constructor
  simp [labelLaw,Measure.finset_sum_apply,Measure.smul_apply,← ENNReal.coe_finset_sum,p.total]

theorem labelMass (p : Parameters k d) (i : Fin k) : labelLaw p {i} = (p.weight i : ℝ≥0∞) := by
  classical
  simp [labelLaw,Measure.finset_sum_apply,Measure.smul_apply,Set.indicator_apply]

def makeLabeled (p : Parameters k d) (x : Fin k × (Fin d → ℝ)) : Fin k × Point d :=
  (x.1,fun j => p.center x.1 j + (p.scale x.1 : ℝ)*x.2 j)

/-- Independent label and standard noise generate exactly the joint law of one planted
observation. The map used in the analysis only erases information on passage to the learner. -/
theorem makeLabeledLaw (p : Parameters k d) : MeasurePreserving (makeLabeled p)
    ((labelLaw p).prod (Screen.gaussianPanel d)) (Latent.oneDraw p) := by
  have hf : Measurable (makeLabeled p) := by
    apply measurable_fst.prodMk
    apply measurable_pi_lambda
    intro j
    exact ((measurable_of_countable (f:=fun i => p.center i j)).comp measurable_fst).add
      (((measurable_of_countable (f:=fun i => (p.scale i:ℝ))).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd))
  refine ⟨hf,?_⟩
  ext S hS
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS)]
  have hm := measurable_measure_prodMk_left (ν:=Screen.gaussianPanel d) (hf hS)
  simp only [labelLaw,lintegral_finset_sum_measure,lintegral_smul_measure,
    lintegral_dirac' _ hm,Latent.oneDraw,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hp := Screen.affinePreserving (p.center i) (p.scale i)
  have hm' : Measurable (Prod.mk i : Point d → Fin k × Point d) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm' hS]
  congr 1
  exact hp.measure_preimage (hm' hS).nullMeasurableSet

/-- First draw the iid labels and the iid Gaussian vectors in independent arrays. The
resulting panel has exactly the joint law used to analyze the original iid mixture tapes. -/
theorem coupledPanelLaw (p : Parameters k d) (m : ℕ) :
    MeasurePreserving (fun a : (Fin m → Fin k) × (Fin m → Point d) => fun j =>
      makeLabeled p (a.1 j,a.2 j))
      ((Measure.pi (fun _ : Fin m => labelLaw p)).prod
        (Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)))
      (Measure.pi (fun _ : Fin m => Latent.oneDraw p)) := by
  let split := measurePreserving_arrowProdEquivProdArrow (Fin k) (Point d) (Fin m)
    (fun _ => labelLaw p) (fun _ => Screen.gaussianPanel d)
  exact (measurePreserving_pi (fun _ : Fin m => (labelLaw p).prod (Screen.gaussianPanel d))
    (fun _ => Latent.oneDraw p) (fun _ => makeLabeledLaw p)).comp split.symm

theorem mixtureLabelCountTail (p : Parameters k d) (m h : ℕ) (w : ℝ) (hw : ∀ i, w ≤ p.weight i) :
    (Measure.pi (fun _ : Fin m => labelLaw p)).real
      {x | ∃ i, (Finset.univ.filter (fun j => x j=i)).card < h} ≤
      (k:ℝ)*Real.exp ((h:ℝ)-(m:ℝ)*w/2) := by
  simpa using allLabelCounts (labelLaw p) w (fun i => by
    change w ≤ ((labelLaw p) {i}).toReal
    simpa [labelMass] using hw i) m h
private theorem mixBound {ι A : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace A] (labelsM : Measure ι) [IsProbabilityMeasure labelsM]
    (γ : Measure A) [IsProbabilityMeasure γ] (F : ι → Set A) (u : ℝ)
    (bound : ∀ i, γ.real (F i) ≤ u) :
    (labelsM.prod γ).real {x | x.2 ∈ F x.1} ≤ u := by
  classical
  let fiber (i : ι) := ({i} : Set ι) ×ˢ (F i)
  have sub : {x : ι × A | x.2 ∈ F x.1} ⊆ ⋃ i, fiber i := by
    intro x hx; exact Set.mem_iUnion.mpr ⟨x.1,rfl,hx⟩
  calc
    _ ≤ _ := measureReal_mono sub
    _ ≤ ∑ i, (labelsM.prod γ).real (fiber i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, labelsM.real {i}*u := by
      refine Finset.sum_le_sum fun i _ => ?_
      change (labelsM.prod γ).real ({i} ×ˢ F i) ≤ _
      rw [measureReal_prod_prod]
      exact mul_le_mul_of_nonneg_left (bound i) measureReal_nonneg
    _ = u := by rw [← Finset.sum_mul,sum_measureReal_singleton]; simp

/-- Failure of the five panel conditions under the actual planted label and Gaussian
noise law. No count, mean concentration, radius-concentration or sample-splitting
assumption about the graph appears on the right. The remaining term is the event of
an edge error in the actual graph built from the observations. -/
theorem mixturePanelFailure (p : Parameters k d) (m h : ℕ)
    (build : (Fin m → Vec d) → Panel (Vec d) m) (observed : ∀ Y, (build Y).sample = Y)
    (target : Fin k → Prop) (w : ℝ) (hw : ∀ i, w ≤ p.weight i) (hh : 0<h) (hd : d≤h)
    {a u ε : ℝ} (ha : 0≤a) (hu : 0≤u) (sched : 4*(Real.log (m+1:ℝ)+u+1) ≤ a^2)
    (hp : 0<ε) (he : ε≤1) :
    let μ := fun i => (WithLp.toLp 2 (p.center i) : Vec d)
    let σ := fun i => (p.scale i : ℝ)
    let law := (Measure.pi (fun _ : Fin m => labelLaw p)).prod
      (Measure.pi (fun _ : Fin m => Screen.gaussianPanel d))
    let panel := fun (t : (Fin m → Fin k) × (Fin m → Point d)) => build (panelPoint μ σ t.1 t.2)
    let edge := {t | ¬ ((∀ x y, (panel t).graph.Adj x y → t.1 x=t.1 y) ∧
      ∀ i, target i → ∀ x y, t.1 x=i → t.1 y=i → x≠y → (panel t).graph.Adj x y)}
    law.real {t | ¬PanelGood μ σ (panel t) t.1 target h (Real.sqrt d) a (Real.sqrt d*ε)} ≤
      law.real edge + (k:ℝ)*Real.exp ((h:ℝ)-(m:ℝ)*w/2) +
      ((m:ℝ)+1)*Real.exp (-u) + (m:ℝ)*(2*Real.exp (-(d:ℝ)*ε^2/16)) := by
  classical
  intro μ σ law panel edge
  let labelsM := Measure.pi (fun _ : Fin m => labelLaw p)
  let γ := Measure.pi (fun _ : Fin m => Screen.gaussianPanel d)
  let cnt := {z : Fin m → Fin k | ∃ i, (Finset.univ.filter (fun j => z j=i)).card<h}
  let means (z : Fin m → Fin k) := {g | ∃ (i : Fin k) (U : Finset (Fin m)), h≤U.card ∧
    (∀ j ∈ U, z j=i) ∧ a*σ i < dist (groupMean (panelPoint μ σ z g) U) (μ i)}
  let radii (z : Fin m → Fin k) := {g | ∃ j, (Real.sqrt d*ε)*σ (z j) <
        |dist (panelPoint μ σ z g j) (μ (z j))-Real.sqrt d*σ (z j)|}
  let meansBad := {t : (Fin m → Fin k) × (Fin m → Point d) | t.2 ∈ means t.1}
  let radiiBad := {t : (Fin m → Fin k) × (Fin m → Point d) | t.2 ∈ radii t.1}
  have meanBound := mixBound labelsM γ means _ (fun z => allPurePanelMeans μ σ z p.positive hh hd ha hu sched)
  have radBound := mixBound labelsM γ radii _ (fun z => allPanelRadii μ σ z p.positive hp he)
  have counts : law.real (cnt ×ˢ (Set.univ : Set (Fin m → Point d))) ≤
      (k:ℝ)*Real.exp ((h:ℝ)-(m:ℝ)*w/2) := by
    change (labelsM.prod γ).real _ ≤ _
    simpa only [measureReal_prod_prod,measureReal_univ_eq_one,mul_one] using
      (show labelsM.real cnt ≤ _ from mixtureLabelCountTail p m h w hw)
  apply (measureReal_mono (μ:=law) (s₂:=((edge ∪ (cnt ×ˢ Set.univ)) ∪ meansBad) ∪ radiiBad) ?_).trans
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add_left counts _)) meanBound)) radBound))
  intro t fail
  by_contra H
  have h3 := not_or.mp H
  have h2 := not_or.mp h3.1
  have h1 := not_or.mp h2.1
  have hedge := not_not.mp h1.1
  apply fail
  have same := observed (panelPoint μ σ t.1 t.2)
  refine ⟨fun {x y} => hedge.1 x y,fun i hi {x y} => hedge.2 i hi x y,?_,?_,?_⟩
  · intro i _
    exact le_of_not_gt fun bad => h1.2 ⟨⟨i,bad⟩,Set.mem_univ _⟩
  · intro i U hn hpure
    rw [show (panel t).sample = _ from same]
    exact le_of_not_gt fun bad => h2.2 ⟨i,U,hn,hpure,bad⟩
  · intro j
    rw [show (panel t).sample = _ from same]
    exact le_of_not_gt fun bad => h3.2 ⟨j,bad⟩

end
end SeparatedGMM.PhaseRecovery
