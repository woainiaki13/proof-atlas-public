import SeparatedGMM.Annulus
import SeparatedGMM.AffineSampling

/-! The finite single-linkage scan used by the low-dimensional initializer.
Every candidate is computed from the observations and a distance threshold
occurring in the sample. Equal lengths are included simultaneously. -/
noncomputable section
namespace SeparatedGMM.LowInitializer
open Finset
variable {m k d : ℕ} {E : Type*} [PseudoMetricSpace E]

def graph (X : Fin m → E) (r : ℝ) : SimpleGraph (Fin m) where
  Adj i j := i≠j ∧ dist (X i) (X j) ≤ r
  symm := by intro i j h; exact ⟨h.1.symm, by simpa only [dist_comm (X j) (X i)] using h.2⟩
  loopless := by intro _ h; exact h.1 rfl
instance (X : Fin m → E) (r : ℝ) : DecidableRel (graph X r).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ ≤ _))

def node (X : Fin m → E) (r : ℝ) (x : Fin m) := PhaseRecovery.component (graph X r) x

def nodes (X : Fin m → E) : Finset (Finset (Fin m)) :=
  Finset.univ.image fun q : Fin m × Fin m × Fin m => node X (dist (X q.1) (X q.2.1)) q.2.2

theorem memNodes (X : Fin m → E) (U : Finset (Fin m)) :
    U ∈ nodes X ↔ ∃ a b x, node X (dist (X a) (X b)) x = U := by
  simp [nodes,Prod.exists]

private theorem nodeMono (X : Fin m → E) {r t : ℝ} (h : r ≤ t) (x : Fin m) :
    node X r x ⊆ node X t x := by
  intro y hy
  exact (PhaseRecovery.mem_component _ _ _).mpr (((PhaseRecovery.mem_component _ _ _).mp hy).mono
    (show graph X r ≤ graph X t from fun _ _ e => ⟨e.1,e.2.trans h⟩))

/-- Only nested components can intersect, including when thresholds coincide. -/
theorem laminar (X : Fin m → E) {U V : Finset (Fin m)} (hu : U ∈ nodes X) (hv : V ∈ nodes X)
    {j : Fin m} (ju : j∈U) (jv : j∈V) : U ⊆ V ∨ V ⊆ U := by
  obtain ⟨a,b,x,rfl⟩ := (memNodes X _).mp hu
  obtain ⟨c,e,y,rfl⟩ := (memNodes X _).mp hv
  have u := PhaseRecovery.component_same _ ju
  have v := PhaseRecovery.component_same _ jv
  change node X _ j = node X _ x at u
  change node X _ j = node X _ y at v
  rw [←u,←v]
  rcases le_total (dist (X a) (X b)) (dist (X c) (X e)) with h|h
  · exact Or.inl (nodeMono X h j)
  · exact Or.inr (nodeMono X h j)

private theorem closedWalk {G : SimpleGraph (Fin m)} (U : Finset (Fin m))
    (stable : ∀ a ∈ U, ∀ b, G.Adj a b → b∈U) {a b : Fin m} (w : G.Walk a b) (h : a∈U) : b∈U := by
  induction w with
  | nil => exact h
  | cons e _ ih => exact ih (stable _ h _ e)

def labels (l : Fin m → Fin k) (i : Fin k) := AffineSampling.fiber l i
@[simp] theorem memLabels (l : Fin m → Fin k) (i : Fin k) (j : Fin m) :
    j ∈ labels l i ↔ l j=i := by simp [labels,AffineSampling.fiber]

/-- Every outgoing distance exceeds twice every distance in the group. -/
def Gap (X : Fin m → E) (l : Fin m → Fin k) : Prop :=
  ∀ i, ∀ a∈labels l i, ∀ b∈labels l i, ∀ x∈labels l i, ∀ y∉labels l i,
    2*dist (X a) (X b)<dist (X x) (X y)

theorem groupNode (X : Fin m → E) (l : Fin m → Fin k) (gap : Gap X l) (i : Fin k)
    (nonempty : (labels l i).Nonempty) : labels l i ∈ nodes X := by
  let G := labels l i
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨⟨a,b⟩,hab,top⟩ := Finset.exists_max_image (G ×ˢ G)
    (fun q => dist (X q.1) (X q.2)) ⟨(x,x),Finset.mem_product.mpr ⟨hx,hx⟩⟩
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  let r := dist (X a) (X b)
  refine (memNodes _ _).mpr ⟨a,b,x,?_⟩
  ext j
  rw [show node X (dist (X a) (X b)) x = PhaseRecovery.component (graph X r) x by rfl,
    PhaseRecovery.mem_component]
  constructor
  · intro hj
    apply hj.symm.elim (fun w => closedWalk G ?_ w hx)
    intro v hv u edge
    by_contra hu
    have far := gap i a ha b hb v hv u hu
    exact (not_le_of_gt (show r<dist (X v) (X u) by dsimp [r]; linarith [dist_nonneg (x:=X a) (y:=X b)])) edge.2
  · intro hj
    by_cases h : j=x
    · exact h ▸ .refl _
    · exact SimpleGraph.Adj.reachable (G:=graph X r) ⟨h,top (j,x) (Finset.mem_product.mpr ⟨hj,hx⟩)⟩

def passes (X : Fin m → E) (s : ℕ) (U : Finset (Fin m)) : Prop :=
  ¬Annulus.rejected (fun a b => dist (X a) (X b)) s U

instance (X : Fin m → E) (s : ℕ) (U : Finset (Fin m)) : Decidable (passes X s U) := by
  unfold passes Annulus.rejected
  infer_instance

/-- Compare inclusion only with the finitely many computed candidate nodes. -/
def selected (X : Fin m → E) (s : ℕ) := (nodes X).filter (fun U =>
  passes X s U ∧ ∀ V ∈ nodes X, passes X s V → U ⊆ V → V = U)

/-- The observable scan identifies every planted group exactly. The three
events here separate geometry, exclusion of degenerate groups, and the
empirical Gaussian annulus condition. -/
theorem selected_iff (X : Fin m → E) (s : ℕ) (l : Fin m → Fin k)
    (gap : Gap X l) (card : ∀ i, m ≤ 3*s*(labels l i).card)
    (distinct : ∀ i, ∃ a∈labels l i, ∃ b∈labels l i, 0 < dist (X a) (X b))
    (truePass : ∀ i, passes X s (labels l i)) (U : Finset (Fin m)) :
    U ∈ selected X s ↔ ∃ i, U=labels l i := by
  classical
  have ne (i : Fin k) : (labels l i).Nonempty := by obtain ⟨a,ha,_⟩ := distinct i; exact ⟨a,ha⟩
  have gn (i : Fin k) := groupNode X l gap i (ne i)
  have inc (i j : Fin k) (h : labels l i ⊆ labels l j) : labels l i = labels l j := by
    obtain ⟨a,ha⟩ := ne i
    exact congrArg (labels l) (((memLabels _ _ _).mp ha).symm.trans ((memLabels _ _ _).mp (h ha)))
  simp only [selected,Finset.mem_filter]
  apply Annulus.maximalPassed (nodes:=(nodes X:Set (Finset (Fin m)))) (pass:=passes X s) (group:=labels l) ?_
    (fun i => ⟨gn i,truePass i⟩) inc
  intro V hn hp
  obtain ⟨a,b,x,hxv⟩ := (memNodes X _).mp hn
  have hx : x∈V := hxv ▸ PhaseRecovery.component_self _ _
  let i := l x
  have xi : x∈labels l i := (memLabels _ _ _).mpr rfl
  by_contra no
  have notin (j : Fin k) : ¬ V ⊆ labels l j := fun h => no ⟨j,h⟩
  have allin {z j} (zv : z∈V) (zj : z∈labels l j) : labels l j ⊆ V :=
    (laminar X hn (gn j) zv zj).resolve_left (notin j)
  have fi := allin hx xi
  obtain ⟨z,hz,zn⟩ := Finset.not_subset.mp (notin i)
  have zj : z ∈ labels l (l z) := (memLabels _ _ _).mpr rfl
  have fj := allin hz zj
  obtain ⟨u,hu,v,hv,pos⟩ := distinct i
  apply hp
  refine Annulus.mixedRejected _ s V (labels l i) u hu fi ⟨v,hv,pos⟩
    (fun v hv z _ hz => gap i u hu v hv u hu z hz) ((Finset.card_le_univ _).trans ?_) ?_
  · simpa using card i
  · have hsub : labels l (l z) ⊆ V \ labels l i := by
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨fj hj,?_⟩
      intro jn
      exact zn ((memLabels _ _ _).mpr (((memLabels _ _ _).mp hj).symm.trans ((memLabels _ _ _).mp jn)))
    exact (show V.card≤m by simpa using Finset.card_le_univ V).trans
      ((card (l z)).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)))

/-- The separation and all-point norm tests have precisely the deterministic
consequence required by every linkage distance comparison. -/
theorem gapOfRadii (X : Fin m → E) (l : Fin m → Fin k) (μ : Fin k → E) (r : Fin k → ℝ)
    (close : ∀ j, dist (X j) (μ (l j)) ≤ r (l j))
    (separate : ∀ i j, i ≠ j → 6*max (r i) (r j) < dist (μ i) (μ j)) : Gap X l := by
  intro i a ha b hb x hx y hy
  have la := (memLabels _ _ _).mp ha
  have lb := (memLabels _ _ _).mp hb
  have lx := (memLabels _ _ _).mp hx
  have ly : i ≠ l y := fun h => hy ((memLabels _ _ _).mpr h.symm)
  have ba := close a; rw [la] at ba
  have bb := close b; rw [lb,dist_comm (X b)] at bb
  have bx := close x; rw [lx,dist_comm (X x)] at bx
  have ds := separate _ _ ly
  have across := dist_triangle4 (μ i) (X x) (X y) (μ (l y))
  linarith only [across,ds,close y,bx,ba,bb,dist_triangle (X a) (μ i) (X b),
    le_max_left (r i) (r (l y)),le_max_right (r i) (r (l y))]

/-- Output entries indexed by the finite family of selected clusters. -/
def estimate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Fin m → F) (s : ℕ) (U : selected X s) : F := PhaseRecovery.groupMean X U

theorem matchEstimates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Fin m → F) (s : ℕ) (l : Fin m → Fin k)
    (gap : Gap X l) (card : ∀ i,m ≤ 3*s*(labels l i).card)
    (distinct : ∀ i, ∃ a∈labels l i, ∃ b∈labels l i, 0 < dist (X a) (X b))
    (truePass : ∀ i, passes X s (labels l i)) :
    ∃ φ : Fin k ≃ selected X s, ∀ i, estimate X s (φ i) = PhaseRecovery.groupMean X (labels l i) := by
  classical
  let f (i : Fin k) : selected X s :=
    ⟨labels l i,(selected_iff X s l gap card distinct truePass _).mpr ⟨i,rfl⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨x,hx,_⟩ := distinct i
    have heq := congrArg Subtype.val eq
    change labels l i=labels l j at heq
    exact ((memLabels _ _ _).mp hx).symm.trans ((memLabels _ _ _).mp (heq ▸ hx))
  have sur : Function.Surjective f := by
    rintro ⟨U,hU⟩
    obtain ⟨i,rfl⟩ := (selected_iff X s l gap card distinct truePass _).mp hU
    exact ⟨i,rfl⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun _ => rfl⟩

end SeparatedGMM.LowInitializer
