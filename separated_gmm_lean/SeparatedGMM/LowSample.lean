import SeparatedGMM.LowInitializer
import SeparatedGMM.LowGaussianAnnulus

/-! Statistical transfer from the actual mixture panel to the finite distance
tests of the low-dimensional initializer. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
namespace SeparatedGMM.LowInitializer
open AffineSampling
variable {k m d : ℕ}

/-- All quantities controlling the linkage scan take values in a finite type. -/
abbrev Comparisons (m : ℕ) := (Fin m → Fin m → Fin m → Fin m → Bool) × (Fin m → Fin m → Fin m → Fin m → Bool)

def signature {E : Type*} [PseudoMetricSpace E] (X : Fin m → E) : Comparisons m :=
  (fun a b c d => decide (dist (X a) (X b) ≤ dist (X c) (X d)),
   fun a b c d => decide (2*dist (X a) (X b) < dist (X c) (X d)))

private theorem checks {E : Type*} [PseudoMetricSpace E] (X Y : Fin m → E)
    (eq : signature X=signature Y) (a b c d : Fin m) :
    (dist (X a) (X b) ≤ dist (X c) (X d) ↔ dist (Y a) (Y b) ≤ dist (Y c) (Y d)) ∧
    (2*dist (X a) (X b) < dist (X c) (X d) ↔ 2*dist (Y a) (Y b) < dist (Y c) (Y d)) := by
  exact ⟨by simpa [signature] using congrArg (fun (t : Comparisons m) => t.1 a b c d) eq,
    by simpa [signature] using congrArg (fun (t : Comparisons m) => t.2 a b c d) eq⟩

theorem nodesCongr {E : Type*} [PseudoMetricSpace E] (X Y : Fin m → E) (eq : signature X=signature Y) :
    nodes X=nodes Y := by
  apply Finset.image_congr
  intro q _
  have h : graph X (dist (X q.1) (X q.2.1)) = graph Y (dist (Y q.1) (Y q.2.1)) := by
    ext i j; exact and_congr Iff.rfl (checks X Y eq i j q.1 q.2.1).1
  ext j
  change j ∈ PhaseRecovery.component _ _ ↔ j ∈ PhaseRecovery.component _ _
  simp only [PhaseRecovery.mem_component,h]

theorem passesCongr {E : Type*} [PseudoMetricSpace E] (s : ℕ) (X Y : Fin m → E)
    (eq : signature X=signature Y) (U : Finset (Fin m)) : passes X s U ↔ passes Y s U := by
  have one (A B : Fin m → E) (he : signature A=signature B) :
      Annulus.rejected (fun i j=>dist (A i) (A j)) s U →
      Annulus.rejected (fun i j=>dist (B i) (B j)) s U := by
    rintro ⟨x,hx,y,hy,po,inn,out,gap⟩
    have cs := checks A B he
    have cr := (cs x x x y).2
    simp only [dist_self,mul_zero] at cr
    have r₁ : U.filter (fun z=>dist (A x) (A z)≤dist (A x) (A y)) =
        U.filter (fun z=>dist (B x) (B z)≤dist (B x) (B y)) :=
      Finset.filter_congr fun z _ => (cs x z x y).1
    have r₂ : U.filter (fun z=>2*dist (A x) (A y)<dist (A x) (A z)) =
        U.filter (fun z=>2*dist (B x) (B y)<dist (B x) (B z)) :=
      Finset.filter_congr fun z _ => (cs x y x z).2
    exact ⟨x,hx,y,hy,cr.mp po,r₁ ▸ inn,r₂ ▸ out,fun z hz => (gap z hz).imp
      (cs x z x y).1.mp (cs x y x z).2.mp⟩
  exact not_congr ⟨one X Y eq,one Y X eq.symm⟩

theorem ofSignature {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (P : (Fin m → E) → Prop)
    (constant : ∀ X Y, signature X=signature Y → P X → P Y) : MeasurableSet {X | P X} := by
  have md (X Y : (Fin m → E) → ℝ) (v : Measurable X) (w : Measurable Y) :
      Measurable (fun x => decide (X x≤Y x)) ∧ Measurable (fun x => decide (X x<Y x)) := by
    constructor
    · convert (measurable_const (a:=true)).ite (measurableSet_le v w) (measurable_const (a:=false)) using 1
    · convert (measurable_const (a:=true)).ite (measurableSet_lt v w) (measurable_const (a:=false)) using 1
  have comp : Measurable (signature (m:=m) (E:=E)) := by
    apply Measurable.prodMk
    · apply measurable_pi_lambda; intro a; apply measurable_pi_lambda; intro b; apply measurable_pi_lambda; intro c; apply measurable_pi_lambda; intro d
      exact (md _ _ ((measurable_pi_apply a).dist (measurable_pi_apply b)) ((measurable_pi_apply c).dist (measurable_pi_apply d))).1
    · apply measurable_pi_lambda; intro a; apply measurable_pi_lambda; intro b; apply measurable_pi_lambda; intro c; apply measurable_pi_lambda; intro d
      exact (md _ _ (((measurable_pi_apply a).dist (measurable_pi_apply b)).const_mul 2) ((measurable_pi_apply c).dist (measurable_pi_apply d))).2
  let B := {q : Comparisons m | ∃ X,signature X=q ∧ P X}
  have eq : {X | P X} = signature ⁻¹' B := by
    ext X
    exact ⟨fun h => ⟨X,rfl,h⟩,fun ⟨Y,he,hh⟩ => constant Y X he hh⟩
  rw [eq]; exact comp (Set.Countable.measurableSet (Set.to_countable B))

theorem passesMeasurable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (s : ℕ) (U : Finset (Fin m)) : MeasurableSet {X : Fin m → E | passes X s U} :=
  ofSignature _ (fun X Y he => (passesCongr s X Y he U).mp)

theorem selectedCongr {E : Type*} [PseudoMetricSpace E] (s : ℕ) (X Y : Fin m → E)
    (he : signature X=signature Y) : selected X s=selected Y s := by
  unfold selected
  rw [nodesCongr X Y he]
  apply Finset.filter_congr; intro U _
  simp only [passesCongr s X Y he]

private theorem filterCount {U : Finset (Fin m)} (e : Fin (Fintype.card U) ≃ U)
    (P : Fin m → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun j => P (e j).val)).card = (U.filter P).card := by
  apply Finset.card_bij (fun j _ => (e j).val)
  · intro j hj; exact Finset.mem_filter.mpr ⟨(e j).property,(Finset.mem_filter.mp hj).2⟩
  · intro a _ b _ he; exact e.injective (Subtype.ext he)
  · intro a ha
    obtain ⟨hau,hap⟩ := Finset.mem_filter.mp ha
    exact ⟨e.symm ⟨a,hau⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hap⟩,by simp⟩

/-- Reindexing a planted group preserves every empirical count in the
observable two-anchor rejection witness. -/
theorem fiberTest {E : Type*} [PseudoMetricSpace E] (X : Fin m → E) (s : ℕ) (U : Finset (Fin m))
    (e : Fin (Fintype.card U) ≃ U) :
    ¬passes X s U ↔ ¬passes (fun j => X (e j).val) s Finset.univ := by
  classical
  simp only [passes,not_not]
  have cin (x y) := filterCount e (fun z => dist (X x) (X z) ≤ dist (X x) (X y))
  have cout (x y) := filterCount e (fun z => 2*dist (X x) (X y) < dist (X x) (X z))
  constructor
  · rintro ⟨x,hx,y,hy,po,inn,out,gap⟩
    let a := e.symm ⟨x,hx⟩
    let b := e.symm ⟨y,hy⟩
    refine ⟨a,Finset.mem_univ _,b,Finset.mem_univ _,by simpa [a,b] using po,?_,?_,?_⟩
    · simpa [a,b,cin x y] using inn
    · simpa [a,b,cout x y] using out
    · intro j _; simpa [a,b] using gap (e j).val (e j).property
  · rintro ⟨a,_,b,_,po,inn,out,gap⟩
    refine ⟨(e a).val,(e a).property,(e b).val,(e b).property,po,?_,?_,?_⟩
    · simpa [cin (e a).val (e b).val] using inn
    · simpa [cout (e a).val (e b).val] using out
    · intro u hu; simpa using gap (e.symm ⟨u,hu⟩) (Finset.mem_univ _)

def physical (p : Parameters k d) (l : Fin m → Fin k) (g : Fin m → Point d) (j : Fin m) :
    Vec d := vec (obs l p.center p.scale g j)

abbrev euclideanLaw (p : Parameters k d) (i : Fin k) := (Screen.spherical (p.center i) (p.scale i)).map vec

/-- Each fixed latent fiber, after dropping its labels, has the exact iid
spherical law needed for the two-anchor probability bound. -/
theorem fiberLaw (p : Parameters k d) (l : Fin m → Fin k) (i : Fin k) :
    let U := labels l i
    let e := (Fintype.equivFin U).symm
    MeasurePreserving (fun g j => physical p l g (e j).val)
      (Sampling.tape (Screen.gaussianPanel d) m) (Sampling.tape (euclideanLaw p i) (Fintype.card U)) := by
  intro U e
  let f (x : Point d) := vec (p.center i+(p.scale i:ℝ) • x)
  have fs : MeasurePreserving f (Screen.gaussianPanel d) (euclideanLaw p i) :=
    (show MeasurePreserving vec (Screen.spherical (p.center i) (p.scale i)) (euclideanLaw p i) from ⟨mvec d,rfl⟩).comp (Screen.affinePreserving _ _)
  have g := (measurePreserving_pi (fun _ : Fin (Fintype.card U) => Screen.gaussianPanel d)
    (fun _ => euclideanLaw p i) (fun _ => fs)).comp (groupTapeLaw U)
  convert g using 1
  funext v j
  change vec (p.center (l (e j).val)+(p.scale (l (e j).val):ℝ) • v (e j).val) = f (v (e j).val)
  rw [(memLabels _ _ _).mp (e j).property]

theorem rejectProbability (p : Parameters k d) (l : Fin m → Fin k) (s : ℕ) (i : Fin k) :
    (Sampling.tape (Screen.gaussianPanel d) m).real {g | ¬passes (physical p l g) s (labels l i)} =
      (Sampling.tape (euclideanLaw p i) (Fintype.card (labels l i))).real {x | ¬passes x s Finset.univ} := by
  let U := labels l i
  let e := (Fintype.equivFin U).symm
  have eq : {g | ¬passes (physical p l g) s U} =
      (fun g j => physical p l g (e j).val) ⁻¹' {x | ¬passes x s Finset.univ} := by
    ext g; exact fiberTest _ s U e
  change (Sampling.tape (Screen.gaussianPanel d) m).real {g | ¬passes (physical p l g) s U} = _
  rw [eq]
  exact congrArg ENNReal.toReal ((fiberLaw p l i).measure_preimage (passesMeasurable s _).compl.nullMeasurableSet)

private theorem noiseInjective (hd : 0<d) :
    (Sampling.tape (Screen.gaussianPanel d) m).real {g | ¬Function.Injective g} = 0 := by
  classical
  let ν := Screen.gaussianPanel d
  let P := Sampling.tape ν m
  let B (i j : Fin m) := {g : Fin m → Point d | i≠j ∧ g i=g j}
  have ind : iIndepFun (fun (i : Fin m) (x : Fin m → Point d) => x i) P :=
    iIndepFun_pi (μ:=fun _ : Fin m => ν) (X:=fun _=>id) (fun _=>measurable_id.aemeasurable)
  have pair (i j : Fin m) (h : i≠j) :
      MeasurePreserving (fun x : Fin m → Point d => (x i,x j)) P (ν.prod ν) := by
    have ei := measurePreserving_eval (fun _ : Fin m => ν) i
    have ej := measurePreserving_eval (fun _ : Fin m => ν) j
    refine ⟨ei.measurable.prodMk ej.measurable,?_⟩
    exact ((indepFun_iff_map_prod_eq_prod_map_map ei.measurable.aemeasurable ej.measurable.aemeasurable).mp
      (ind.indepFun h)).trans (by rw [ei.map_eq,ej.map_eq])
  have diag : (ν.prod ν).real {q : Point d × Point d | q.1=q.2} = 0 := by
    have small := ScalePilot.pairSmall (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤0) hd
      (0 : Point d) 0 1 1 (by norm_num)
    have eqν : Screen.spherical (0 : Point d) 1 = ν := by simp [Screen.spherical,ν,Screen.gaussianPanel]
    rw [eqν] at small
    have sub : {q : Point d × Point d | q.1=q.2} ⊆ {q | ScalePilot.distance q≤0} := by
      rintro ⟨x,y⟩ (h : x=y); subst y; simp [ScalePilot.distance,Screen.radius,Screen.sqDistance]
    exact le_antisymm ((measureReal_mono sub).trans (by simpa using small)) measureReal_nonneg
  have each (i j : Fin m) : P.real (B i j)=0 := by
    by_cases h : i=j
    · subst j; simp [B]
    · have eq : B i j = (fun x : Fin m → Point d => (x i,x j)) ⁻¹' {q | q.1=q.2} := by ext x; simp [B,h]
      rw [eq]
      exact (congrArg ENNReal.toReal ((pair i j h).measure_preimage
        (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet)).trans diag
  have sub : {g : Fin m → Point d | ¬Function.Injective g} ⊆ ⋃ i, ⋃ j, B i j := by
    intro g hg; by_contra h; apply hg; intro i j hij
    by_contra hn; exact h (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hn,hij⟩⟩)
  refine le_antisymm ((measureReal_mono (μ:=P) sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)) measureReal_nonneg
  exact (Finset.sum_le_sum (fun i _ => measureReal_iUnion_fintype_le (B i))).trans_eq (by simp [each])

private theorem physicalDistinct (p : Parameters k d) (l : Fin m → Fin k) (g : Fin m → Point d)
    (inject : Function.Injective g) {h : ℕ} (hh : 2≤h) (hc : ∀ i,h≤(labels l i).card)
    (i : Fin k) : ∃ a∈labels l i,∃ b∈labels l i,0<dist (physical p l g a) (physical p l g b) := by
  obtain ⟨a,ha,b,hb,hn⟩ := Finset.one_lt_card.mp (hh.trans (hc i))
  refine ⟨a,ha,b,hb,dist_pos.mpr (fun eq => hn (inject ?_))⟩
  change vec (p.center (l a)+(p.scale (l a):ℝ) • g a) = vec (p.center (l b)+(p.scale (l b):ℝ) • g b) at eq
  rw [(memLabels _ _ _).mp ha,(memLabels _ _ _).mp hb] at eq
  have v := add_left_cancel (congrArg WithLp.ofLp eq)
  exact (smul_right_injective (Point d) (show (p.scale i:ℝ) ≠ 0 from (show (0:ℝ)<p.scale i from p.positive i).ne')) v

private theorem radiiFailure (p : Parameters k d) (l : Fin m → Fin k) {K : ℝ} (hK : 0≤K) :
    (Sampling.tape (Screen.gaussianPanel d) m).real {g | ∃ j,
      K*(p.scale (l j):ℝ)<dist (physical p l g j) (vec (p.center (l j)))} ≤
      m*Real.exp ((d:ℝ)/2*Real.log 2-K^2/4) := by
  have est := Adaptive.adaptiveUnion (Sampling.tape (Screen.gaussianPanel d) m) d
    (fun (j : Fin m) (g : Fin m → Point d) => g j) (fun j => measurePreserving_eval (fun _=> Screen.gaussianPanel d) j) (K^2)
  apply (measureReal_mono (s₂:= {g : Fin m → Point d | ∃ j,K^2≤Screen.sqDistance 0 (g j)}) ?_).trans
    (by simpa using est)
  rintro g ⟨j,hj⟩
  have eq : dist (physical p l g j) (vec (p.center (l j))) = (p.scale (l j):ℝ)*‖vec (g j)‖ := by
    change dist (vec (p.center (l j))+(p.scale (l j):ℝ) • vec (g j)) _ = _
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (p.scale _).coe_nonneg]
  rw [eq,mul_comm K] at hj
  have h := (mul_lt_mul_iff_right₀ (show (0:ℝ)<p.scale (l j) from p.positive _)).mp hj
  refine ⟨j,(pow_le_pow_left₀ hK h.le 2).trans_eq ?_⟩
  simp [EuclideanSpace.norm_sq_eq,vec,Screen.sqDistance,Real.norm_eq_abs]

private theorem meanFailure (p : Parameters k d) (l : Fin m → Fin k) {h : ℕ}
    (hh : 0<h) (many : ∀ i,h≤(labels l i).card) {a : ℝ} (ha : 0<a) :
    (Sampling.tape (Screen.gaussianPanel d) m).real {g | ∃ i,
      a*(p.scale i:ℝ)<dist (PhaseRecovery.groupMean (physical p l g) (labels l i)) (vec (p.center i))} ≤
      k*d/(h*a^2) := by
  let P := Sampling.tape (Screen.gaussianPanel d) m
  let A (i : Fin k) := {g : Fin m → Point d | a*(p.scale i:ℝ)<dist
    (PhaseRecovery.groupMean (physical p l g) (labels l i)) (vec (p.center i))}
  have per (i : Fin k) : P.real (A i) ≤ d/(h*a^2) := by
    let U := labels l i
    have up := hh.trans_le (many i)
    obtain ⟨mv,μ,V⟩ := vecMoments d
    have rad := groupTail U up vec (mvec d) mv V.le ha
    rw [μ] at rad
    simp only [sub_zero] at rad
    have sub : A i ⊆ {g | a≤‖group U vec g‖} := by
      intro g hg
      change _ < dist (vec (center l (obs l p.center p.scale g) i)) _ at hg
      rw [centerObs _ _ _ _ i up,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (p.scale _).coe_nonneg,mul_comm a] at hg
      exact ((mul_lt_mul_iff_right₀ (show (0:ℝ)<p.scale i from p.positive _)).mp hg).le
    refine (measureReal_mono (μ:=P) sub).trans (rad.trans (div_le_div_of_nonneg_left
      (Nat.cast_nonneg d) (by positivity) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg a))))
    exact_mod_cast many i
  rw [show {g : Fin m → Point d | ∃ i, a*(p.scale i:ℝ)<dist (PhaseRecovery.groupMean (physical p l g)
    (labels l i)) (vec (p.center i))} = ⋃ i,A i by ext; simp [A]]
  exact (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _=>per i).trans_eq (by simp; ring))

/-- An observable output condition on a fixed-length panel. -/
def Success (p : Parameters k d) (s : ℕ) (a : ℝ) (X : Fin m → Vec d) : Prop :=
  ∃ f : Fin k → Finset (Fin m), Function.Injective f ∧ selected X s=Finset.univ.image f ∧
    ∀ i, dist (PhaseRecovery.groupMean X (f i)) (vec (p.center i)) ≤ a*(p.scale i:ℝ)

theorem successMatching (p : Parameters k d) (s : ℕ) (a : ℝ) (X : Fin m → Vec d) (h : Success p s a X) :
    ∃ e : Fin k ≃ selected X s, ∀ i, dist (estimate X s (e i)) (vec (p.center i)) ≤ a*(p.scale i:ℝ) := by
  classical
  obtain ⟨f,inj,sur,close⟩ := h
  let g (i : Fin k) : selected X s := ⟨f i,by rw [sur]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have gi : Function.Injective g := fun _ _ eq => inj (congrArg Subtype.val eq)
  have gs : Function.Surjective g := by
    rintro ⟨U,hU⟩
    rw [sur] at hU
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hU
    exact ⟨i,rfl⟩
  exact ⟨Equiv.ofBijective g ⟨gi,gs⟩,close⟩

theorem successMeasurable (p : Parameters k d) (s : ℕ) (a : ℝ) :
    MeasurableSet {X : Fin m → Vec d | Success p s a X} := by
  classical
  unfold Success
  rw [setOf_exists]
  apply MeasurableSet.iUnion; intro f
  have disc := ofSignature (fun X : Fin m → Vec d => Function.Injective f ∧ selected X s=Finset.univ.image f)
    (fun X Y he h => ⟨h.1,(selectedCongr s X Y he).symm.trans h.2⟩)
  have qm (i : Fin k) : Measurable (fun X : Fin m → Vec d => PhaseRecovery.groupMean X (f i)) := by
    unfold PhaseRecovery.groupMean; fun_prop
  have qm' : MeasurableSet {X : Fin m → Vec d | ∀ i,
      dist (PhaseRecovery.groupMean X (f i)) (vec (p.center i)) ≤ a*(p.scale i:ℝ)} := by
    rw [setOf_forall]; exact MeasurableSet.iInter fun i => measurableSet_le ((qm i).dist measurable_const) measurable_const
  convert disc.inter qm' using 1; ext X; exact and_assoc.symm

private theorem conditionalRisk (p : Parameters k d) (l : Fin m → Fin k) (s : ℕ) {h : ℕ} (hh : 2≤h)
    (Ncard : m≤3*s*h) (many : ∀ i,h≤(labels l i).card) (hd : 0<d) {K a η : ℝ}
    (hK : 0≤K) (ha : 0<a)
    (sep : ∀ i j,i≠j → 6*max (K*(p.scale i:ℝ)) (K*(p.scale j:ℝ)) < dist (vec (p.center i)) (vec (p.center j)))
    (emp : ∀ i, (Sampling.tape (euclideanLaw p i) (Fintype.card (labels l i))).real
      {X | ¬passes X s Finset.univ} ≤ η) :
    (Sampling.tape (Screen.gaussianPanel d) m).real {g | ¬Success p s a (physical p l g)} ≤
      (k:ℝ)*η + m*Real.exp ((d:ℝ)/2*Real.log 2-K^2/4) + k*d/(h*a^2) := by
  classical
  let ν := Sampling.tape (Screen.gaussianPanel d) m
  let A := {g | ∃ i, ¬passes (physical p l g) s (labels l i)}
  let B := {g | ∃ j,K*(p.scale (l j):ℝ)<dist (physical p l g j) (vec (p.center (l j)))}
  let C := {g | ∃ i,a*(p.scale i:ℝ)<dist (PhaseRecovery.groupMean (physical p l g) (labels l i)) (vec (p.center i))}
  let D := {g : Fin m → Point d | ¬Function.Injective g}
  have sub : {g | ¬Success p s a (physical p l g)} ⊆ ((A ∪ B) ∪ C) ∪ D := by
    intro g fail
    by_contra none
    have ok : ∀ i, passes (physical p l g) s (labels l i) := fun i => by
      by_contra no; exact none (Or.inl (Or.inl (Or.inl ⟨i,no⟩)))
    have radii (j) : dist (physical p l g j) (vec (p.center (l j))) ≤ K*(p.scale (l j):ℝ) :=
      le_of_not_gt fun no => none (Or.inl (Or.inl (Or.inr ⟨j,no⟩)))
    have means (i) : dist (PhaseRecovery.groupMean (physical p l g) (labels l i)) (vec (p.center i)) ≤ a*(p.scale i:ℝ) :=
      le_of_not_gt fun no => none (Or.inl (Or.inr ⟨i,no⟩))
    have inject : Function.Injective g := by by_contra no; exact none (Or.inr no)
    have nod := selected_iff (physical p l g) s l (gapOfRadii _ _ _ _ radii sep)
      (fun i => Ncard.trans (Nat.mul_le_mul_left _ (many i))) (physicalDistinct p l g inject hh many) ok
    refine fail ⟨labels l,?_,?_,means⟩
    · intro i j eq
      obtain ⟨x,hx,_,_,_⟩ := physicalDistinct p l g inject hh many i
      exact ((memLabels _ _ _).mp hx).symm.trans ((memLabels _ _ _).mp (eq ▸ hx))
    · ext U; simp only [nod,Finset.mem_image,Finset.mem_univ,true_and]; exact exists_congr fun _ => eq_comm
  have pa : ν.real A ≤ k*η := by
    dsimp [A]; rw [setOf_exists]
    exact (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      fun i _ => (rejectProbability p l s i).trans_le (emp i)).trans_eq (by simp))
  have bd := noiseInjective (m:=m) hd
  have b1 := measureReal_union_le (μ:=ν) A B
  have b2 := measureReal_union_le (μ:=ν) (A∪B) C
  have b3 := measureReal_union_le (μ:=ν) ((A∪B)∪C) D
  have pb : ν.real B ≤ _ := radiiFailure p l hK
  have pc : ν.real C ≤ _ := meanFailure p l (by omega) many ha
  have pd : ν.real D = 0 := bd
  exact (measureReal_mono (μ:=ν) sub).trans (by linarith only [pa,pb,pc,pd,b1,b2,b3])

/-- Risk of the implementable distance scan under the raw unlabeled iid law.
Its only single-component term is the iid two-anchor empirical test. -/
theorem rawFailure (p : Parameters k d) (s : ℕ) {h : ℕ} (hh : 2≤h) (Ncard : m≤3*s*h)
    (hd : 0<d) {w K a η : ℝ} (hw : ∀ i,w≤p.weight i) (hK : 0≤K) (ha : 0<a)
    (sep : ∀ i j,i≠j → 6*max (K*(p.scale i:ℝ)) (K*(p.scale j:ℝ)) < dist (vec (p.center i)) (vec (p.center j)))
    (emp : ∀ (i : Fin k) (u : ℕ), h≤u → (Sampling.tape (euclideanLaw p i) u).real {X | ¬passes X s Finset.univ} ≤ η) :
    (Sampling.tape p.law m).real {x | ¬Success p s a (fun j => vec (x j))} ≤
      (k:ℝ)*Real.exp ((h:ℝ)-(m:ℝ)*w/2) + ((k:ℝ)*η + m*Real.exp ((d:ℝ)/2*Real.log 2-K^2/4) + k*d/(h*a^2)) := by
  classical
  let π := Sampling.tape (PhaseRecovery.labelLaw p) m
  let γ := Sampling.tape (Screen.gaussianPanel d) m
  let gen := fun t : (Fin m → Fin k) × (Fin m → Point d) => obs t.1 p.center p.scale t.2
  have genLaw : MeasurePreserving gen (π.prod γ) (Sampling.tape p.law m) :=
    (measurePreserving_pi (fun _ : Fin m => Latent.oneDraw p) (fun _ => p.law) (fun _ => Latent.forgetOne p)).comp
      (PhaseRecovery.coupledPanelLaw p m)
  let Bad := {x : Fin m → Point d | ¬Success p s a (fun j=>vec (x j))}
  have mb : MeasurableSet Bad := (measurable_pi_lambda _ (fun j => (mvec d).comp (measurable_pi_apply j)))
    (successMeasurable (m:=m) p s a).compl
  let count := {l : Fin m → Fin k | ∃ i,(labels l i).card<h}
  let F (l : Fin m → Fin k) := if ∀ i,h≤(labels l i).card then {g | ¬Success p s a (physical p l g)} else ∅
  let err := (k:ℝ)*η + m*Real.exp ((d:ℝ)/2*Real.log 2-K^2/4) + k*d/(h*a^2)
  have per (l) : γ.real (F l) ≤ err := by
    by_cases ok : ∀ i,h≤(labels l i).card
    · simp only [F,if_pos ok]; apply conditionalRisk p l s hh Ncard ok hd hK ha sep
      exact fun i => emp i _ (by rw [Fintype.card_coe]; exact ok i)
    · simp only [F,if_neg ok,measureReal_empty]
      by_cases hk : 0<k
      · have ni : 0≤η := measureReal_nonneg.trans (emp ⟨0,hk⟩ h le_rfl)
        dsimp [err]; positivity
      · have : k=0 := by omega
        simp [err,this]; positivity
  have sub : gen ⁻¹' Bad ⊆ (count ×ˢ Set.univ) ∪ ⋃ l,({l} : Set (Fin m → Fin k)) ×ˢ F l := by
    intro v hv; by_cases ok : ∀ i,h≤(labels v.1 i).card
    · right; exact mem_iUnion.mpr ⟨v.1,rfl,by simpa [F,ok] using (show ¬Success p s a (physical p v.1 v.2) from hv)⟩
    · left; exact ⟨by simpa [count] using ok,trivial⟩
  change (Sampling.tape p.law m).real Bad ≤ _
  rw [show (Sampling.tape p.law m).real Bad=(π.prod γ).real (gen ⁻¹' Bad) from
    congrArg ENNReal.toReal (genLaw.measure_preimage mb.nullMeasurableSet).symm]
  refine (measureReal_mono (μ:=π.prod γ) sub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    exact PhaseRecovery.mixtureLabelCountTail p m h w hw
  · refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (g:=fun l=>π.real {l}*err) ?_).trans_eq ?_)
    · intro i _; rw [measureReal_prod_prod]; exact mul_le_mul_of_nonneg_left (per i) measureReal_nonneg
    · rw [←Finset.sum_mul,sum_measureReal_singleton]; simp [err]

end SeparatedGMM.LowInitializer
