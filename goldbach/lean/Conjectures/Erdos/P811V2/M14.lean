import Conjectures.Erdos.P811V2.DeltaChecks
import Conjectures.Erdos.P811V2.Digits01
import Conjectures.Erdos.P811V2.M12
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open MeasureTheory Finset Filter eD bY
namespace Me
abbrev C:= Fin 6
private def append (q: Words 2): C ↪ Words 3 where
  toFun i:= Fin.snoc q i
  inj' := by
    intro i j hij
    simpa only [Fin.snoc_last] using congrFun hij (Fin.last 2)
lemma cQy (z: Profile 3) (q: Words 2)
    (ht : ∑ w,(z w: ℝ)= 1) :
    (project 2 z q: ℝ) = ∑ i,(z (Fin.snoc q i): ℝ):= by
  change min 1 (∑ i,(z (Fin.snoc q i): ℝ))= _
  apply min_eq_right
  refine (show (∑ i,(z (Fin.snoc q i): ℝ)) ≤ ∑ w,(z w: ℝ) from ?_).trans_eq ht
  calc
    _ = ∑ w ∈ Finset.univ.map (append q),(z w: ℝ):= by rw [Finset.sum_map]; rfl
    _≤ _:= Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun w _ _=> (z w).2.1)
private lemma cuV {I: Type*} (S: Finset I)
    (f: I→ ℝ) (hf : ∀ i ∈ S,0≤ f i) :
    (∑ i ∈ S,ENNReal.ofReal (f i))= ENNReal.ofReal (∑ i ∈ S,f i):= by
  classical
  induction S using Finset.induction_on with
  | empty=> simp
  | insert a S ha ih =>
    have hs : ∀ i ∈ S,0≤ f i:= fun i hi=> hf i (mem_insert_of_mem hi)
    rw [sum_insert ha,sum_insert ha,ih hs,
      ENNReal.ofReal_add (hf a (mem_insert_self a S)) (Finset.sum_nonneg hs)]
private lemma djb {ε: ℝ} {μ : ∀ k,ProbabilityMeasure (Profile k)}
    (h: Laws ε μ) (q: Words 2) (j: C)
    (A: Set (Profile 2)) (hA: MeasurableSet A)
    (w: Profile 2→ ENNReal) (hw: Measurable w) :
    (∫⁻ z in (project 2) ⁻¹' A,
      ENNReal.ofReal (z (Fin.snoc q j): ℝ)* w (project 2 z) ∂(c7 μ 3)) =
      ∫⁻ p in A,ENNReal.ofReal ((p q: ℝ) / 6)* w p ∂(c7 μ 2):= by
  have hp:= qo 2
  have hf: Measurable (fun z: Profile 3=> ENNReal.ofReal (z (Fin.snoc q j): ℝ)):= by fun_prop
  have hg: Measurable (fun p: Profile 2=> ENNReal.ofReal ((p q: ℝ) / 6)):= by fun_prop
  calc
    _ = ∫⁻ z in (project 2) ⁻¹' A,w (project 2 z)
        ∂((c7 μ 3).withDensity (fun z=> ENNReal.ofReal (z (Fin.snoc q j): ℝ))) :=
      (setLIntegral_withDensity_eq_setLIntegral_mul _ hf (hw.comp hp) (hp hA)).symm
    _ = ∫⁻ p in A,w p
        ∂(((c7 μ 3).withDensity (fun z=> ENNReal.ofReal (z (Fin.snoc q j): ℝ))).map
          (project 2)):= (setLIntegral_map hA hw hp).symm
    _= _:= by
      rw [h.anchor 2 q j]
      exact setLIntegral_withDensity_eq_setLIntegral_mul _ hg hw hA
private noncomputable def normalized (q: Words 2) (j: C) (z: Profile 3): ENNReal :=
  ENNReal.ofReal ((z (Fin.snoc q j): ℝ) / (project 2 z q: ℝ))
private lemma b8f (q: Words 2) (j: C) :
    Measurable (normalized q j):= by
  unfold normalized
  have hproj: Measurable (fun z: Profile 3=> (project 2 z q: ℝ)) :=
    (show Measurable (fun p: Profile 2=> (p q: ℝ)) from measurable_subtype_coe.comp (measurable_pi_apply q)).comp (qo 2)
  have hcoord: Measurable (fun z: Profile 3=> (z (Fin.snoc q j): ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply _)
  exact (hcoord.div hproj).ennreal_ofReal
lemma coL {ε: ℝ} {μ : ∀ k,ProbabilityMeasure (Profile k)}
    (h: Laws ε μ) (q: Words 2) (j: C)
    (A: Set (Profile 2)) (hA: MeasurableSet A)
    (hpos : ∀ p ∈ A,0< (p q: ℝ)) :
    (∫⁻ z in (project 2) ⁻¹' A,normalized q j z ∂(c7 μ 3)) =
      ENNReal.ofReal (1/6)* c7 μ 2 A:= by
  let w: Profile 2→ ENNReal:= fun p=> ENNReal.ofReal (p q: ℝ)⁻¹
  have hw: Measurable w:= by
    exact ((measurable_subtype_coe.comp (measurable_pi_apply q)).inv).ennreal_ofReal
  calc
    _ = ∫⁻ z in (project 2) ⁻¹' A,
          ENNReal.ofReal (z (Fin.snoc q j): ℝ)* w (project 2 z) ∂(c7 μ 3):= by
      congr 1
      funext z
      rw [normalized,div_eq_mul_inv,ENNReal.ofReal_mul (z _).2.1]
    _ = ∫⁻ p in A,ENNReal.ofReal ((p q: ℝ) / 6)* w p ∂(c7 μ 2) :=
      djb h q j A hA w hw
    _ = ∫⁻ _ in A,ENNReal.ofReal (1/6) ∂(c7 μ 2):= by
      apply setLIntegral_congr_fun hA
      intro p hp
      have hq:= hpos p hp
      change ENNReal.ofReal ((p q: ℝ) / 6)* ENNReal.ofReal ((p q: ℝ)⁻¹)= _
      rw [← ENNReal.ofReal_mul (div_nonneg (p q).2.1 (by norm_num))]
      congr 1
      field_simp
    _= _:= by simp
lemma dVF {ε: ℝ} {μ : ∀ k,ProbabilityMeasure (Profile k)}
    (h: Laws ε μ) (q: Words 2) (L: Finset C)
    (A: Set (Profile 2)) (hA: MeasurableSet A) (hpos : ∀ p ∈ A,0< (p q: ℝ))
    (B: Set (Profile 3)) (hB: MeasurableSet B)
    (hcover : ∀ᵐ z ∂(c7 μ 3),project 2 z ∈ A →
      (∃ j ∈ L,0< (z (Fin.snoc q j): ℝ))→ z ∈ B) :
    (L.card: ENNReal)* (ENNReal.ofReal (1/6)* c7 μ 2 A) ≤
      c7 μ 3 ((project 2) ⁻¹' A ∩ B):= by
  classical
  let E:= (project 2) ⁻¹' A
  have hE: MeasurableSet E:= (qo 2) hA
  calc
    _ = ∫⁻ z in E, ∑ j ∈ L,normalized q j z ∂(c7 μ 3):= by
      rw [lintegral_finsetSum L (fun j _=> b8f q j)]
      simp only [E,coL h q _ A hA hpos,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∫⁻ z in E,B.indicator (fun _=> (1: ENNReal)) z ∂(c7 μ 3):= by
      apply setLIntegral_mono_ae' hE
      filter_upwards [hcover,h.total 3] with z hz htot hzE
      have hp: 0< (project 2 z q: ℝ):= hpos _ hzE
      by_cases hb: z ∈ B
      · rw [Set.indicator_of_mem hb]
        unfold normalized
        rw [cuV L _ (fun j _=> div_nonneg (z _).2.1 hp.le),
          ← Finset.sum_div]
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        simp only [div_le_iff₀ hp,one_mul]
        rw [cQy z q htot]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _=> (z _).2.1)
      · rw [Set.indicator_of_notMem hb]
        refine le_of_eq (Finset.sum_eq_zero fun j hj => ?_)
        have hz0: (z (Fin.snoc q j): ℝ)= 0 :=
          le_antisymm (le_of_not_gt fun hposj=> hb (hz hzE ⟨j,hj,hposj⟩)) (z _).2.1
        simp [normalized,hz0]
    _= _:= by rw [lintegral_indicator hB]; simp [Measure.restrict_apply hB,E,Set.inter_comm]
end Me
namespace Me
def Dw
    (Q: Finset (Words 2)) (L: Finset C) (z: Profile 3): Prop :=
  ∃ q ∈ Q, ∃ j ∈ L,0< (z (Fin.snoc q j): ℝ)
lemma QH (Q: Finset (Words 2)) (L: Finset C) :
    MeasurableSet {z | Dw Q L z}:= by
  have h: {z | Dw Q L z} =
      ⋃ q: Q, ⋃ j: L, {z: Profile 3 | 0< (z (Fin.snoc q.val j.val): ℝ)}:= by
    ext z
    simp [Dw]
  rw [h]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro j
  have hf: Measurable (fun z: Profile 3=> (z (Fin.snoc q.val j.val): ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply (Fin.snoc q.val j.val: Words 3))
  exact measurableSet_lt measurable_const hf
lemma d6A {ε: ℝ} {μ : ∀ k,ProbabilityMeasure (Profile k)}
    (h: Laws ε μ) (S Q: Finset (Words 2)) (L: Finset C)
    (hSQ : ∃ q ∈ S,q ∈ Q) :
    (L.card: ℝ) / 6* (c7 μ 2 {p | support p= S}).toReal ≤
      (c7 μ 3 ((project 2) ⁻¹' {p | support p= S} ∩
        {z | Dw Q L z})).toReal:= by
  obtain ⟨q,hs,hq⟩ := hSQ
  let A: Set (Profile 2):= {p | support p= S}
  let B: Set (Profile 3):= {z | Dw Q L z}
  have ha: MeasurableSet A:= vN S
  have hpos : ∀ p ∈ A,0< (p q: ℝ):= by
    intro p hp
    apply mem_support.mp
    exact (show support p= S from hp).symm ▸ hs
  have hcover : ∀ᵐ z ∂(c7 μ 3),project 2 z ∈ A →
      (∃ j ∈ L,0< (z (Fin.snoc q j): ℝ))→ z ∈ B:= by
    filter_upwards [] with z _ hz
    exact ⟨q,hq,hz⟩
  have hl:= dVF h q L A ha hpos B (QH Q L) hcover
  have hh:= ENNReal.toReal_mono (measure_ne_top (c7 μ 3) _) hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by norm_num: 0≤ (1 / 6: ℝ))] at hh
  simpa only [A,B, ← mul_assoc,mul_one_div] using hh
noncomputable def Ew (Q: Finset (Words 2)) (L: Finset C) (p: Profile 3): ℝ :=
  {z | Dw Q L z}.indicator (fun _=> (1: ℝ)) p
lemma c2V {μ : ∀ k,ProbabilityMeasure (Profile k)}
    (A: Set (Profile 2)) (Q: Finset (Words 2)) (L: Finset C) :
    (∫ p in (project 2) ⁻¹' A,Ew Q L p ∂(c7 μ 3)) =
      (c7 μ 3 ((project 2) ⁻¹' A ∩ {z | Dw Q L z})).toReal:= by
  unfold Ew
  rw [integral_indicator (QH Q L),setIntegral_const]
  simp [measureReal_def,Measure.restrict_apply (QH Q L),Set.inter_comm]
lemma ale (Q: Finset (Words 2)) (L: Finset C)
    (ν: Measure (Profile 3)) [IsFiniteMeasure ν] :
    Integrable (Ew Q L) ν :=
  (integrable_const (1: ℝ)).indicator (QH Q L)
lemma Ec (c: Words 3→ ℝ) (p: Profile 3)
    (hm : ∀ a i,mass p (fun q=> decide (q a= i))= 1/6)
    (g: Fin 3→ C→ ℝ) (hc : ∀ q ∈ support p,c q ≤ ∑ a,g a (q a)) :
    k3.score c p≤ (∑ a, ∑ i,g a i) / 6:= by
  classical
  have step (q: Words 3) :
      (p q: ℝ)* c q≤ (p q: ℝ) * ∑ a,g a (q a):= by
    by_cases hs: q ∈ support p
    · exact mul_le_mul_of_nonneg_left (hc q hs) (p q).2.1
    · have hz: (p q: ℝ)= 0 :=
        le_antisymm (le_of_not_gt fun hp=> hs (mem_support.mpr hp)) (p q).2.1
      simp [hz]
  calc
    _ ≤ ∑ q: Words 3,(p q: ℝ) * ∑ a,g a (q a) :=
      sum_le_sum (fun q _=> step q)
    _ = ∑ a: Fin 3,(∑ i,g a i) / 6:= by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun a _=> k3.axis p a (g a) (hm a))
    _= _:= by rw [← sum_div]
lemma cSF (c: Words 3→ ℝ) (ν: Measure (Profile 3)) [IsFiniteMeasure ν] :
    Integrable (k3.score c) ν:= by
  apply integrable_finsetSum
  intro q _
  have hn: Integrable (fun _: Profile 3=> (1: ℝ)) ν:= integrable_const _
  have he: Measurable fun p: Profile 3=> (p q: ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply q)
  have hi:= hn.bdd_mul he.aestronglyMeasurable (Filter.Eventually.of_forall fun p=> by
    rw [Real.norm_of_nonneg (p q).2.1]
    exact (p q).2.2)
  simpa only [mul_one] using hi.mul_const (c q)
lemma QC {ι: Type*} [Fintype ι]
    {ε: ℝ} {μ : ∀ k,ProbabilityMeasure (Profile k)} (h: Laws ε μ)
    (S: Finset (Words 2)) (g: Words 3→ ℝ) (D: ℝ)
    (Q: ι→ Finset (Words 2)) (L: ι→ Finset C) (w: ι→ ℝ)
    (hw : ∀ t,0≤ w t) (hQS : ∀ t, ∃ q ∈ S,q ∈ Q t)
    (hn : ∀ q ∈ S,0≤ k3.projected g q)
    (hp : ∃ q ∈ S,0< k3.projected g q)
    (hD: D ≤ ∑ t,w t* ((L t).card: ℝ) / 6)
    (hu : ∀ᵐ z ∂(c7 μ 3),support (project 2 z)= S →
      k3.score g z≤ (D - ∑ t,w t* Ew (Q t) (L t) z) / 6) :
    c7 μ 2 {p | support p= S}= 0:= by
  classical
  by_contra hnon
  let A: Set (Profile 2):= {p | support p= S}
  let B: Set (Profile 3):= (project 2) ⁻¹' A
  let ν:= (c7 μ 3).restrict B
  let R:= (c7 μ 2 A).toReal
  let H: Profile 3→ ℝ:= fun z => ∑ t,w t* Ew (Q t) (L t) z
  have hA: MeasurableSet A:= vN S
  have hB: MeasurableSet B:= (qo 2) hA
  have hMass: ν.real Set.univ= R:= by
    change (((c7 μ 3).restrict B) Set.univ).toReal= R
    rw [Measure.restrict_apply_univ]
    have hproj:= congrArg (fun M: Measure (Profile 2)=> M A) (h.marginal 2)
    rw [Measure.map_apply (qo 2) hA] at hproj
    change (c7 μ 3 B).toReal= R
    rw [hproj]
  have hI: Integrable H ν :=
    integrable_finsetSum _ (fun t _=> (ale (Q t) (L t) ν).const_mul (w t))
  have hHall: R* D ≤ ∫ z,H z ∂ν:= by
    unfold H
    rw [integral_finsetSum _ (fun t _=> (ale (Q t) (L t) ν).const_mul (w t))]
    calc
      _≤ R * ∑ t,w t* ((L t).card: ℝ) / 6 :=
        mul_le_mul_of_nonneg_left hD ENNReal.toReal_nonneg
      _ = ∑ t,w t* (((L t).card: ℝ) / 6* R):= by
        rw [mul_sum]
        exact sum_congr rfl (fun t _=> by ring)
      _≤ _:= by
        apply sum_le_sum
        intro t _
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (hw t)
        have he:= d6A h S (Q t) (L t) (hQS t)
        simpa only [A,B,ν,R,c2V] using he
  have hupper : ∫ z,k3.score g z ∂ν≤ 0:= by
    calc
      _ ≤ ∫ z,(D - H z) / 6 ∂ν:= by
        apply integral_mono_ae (cSF g ν) (((integrable_const D).sub hI).div_const 6)
        filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem hB] with z hz hzb
        exact hz hzb
      _= (R* D - ∫ z,H z ∂ν) / 6:= by
        rw [integral_div,integral_sub (integrable_const D) hI,integral_const,smul_eq_mul,hMass]
      _≤ _:= div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hHall) (by norm_num)
  have hPos: 0 < ∫ p in A,k3.mean g p ∂(c7 μ 2):= by
    let ν₂:= (c7 μ 2).restrict A
    have hi: Integrable (k3.mean g) ν₂:= by
      refine integrable_finsetSum _ (fun q _ => ?_)
      have he: Measurable fun p: Profile 2=> (p q: ℝ) :=
        measurable_subtype_coe.comp (measurable_pi_apply q)
      have hh: Integrable (fun _: Profile 2=> (1: ℝ)) ν₂:= integrable_const _
      have hi:= hh.bdd_mul he.aestronglyMeasurable (Filter.Eventually.of_forall fun p=> by
        rw [Real.norm_of_nonneg (p q).2.1]
        exact (p q).2.2)
      simpa only [mul_one] using hi.mul_const (k3.projected g q)
    have hpoint {p: Profile 2} (hpa: p ∈ A): 0< k3.mean g p:= by
      obtain ⟨u,hu,hg⟩ := hp
      have hs: support p= S:= hpa
      refine sum_pos' (fun q _ => ?_) ⟨u,mem_univ _,mul_pos (mem_support.mp (hs ▸ hu)) hg⟩
      by_cases hq: q ∈ S
      · exact mul_nonneg (p q).2.1 (hn q hq)
      · have hz: (p q: ℝ)= 0 :=
          le_antisymm (le_of_not_gt fun hh=> hq (hs ▸ mem_support.mpr hh)) (p q).2.1
        simp [hz]
    apply (integral_pos_iff_support_of_nonneg_ae ?_ hi).mpr
    · apply lt_of_lt_of_le _ (measure_mono (show A ⊆ Function.support (k3.mean g) from
          fun _ hh=> (hpoint hh).ne'))
      change 0< ((c7 μ 2).restrict A) A
      rw [Measure.restrict_apply hA,Set.inter_self]
      exact pos_iff_ne_zero.mpr hnon
    · filter_upwards [ae_restrict_mem hA] with p hp
      exact (hpoint hp).le
  exact (not_lt_of_ge hupper) ((k3.ayK g h A hA).symm ▸ hPos)
end Me
namespace Me
open dD
def ac1 (m: Nat) (K: Finset C) (a b: C): Prop :=
  ∀ i j: C,i ∈ K→ j ∉ K→ adjacent m i j= true→ i= a∧ j= b
instance (m: Nat) (K: Finset C) (a b: C): Decidable (ac1 m K a b) :=
  inferInstanceAs (Decidable (∀ i j: C,i ∈ K→ j ∉ K→ adjacent m i j= true→ i= a∧ j= b))
private lemma bLt (p: Profile 2) (i j: C) :
    cgi.occupied (fun q: Words 2=> q 0) (fun q=> q 1)
      (fun q=> (p q: ℝ)) i j↔ 0< (p ![i,j]: ℝ):= by
  constructor
  · rintro ⟨q,hi,hj,hq⟩
    have hh: q = ![i,j]:= (finTwoArrowEquiv C).injective (Prod.ext hi hj)
    rwa [hh] at hq
  · intro hq
    exact ⟨![i,j],rfl,rfl,hq⟩
lemma NG (p: Profile 2) (m: Nat) (hm: e4 p= m)
    (hu : ∀ a i,mass p (fun q=> decide (q a= i))= 1/6)
    (K: Finset C) {a b: C} (ha: a ∈ K) (hb: b ∉ K)
    (hU: ac1 m K a b) (hEdge: adjacent m a b= true) :
    0< (p ![a,b]: ℝ)∧ 0< (p ![b,a]: ℝ):= by
  classical
  let f: Words 2→ C:= fun q=> q 0
  let g: Words 2→ C:= fun q=> q 1
  have hf i : ∑ q ∈ univ.filter (fun q=> f q= i),(p q: ℝ)= 1/6:= by
    simpa [mass,f] using hu 0 i
  have hg i : ∑ q ∈ univ.filter (fun q=> g q= i),(p q: ℝ)= 1/6:= by
    simpa [mass,g] using hu 1 i
  have hUnique₁ (q: Words 2) (hq: 0< (p q: ℝ)) (hi: f q ∈ K) (hj: g q ∉ K) :
       f q= a∧ g q= b:= by
    have hne: f q ≠ g q:= fun hh=> hj (hh ▸ hi)
    have hw: q = ![f q,g q] :=
      (finTwoArrowEquiv C).injective (Prod.ext rfl rfl)
    have he: adjacent (e4 p) (f q) (g q)= true :=
      (Bk p (f q) (g q)).mpr ⟨hne,Or.inl (show 0< (p ![f q,g q]: ℝ) by rwa [← hw])⟩
    exact hU _ _ hi hj (hm ▸ he)
  have hUnique₂ (q: Words 2) (hq: 0< (p q: ℝ)) (hi: g q ∈ K) (hj: f q ∉ K) :
       g q= a∧ f q= b:= by
    have hne: g q ≠ f q:= fun hh=> hj (hh ▸ hi)
    have hw: q = ![f q,g q] :=
      (finTwoArrowEquiv C).injective (Prod.ext rfl rfl)
    have he: adjacent (e4 p) (g q) (f q)= true :=
      (Bk p (g q) (f q)).mpr ⟨hne,Or.inr (show 0< (p ![f q,g q]: ℝ) by rwa [← hw])⟩
    exact hU _ _ hi hj (hm ▸ he)
  have hbf:= cgi.aP3 f g (fun q=> (p q: ℝ)) (1/6) K
      (fun q=> (p q).2.1) hf hg ha hb hUnique₁ hUnique₂
  have hab: (0< (p ![a,b]: ℝ))↔ 0< (p ![b,a]: ℝ):= by
    exact (bLt p a b).symm.trans (hbf.trans (bLt p b a))
  rcases ((Bk p a b).mp (hm.symm ▸ hEdge)).2 with h1 | h2
  · exact ⟨h1,hab.mp h1⟩
  · exact ⟨hab.mpr h2,h2⟩
end Me
open jf (qG rD uY vZ qz)
open dD eW dM.Num
namespace dM
open eW bY
open dM.Num
private lemma bmN : ∀ a b: C,(1 <<< a.val).testBit b.val= decide (a= b):= p8ok
lemma d6F (m: Nat) (i j: C) (ls: List C) :
    (Cm m i ls).testBit j.val= true↔ j ∈ ls∧ permits m i j= true:= by
  induction ls with
  | nil=> simp [Cm]
  | cons a ls ih =>
    by_cases h₁: permits m i a= true
    · by_cases h₂: a= j
      · subst j
        simp only [Cm,h₁,if_pos,Nat.testBit_or,bmN,decide_true,Bool.true_or,List.mem_cons,true_or,true_and]
      · rw [Cm,if_pos h₁,Nat.testBit_or,bmN]
        simp [h₂,Ne.symm h₂,ih]
    · by_cases h₂: a= j
      · subst j
        simp [Cm,h₁,ih]
      · simp [Cm,h₁,h₂,ih,Ne.symm h₂]
lemma ciQ (m: Nat) (i j: C) :
    (DZ (neighbors m) i).testBit j.val= permits m i j:= by
  apply Bool.eq_iff_iff.mpr
  have hi: ((List.finRange 6).map (fun i=> Cm m i (List.finRange 6)))[i.val]? =
      some (Cm m i (List.finRange 6)):= by
    rw [List.getElem?_map]
    have he: (List.finRange 6)[i.val]? = some i:= by
      rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
      simp
    simp [he]
  simp only [DZ,neighbors,List.getElem?_toArray,hi,Option.getD_some]
  rw [d6F]
  simp
private lemma dX6 : ∀ x: Fin 64,
    (x.val != 0)= (List.finRange 6).any (fun i=> x.val.testBit i.val):= by
  decide +kernel
lemma ayw (u v t: Nat) :
    Nj (neighbors u) (neighbors v) t= a8i u v t:= by
  let z:= if qw t then DZ (neighbors u) (qg t) &&& DZ (neighbors v) (oM t)
    else (DZ (neighbors u) (qg t) &&& DZ (neighbors v) (oM t)) |||
      (DZ (neighbors u) (oM t) &&& DZ (neighbors v) (qg t))
  have hle: z &&& DA t≤ DA t:= Nat.and_le_right
  have hlt: z &&& DA t< 64:= hle.trans_lt (Nat.mod_lt t (by decide))
  have hz:= dX6 (⟨z &&& DA t,hlt⟩ : Fin 64)
  change ((z &&& DA t) != 0)= a8i u v t
  change ((z &&& DA t) != 0) =
    (List.finRange 6).any (fun k=> (z &&& DA t).testBit k.val) at hz
  rw [hz]
  unfold z a8i fits aar
  cases h: qw t <;> simp [h,Nat.testBit_and,Nat.testBit_or,ciQ,Bool.and_comm]
lemma bLx (m z: Nat): kH m z< 2^15:= by
  have aux (xs: List (Fin 15)): zH m z xs< 2^15:= by
    induction xs with
    | nil=> change 32767< (2^15: Nat); decide
    | cons i is ih =>
      unfold zH
      split
      · exact lt_of_le_of_lt Nat.and_le_right ih
      · exact ih
  exact aux (List.finRange 15)
lemma Ka (m z: Nat) :
    kH m (kH m (kH m z))= kH m z:= by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk: k< 15
  · let i: Fin 15:= ⟨k,hk⟩
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hi
      apply (qG _ _ i).mpr
      intro j hj
      have H: (kH m (kH m z)).testBit j.val= true:= by
        apply (qG _ _ j).mpr
        intro b hb
        rw [rD]
        exact (qG _ _ b).mp hb j hj
      exact (qG _ _ i).mp hi j H
    · intro hi
      apply (qG _ _ i).mpr
      intro j hj
      rw [rD]
      exact (qG _ _ j).mp hj i hi
  · rw [Nat.testBit_lt_two_pow ((bLx _ _).trans_le
        (Nat.pow_le_pow_right (by decide: 0< (2: Nat)) (Nat.le_of_not_gt hk))),
        Nat.testBit_lt_two_pow ((bLx _ _).trans_le
        (Nat.pow_le_pow_right (by decide: 0< (2: Nat)) (Nat.le_of_not_gt hk)))]
lemma ajf (d: kD) (hd: complete d= true)
    {S: Finset (Words 3)} (hs: sI S) (hm: b9 S 0 1= d.root) :
    ∃ l,Good d l ∧ ∀ q ∈ S,
      permits d.root (q 0) (q 1)= true∧ fits l.u l.v (q 0) (q 1) (q 2)= true:= by
  let u₀:= b9 S 0 2
  let v₀:= b9 S 1 2
  let u:= kH d.root v₀
  let v:= kH d.root u
  have hu : ∀ i: Fin 15,u₀.testBit i.val= true→ u.testBit i.val= true:= by
    intro i hi
    apply (qG d.root v₀ i).mpr
    intro j hj
    rw [rD]
    exact uY hs hm hi hj
  have hv : ∀ j: Fin 15,v₀.testBit j.val= true→ v.testBit j.val= true:= by
    intro j hj
    apply (qG d.root u j).mpr
    intro i hi
    rw [rD]
    exact (qG d.root v₀ i).mp hi j hj
  have hw (q: Words 3) (hq: q ∈ S) :
      permits d.root (q 0) (q 1)= true ∧
        permits u (q 0) (q 2)= true∧ permits v (q 1) (q 2)= true :=
    ⟨hm ▸ qz hq 0 1,
      vZ hu (qz hq 0 2),vZ hv (qz hq 1 2)⟩
  have hC: lB d.root u v= true:= by
    apply List.all_eq_true.mpr
    intro e _
    let i:= (jf.edge e).1
    let j:= (jf.edge e).2
    change (!adjacent d.root i j ||
      (List.finRange 6).any (fun k=> (permits u i k && permits v j k) ||
        (permits u j k && permits v i k)))= true
    cases hij: adjacent d.root i j
    · simp [hij]
    · simp only [hij,Bool.not_true,Bool.false_or,List.any_eq_true]
      have hh:= (gP S 0 1 i j).mp (hm.symm ▸ hij)
      rcases hh.2 with ⟨q,hq,h₀,h₁⟩ | ⟨q,hq,h₀,h₁⟩
      · obtain ⟨_,ha,hb⟩ := hw q hq
        refine ⟨q 2,List.mem_finRange _, ?_⟩
        simp [← h₀, ← h₁,ha,hb]
      · obtain ⟨_,ha,hb⟩ := hw q hq
        refine ⟨q 2,List.mem_finRange _, ?_⟩
        simp [← h₀, ← h₁,ha,hb]
  obtain ⟨l,hlu,hlv,hgood⟩ := resolve d hd (u:= u)
    (a80 d hd v₀) (Ka d.root v₀) hC
  refine ⟨l,hgood,fun q hq => ?_⟩
  rw [hlu,hlv]
  exact ⟨(hw q hq).1,by simp [fits,u,v,(hw q hq).2.1,(hw q hq).2.2]⟩
end dM
open MeasureTheory Filter Finset eD bY eW dD dM.Num
open Me
namespace dM
def Mt (t: Nat): Finset (Words 2) :=
  if qw t then {![qg t,oM t]}
  else {![qg t,oM t], ![oM t,qg t]}
def agQ (t: Nat): Finset C :=
  univ.filter (fun i=> aar t i= true)
def eGe (m: Nat) (i j: C): Nat :=
  if m == 633 then
    match i.val,j.val with
    | 0,1=> 49
    | 1,0=> 14
    | 0,4=> 47
    | 4,0=> 16
    | 0,5=> 31
    | 5,0=> 32
    | _,_=> 0
  else
    match i.val,j.val with
    | 0,2=> 35
    | 2,0=> 28
    | _,_=> 0
def cut (m: Nat) (i j: C): Finset C :=
  univ.filter (fun k=> (eGe m i j).testBit k.val)
def Ao (m c: Nat): Prop :=
  let i:= qg c
  let j:= oM c
  adjacent m i j= true ∧
    (qw c= true→ i ∈ cut m i j∧ j ∉ cut m i j ∧
      ac1 m (cut m i j) i j)
instance (m c: Nat): Decidable (Ao m c) :=
  inferInstanceAs (Decidable (_∧ _))
def a8s (d: kD): Prop :=
  ∀ t: Fin (tests d).size,Ao d.root (tests d)[t].2
lemma zD (d: kD)
    (h: d.hall.all (fun g=> decide (Ao d.root (64*g.key)))= true) :
    a8s d:= by
  intro t
  have hx:= Array.getElem_mem_toList (xs:= tests d) t.isLt
  change (tests d)[t] ∈ (d.hall.flatMap j5.entries).toArray.toList at hx
  rw [List.toList_toArray] at hx
  obtain ⟨g,hg,hm⟩ := List.mem_flatMap.mp hx
  change (tests d)[t] ∈ g.weights.map (fun w=> (w.1,64*g.key+w.2.val)) at hm
  obtain ⟨p,_,hp⟩ := List.mem_map.mp hm
  have ha: Ao d.root (64*g.key) :=
    of_decide_eq_true (List.all_eq_true.mp h g hg)
  rw [← hp]
  change Ao d.root (64*g.key+p.2.val)
  have hb:= p.2.isLt
  have h0: (64*g.key+p.2.val) / 768= (64*g.key) / 768:= by omega
  have h1: (64*g.key+p.2.val) / 128= (64*g.key) / 128:= by omega
  have h2: (64*g.key+p.2.val) / (2:Nat)^6= (64*g.key) / (2:Nat)^6:= by
    change (64*g.key+p.2.val) / 64= (64*g.key) / 64
    omega
  simpa only [Ao,qg,oM,qw,
    Nat.testBit_eq_decide_div_mod_eq,h0,h1,h2] using ha
lemma r6 (n: Nat) (f: Fin n→ Int): zO n f = ∑ x,f x:= by
  exact List.sum_ofFn
lemma aaP (t: Nat): Cc t= (agQ t).card:= by
  have h : ∀ x: Fin 64,((List.finRange 6).filter (fun i=> x.val.testBit i.val)).length =
      (Finset.univ.filter (fun i: C=> x.val.testBit i.val= true)).card:= p8ok
  exact h ⟨DA t,Nat.mod_lt _ (by decide)⟩
private lemma parentMask (p: Profile 3) :
    b9 (support p) 0 1= b9 (support (project 2 p)) 0 1:= by
  have hx: iW (support p) (support (project 2 p)):= fun q=> r9 p q
  apply yI (gJ _ _ _) (gJ _ _ _)
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [gP,gP,lJ hx,lJ hx]
private lemma Ky {S: Finset (Words 2)} {q: Words 2} (h: q ∈ S) :
    permits (b9 S 0 1) (q 0) (q 1)= true:= by
  by_cases hne: q 0= q 1
  · simp [permits,hne]
  · have hE:= (gP S 0 1 (q 0) (q 1)).mpr
      ⟨hne,Or.inl ⟨q,h,rfl,rfl⟩⟩
    simp [permits,hE]
private lemma alC (p: Profile 2) (i j: C) (h: adjacent (e4 p) i j= true) :
    ![i,j] ∈ support p ∨ ![j,i] ∈ support p:= by
  obtain ⟨_,hp⟩ := (Bk p i j).mp h
  exact hp.imp mem_support.mpr mem_support.mpr
private lemma bw3 (d: kD) (hAnc: a8s d)
    (p: Profile 2) (hm: e4 p= d.root)
    (hu : ∀ a i,mass p (fun q=> decide (q a= i))= 1/6)
    (t: Fin (tests d).size) :
    ∃ q ∈ support p,q ∈ Mt (tests d)[t].2:= by
  let a:= (tests d)[t].2
  let i:= qg a
  let j:= oM a
  have hx:= hAnc t
  by_cases h: qw a= true
  · obtain ⟨hi,hj,hU⟩ := hx.2 h
    have hp:= (NG p d.root hm hu (cut d.root i j) hi hj hU hx.1).1
    exact ⟨![i,j],mem_support.mpr hp,by
      change ![i,j] ∈ Mt a
      simp [Mt,i,j,h]⟩
  · rcases alC p i j (hm.symm ▸ hx.1) with hp | hp
    · exact ⟨![i,j],hp,by
      change ![i,j] ∈ Mt a
      simp [Mt,i,j,h]⟩
    · exact ⟨![j,i],hp,by
      change ![j,i] ∈ Mt a
      simp [Mt,i,j,h]⟩
private lemma aTt (u v t: Nat) {p: Profile 3}
    (hword : ∀ q ∈ support p,fits u v (q 0) (q 1) (q 2)= true)
    (hE: Dw (Mt t) (agQ t) p): a8i u v t= true:= by
  obtain ⟨q,hq,j,hj,hp⟩ := hE
  have ha:= hword (Fin.snoc q j) (mem_support.mpr hp)
  have h0: (Fin.snoc q j: Words 3) 0= q 0:= by
    have he: (Fin.castSucc (0: Fin 2))= (0: Fin 3):= by decide
    have hx: (Fin.snoc q j: Words 3) (Fin.castSucc (0: Fin 2))= q 0 :=
      @Fin.snoc_castSucc 2 (fun _=> Fin 6) j q (0: Fin 2)
    rwa [he] at hx
  have h1: (Fin.snoc q j: Words 3) 1= q 1:= by
    have he: (Fin.castSucc (1: Fin 2))= (1: Fin 3):= by decide
    have hx: (Fin.snoc q j: Words 3) (Fin.castSucc (1: Fin 2))= q 1 :=
      @Fin.snoc_castSucc 2 (fun _=> Fin 6) j q (1: Fin 2)
    rwa [he] at hx
  have h2: (Fin.snoc q j: Words 3) 2= j:= Fin.snoc_last ..
  rw [h0,h1,h2] at ha
  apply List.any_eq_true.mpr
  refine ⟨j,List.mem_finRange _, ?_⟩
  have hJ: aar t j= true:= (Finset.mem_filter.mp hj).2
  by_cases h: qw t= true
  · have hEq: q = ![qg t,oM t]:= by simpa [Mt,h] using hq
    subst q
    simpa [hJ,h] using ha
  · have hEq: q = ![qg t,oM t]∨ q = ![oM t,qg t]:= by
      simpa [Mt,h] using hq
    rcases hEq with rfl | rfl
    · have ha' : fits u v (qg t) (oM t) j= true:= ha
      simp [hJ,ha']
    · have ha' : fits u v (oM t) (qg t) j= true:= ha
      have hF: qw t= false:= Bool.eq_false_of_not_eq_true h
      simp [hJ,hF,ha']
noncomputable def zG (d: kD) (q: Words 3): ℝ :=
  cost d (q 0) (q 1) (q 2)
private lemma CQ (d: kD) (q: Words 2) :
    k3.projected (zG d) q =
      ((∑ k: C,cost d (q 0) (q 1) k: Int): ℝ) / 6:= by
  unfold k3.projected zG
  rw [Int.cast_sum]
  congr 1
private lemma avO (d: kD) (hB: o9 d) (l: Lift)
    (hl: Good d l) (p: Profile 3)
    (hu : ∀ a i,mass p (fun q=> decide (q a= i))= 1/6)
    (hw : ∀ q ∈ support p,permits d.root (q 0) (q 1)= true ∧
      fits l.u l.v (q 0) (q 1) (q 2)= true) :
    k3.score (zG d) p ≤
      ((d.budget: ℝ) - ∑ t: Fin (tests d).size,
        ((tests d)[t].1: ℝ)* Ew (Mt (tests d)[t].2) (agQ (tests d)[t].2) p) / 6:= by
  let g: Fin 3→ C→ ℝ:= fun a i=> gauge d l a i
  have hs:= Ec (zG d) p hu g (by
    intro q hq
    rw [Fin.sum_univ_three]
    dsimp only [zG,g]
    exact_mod_cast (hl.2 (q 0) (q 1) (q 2) (hw _ hq).1 (hw _ hq).2))
  have hG :
      (∑ a: Fin 3, ∑ i: C,g a i)+ (Ez d l.u l.v: ℝ)≤ (d.budget: ℝ):= by
    have he:= hl.1
    simp only [r6] at he
    dsimp only [g]
    exact_mod_cast he
  let n:= (tests d).size
  have hE :
      (∑ t: Fin n,((tests d)[t].1: ℝ) *
        Ew (Mt (tests d)[t].2) (agQ (tests d)[t].2) p) ≤
      (Ez d l.u l.v: ℝ):= by
    rw [Kw,r6,Int.cast_sum]
    apply sum_le_sum
    intro t _
    have ht: 0≤ ((tests d)[t].1: ℝ):= by exact_mod_cast hB.2 t
    by_cases hp: Dw (Mt (tests d)[t].2) (agQ (tests d)[t].2) p
    · have htest:= aTt l.u l.v (tests d)[t].2 (fun q hq=> (hw q hq).2) hp
      have hmem: p ∈ {z | Dw (Mt (tests d)[t].2) (agQ (tests d)[t].2) z}:= hp
      have he: Ew (Mt (tests d)[t].2) (agQ (tests d)[t].2) p= 1 :=
        Set.indicator_of_mem hmem _
      have hfast: Nj (neighbors l.u) (neighbors l.v) (tests d)[t].2= true :=
        (ayw _ _ _).trans htest
      rw [he,if_pos hfast,mul_one]
    · have hmem: p ∉ {z | Dw (Mt (tests d)[t].2) (agQ (tests d)[t].2) z}:= hp
      have he: Ew (Mt (tests d)[t].2) (agQ (tests d)[t].2) p= 0 :=
        Set.indicator_of_notMem hmem _
      rw [he,mul_zero]
      split
      · exact ht
      · simp
  linarith
lemma ba6 (d: kD) (hc: complete d= true)
    (hB: o9 d) (hG: a15 d) (hA: a8s d)
    {ε: ℝ} {μ : ∀ k,ProbabilityMeasure (Profile k)} (h: Laws ε μ) :
    c7 μ 2 {p | e4 p= d.root}= 0:= by
  let A: Set (Profile 2):= {p | e4 p= d.root}
  by_contra hz
  have classes : ∃ S: Finset (Words 2),
      c7 μ 2 (A ∩ {p | support p= S}) ≠ 0:= by
    classical
    by_contra! zero
    apply hz
    refine measure_mono_null (t := ⋃ S: Finset (Words 2),
      A ∩ {p | support p= S}) ?_ (measure_iUnion_null_iff.mpr zero)
    intro p hp
    exact Set.mem_iUnion.mpr ⟨support p,hp,rfl⟩
  obtain ⟨S,hS⟩ := classes
  let B: Set (Profile 2):= {p | support p= S}
  have hBpos: c7 μ 2 B ≠ 0:= by
    exact fun hh=> hS (measure_mono_null Set.inter_subset_right hh)
  obtain ⟨p₁,hpA,hpB⟩ := nonempty_of_measure_ne_zero hS
  have hRoot: b9 S 0 1= d.root:= by
    rw [← (show support p₁= S from hpB),dD.gC]
    exact hpA
  let U: Set (Profile 2):= {p | ∀ a i,mass p (fun q=> decide (q a= i))= 1/6}
  have hUn: c7 μ 2 Uᶜ= 0:= mem_ae_iff.mp (h.uniform 2)
  have hBU: c7 μ 2 (B ∩ U) ≠ 0:= by
    rw [measure_inter_conull hUn]
    exact hBpos
  obtain ⟨p,hpB,hu⟩ := nonempty_of_measure_ne_zero hBU
  have hpS: support p= S:= hpB
  have hpM: e4 p= d.root:= by
    rw [← dD.gC,hpS]
    exact hRoot
  apply hBpos
  refine QC h S (zG d) d.budget
    (fun t: Fin (tests d).size=> Mt (tests d)[t].2)
    (fun t=> agQ (tests d)[t].2) (fun t=> (tests d)[t].1)
    (fun t=> by exact_mod_cast hB.2 t)
    (fun t=> hpS ▸ bw3 d hA p hpM hu t) ?_ ?_ ?_ ?_
  · intro q hq
    rw [CQ]
    apply div_nonneg _ (by norm_num)
    have he:= hG.1 (q 0) (q 1) (hRoot ▸ Ky hq)
    rw [r6] at he
    exact_mod_cast he
  · rcases alC p 0 1 (hpM.symm ▸ hG.2.1) with hs | hs
    · refine ⟨![0,1],hpS ▸ hs, ?_⟩
      rw [CQ]
      apply div_pos _ (by norm_num)
      have he:= hG.2.2.1
      rw [a8v,r6] at he
      exact_mod_cast he
    · refine ⟨![1,0],hpS ▸ hs, ?_⟩
      rw [CQ]
      apply div_pos _ (by norm_num)
      have he:= hG.2.2.2
      rw [a8v,r6] at he
      exact_mod_cast he
  · have hb: 6* (d.budget: ℝ) ≤ ∑ t: Fin (tests d).size,
        ((tests d)[t].1: ℝ)* (Cc (tests d)[t].2: ℝ):= by
      have he:= hB.1
      rw [r6] at he
      exact_mod_cast he
    simp only [aaP] at hb
    rw [← sum_div]
    apply (le_div_iff₀ (by norm_num: (0: ℝ)< 6)).2
    linarith
  · filter_upwards [h.uniform 3,h.triangle] with z hzu hzt hzs
    have h0: b9 (support z) 0 1= d.root:= by rwa [parentMask,hzs]
    obtain ⟨l,hl,hw⟩ := ajf d hc (tq hzt) h0
    exact avO d hB l hl z hzu hw
end dM
open d5
namespace dM
def JX (m n: Nat) (f: C→ C): Prop :=
  Inj f∧ Onto f ∧ ∀ i j,adjacent m i j= true→ adjacent n (f i) (f j)= true
instance (m n: Nat) (f: C→ C): Decidable (JX m n f) :=
  inferInstanceAs (Decidable (_∧ _))
private lemma wX {m n: Nat}
    (h: kT m n) {x y: C} (he: adjacent m x y= true): adjacent n x y= true:= by
  simp only [adjacent,Bool.and_eq_true,bne_iff_ne] at he ⊢
  exact ⟨he.1,(l7 m n).mp h _ he.2⟩
private lemma G7 {m n: Nat} (hm: m< 32768)
    (h : ∀ i j,adjacent m i j= true→ adjacent n i j= true): kT m n:= by
  apply (l7 m n).mpr
  intro k hk
  by_cases hk' : k< 15
  · let a: Fin 15:= ⟨k,hk'⟩
    obtain ⟨hij,hh⟩ := jf.Bn a
    have hbit: adjacent m (jf.edge a).1 (jf.edge a).2= true:= by
      simp [adjacent,hij.ne,hh,show a.val= k from rfl,hk]
    have hnew:= h (jf.edge a).1 (jf.edge a).2 hbit
    simpa [adjacent,hij.ne,hh,show a.val= k from rfl] using hnew
  · have hlt: m< 2^k:= hm.trans_le (Nat.pow_le_pow_right (by decide: 0< (2: Nat)) (Nat.le_of_not_gt hk'))
    simp [Nat.testBit_lt_two_pow hlt] at hk
lemma JX.trans {m n o: Nat} {f g: C→ C}
    (h₁: JX m n f) (h₂: JX n o g): JX m o (g ∘ f):= by
  refine ⟨fun i j h=> h₁.1 i j (h₂.1 _ _ h), ?_, ?_⟩
  · intro j
    obtain ⟨x,hx⟩ := h₂.2.1 j
    obtain ⟨i,hi⟩ := h₁.2.1 x
    exact ⟨i,by simp [hi,hx]⟩
  · intro i j h
    exact h₂.2.2 _ _ (h₁.2.2 _ _ h)
lemma Renames.into {m n: Nat} {f: C→ C} (h: Renames m n f): JX m n f :=
  ⟨h.1,h.2.1,fun i j hh=> h.2.2 i j ▸ hh⟩
private lemma dwh (m: Nat) (i j: C): adjacent m i j= adjacent m j i:= by
  by_cases h: i= j
  · subst j; rfl
  · have h₁: (i != j)= true:= by simp [bne,h]
    have h₂: (j != i)= true:= by simp [bne,Ne.symm h]
    simp only [adjacent,jB,h₁,h₂,Bool.true_and]
    rw [min_comm i.val j.val,max_comm i.val j.val]
private def Kd (n: Nat): Profile 2:= fun q =>
  if adjacent n (q 0) (q 1) then ⟨1,zero_le_one,le_rfl⟩ else ⟨0,le_rfl,zero_le_one⟩
private lemma cSG (n: Nat) (hn: n< 32768): e4 (Kd n)= n:= by
  apply yI (vV _) hn
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [Bk]
  have H (a b: C) :
      (0< (Kd n ![a,b]: ℝ))↔ adjacent n a b= true:= by
    cases h: adjacent n a b <;> simp [Kd,h]
  rw [H,H,dwh n j i,or_self]
  constructor
  · exact And.right
  · intro hh
    have hi:= hh
    simp only [adjacent,Bool.and_eq_true,bne_iff_ne] at hi
    exact ⟨hi.1,hh⟩
lemma aic {m n: Nat} {f: C→ C} {cs: List Nat}
    (hm: m< 32768) (hn: n< 32768) (hc: n ∈ cs)
    (h: JX m n f): m ∈ m8 cs:= by
  let e: Equiv.Perm C:= Equiv.ofBijective f ⟨fun i j hh=> h.1 i j hh,h.2.1⟩
  let g:= e4 (j7 e.symm 2 (Kd n))
  have hG: Renames g n e:= by
    refine ⟨fun i j hh=> e.injective hh,e.surjective,?_⟩
    intro i j
    have hh:= (qA e.symm (Kd n)).2.2 (e i) (e j)
    simpa only [cSG n hn,e.symm_apply_apply] using hh.symm
  refine ⟨⟨g,vV _⟩,G7 hm ?_,n,hc,e,hG⟩
  intro i j hh
  rw [hG.2.2]
  exact h.2.2 i j hh
private lemma Fz {a b: Nat} (h: kT a b) (hne: a ≠ b) (hb: b< 32768) :
    ∃ i: Fin 15,b.testBit i.val= true∧ a.testBit i.val= false:= by
  by_contra hN
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  refine ⟨(l7 a b).mp h i,?_⟩
  intro hi
  by_cases hi' : i< 15
  · cases ha: a.testBit i
    · exact False.elim (hN ⟨⟨i,hi'⟩,hi,ha⟩)
    · rfl
  · have hlt: b< 2^i:= hb.trans_le (Nat.pow_le_pow_right (by decide: 0< (2: Nat)) (Nat.le_of_not_gt hi'))
    simp [Nat.testBit_lt_two_pow hlt] at hi
private lemma ac6 {a b: Nat} {i: Fin 15} (h: kT a b)
    (hmiss: a.testBit i.val= false): kT a (b ^^^ (1 <<< i.val)):= by
  apply (l7 _ _).mpr
  intro j hj
  have hk: j ≠ i.val:= fun e=> by simp [e,hmiss] at hj
  have hs: (1 <<< i.val).testBit j= false:= by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,hk,Ne.symm hk]
  rw [Nat.testBit_xor,hs]
  simpa using (l7 a b).mp h j hj
def e8C (b: Fin 15): Nat × (C→ C) :=
  match b.val with
  | 2=> (2012, ![2,0,1,5,3,4])
  | 3=> (2012, ![2,0,1,3,5,4])
  | 4=> (2012, ![2,0,1,3,4,5])
  | 6=> (2012, ![0,2,1,5,3,4])
  | 7=> (2012, ![0,2,1,3,5,4])
  | 8=> (2012, ![0,2,1,3,4,5])
  | 9=> (2012, ![0,1,2,5,3,4])
  | 10=> (2012, ![0,1,2,3,5,4])
  | 11=> (2012, ![0,1,2,3,4,5])
  | _=> (0,id)
def ayt (b: Fin 15): Nat × (C→ C) :=
  match b.val with
  | 0=> (760, ![4,5,1,2,3,0])
  | 1=> (5905, ![0,1,2,3,4,5])
  | 4=> (760, ![4,0,1,2,3,5])
  | 8=> (633, ![0,4,1,2,3,5])
  | 9=> (760, ![1,2,4,5,0,3])
  | 10=> (760, ![1,2,4,0,5,3])
  | 12=> (633, ![1,2,0,4,5,3])
  | _=> (0,id)
def bwU (b: Fin 15): Nat × (C→ C) :=
  match b.val with
  | 0=> (5905, ![0,2,3,4,1,5])
  | 3=> (760, ![4,1,2,3,5,0])
  | 4=> (760, ![4,1,2,3,0,5])
  | 5=> (760, ![1,4,5,0,2,3])
  | 6=> (760, ![1,4,0,5,2,3])
  | 9=> (2012, ![0,3,1,2,4,5])
  | _=> (0,id)
lemma dJx : ∀ b: Fin 15,(4060: Nat).testBit b.val= true →
    (e8C b).1= 2012∧ Renames (4060 ^^^ (1 <<< b.val)) 2012 (e8C b).2:= by
  decide +kernel
lemma dJy : ∀ b: Fin 15,(5907: Nat).testBit b.val= true →
    (ayt b).1 ∈ [5905,760,633]∧ Renames (5907 ^^^ (1 <<< b.val))
      (ayt b).1 (ayt b).2:= by
  decide +kernel
lemma dV9 : ∀ b: Fin 15,(633: Nat).testBit b.val= true →
    (bwU b).1 ∈ [5905,760,684,2012]∧ JX (633 ^^^ (1 <<< b.val))
      (bwU b).1 (bwU b).2:= by
  decide +kernel
private lemma QS {m n o: Nat} {f: C→ C}
    (he: Renames n o f) (hs: kT m n) :
    JX m o f :=
  ⟨he.1,he.2.1,fun i j hi=> he.2.2 i j ▸ wX hs hi⟩
private lemma e0Q {m n o: Nat} {f g: C→ C}
    (h₁: Renames m n f) (h₂: Renames n o g): Renames m o (g ∘ f):= by
  have hh:= (Renames.into h₁).trans (Renames.into h₂)
  exact ⟨hh.1,hh.2.1,fun i j=> (h₁.2.2 i j).trans (h₂.2.2 (f i) (f j))⟩
lemma d4a {μ : ∀ k,ProbabilityMeasure (Profile k)}
    (hLoose: iE μ (m8 [5907,684,4060]))
    (h633 : ∀ᵐ p ∂c7 μ 2, ¬ ∃ f,Renames (e4 p) 633 f)
    (h5907 : ∀ᵐ p ∂c7 μ 2, ¬ ∃ f,Renames (e4 p) 5907 f)
    (h4060 : ∀ᵐ p ∂c7 μ 2, ¬ ∃ f,Renames (e4 p) 4060 f) :
    iE μ (m8 [2012,5905,760,684]):= by
  filter_upwards [hLoose,h633,h5907,h4060] with p hp h₆ h₅ h₄
  obtain ⟨g,hpg,m,hm,f,hgf⟩ := hp
  let e: Equiv.Perm C:= qK hgf
  let z:= j7 e 2 p
  let s:= e4 z
  have hE: Renames (e4 p) s e:= qA e p
  have hns: kT s m:= by
    apply G7 (vV _)
    intro i j hij
    have hh:= wX hpg (show adjacent (e4 p) (e.symm i) (e.symm j)= true by
      rw [hE.2.2,e.apply_symm_apply,e.apply_symm_apply]
      exact hij)
    rw [hgf.2.2] at hh
    change adjacent m (e (e.symm i)) (e (e.symm j))= true at hh
    simpa only [e.apply_symm_apply] using hh
  have hmB: m< 32768:= by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have step (n: Nat) (hmem: n ∈ [2012,5905,760,684]) (f' : C→ C)
      (hh: JX s n f'): e4 p ∈ m8 [2012,5905,760,684]:= by
    apply aic (vV _) _ hmem ((Renames.into hE).trans hh)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · have hn: s ≠ 5907:= by
      intro hh
      exact h₅ ⟨e,hh ▸ hE⟩
    obtain ⟨b,hb,hb'⟩ := Fz hns hn hmB
    have hd:= dJy b hb
    have hSub:= ac6 hns hb'
    rcases (show (ayt b).1= 5905∨ (ayt b).1= 760∨ (ayt b).1= 633 by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using hd.1) with h1 | h1 | h1
    · exact step 5905 (by decide) _ (h1 ▸ QS hd.2 hSub)
    · exact step 760 (by decide) _ (h1 ▸ QS hd.2 hSub)
    · let f₁:= (ayt b).2
      have hh:= QS (h1 ▸ hd.2) hSub
      have hN: 633< 32768:= by decide
      let ep: Equiv.Perm C:= Equiv.ofBijective f₁ ⟨fun i j h=> hh.1 i j h,hh.2.1⟩
      let zz:= j7 ep 2 z
      let t:= e4 zz
      have hT: Renames s t ep:= qA ep z
      have htSub: kT t 633:= by
        apply G7 (vV _)
        intro i j h
        have hsij: adjacent s (ep.symm i) (ep.symm j)= true:= by
          rw [hT.2.2,ep.apply_symm_apply,ep.apply_symm_apply]
          exact h
        have hnew:= hh.2.2 _ _ hsij
        change adjacent 633 (ep (ep.symm i)) (ep (ep.symm j))= true at hnew
        simpa only [ep.apply_symm_apply] using hnew
      have hneq: t ≠ 633:= by
        intro hh
        exact h₆ ⟨ep ∘ e,hh ▸ e0Q hE hT⟩
      obtain ⟨b',hb1,hb2⟩ := Fz htSub hneq hN
      have hd' := dV9 b' hb1
      let f' := (bwU b').2
      have hf' : JX t (bwU b').1 f' :=
        ⟨hd'.2.1,hd'.2.2.1,fun i j h=> hd'.2.2.2 i j (wX (ac6 htSub hb2) h)⟩
      refine step (bwU b').1 ?_ (f' ∘ ep) ((Renames.into hT).trans hf')
      simpa [List.mem_cons,or_comm,or_left_comm,or_assoc] using hd'.1
  · exact step 684 (by decide) id ⟨fun _ _ h=> h,fun x=> ⟨x,rfl⟩,
      fun _ _ h=> wX hns h⟩
  · have hn: s ≠ 4060:= by
      intro hh
      exact h₄ ⟨e,hh ▸ hE⟩
    obtain ⟨b,hb,hb'⟩ := Fz hns hn hmB
    have hd:= dJx b hb
    exact step 2012 (by decide) _ (QS hd.2 (ac6 hns hb'))
end dM
namespace dM
lemma eus: a8s zP:= zD _ (p8ok)
lemma emP: a8s oc:= zD _ (p8ok)
lemma dXa {ε: ℝ} {μ : ∀ k,ProbabilityMeasure (Profile k)}
    (h: Laws ε μ): c7 μ 2 {p | e4 p= 633}= 0 :=
  ba6 zP e8s euu ev2 eus h
lemma dKX {ε: ℝ} {μ : ∀ k,ProbabilityMeasure (Profile k)}
    (h: Laws ε μ): c7 μ 2 {p | e4 p= 5907}= 0 :=
  ba6 oc dTU emS enJ emP h
lemma aKT {ε: ℝ} {μ : ∀ k,ProbabilityMeasure (Profile k)}
    (h: Laws ε μ) (hLoose: iE μ (m8 [5907,684,4060])) :
    iE μ (m8 [2012,5905,760,684]):= by
  apply d4a hLoose
  · exact measure_eq_zero_iff_ae_notMem.mp
      (m9.Ny h (m:= 633) (by decide) (fun _ hν=> dXa hν))
  · exact measure_eq_zero_iff_ae_notMem.mp
      (m9.Ny h (m:= 5907) (by decide) (fun _ hν=> dKX hν))
  · exact measure_eq_zero_iff_ae_notMem.mp (m9.bCb h)
end dM
end
section
namespace jE
open gX
def summarize (mask: Nat) (xs: List BH): Nat :=
  xs.foldl (fun z p=> if p.2 &&& mask= 0 then z else z ||| p.1) 0
def jO: Nat→ Nat→ List Nat
  | 0,_=> [0]
  | k+1,w =>
    let prev:= jO k w
    if w.testBit k then prev ++ prev.map (· + (1 <<< k)) else prev
lemma Bz (k w v: Nat) (hv: v< 2^k)
    (hw : ∀ i< k,v.testBit i= true→ w.testBit i= true) :
    v ∈ jO k w:= by
  induction k generalizing v with
  | zero =>
    have e: v= 0:= by simpa using hv
    simp [jO,e]
  | succ k ih =>
    have hr: HMod.hMod v (2^k)< 2^k:= Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm:= ih (HMod.hMod v (2^k)) hr (by
      intro i hi bit
      apply hw i (by omega)
      simpa [Nat.testBit_mod_two_pow,hi] using bit)
    have hb: v< 2^k+ 2^k:= by
      simpa [Nat.pow_succ,Nat.mul_two] using hv
    by_cases hsmall: v< 2^k
    · rw [Nat.mod_eq_of_lt hsmall] at hm
      simp only [jO]
      split
      · exact List.mem_append_left _ hm
      · exact hm
    · have sum: v= 2^k+ HMod.hMod v (2^k):= by
        have ve: v= 2^k+ (v-2^k):= by omega
        have lo: v - 2^k< 2^k:= by omega
        conv=> rhs; arg 2; arg 1; rw [ve]
        simp [Nat.add_mod_left,Nat.mod_eq_of_lt lo]
        omega
      have bk: v.testBit k= true:= by
        conv=> lhs; arg 1; rw [sum]
        simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hr]
      have bw:= hw k (by omega) bk
      simp only [jO,bw, ↓reduceIte,List.mem_append]
      apply Or.inr
      apply List.mem_map.mpr
      exact ⟨_,hm,by rw [Nat.one_shiftLeft]; omega⟩
def shape (xs: List Nat): List BH :=
  (List.range 16).filterMap (fun g =>
    let h:= xs.foldl (fun z q=> if k5 q 1 2= g then z ||| (1 <<< k5 q 0 2) else z) 0
    if h= 0 then none else some (1 <<< g,h))
private lemma c39 {α: Type} (f: Nat→ α→ Nat) (i: Nat)
    (mono : ∀ z a,z.testBit i= true→ (f z a).testBit i= true)
    (as: List α) (z: Nat) (hz: z.testBit i= true): (as.foldl f z).testBit i= true:= by
  induction as generalizing z with
  | nil=> exact hz
  | cons a as ih=> exact ih _ (mono _ _ hz)
private lemma bl6 {α: Type} (f: Nat→ α→ Nat) (i: Nat)
    (mono : ∀ z a,z.testBit i= true→ (f z a).testBit i= true)
    (as: List α) (a: α) (ha: a ∈ as) (make : ∀ z,(f z a).testBit i= true) (z: Nat) :
    (as.foldl f z).testBit i= true:= by
  induction as generalizing z with
  | nil=> simp at ha
  | cons t ts ih =>
    rcases List.mem_cons.mp ha with eq | mem
    · subst t
      exact c39 f i mono ts (f z a) (make z)
    · exact ih mem (f z t)
private lemma af7 {x i: Nat} (h: x.testBit i= true): x ≠ 0:= by
  rintro rfl
  simp at h
lemma LY {xs: List Nat} {q mask: Nat} (hq: q ∈ xs)
    (hg: k5 q 1 2< 16) (hm: mask.testBit (k5 q 0 2)= true) :
    (summarize mask (shape xs)).testBit (k5 q 1 2)= true:= by
  let g:= k5 q 1 2
  let f:= k5 q 0 2
  let h:= xs.foldl (fun z q' => if k5 q' 1 2= g then z ||| (1 <<< k5 q' 0 2) else z) 0
  have hb: h.testBit f= true:= by
    apply bl6 _ _ _ xs q hq _ 0
    · intro z a hz
      split <;> simp [hz]
    · intro z
      simp [g,f,Nat.one_shiftLeft]
  have hshape: (1 <<< g,h) ∈ shape xs:= by
    apply List.mem_filterMap.mpr
    exact ⟨g,List.mem_range.mpr hg,by
      change (if h= 0 then none else some (1 <<< g,h))= _
      simp [af7 hb]⟩
  have hchoose: h &&& mask ≠ 0:= af7 (i:=f) (by simp [hb,hm,f])
  apply bl6 _ _ _ _ (1 <<< g,h) hshape _ 0
  · intro z a hz
    split <;> simp [hz]
  · intro z
    simp [hchoose,Nat.one_shiftLeft,g]
def realized (u v q: Nat): Prop :=
  (u ||| 32768).testBit (k5 q 0 2)= true ∧
    (v ||| 32768).testBit (k5 q 1 2)= true
end jE
namespace jE
open gX
def twists: List (List Nat):= [[0,1,2,3,4,5],[0,1,2,3,5,4],[0,1,3,2,4,5],[0,1,3,2,5,4],[0,2,1,3,4,5],[0,2,1,3,5,4],[0,2,3,1,4,5],[0,2,3,1,5,4],[0,3,1,2,4,5],[0,3,1,2,5,4],[0,3,2,1,4,5],[0,3,2,1,5,4]]
def e7R: List (Nat × Nat):= P8.net 3 3 15 0x2cae3aa26a9859468818408
def bl5: List (List BH):= [[(1,1),(2,2),(4,4),(8,32776),(16,32784),(128,1),(256,1),(1024,2),(2048,2),(4096,4),(8192,4),(16384,24),(32768,32792)],[(1,1),(2,1),(4,1),(32,32800),(64,32832),(128,128),(256,256),(512,96),(1024,128),(2048,256),(4096,128),(8192,256),(32768,32864)],[(1,2),(2,2),(4,2),(32,32800),(64,544),(128,1024),(256,2048),(512,33280),(1024,1024),(2048,2048),(4096,1024),(8192,2048),(32768,33312)],[(1,4),(2,4),(4,4),(32,576),(64,32832),(128,4096),(256,8192),(512,33280),(1024,4096),(2048,8192),(4096,4096),(8192,8192),(32768,33344)],[(1,128),(2,1024),(4,4096),(8,32776),(16,16384),(128,128),(1024,1024),(4096,4096),(16384,16384),(32768,32776)],[(1,256),(2,2048),(4,8192),(8,16384),(16,32784),(256,256),(2048,2048),(8192,8192),(16384,16384),(32768,32784)],[(1,385),(2,3074),(4,12292),(8,49160),(16,49168),(32768,32792)],[(1,7),(32,33312),(64,33344),(128,5248),(256,10496),(32768,32864)],[(2,7),(32,32864),(512,33344),(1024,5248),(2048,10496),(32768,33312)],[(4,7),(64,32864),(512,33312),(4096,5248),(8192,10496),(32768,33344)],[(8,32776),(128,129),(1024,1026),(4096,4100),(16384,16400),(32768,32776)],[(16,32784),(256,257),(2048,2050),(8192,8196),(16384,16392),(32768,32784)],[(1,7),(2,7),(4,7),(8,32776),(16,32784),(32768,32792)],[(1,385),(32,32864),(64,32864),(128,129),(256,257),(32768,32864)],[(2,3074),(32,33312),(512,33312),(1024,1026),(2048,2050),(32768,33312)],[(4,12292),(64,33344),(512,33344),(4096,4100),(8192,8196),(32768,33344)],[(8,49160),(128,5248),(1024,5248),(4096,5248),(16384,16392),(32768,32776)],[(16,49168),(256,10496),(2048,10496),(8192,10496),(16384,16400),(32768,32784)],[(1,128),(2,1024),(4,4096),(8,32768),(16,16384),(128,1),(1024,2),(4096,4),(16384,16),(32768,8)],[(1,256),(2,2048),(4,8192),(8,16384),(16,32768),(256,1),(2048,2),(8192,4),(16384,8),(32768,16)],[(1,2),(2,1),(32,32768),(64,512),(128,1024),(256,2048),(512,64),(1024,128),(2048,256),(32768,32)],[(1,4),(4,1),(32,512),(64,32768),(128,4096),(256,8192),(512,32),(4096,128),(8192,256),(32768,64)],[(2,4),(4,2),(32,64),(64,32),(512,32768),(1024,4096),(2048,8192),(4096,1024),(8192,2048),(32768,512)],[(8,49160),(16,49168),(32,33376),(64,33376),(512,33376),(16384,16408),(32768,33400)],[(1,391),(2,3079),(4,12295),(128,5249),(256,10497),(1024,5250),(2048,10498),(4096,5252),(8192,10500)]]
def aVh: List (Nat × List BH):= [(1,[(1,1),(2,1),(4,1),(128,1),(256,1)]),(2,[(1,2),(2,2),(4,2),(1024,2),(2048,2)]),(4,[(1,4),(2,4),(4,4),(4096,4),(8192,4)]),(8,[(8,8),(16384,8),(32768,8)]),(16,[(16,16),(16384,16),(32768,16)]),(32,[(32,32),(64,32),(512,32),(32768,32)]),(64,[(32,64),(64,64),(512,64),(32768,64)]),(128,[(1,128),(128,128),(1024,128),(4096,128)]),(256,[(1,256),(256,256),(2048,256),(8192,256)]),(512,[(32,512),(64,512),(512,512),(32768,512)]),(1024,[(2,1024),(128,1024),(1024,1024),(4096,1024)]),(2048,[(2,2048),(256,2048),(2048,2048),(8192,2048)]),(4096,[(4,4096),(128,4096),(1024,4096),(4096,4096)]),(8192,[(4,8192),(256,8192),(2048,8192),(8192,8192)]),(16384,[(8,16384),(16,16384),(16384,16384)])]
def djz: List BH:= [(1,391),(2,3079),(4,12295),(8,49160),(16,49168),(32,33376),(64,33376),(128,5249),(256,10497),(512,33376),(1024,5250),(2048,10498),(4096,5252),(8192,10500),(16384,16408),(32768,33400)]
def clash: List BH:= [(1,16384),(2,16384),(4,16384),(8,10496),(16,5248),(32,12288),(64,3072),(128,528),(256,520),(512,384),(1024,80),(2048,72),(4096,48),(8192,40),(16384,7)]
def Dz: Nat:= P8Digits.n17
def a84 (p: List Nat) (x: Nat): Nat :=
  e7R.foldl (fun z e =>
    if x.testBit (edge e.1 e.2)
    then z ||| (1 <<< edge (p[e.1]?.getD 0) (p[e.2]?.getD 0))
    else z) 0
def vT (k: Nat) (m: Nat): Nat:= a84 (twists[k]?.getD []) m
def a8t (p: List Nat): Prop :=
  p.length= 6∧ p.Nodup∧ p.all (fun i=> i< 6)= true∧ a84 p 632= 632 ∧
    ((∀ i: Fin 6,tK (p[i.val]?.getD 0)= tK i.val) ∨
     (∀ i: Fin 6,tK (p[i.val]?.getD 0) = !(tK i.val)))
lemma cCv : ∀ p ∈ twists,a8t p:= by
  intro p hp
  simp only [twists,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold a8t; decide +kernel)
def orient (k: Nat): Option BH :=
  let r:= k/24
  let t:= Nat.mod (k/2) 12
  ((uO.groups[r/64]?.getD [])[Nat.mod r 64]?).map fun p =>
    if Nat.mod k 2= 0 then (vT t p.u,vT t p.v) else (vT t p.v,vT t p.u)
def covered (u v: Nat): Prop := ∃ k,orient k= some (u,v)
lemma dI4 {u v: Nat} (h: covered u v) :
    ∃ q ∈ uO.representatives, ∃ p ∈ twists,a8t p ∧
      ((a84 p q.1,a84 p q.2)= (u,v) ∨
      (a84 p q.2,a84 p q.1)= (u,v)):= by
  obtain ⟨k,h⟩ := h
  let r:= k/24
  let t:= Nat.mod (k/2) 12
  have hlen: twists.length= 12:= by decide
  have ht: t< twists.length:= hlen.symm ▸ Nat.mod_lt _ (by decide)
  let p:= twists[t]
  have hp: p ∈ twists:= List.getElem_mem ht
  refine ?_
  change ((uO.groups[r/64]?.getD [])[Nat.mod r 64]?).map
    (fun c=> if Nat.mod k 2= 0 then (vT t c.u,vT t c.v)
      else (vT t c.v,vT t c.u))= some (u,v) at h
  cases hg: uO.groups[r/64]? with
  | none=> simp [hg] at h
  | some g =>
    cases hc: g[Nat.mod r 64]? with
    | none=> simp [hg,hc] at h
    | some c =>
      have rep: c.pair ∈ uO.representatives:= List.mem_map.mpr
        ⟨c,List.mem_flatten.mpr ⟨g,List.mem_of_getElem? hg,
          List.mem_of_getElem? hc⟩,rfl⟩
      refine ⟨c.pair,rep,p,hp,cCv p hp,?_⟩
      simp only [hg,Option.getD_some,hc,Option.map_some,Option.some.injEq] at h
      have hcAt (m: Nat): vT t m= a84 p m:= by
        rw [vT,List.getElem?_eq_getElem ht]
        rfl
      simp only [hcAt] at h
      split at h
      · exact Or.inl h
      · exact Or.inr h
def forbidden (u: Nat): Nat :=
  clash.foldl (fun z c=> if c.1 &&& u= 0 then z else z ||| c.2) 0
def eligible (u: Nat): List Nat :=
  let mask:= u ||| 32768
  let req:= (bl5 ++ ((aVh.filter (fun t=> t.1 &&& u != 0)).map Prod.snd)).map
    (summarize mask)
  if req.contains 0 then [] else
    let usable:= summarize mask djz &&& (32767 ^^^ forbidden u)
    let pos:= req.filter (fun r=> r< 32768)
    (jO 15 usable).filter (fun v=> nT.jS v && pos.all (fun r=> r &&& v != 0))
def w6 (xs: List Nat): Nat:= xs.foldl (fun a k=> a ||| (1 <<< k)) 0
private lemma dPj (xs: List Nat) (s q: Nat) :
  (xs.foldl (fun z i=> z ||| (1 <<< i)) s).testBit q= (s.testBit q || xs.contains q):= by
  induction xs generalizing s with
  | nil=> simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    simp [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_assoc,eq_comm]
lemma aGG {xs: List Nat} {q: Nat} :
    (w6 xs).testBit q= true↔ q ∈ xs:= by
  rw [w6,dPj]
  simp
def surface (chunks: List (Nat × Nat)): Nat :=
  chunks.foldl (fun z a=> z ||| (a.2 <<< (a.1*128))) 0
structure Bucket where
  u: Nat
  codeBits: Nat
  codes: List (Nat × Nat)
def checkCoverage (u b: Nat): Bool :=
  (eligible u).all (fun v=> b.testBit v)
def aZ (u: Nat) (xs: List (Nat × Nat)): Bool :=
  xs.all (fun x=> orient x.2 == some (u,x.1))
lemma g5 (u: Nat) (xs ys: List (Nat × Nat)) :
    aZ u (xs ++ ys)= (aZ u xs && aZ u ys):= by
  simp [aZ,List.all_append]
def e8 (b: Bucket): Prop :=
  checkCoverage b.u b.codeBits= true ∧
  b.codeBits= w6 (b.codes.map Prod.fst)∧ aZ b.u b.codes= true
lemma ciT {b: Bucket} (h: e8 b) {v: Nat}
    (hv: v ∈ eligible b.u): covered b.u v:= by
  have hh: b.codeBits.testBit v= true:= List.all_eq_true.mp h.1 v hv
  rw [h.2.1,aGG] at hh
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hh
  have hs:= List.all_eq_true.mp h.2.2 w hw
  exact ⟨w.2,he ▸ (beq_iff_eq.mp hs)⟩
def l8 (c: Nat × Nat): Bool :=
  decide (c.2< 12) && Dz.testBit (vT c.2 c.1)
lemma d1X {c: Nat × Nat} (h: l8 c= true) :
    ∃ p ∈ twists,a8t p∧ Dz.testBit (a84 p c.1)= true:= by
  simp only [l8,Bool.and_eq_true,decide_eq_true_eq] at h
  have hlt: c.2< twists.length:= by simpa [twists] using h.1
  have hm: twists[c.2] ∈ twists:= List.getElem_mem hlt
  refine ⟨_,hm,cCv _ hm,?_⟩
  simpa only [vT,List.getElem?_eq_getElem hlt,Option.getD_some] using h.2
end jE
namespace jE
open gX dD
def Aa: List Nat:= (List.range 216).filter (C8 32767 32767)
def bwu: List (List Nat) :=
  ((List.range 3).flatMap (fun a=> (List.range 6).map (fun c=> Aa.filter (fun q=> coord q a == c)))) ++
  (((List.range 15).filter (fun e=> (632: Nat).testBit e)) ++ [15,16]).map (fun e=> Aa.filter (aaZ e))
lemma b87: bl5= bwu.map shape:= p8ok
lemma aVi: aVh= (List.range 15).map
    (fun e=> (1 <<< e,shape (Aa.filter (fun q=> k5 q 0 2 == e)))):= p8ok
lemma cgp: djz= shape Aa:= p8ok
private lemma Yj {x i: Nat} (h: x.testBit i= true): x ≠ 0:= by
  rintro rfl
  simp at h
def a82 (u: Nat): List (List Nat) :=
  bwu ++ ((List.range 15).filter (fun e=> (1 <<< e) &&& u != 0)).map
    (fun e=> Aa.filter (fun q=> k5 q 0 2 == e))
lemma agS (u: Nat) :
    bl5 ++ ((aVh.filter (fun t=> t.1 &&& u != 0)).map Prod.snd) =
      (a82 u).map shape:= by
  rw [b87,aVi]
  simp [a82,List.filter_map,List.map_map,Function.comp_def]
lemma a0Z {q: Nat} (hq: q ∈ Aa): k5 q 1 2< 16:= by
  have h: Aa.all (fun z=> decide (k5 z 1 2< 16))= true:= by rfl
  exact of_decide_eq_true (List.all_eq_true.mp h _ hq)
lemma bkZ {u: Nat} {s: List Nat} (hs: s ∈ a82 u) {q: Nat} (hq: q ∈ s) :
    q ∈ Aa:= by
  rcases List.mem_append.mp hs with a | b
  · rcases List.mem_append.mp a with a | b
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp a
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact (List.mem_filter.mp hq).1
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      exact (List.mem_filter.mp hq).1
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
    exact (List.mem_filter.mp hq).1
private lemma cNk {i: Nat} (hi: i< 15): (32768: Nat).testBit i= false:= by
  change (2^15: Nat).testBit i= false
  exact Nat.testBit_two_pow_of_ne (by omega)
private lemma dVs {i: Nat} (hi: i< 15): (32767: Nat).testBit i= true:= by
  change (2^15-1: Nat).testBit i= true
  exact (Nat.testBit_two_pow_sub_one 15 i).trans (decide_eq_true hi)
lemma aTq {u v: Nat} (hv: v< 32768) (hcap: nT.jS v= true)
    (hnorain : ∀ i< 15,v.testBit i= true→ (forbidden u).testBit i= false)
    (hEdge : ∀ i< 15,v.testBit i= true →
      ∃ q ∈ Aa,k5 q 1 2= i∧ (u ||| 32768).testBit (k5 q 0 2)= true)
    (hPos : ∀ s ∈ a82 u, ∃ q ∈ s,realized u v q): v ∈ eligible u:= by
  let mask:= u ||| 32768
  let rs:= ((a82 u).map shape).map (summarize mask)
  have hr : ∀ r ∈ rs, ∃ i< 16,r.testBit i= true∧ (v ||| 32768).testBit i= true:= by
    intro r h
    obtain ⟨sh,hsh,rfl⟩ := List.mem_map.mp h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hsh
    obtain ⟨q,hq,hm,hv'⟩ := hPos _ hs
    have hg:= a0Z (bkZ hs hq)
    exact ⟨_,hg,LY hq hg hm,hv'⟩
  have nz: rs.contains 0= false:= by
    apply Bool.eq_false_iff.mpr
    intro ht
    have h0: 0 ∈ rs:= by simpa using ht
    obtain ⟨i,_,hi,_⟩ := hr _ h0
    simp at hi
  have hpos: (rs.filter (fun r=> decide (r< 32768))).all (fun r=> r &&& v != 0)= true:= by
    apply List.all_eq_true.mpr
    intro r h
    have h0:= List.mem_filter.mp h
    have lt: r< 32768:= of_decide_eq_true h0.2
    obtain ⟨i,hi,br,bv⟩ := hr _ h0.1
    have i15: i< 15:= by
      apply Classical.byContradiction
      intro hh
      have eq: i= 15:= by omega
      subst i
      exact (by have nn:= Nat.ge_two_pow_of_testBit br; omega)
    have vv: v.testBit i= true:= by simpa [cNk i15] using bv
    have nn: r &&& v ≠ 0:= Yj (i:=i) (by simp [br,vv])
    simpa using nn
  have member: v ∈ jO 15 (summarize mask djz &&& (32767 ^^^ forbidden u)):= by
    apply Bz _ _ _ hv
    intro i hi hbit
    obtain ⟨q,hq,qend,hm⟩ := hEdge i hi hbit
    have h:= LY hq (a0Z hq) hm
    rw [qend, ← cgp] at h
    simp [h,dVs hi,hnorain _ hi hbit,mask]
  unfold eligible
  rw [agS]
  change v ∈ if rs.contains 0= true then [] else
    (jO 15 (summarize mask djz &&& (32767 ^^^ forbidden u))).filter
      (fun j=> nT.jS j && (rs.filter (fun r=> decide (r< 32768))).all (fun r=> r &&& j != 0))
  simp only [nz,Bool.false_eq_true, ↓reduceIte,List.mem_filter,hcap,hpos,Bool.and_self,
    and_true]
  exact member
lemma b9H {u v q: Nat} (had: C8 u v q= true): realized u v q:= by
  simp only [C8,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at had
  have loop: (32768: Nat).testBit 15= true:= by rfl
  constructor
  · rcases had.1.2 with h | h
    · simp [h,loop]
    · simp [h]
  · rcases had.2 with h | h
    · simp [h,loop]
    · simp [h]
lemma dh8 {u v: Nat}
    (colorsHit : ∀ a< 3, ∀ c< 6, ∃ q ∈ Aa,coord q a= c∧ realized u v q)
    (requiredHit : ∀ t,Cn u v t= true → ∃ q ∈ Aa,aaZ t q= true∧ realized u v q) :
    (∀ i< 15,v.testBit i= true →
      ∃ q ∈ Aa,k5 q 1 2= i∧ (u ||| 32768).testBit (k5 q 0 2)= true) ∧
    (∀ s ∈ a82 u, ∃ q ∈ s,realized u v q):= by
  constructor
  · intro i hi hv
    have hr: Cn u v (32+i)= true:= by simp [Cn,show ¬32+i< 15 by omega,
      show ¬32+i< 17 by omega,show ¬32+i< 32 by omega,show 32+i< 47 by omega,hv]
    obtain ⟨q,hq,ht,hm⟩ := requiredHit _ hr
    have he: k5 q 1 2= i:= by
      simpa [aaZ,show ¬32+i< 15 by omega,show 32+i ≠ 15 by omega,
        show 32+i ≠ 16 by omega,show ¬32+i< 32 by omega] using ht
    exact ⟨q,hq,he,hm.1⟩
  · intro s hs
    rcases List.mem_append.mp hs with fh | sh
    · rcases List.mem_append.mp fh with co | ta
      · obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp co
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
        obtain ⟨q,hq,eq,hm⟩ := colorsHit _ (List.mem_range.mp ha) _ (List.mem_range.mp hc)
        exact ⟨q,List.mem_filter.mpr ⟨hq,beq_iff_eq.mpr eq⟩,hm⟩
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ta
        have hr: Cn u v t= true:= by
          rcases List.mem_append.mp ht with a | b
          · obtain ⟨j,m⟩ := List.mem_filter.mp a
            simp [Cn,List.mem_range.mp j,m]
          · simp at b
            rcases b with rfl | rfl <;> rfl
        obtain ⟨q,hq,h,hm⟩ := requiredHit _ hr
        exact ⟨q,List.mem_filter.mpr ⟨hq,h⟩,hm⟩
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp sh
      obtain ⟨er,eu⟩ := List.mem_filter.mp he
      have h15:= List.mem_range.mp er
      have nonzero: (1 <<< e) &&& u ≠ 0:= by simpa using eu
      have heb: u.testBit e= true:= by
        cases h: u.testBit e with
        | true=> rfl
        | false =>
          exfalso
          apply nonzero
          apply Nat.eq_of_testBit_eq
          intro i
          by_cases ei: e= i
          · subst i; simp [h]
          · simp [Nat.one_shiftLeft,ei]
      have hr: Cn u v (17+e)= true:= by
        simp [Cn,show ¬17+e< 15 by omega,show ¬17+e< 17 by omega,show 17+e< 32 by omega,heb]
      obtain ⟨q,hq,h,hm⟩ := requiredHit _ hr
      have eq: k5 q 0 2= e:= by simpa [aaZ,show ¬17+e< 15 by omega,show 17+e ≠ 15 by omega,show 17+e ≠ 16 by omega,show 17+e< 32 by omega] using h
      exact ⟨q,List.mem_filter.mpr ⟨hq,beq_iff_eq.mpr eq⟩,hm⟩
abbrev Eo:= (Col × Col) × (Col × Col) × (Col × Col)
def endpoints (p: Eo): List Col:= [p.1.1,p.1.2,p.2.1.1,p.2.1.2,p.2.2.1,p.2.2.2]
def aAE: List Eo:= [((0,4),((1,2),(3,5))),((0,4),((1,3),(2,5))),((0,4),((1,5),(2,3))),((0,4),((2,3),(1,5))),((0,4),((2,5),(1,3))),((0,4),((3,5),(1,2))),((0,5),((1,2),(3,4))),((0,5),((1,3),(2,4))),((0,5),((1,4),(2,3))),((0,5),((2,3),(1,4))),((0,5),((2,4),(1,3))),((0,5),((3,4),(1,2))),((1,2),((0,3),(4,5))),((1,2),((0,4),(3,5))),((1,2),((0,5),(3,4))),((1,2),((3,4),(0,5))),((1,2),((3,5),(0,4))),((1,2),((4,5),(0,3))),((1,3),((0,2),(4,5))),((1,3),((0,4),(2,5))),((1,3),((0,5),(2,4))),((1,3),((2,4),(0,5))),((1,3),((2,5),(0,4))),((1,3),((4,5),(0,2))),((2,3),((0,1),(4,5))),((2,3),((0,4),(1,5))),((2,3),((0,5),(1,4))),((2,3),((1,4),(0,5))),((2,3),((1,5),(0,4))),((2,3),((4,5),(0,1)))]
lemma bEf: aAE.all (fun p =>
    decide (endpoints p).Nodup && adjacent 632 p.1.1 p.1.2 &&
    decide (p.2.1.1 ≠ p.2.1.2) && decide (p.2.2.1 ≠ p.2.2.2))= true:= by rfl
lemma bgg: clash.all (fun c=> (List.range 15).all (fun i =>
    !(c.2.testBit i) || aAE.any (fun p =>
      c.1 == (1 <<< jB p.2.1.1 p.2.1.2) && jB p.2.2.1 p.2.2.2 == i)))= true:= by rfl
private lemma axN {e u: Nat} (h: (1 <<< e) &&& u ≠ 0): u.testBit e= true:= by
  cases hf: u.testBit e with
  | true=> rfl
  | false =>
    exfalso
    apply h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases he: e= j
    · subst j
      simp [hf]
    · simp [Nat.one_shiftLeft,Nat.testBit_two_pow,he]
lemma dXh {u v: Nat}
    (hn : ∀ p: Eo,p ∈ aAE→ (endpoints p).Nodup→ adjacent 632 p.1.1 p.1.2= true →
      adjacent u p.2.1.1 p.2.1.2= true→ adjacent v p.2.2.1 p.2.2.2= true→ False)
    {i: Nat} (hi: i< 15) (hv: v.testBit i= true): (forbidden u).testBit i= false:= by
  have each (c: BH) (hc: c ∈ clash) (present: c.1 &&& u ≠ 0): c.2.testBit i= false:= by
    apply Bool.eq_false_iff.mpr
    intro hb
    have yes:= List.all_eq_true.mp (List.all_eq_true.mp bgg c hc) i (List.mem_range.mpr hi)
    simp only [hb,Bool.not_true,Bool.false_or] at yes
    obtain ⟨p,hp,hp1⟩ := List.any_eq_true.mp yes
    have hs:= List.all_eq_true.mp bEf p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
    simp only [Bool.and_eq_true,beq_iff_eq] at hp1
    obtain ⟨hs0,hs1⟩ := hp1
    rw [hs0] at present
    have bu:= axN present
    exact hn p hp hs.1.1.1 hs.1.1.2 (by simp [adjacent,hs.1.2,bu]) (by simp [adjacent,hs.2,hs1,hv])
  let step:= fun (z: Nat) (c: BH)=> if c.1 &&& u= 0 then z else z ||| c.2
  have go (cs: List BH) (within : ∀ c ∈ cs,c ∈ clash) (z: Nat) (hz: z.testBit i= false) :
      (cs.foldl step z).testBit i= false:= by
    induction cs generalizing z with
    | nil=> exact hz
    | cons c cs ih =>
      apply ih (fun q h=> within q (List.mem_cons_of_mem _ h)) (step z c)
      by_cases h: c.1 &&& u= 0
      · simpa [step,h] using hz
      · simp [step,h,hz,each c (within c (by simp)) h]
  exact go clash (fun _ m=> m) 0 (by simp)
end jE
end
section
namespace iF
open Finset D7
abbrev Gq:= Fin 3→ Fin 6
def code (q: Gq): Nat:= (q 0).val* 36+ (q 1).val* 6+ (q 2).val
lemma dTQ (q: Gq): code q< 216:= by
  have h0:= (q 0).isLt
  have h1:= (q 1).isLt
  have h2:= (q 2).isLt
  unfold code
  omega
lemma sO (q: Gq) (a: Fin 3): coord (code q) a.val= (q a).val:= by
  have h0:= (q 0).isLt
  have h1:= (q 1).isLt
  have h2:= (q 2).isLt
  have all : ∀ b: Fin 3,b= 0∨ b= 1∨ b= 2:= by decide
  rcases all a with rfl | rfl | rfl
  · change (code q / 36) % 6= _
    unfold code
    omega
  · change (code q / 6) % 6= _
    unfold code
    omega
  · change (code q / 1) % 6= _
    rw [Nat.div_one]
    unfold code
    omega
private lemma dX4 (a: Nat): DX a< 3:= by
  unfold DX
  split <;> decide
private lemma dEL (a: Nat): wN a< 3:= by
  unfold wN
  split <;> decide
private def EY (m: Nat): Finset (Fin 6):= univ.filter fun i=> m.testBit i.val= true
private lemma Qz (m: Nat): (EY m).card= population m:= by
  have he: (EY m).map Fin.valEmbedding =
      ((List.range 6).filter fun i=> m.testBit i).toFinset:= by
    ext n
    simp only [EY,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Fin.valEmbedding_apply,List.mem_toFinset,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt,hi⟩
    · rintro ⟨hi,hb⟩
      exact ⟨⟨n,hi⟩,hb,rfl⟩
  rw [← Finset.card_map Fin.valEmbedding,he]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)
private lemma ayH {ps: List Nat} {x: Gq→ ℝ} {mass0: ℝ}
    (hm: 0< mass0) (hx : ∀ q,0≤ x q) (hun: EZ x mass0)
    (had : ∀ q,0< x q→ code q ∈ ps) (q: Gq) (hq: 0< x q)
    {c: Nat} (hc: dto ps (code q) c= true): False:= by
  let a: Fin 3:= ⟨DX (aTo c),dX4 _⟩
  let b: Fin 3:= ⟨wN (aTo c),dEL _⟩
  let rs:= dTX c
  let cs:= dTW c
  simp only [dto,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨_,hNot⟩,hCard⟩,hAll⟩ := hc
  change rs.testBit (coord (code q) a.val)= false at hNot
  rw [sO] at hNot
  obtain ⟨σ,hσ,hLinks⟩ := Fy hm hx hun
    (A:= fun w=> code w ∈ ps) had a b hq
  have hsub: (EY rs).image σ ⊆ EY cs:= by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    have hkBits: rs.testBit k.val= true:= (Finset.mem_filter.mp hk).2
    have hkne: k ≠ q a:= by
      intro hh
      subst k
      exact Bool.noConfusion (hkBits.symm.trans hNot)
    have hσne: σ k ≠ q b:= fun h=> hkne (σ.injective (h.trans hσ.symm))
    obtain ⟨w,hpw,hwa,hwb⟩ := hLinks k
    have hv:= List.all_eq_true.mp hAll (code w) hpw
    change (!rs.testBit (coord (code w) a.val) ||
      coord (code w) b.val == coord (code q) b.val ||
      cs.testBit (coord (code w) b.val))= true at hv
    rw [sO w a,sO w b,sO q b,hwa,hwb] at hv
    have hneq: ((σ k).val == (q b).val)= false :=
      beq_eq_false_iff_ne.mpr (fun h=> hσne (Fin.ext h))
    have yes: cs.testBit (σ k).val= true:= by
      simpa only [hkBits,hneq,Bool.not_true,Bool.false_or] using hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩
  have hh:= Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective,Qz,Qz] at hh
  exact (Nat.not_lt_of_ge hh) hCard
lemma aTx {m: Nat} {r: Rejected} (hv: rejects m r= true)
    {x: Gq→ ℝ} {mass0: ℝ}
    (hm: 0< mass0) (hx : ∀ q,0≤ x q) (hun: EZ x mass0)
    (had : ∀ q,0< x q→ code q ∈ pts m r.u r.v)
    (hevent : ∀ t,required m r.u r.v t= true → ∃ q,0< x q∧ hit t (code q)= true) :
    False:= by
  have h:= eBM hv
  obtain ⟨q,hq,hHit⟩ := hevent r.event h.1
  obtain ⟨c,hc⟩ := h.2 _ (had q hq) hHit
  exact ayH hm hx hun had q hq hc
open MeasureTheory bY eW
private lemma aTl (q: Gq): coord (code q) 0= (q 0).val:= sO q 0
private lemma aTm (q: Gq): coord (code q) 1= (q 1).val:= sO q 1
private lemma cDy (q: Gq): coord (code q) 2= (q 2).val:= sO q 2
private lemma Y9 {m: Nat} {i j: Fin 6}
    (h: i= j∨ dD.adjacent m i j= true): linked m i.val j.val= true:= by
  rcases h with rfl | h
  · simp [linked]
  · have hb:= (Bool.and_eq_true_iff.mp h).2
    change ((i.val == j.val) || m.testBit (dD.jB i j))= true
    simp only [hb,Bool.or_true]
private lemma evR (m: Nat) (i j: Fin 6) :
    opened m i.val j.val= dD.adjacent m i j:= by
  unfold opened dD.adjacent dD.jB edge
  by_cases h: i= j
  · subst j
    simp
  · have h' : i.val ≠ j.val:= fun he=> h (Fin.ext he)
    rw [bne_iff_ne.mpr h,bne_iff_ne.mpr h']
private lemma eCC (i: Fin 6): i ∈ ({0,1,2}: Finset (Fin 6))↔ i.val< 3:= by
  decide +kernel +revert
private lemma aTE (q: Gq) (a b: Fin 3) :
    rV (coord (code q) a.val) (coord (code q) b.val) =
      jW {0,1,2} a b q:= by
  rw [sO,sO]
  simp only [rV,jW,eCC]
private lemma aKZ {μ: Measure (Profile 3)} {s: Finset (Words 2)} {p: Profile 3}
    (h: gT μ s {0,1,2} false p) {m u v: Nat}
    (hm: b9 s 0 1= m) (hu: b9 (support p) 0 2= u)
    (hv: b9 (support p) 1 2= v) (q: Gq) (hq: q ∈ support p) :
    code q ∈ pts m u v:= by
  have hs:= h.grid q hq
  rw [hm,hu,hv] at hs
  have hne: q 0 ≠ q 1:= by
    intro he
    have hh:= hs.2
    simp [jW,he] at hh
  have h01:= hs.1.1.resolve_left hne
  have hc: rV (coord (code q) 0) (coord (code q) 1)= false :=
    (aTE q 0 1).trans hs.2
  unfold pts base
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (dTQ q),?_⟩
    rw [aOS,hc,aTl,aTm,evR,h01]
    rfl
  · rw [admits,aTl,aTm,cDy,Y9 hs.1.2.1,Y9 hs.1.2.2]
    rfl
private lemma Lz {T: Finset Gq} {a b: Fin 3} {i: Nat}
    (hi: i< 15) (hb: (b9 T a b).testBit i= true) :
    ∃ q ∈ T,adC (code q) a.val b.val i= true:= by
  obtain ⟨c,d,hne,he⟩ := a5W ⟨i,hi⟩
  have had: dD.adjacent (b9 T a b) c d= true :=
    Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hne,by simpa [he] using hb⟩
  obtain ⟨_,hw|hw⟩ := (gP T a b c d).mp had
  · obtain ⟨q,hq,hc,hd⟩ := hw
    refine ⟨q,hq,?_⟩
    have hval: c.val ≠ d.val:= fun hh=> hne (Fin.ext hh)
    have hE: edge c.val d.val= i:= he
    simp [adC,sO,hc,hd,hval,hE]
  · obtain ⟨q,hq,hd,hc⟩ := hw
    refine ⟨q,hq,?_⟩
    have hval: d.val ≠ c.val:= fun hh=> hne (Fin.ext hh).symm
    have hE: edge d.val c.val= i:= by
      change edge c.val d.val= i at he
      simpa only [edge,min_comm d.val c.val,max_comm d.val c.val] using he
    simp [adC,sO,hc,hd,hval,hE]
private lemma ai1 {μ: Measure (Profile 3)} {s: Finset (Words 2)} {p: Profile 3}
    (h: gT μ s {0,1,2} false p) {t: Nat} (ht: t< 18) :
    ∃ q ∈ support p,hit t (code q)= true:= by
  let a: Fin 3:= ⟨t/6,by omega⟩
  let i: Fin 6:= ⟨Nat.mod t 6,Nat.mod_lt _ (by decide)⟩
  have hm: 0< mass p (fun q=> decide (q a= i)):= by rw [h.uniform]; norm_num
  obtain ⟨q,hq,hqi⟩ := (Yb p (fun q=> decide (q a= i))).mp hm
  have he: q a= i:= of_decide_eq_true hqi
  refine ⟨q,hq,?_⟩
  have he' := sO q a
  rw [he] at he'
  simp only [hit,ht,ite_true]
  exact beq_iff_eq.mpr he'
lemma a0H {μ: Measure (Profile 3)} {s: Finset (Words 2)} {p: Profile 3}
    (h: gT μ s {0,1,2} false p) {m u v: Nat}
    (hm: b9 s 0 1= m) (hu: b9 (support p) 0 2= u)
    (hv: b9 (support p) 1 2= v) {t: Nat} (ht: required m u v t= true) :
    ∃ q ∈ support p,hit t (code q)= true:= by
  by_cases h0: t< 18
  · exact ai1 h h0
  by_cases h1: t< 33
  · have hb: m.testBit (t-18)= true:= by simpa [required,h0,h1] using ht
    have hm' : b9 (support p) 0 1= m:= h.pairMask01.symm.trans hm
    rw [← hm'] at hb
    obtain ⟨q,hq,he⟩ := Lz (T:= support p) (a:= 0) (b:= 1) (by omega) hb
    exact ⟨q,hq,by simpa [hit,h0,h1] using he⟩
  by_cases h2: t< 48
  · have hb: u.testBit (t-33)= true:= by simpa [required,h0,h1,h2] using ht
    rw [← hu] at hb
    obtain ⟨q,hq,he⟩ := Lz (T:= support p) (a:= 0) (b:= 2) (by omega) hb
    exact ⟨q,hq,by simpa [hit,h0,h1,h2] using he⟩
  by_cases h3: t< 63
  · have hb: v.testBit (t-48)= true:= by simpa [required,h0,h1,h2,h3] using ht
    rw [← hv] at hb
    obtain ⟨q,hq,he⟩ := Lz (T:= support p) (a:= 1) (b:= 2) (by omega) hb
    exact ⟨q,hq,by simpa [hit,h0,h1,h2,h3] using he⟩
  have hlast: t= 63∨ t= 64:= by
    simpa [required,h0,h1,h2,h3,Bool.or_eq_true,beq_iff_eq] using ht
  rcases hlast with rfl|rfl
  · obtain ⟨q,hq,hyes⟩ := h.agree
    refine ⟨q,hq,?_⟩
    have hc: rV (coord (code q) 0) (coord (code q) 2)= true :=
      (aTE q 0 2).trans hyes
    simpa [hit] using hc
  · obtain ⟨q,hq,hno⟩ := h.disagree
    refine ⟨q,hq,?_⟩
    have hc: rV (coord (code q) 0) (coord (code q) 2)= false :=
      (aTE q 0 2).trans hno
    simp [hit,hc]
private def M7 (i: Fin 15): Fin 6 × Fin 6 :=
  let k:= a8B[i.val]?.getD 1
  (⟨Nat.mod (k/6) 6,Nat.mod_lt _ (by decide)⟩,⟨Nat.mod k 6,Nat.mod_lt _ (by decide)⟩)
private lemma aAe (i: Fin 15) :
    (M7 i).1< (M7 i).2∧ dD.jB (M7 i).1 (M7 i).2= i.val:= by
  decide +kernel +revert
private lemma Nh (i j: Fin 15)
    (h: a7X i.val &&& a7X j.val= 0) :
    Disjoint (bY.colors (M7 i)) (bY.colors (M7 j)):= by
  decide +kernel +revert
lemma a5P {μ: Measure (Profile 3)} {s: Finset (Words 2)} {p: Profile 3}
    (h: gT μ s {0,1,2} false p) {m u v: Nat}
    (hm: b9 s 0 1= m) (hu: b9 (support p) 0 2= u)
    (hv: b9 (support p) 1 2= v) (i j: Nat) (hi: i< 15) (hj: j< 15)
    (hU: u.testBit i= true) (hV: v.testBit j= true): clashes m i j= false:= by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨hd,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨k,hk,hk'⟩ := List.any_eq_true.mp hc
  obtain ⟨hM,hk''⟩ := Bool.and_eq_true_iff.mp hk'
  have hk0:= List.mem_range.mp hk
  let a:= M7 ⟨i,hi⟩
  let b:= M7 ⟨j,hj⟩
  let c:= M7 ⟨k,hk0⟩
  have ha: a.1< a.2∧ dD.jB a.1 a.2= i:= aAe ⟨i,hi⟩
  have hb: b.1< b.2∧ dD.jB b.1 b.2= j:= aAe ⟨j,hj⟩
  have hc0: c.1< c.2∧ dD.jB c.1 c.2= k:= aAe ⟨k,hk0⟩
  have hab: Disjoint (bY.colors a) (bY.colors b) :=
    Nh ⟨i,hi⟩ ⟨j,hj⟩ (beq_iff_eq.mp hd)
  have hkc: a7X k &&& (a7X i ||| a7X j)= 0:= beq_iff_eq.mp hk''
  have hxy {x y z: Nat} (h: x &&& (y ||| z)= 0) :
      x &&& y= 0∧ x &&& z= 0:= by
    have h0 : ∀ t,(x.testBit t && (y.testBit t || z.testBit t))= false:= by
      intro t
      have ht:= congrArg (fun n: Nat=> n.testBit t) h
      simpa only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] using ht
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro t <;>
      rw [Nat.testBit_and,Nat.zero_testBit] <;>
      have ht:= h0 t <;>
      cases hx: x.testBit t <;> cases hy: y.testBit t <;> cases hz: z.testBit t <;> simp_all
  have hac: Disjoint (bY.colors a) (bY.colors c) :=
    (Nh ⟨k,hk0⟩ ⟨i,hi⟩ (hxy hkc).1).symm
  have hbc: Disjoint (bY.colors b) (bY.colors c) :=
    (Nh ⟨k,hk0⟩ ⟨j,hj⟩ (hxy hkc).2).symm
  apply Md h.triangle ha.1 hb.1 hc0.1 _ _ _ ⟨hab,hac,hbc⟩
  · simp [dD.adjacent,hu,ne_of_lt ha.1,ha.2,hU]
  · simp [dD.adjacent,hv,ne_of_lt hb.1,hb.2,hV]
  · simp [dD.adjacent,← h.pairMask01,hm,ne_of_lt hc0.1,hc0.2,hM]
lemma aj7 {μ: Measure (Profile 3)} {s: Finset (Words 2)} {p: Profile 3}
    (h: gT μ s {0,1,2} false p) {m u v: Nat}
    (hm: b9 s 0 1= m) (hu: b9 (support p) 0 2= u)
    (hv: b9 (support p) 1 2= v) (hcap: oQ.testBit v= true) :
    (∀ j,v.testBit j= true→ (nS m u).testBit j= true) ∧
      BU oQ m u v (groups m u)= true:= by
  apply Xk (hm ▸ gJ s 0 1)
    (hu ▸ gJ (support p) 0 2) (hv ▸ gJ (support p) 1 2) hcap
  · intro t ht
    obtain ⟨q,hq,hq'⟩ := a0H h hm hu hv ht
    exact ⟨code q,aKZ h hm hu hv q hq,hq'⟩
  · exact a5P h hm hu hv
lemma ad0 {μ: Measure (Profile 3)} {s: Finset (Words 2)} {p: Profile 3}
    (h: gT μ s {0,1,2} false p) {m: Nat} {r: Rejected}
    (hm: b9 s 0 1= m) (hu: b9 (support p) 0 2= r.u)
    (hv: b9 (support p) 1 2= r.v) (hr: rejects m r= true): False:= by
  apply aTx hr (x:= fun q=> (p q: ℝ)) (mass0:= 1/6)
    (by norm_num) (fun q=> (p q).2.1)
  · intro a i
    simpa only [mass,Finset.sum_filter,decide_eq_true_eq] using h.uniform a i
  · exact fun q hq=> aKZ h hm hu hv q (mem_support.mpr hq)
  · intro t ht
    obtain ⟨q,hq,hq'⟩ := a0H h hm hu hv ht
    exact ⟨q,mem_support.mp hq,hq'⟩
end iF
end
section
namespace gQ
open dD Num
structure jL where
  u: Nat
  v: Nat
  g: Nat
  p: Nat
def alE (g p: Nat) (a: Fin 3) (i: C): Int :=
  aj1 g ((p >>> (5* (6*a.val+i.val))) &&& 31)
def aj2 (m costData: Nat) (budget: Int) (z: jL): Bool :=
  decide (zO 3 (fun a=> zO 6 (alE z.g z.p a))≤ budget) &&
  (List.finRange 6).all (fun i=> (List.finRange 6).all (fun j =>
    (List.finRange 6).all (fun k =>
      !permits m i j || !fits z.u z.v i j k ||
      decide (aj1 costData (36*i.val+6*j.val+k.val) ≤
        alE z.g z.p 0 i+ alE z.g z.p 1 j+ alE z.g z.p 2 k))))
def awJ (m: Nat) (cache: Array Nat) (z: jL): Bool :=
  (Mr cache z.v == z.u) && lB m z.u z.v
def bS9 (d: kD) (cache: Array Nat) (z: jL): Bool :=
  (Mr cache z.u == z.v) &&
  ((List.finRange 15).all (fun i=> d.stateBits.testBit (Nz cache i &&& z.u))) &&
  (if awJ d.root cache z then
    match Xq d z.u with
    | none=> false
    | some l =>
      ((l.u == z.u) && (l.v == z.v)) &&
      (((d.gauges[l.r]?.getD 0) == z.g) && ((d.place[l.g]?.getD 0) == z.p))
    else true)
lemma cCa (d: kD) (l: Lift) (hall: d.hall= []) :
    aj2 d.root d.costs d.budget
      ⟨l.u,l.v,d.gauges[l.r]?.getD 0,d.place[l.g]?.getD 0⟩ = ayC d l:= by
  have hz: Xp d l.u l.v= 0:= by
    unfold Xp
    rw [hall]
    rfl
  have hg: abK d l= alE (d.gauges[l.r]?.getD 0) (d.place[l.g]?.getD 0):= rfl
  simp [aj2,ayC,hz,hg,dte]
lemma bfO (d: kD) (cache: Array Nat)
    (hc : ∀ i: Fin 15,Nz cache i= je d.root i)
    (hh: d.hall= []) (z: jL)
    (hi: bS9 d cache z= true)
    (hv: (if awJ d.root cache z then aj2 d.root d.costs d.budget z
      else true)= true): checkState d z.u= true:= by
  rw [← akV d cache hc, ← aC0 d cache]
  simp only [bS9,Bool.and_eq_true,beq_iff_eq] at hi
  have hpartner:= hi.1.1
  have hclose:= hi.1.2
  unfold acw aTj
  rw [hpartner,hclose]
  by_cases hn: awJ d.root cache z= true
  · rw [if_pos hn] at hv
    have hsel:= hi.2
    rw [if_pos hn] at hsel
    cases hf: Xq d z.u with
    | none=> simp [hf] at hsel
    | some l =>
      simp only [hf,Bool.and_eq_true,beq_iff_eq] at hsel
      have hsz :
          (⟨l.u,l.v,d.gauges[l.r]?.getD 0,d.place[l.g]?.getD 0⟩ : jL)= z:= by
        rcases z
        simp only [hsel.1.1,hsel.1.2,hsel.2.1,hsel.2.2]
      have hg: ayC d l= true:= by
        rw [← cCa d l hh,hsz]
        exact hv
      change ((if awJ d.root cache z then _ else true) && true)= true
      rw [if_pos hn]
      simp [hf,hsel.1.1,hsel.1.2,hg]
  · change ((if awJ d.root cache z then _ else true) && true)= true
    rw [if_neg hn]
    rfl
lemma e8j (d: kD) (cache: Array Nat)
    (hc : ∀ i: Fin 15,Nz cache i= je d.root i)
    (hh: d.hall= []) (rows: List jL) {xs: List Nat}
    (he: xs= rows.map jL.u)
    (hi: rows.all (bS9 d cache)= true)
    (hv: rows.all (fun z=> if awJ d.root cache z then aj2 d.root d.costs d.budget z
      else true)= true): dK d xs= true:= by
  apply List.all_eq_true.mpr
  rw [he]
  intro u hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  exact bfO d cache hc hh z
    (List.all_eq_true.mp hi z hz) (List.all_eq_true.mp hv z hz)
end gQ
end
section
namespace gX.lO
open dD gX.Cover nD d5
def aP5: List Nat:= [662,684,920,1880,632]
private lemma cCs: kN &&& n8= kN:= p8ok
lemma b8c {m n: Nat} {g: Fin 32768} {f: Col→ Col}
    (sub: m &&& g.val= m) (hn: n ∈ aP5) (hr: Renames g.val n f) :
    n8.testBit m= true:= by
  have cases: n ∈ Cz∨ n= 632:= by
    simpa only [aP5,Cz,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
      using hn
  rcases cases with tight | rfl
  · have bit:= Cu sub tight hr
    have equal:= congrArg (fun x: Nat=> x.testBit m) cCs
    simpa only [Nat.testBit_and,bit,Bool.true_and] using equal
  obtain ⟨inj,_,rename⟩ := hr
  have bound: m< 32768:= by
    have h: m &&& g.val≤ g.val:= Nat.and_le_right
    rw [sub] at h
    omega
  apply cD1 inj
  apply Bz _ _ _ bound
  intro e he bm
  have bg: g.val.testBit e= true:= by
    have equal:= congrArg (fun x: Nat=> x.testBit e) sub
    simpa [bm] using equal
  obtain ⟨p,hp,ne,eq⟩ := ayI ⟨e,he⟩
  have adj: adjacent g.val p.1 p.2= true:= by simp [adjacent,ne,eq,bg]
  have bit:= QX hp ((rename p.1 p.2).symm.trans adj)
  simpa [eq] using bit
lemma cTK {m: Nat} (hm: m ∈ Ck): n8.testBit m= true:= by
  obtain ⟨g,sub,n,seed,f,rename⟩ := hm
  exact b8c sub (by simpa [Ck,aP5] using seed) rename
end gX.lO
end
section
namespace j8
open bF
def eyM: kD := .palette 13356 64 0x40bfef154578411c2b655b2114017f19b00e3c4555ce8047d171d864f70cf510c8ac53abb86c8386c882af93229f56774032ea93d54abbde3603278d80d1d070ed2e221b2c0bfef000bfa9cfc161e4e292c44d00e057703c3b5a5a5a5ad69834808dcc49b66cb36cdb374ca057bce01ef82c3c9c525889cd1c11ee049731b66d58d80a1db91b5edbb602276013f8181c071f08c01bf0567d60285d6758e0257009fc0bfef000bf0763d137fc0397011fbc25038ff2c501e3a2953ddd91e01cf9d0077c140ecdb0351cd3a66804af4e9cea9fab009fc085ed84c7f14facf55c01bf6e3008782abda03072c468dffe01cb807fd9e12804bc068e02b7e58b0c5450247cf3dc040e00eff0135c01fef0045fc500bdc076fca804ce022700cb8071e780ead010077c2a1e0bcf2d25a6903fa1f3a569b601bf812be98095ce292c44068f834e9fd012bd32009f9d078095c027f7cc05ae405af0c0135cf68849e0285151d80b7ee860377078fd037fdf40a3ef0045f080bcfca804ce03b701cbcf15c029f654025e00bfea7b80015f00b8ecd156a154803eff61025a0297a3a13f04c7e754849a922c0bfef000dfa9bfc0bfef0d025f98040467ea6880e00df804bc017f8e23dbb120293b738ac8ac6ae21b22610249014bd1d09f8263f3bc7163c4321b2e8028fbc3402bfd606010119fa90283b426cf01c01bf0097802ff1c4c76ec02e3b738ab2a6ba61b50130812480a5e8e84fc131f9de3bb98f1e64365d0051f7868057fac0c020233f5680507684d9e038037e034f04d39622030726883f07f3b3da112459003fde0043e484493009a03a7011bb66c0a0e4844cf01c01bf07f3b3da112459003fde0043fd6061d4050e03576cd8141da136780e00df8109d90043dcee2f50097a33d0172e7bd674ee4035f765e00dbe02576d29bf845457cb4043f78010ff5c7202f3f2a01338141da10d7dc7d0e3e674567f08a8ae8228087ef0021feb8e405e7e5402670283b421afb8fa1c7cce8acfe11515d045010fde0043fd71c80bcfca804ce050768435f71f43b211c01df0af9aad91580017f19b00e3c007fb9d00cbe3b0c038f867a886456276039d7799b20e1b2215cf93229aa01c7660267549eaa55def1b0193c6c068e8387643e2e2d961007c22a2ba08a021fbc0087fae390179f950099c0a0ed086bee3e876423803be011f6c038f110065c0c6f4a9ae63024901839227e704c3ba60287e6c062ecc030081f9be40337739c21b6c04cee738fce7601af01fad501cf8349cd0afe047f20b4f00ef99f9b80e3e4005ff78010f8081db0034700ff806fdf5ec2b401c7201f72461110321783e57e6503805bc2a2b8103e8e80f3de0039f4d44d801a380edd8545d8328038e4032e4918a4a40c85e0f95f811ef181eec012f9d7400efb556032f20d27342bfd7d7cd56c8ac000bf74df100011f73bf68c760036f3115abb4fa333b01cebbc94c1b0bd003ef1c6c036ec8065c9c4c525c4623177803c71d4bf05d404ee4b09dde23ee63c79cc365e028133d2b3c0177c0bce03c70283f5570ba381c031f654025e00bfea7b80015f00b8edce2addf554a0071dfd8409680b9ce84fc1313121d52126a48b6403a7ba0657739d72291b9cd8040e03c7019fd051e011f6408076faeb65480c1c98169248d4dfa8f09df0081c0704c4c48778eee63c5c730d96011f7c4c752816ddb3e8cb654aa028725a5a4924052f42507063bc6d907bcd9001c760103f37c8044e33f76b13591aed22014f80c86cb07f3b2159548e09d542b59604007fb9dc000af0273c6a6ab4690a0287451b6da95b37cad660267a0f68168bc6d81b5f9b022bc195b8109c0f0e36170443a0e1f90081d174d2b655b22b0002fdba695b2b001fee76eb7096389290d5e71bdcc47106361b21f2e91bfb4d914daa9595660267a0f6806ff8743c046e0ba7196b8109da06c71b0bd046c05ced1b01a3a0e1da4476716cb06779018392030724a76ef06f857cd56c8ac000bf8cdf101001fee74032f8ec006de622b403a334e75de4a60f95007de9b00dbb2d980270422c123177803c70c038769c078e7a1507a027724c6c7cae8387788fb98f19261b2c2be6ab64560005fc66f880800ff73a0197c760036f3115a01589d80e75de4a60f95007de9b00dbb2d980270422c123177803c71ad380f1cf42a0f404ee498d8f95d070ef11f731e324c365843bc0aee07876b4b4b4b5ad2d2d20237318b6cd966d9b66e9940aff3fd4155e4060e4b4925a49c95da4b624d2d6c20d2c4422c1a700c7c07be4901cbb492d1ad0188f00a108d6dc6db0f93d09027dcb4a269834b5b083480a1cb684ba884dc0aee084769834b5ad2aa4d20237318b6cd966d9b66e9940af1bd90501ef924072ed24b46b40623c0284235b71b6c3e4f42409f72d289a60d2d6c20d202872da12ea41fceec4f6280f7c9203976925a35a0311e014211adb8db61f27a1204fb96944d30696b61069014396d09752296f05cfb31bbd8bf5f320023e00cfa6f880800ff73a019701bbd053e8cd705e0143b0bd003ef1c801b7601f72429c95f82eac5a7788cb1e20bd730d96e10f980b1dbe202224a91059b259b259b65d19e80392812d023bb364b36d2cd8584ed9d9013fc023ec8100edf5d6ca9018392d2492492a0f851fc14aed3d5ad659fc2ec8760267730d96011f6c038f001fee7792a0517abb4afd70050e7ef400fbc7211d636771f33be4bc17502a3b019de232c788730d96147f052b924845ad02d3955897f0b42045396222137071bb0081da0150d0800c1c078ebdc778ec17bcc78b6c00ef 0x3eef3ec43ccb3c8f3b6c3a8439e3399638db384737e9378536b035c33579346d33d2339232e531c33187310c2fe32f352e082d562cfd2bfd2b0c2a5a2a162927283427412532242e2289224221e620b81f3c1ef41cb41c051ad11a261902174d152e12a512400fdb0d800c9a0bc709a9084c06da053203ff031e02e2017201000000
def eyN: kD := .palette 13420 64 P8.y26 0x3e0c3dd83aa438f438633642345633d331dd315930f12f492ed12e742e202c8e2a942a0c29512917283f27932779257024f1235b221b1ff01f3d1f121edc1bc71b861b321a9417871717160b151412d612010fd00e8c0d820d3b0cee0ba50b5c0a2d09c6097207ba075d06d706ac04a8046e044103c20298025d021000ac006e0000
def eyO: kD := .palette 13484 64 P8Digits.n14 0x50ac500c4fe94ee14ead4e0f4c7a4b3049a347f3465a4515437341063f533dec3cbe3a70382d37f1360e35ea346b337e32c532092f6b2d6c2cd22aed29a4290f264823ba234f21761fad1f181ede1d9e1c901bd91afc19ee183716cf160f141a130410e00f0e0d520d2f0b49092d08ab07dd079f06c506100580050a0285008d0000
def eyP: kD := .palette 13548 64 0xb481e5d17502a385084020243f59ecfd973e00cf03e78063dbea1f5d6f8148efa81f50f913ea1f50fae9fb9dac03bf017b80cbc053f447100dbb805e703138081c038fdc5420f4d9900089e8038f902b39202e771b7d01e3b52a05fcd109cb8043c0a1ed307f41b2e4b1234bc248ecb4d9900089e8038f902b392c469a49302d6c682bf810bd30df030b80dffad0d6c0760d804afc07679f2fa28157d323f00df835dcb4b49a22fc0c1f557f8419c137f069011b80e9c10fe01df8413eef4c0b7e042f6902b38135c920920297c51fb9c049e8a1067012f80efc075f06902eb821fc03bf0827dde9816fc085ed20567026b924124052f8a3f738093d14257e03bf01c3e0834824ddf733606278413eef4c8157d1492029769029bc604d7248a6480a5cba3f7380e3e00ef20e472dc533e4f8491c092ec235e4a1dbee0085dca27009d7670099daa57dceb0071ea9b26017f9410011fa6d8900d8b2e36cc6b92b902c29926002272dc4a4f0085c036edc349f69c049f8bb085fb6d5940c5f547783f3db6aca07b7071bd12fe105fa72d4d42c0f44bffd08f3817dc20bf44bfba183ffe950423b71c70042ee77d9c0275d9c942ce8d9be021bb90062ecd40ef2535a6acb4c015e95e8043c01be033700fbc1b0fa7370f4690113f14fbc69f7de6b5527eb7805aec7f370127e2edd0c1fff4a8183c047edc71c010bb9df67009d767250b3a366c04377200c5d9a81de4a6b4d5969802bd2bd00878037c066e01f78361f4e6e1e8d20227e29f78d3efbcd6aa4fd6f00b5d8fe6e024fc5db74307ffd2b405bf011fb71c70042ee77d9c0275d9c942ce8d9b010ddc8031766a077929ad3565a600af4af4021e00df019b807de0d87d39b87a348089f8a7de34fbef35aa93f5bc02d763f9b8093d159e9e0bcf6e292715a8a2fb9d18161eaa1f07e7b6d5942bce05a7eb3cdf81dfc1dae05a7eb3cdfb74307ffd302ffb403fedc71c010bb944e013aece4a16746cd8086ee4018bb3503bc94d69ab2d30057a57a010f006f80cdc03ef06c3e9cdc3d1a4044fc53ef1a7df79ad549fade016bb1fcdc049e8bf423ce05f7082f8169e7e3f5c3f81d1ca40da7e739d39cc058fce9a079d16942ccfc454e1d15ba18403eb0058f6807fdb8e3802177289c0275d9c942ce8d9b010ddc8031766a077929ad3565a600af4af4021e00df019b807de0d87d39b87a348089f8a7de34fbef35aa93f5bc02d763f9b8093d14217f4eb1f40f6ff4b2380a015b85008dc056e054729e7790050f4c029e051f01e3be3dddd2001c73c528eeeee889af45a64c0287b6a98f02bfd533eae2f03a39481b4fce73a73980b1f9d340f3a2c0abe01f7248379c9624207c8403ed595d3045b8211c144fd67a9f0057b74c0b5e404bfcbae0284218b0850169e7e7f085fd3ac017fc04dff4b2380a01515008dc056e054729e7790050f4c029e051f01e3be3c7a40038e78a504f444d7a28263c078e1402b6e25c58414e4f4d804fc11dfc7bbb8060e6823947777722c3f28610070487b71c70042ee513804ebb3803fb3a366c0437e80297559fd4baa75ddad354ae802bc021e00df0293c1aef3775a02273c53ed0979ad549fade016bb1fcdc20067a29e841bda1dcf9ea3c0e5e026706638169e7e3f082fb495042b9783dc72015f808bd813dc098e5e27e3f9430c87b71ce010bf513804ebb3803fb3a366c0437e80297559fd502bb5a6a95d00578043c01be05272d600778043da02273c53ed0979ad549fade016bb1fcdc20067a2b07cf9668126fd4090ef9409ee013f01ffcf43c050f4ac1f5ff5a08077ce773906a9715ac5629b673815b5cd401f76b66f95722fe9559fd4ae34ceb1d15a9958033d2d4227f233793480fbc051e40eaa5d24e3450bb1a2e1dea030701cb808dcce5dd1480143d2b07e790940f8e96402ce404d70ad95e56cd809dcc020b213b3f00878033d2d680caf92d2d2026f04ffb4b5b0699f27e99005fa5020fba74cd1696b480e5c9261c480c5c900d7a171e061f4ce7db05cb938a49c5681f7d04af017fa5efe10197c043e4924920ba780010f24060e4a0a3e074f2480d7c151e882f8087c15ae4b4a32be0777010fc200c67800f1d069f07d7a1bfd1411af0840177e00af81842102811f8631c1f5e86ff45032f80cfcf52492112493d42004f8173cb5025f479bd1bde014f 0x310030832f892e192ce42cc12c302c0d2bc32ba02a66291b27be277427262549250024a62458240c219f1f241ca71c501c1d1bbc1b7018fa189d180617cb155313d11399137612df1283120911650fec0eee0cbc0c7b0c250b71095408a9073b0623052304a303da03b703590336029e0250020e01a9017f010c00d1003500230000
def eyQ: kD := .palette 13612 64 P8Digits.n18 0x465545a04406439c435042fe415e3ffe3ec43da13ce23c123b973ac43a0b386037d1360434a532df31072f462ef92d2a2b3f297c27b9262224ef241a23d5221a21d520521f681de21db91cf61b3419d318831786160d15d6146112e6118f115e10b51075102b0fdb0e100ca00c2f0be20a8008cb0716051403760271016f01000000
def eyR: kD := .palette 13676 64 P8Digits.n20 0x4191416e409540423f993f043dd93d243bfb3b4339db3963389e371f356b339f337632b63227316e30da2f0c2d2d2b6f2a4a2878266325a623dd21f120e81fc61e4d1ba01acc192318c3187f16ad168b1504139c124f115610f6103c100f0f9d0f2d0e460d9b0cbe0c180aaa08d70764063d05f2055d049d043102b5013700a80000
def eyS: kD := .palette 13740 64 P8Digits.n19 0x4386433e42ad41b240fb3ff23dd03bff3b9f39e2380136b135dc34e7326331c52f9c2dc62bc92b8d29b12852280c2740269a266f25c72553247021fd20331eda1e7e1cc01be11b291a7f194d18f617c115f815bc1561150d13f012d0122210a50ff30efa0d7b0cc20c0a0bae095206e204e702f802c4028802540231020e00830000
def eyT: kD := .palette 13804 64 0x136b74015ec8c1b6a900c3e81260253d091895106a12006fde80a7586905a254a4a719da332e719c2122016f54c0009fa2ba68fa3fad2c74dac480103c24629421231663d818d19a522168405bb0097c1fcf0017e017f6460d006f8093e860103b0065da5a48bb576386176a005078d1a1ec68d1a2719da332e719c004828548ea2ba68fa300dbc74dac480103c24629421231663d2498d19a52216840f7e002fc02fec8063e024f30b050b5500abb50bb402a176a005078d1a1ec68d1a27b9fb99c01bf8083e3988e38e0065e3e8c19ae48073c027e4a09be072f04638508402a22fda037700e3c0fa028ffa019735824803dc525900a1c088fd6742e01af45004f80e7db03554055fd4124f00801de037feb3dbf806bc090e087724924924924924a22be159f0797925a4b687ff3d082bc0c5737180f5e8082ecf132dac0121f968258aa10101f13ca70177c0d4e0a87686ef4500105fe8c41029f80bbe803ee12a0457200fce01b79fc7c7420de940bde027f6d92b79b0aea3300e3ce013b8089e9b5b2a0227e45b8aad37040bb71a18de80067a28413db6712017bb60100b5fa925a0e47eaab87608076e3448fc23ee0f0f9ce34640227a6406af423f45041381bbe738d190089e738d28d5f02ef80a3f9a05dc3a04f70343e28582fc7620a0e8e5ba888b2f5cc22da05df0147f5087deec4141d1cb7054597ae61178e200bbe453f620a0e8e5b82a2cbd7308b74da059702eb82a1f90125faceefd140fce06c76462af45a0954c023e00cf600bfa1dd21acad00e3b4b1c100848a139c6249202272f92d30133f7dc5722811f4500cfb8d90b5d88283a396ebbdccb7ae611607874404c722004176d025bc083fe7a29e80c1c06af40db0dc7cac0c2f4e73abaf89b00add9f27867f5dd9ca0ef0253b010bb023fb809976e34a4b120b3c8fb04c780cfc16df00bac14b1e047f71a4bbf5ca3abae880f7c041edb0df00dddb0a00d134334ba1d6aba4949d0065d94e53d78123dc7ca08176e343a38027c8fbaa6c707442744073f7b4db3aa0e4f95d12c9011bb4b226ef2d0065d95283bc094ec0d3ee0265db8d292c482cf23eeaab11dda74ea801578097e9d3a0163b5b024106f402b76d2b79c102edc687df23ec203e94ec4a29d3aa0055e025fa74e8058ed6c09041bd00addb4ade7608076e34437fd9a74e8065ff404be48391c80bfd94cfd7f1a828df3fbffb082fb6758017bb600397eb06b60482cfd97aab11d8201db8d123f011f8047d2c2007ddc802877c04f7654041768071faa2e9d5dee017f23ef88047e020f495801f77200a5dc444088ed024bb4038fd5174eaef700bf91f6028701a79ac20089e00a5dce3cabaa723739c8c49e57f5d0f9e800efc336e13cf9fb7fd9e8431c131e05879c02770513cf6dc025ff61c97a77bfd82f3c068f39c69c01b70113ce71a7519fe105fa72d4d405eed80033c0c5e4b604ae89d8201db8d123f3d8104fc5540423b3c4cb6b00487e56440cef3ca70177c0f0e88098e440082edb8a02178107fcf450af3844fe80fce7ac191350c681956e3fb2474141a273766d807cf18097e0e802fc046f0029b925a037701dbd002373f5bc45cba4e004fc23ae6557022b81e1e8204c722004176dc5010b806dcff9e8a7a110f80b6fa7d3c227e6a5a80c3d900c5e2403d760337815b724d6f10e46c0cce9fd75610c91406ae47d69d6a5082b39980d5c032e01f7670e7432e5201f782015c019f81cc22c227e6a5a80c3d9500b1e2403d7620a001f756effd6022fc48dfe07308b087bb000177c640337023b80c5eaefdbb50bb412b03feb0117e2479dcc22d2c0195c05afd68043bb80607ea2b570563be3387a2ab2154d95345bb410d01d7a4d18c3d25569a7189248ed2a5f256f29090085c036e7fcf450e778043c1b3efeb017ba329d635f6da9af100dfc099e07476d77ab4402b701e38db1df19c3d15590aa6ca9a2dda08680ebd22c61e92ab4d38c492476952f92b7eb400085c036e7fcf45fbf420de94a032b806ddb66d9d04da58652c72ec70042f4e9805ced2004e76601f707f7867bcc1b0098890303c02312bbae6c05af00015f000b7c0a7494a102ab0032e3a02777c98065cb3bb4cb94807de07ed7c50077cf420bedb53eb4201a3b00dbb403efc993086963802172400d1c094e7b401f79de38077ff4223e59ba802f7680a1e00067db66d9b67cada4c038fd2ece0ad49d3006ddb869001c39eb3740197a740f3f0cf79696c0262240c0f06b4c4aeeb9b016bc00057c002df029d25281605560065c7404eef9300cb967769972900fbc104bf007fb7180ddfa3a0213f5045b92d02fbf59ed7da3366a03df0143f13374c038ed8071f8a739c805007ddbf40c0f298071f09d7775cd80b5e0002be0018f00df92940b02ab30f90ecba13e4c032e59dda6550201f782021c03bf08838259dbfa03b7603577f714f93e4d8c0677089785dff163223e44044f240d048ac8dc8dc8e956a19562556e54f961288f9114e3b4078ec03276693d5a4052e02b7a38456ec0d9e8997a420f90151c06ef4132015bf2834087e07308b3d082fdda802f701ab806dda030764c21f27ca04803f39ed007dea7a9f08678407e76fe80eddf00c9dfd669f50f8a1ec01c3806dc584f0c56269206c72d68b1dc08eef980c5df357957ceed7100f1c9094478ed8067f6b29b30117853ad4a0f92b00e4e4925b1a8282a3941a01de74de804fe10a735669d4e402870147808be571401038081dd505331b95fd60287602d700dbf59d4bd0403bfbf4226eca902f1d88872dd27a87c804ce03879fcfd07efd089bb2a40577032bb110e5ba4f50f90179e7f3f41fa11e79d700c9e065f027381f9e827fa6c650235c108e0597024bcf8fda2ca95d26ebbdc018f 0x40e93e6f3bfb3a2639d738ed384437c6377936873649358f343c337332f1327d319b30fe30752ffb2e712de62d642be92b6229ed287b276f265825d2259d24c923db22e221ff21c42136210c20861fc51f0f1e851ccb1c061bc719cb18e117ef162515b113d5111f10020d150c7b0a49075d067503ca029501e3013100b500400000
def eyU: kD := .palette 13868 64 0x10247b70098f080319e01421001fce900405d72d2492d692493092f8585c179ed0287a281e12b702fb8057da12678097e303fba2dbc7404ef08f40bee4b4b22d26159f240cde10af64497f17c095f8a48481cc04be056700f7968379c90183b6013f0227c56be136f68205c908938ad03f39680c1dffdf02b7c57fe056f644906f392030780afc297e08d70bac00cce71033f84251edc03bfec053e0937249251b1f0def835de073e02039f4bdfc0e6fddc04b780181c05ae4e2b7f1f80b1fec37bed082ea42033bfd8147c2055f4c97c297e08d70ba96b40b4e71f428087c213cf6e01dff6074f02a7c3a92d2ca060cdf684d6f521019de8b11e83d057ed808dc027f686ef450543b4377a2f7700c5c09ce04e768129f8a0ae0ff767adcc052ce3600e780e3dc018bc72348dab1bfb4dc23b9ddeea65a0591ba3b8b4c37d4a063536d80a5c93f6bb5673168fa9c6e6ddae80aaec890733f3014bb6c2bf59dd2b1aea9b6fb9b76b022f814fc925a5ad25ad3024b4982e7c219e5d3011bb6f9b663070ad8c0b37c524c2368894353a529d3a6436f0ddae2404e7086bc0fbd17901c1e3988e00e803779d44c7640ca058faa27dc018fc000fb92112056724060e4b224936b7ad284cfb3d7d5c6a85c013f810035f8e73977a507224ce71a3e34fb89e8cce71a33664e21c4893eaa7a4a075d905b3d6c04ee036f012f80ade38e38e99ac42ae92699a669d32699a74cd334c05df7a02901ce02c764165080dee492422492422492510df00c78171d845e0a87686ef45090fb9c04678e003bd201779808778e0101c0a4e628b9d8814ae480c1c949b8d292492d284cf90233ce0077ab1809fda10231cb4b490233b67e7f07ffb4091e01f78ca0237eac0a6f030ba5a5a4811dfa809e3fc043e09b72d25a6905f085f8203d20257b1050007fd1cde018f02e3845bd618e0a87686ef4500c78171c1b5e03c7586382a1da1bbd14044ed2aa19646a4402eff467a3212d61a715a4fba10a6ac81c102edc6870774dda9a2940c7f200057c01de057702f38095cf5807dd9d414cfe111f686ef4500c78143c017e0daf01e3ac31c150ed0dde8ac880a7d802ff862d09a025769dc4d00a5e83d6d10400bfc029e48449e9cc3dd74c035f45007fc035023bc0077808bc042ec0c6e140801e3f5602e76ab870543b0133a123d15a2803fe01a815fc11be51181691801ab8095c044e9e67054380ddc150ec08ce828f45a8116fa11fa29b5ba05c70257d0035720477c00d5c04ae3a97509d8700778121c05ce023f01bb82a1d8119d051e8a4042e68081f00c1f1289259cce29e5621b0a6807dd602e048760207e1d6e301afa0e9e0165452021734037f220183e25124b4c80c1f9587614d00fbac05c102edc6870774d94d107fbb3c5d4057f007fe0197021b80fdeeb4046e025744eabe94ec3803bc013e03ef20091e037701638101da0307604674147a2d0ef00bfc055e49a06cb935ce9d39cc75aa97481f745b3c5d4057f0051ed8edd6d2c38ab7c5c9788044f2105cebb2491b834e9b5b5ceaa99b20fcf0d3ff0175c060ec50201b7a8fa3e8c05af197d1f801de6b4c12550023e010f00778083ea317508d8c3349ce483343004cf4079c942a4b2ad3c476288e35004fe3b14db49f69d2c60019f7a013f8359c0cbeda00cab4f61d96d81c7e009bc078e143a850840111f3c77965793a601c76c055f0027e3afe84da51274f916e9a7ebea1ad09156e9ce694924804577553a91073c480d8e49028bb4060ec44d182c45fb6f8c0033d1425ae01bf6058724aa0ea7248071caa4bfe3e6d6e8149d20257d008270173d0019bac3484ba84f5b8085d907a019f54c0456805fc066ec4086e04276402070a42f2405b965bd6012f 0x2a4529d8296c292228c72885283127e727a2273927162691266e261325af257f253924fe24db244b23ea23c7234e231e22c12231221521e81fbf1f0d1e8f1d971d531cda1cb71c081ab71975190518a5177416d1160715bd154e14dd145b1346126511d210b90fa70e910e600d1e0bed0ae5094c089c050c04b2042c024301b20000
def eyV: kD := .palette 13932 64 0x10ae3f150091f3d49a3efc247e038f5402de6a02af69016bc20d3d4955a14a10b0e093009a67d5f0c238097c9241a4e492d089267c9f012782f3c96c09a3efc264ea8089c046f20049f6d049e90103b12494401b7ac54fcde05e808dc027f020bb403af9203c7c5268aff02e7d52fe89a124a924c621b71b6d9e1a02070ad02af8057db4a73d37601dff13404cf9211268f7f65e00ff980361cb6011267d5f01dfc044d08072edf36e9810dfeb0363933d37601df80ddda4c03ef31f5555a02074bd881408de015fa953c9f00dbd1012782f3c9644c25be032f4c07c0bfe029f0a0307680f1d88032e05f73f73808dd804bec80efe01bf69089021392134a227e138f06ab920667e281cf80817fc053e520183b4078ec4dba05f73f73808dd804bec286f19fbfd88c28ae0c8f240cced0087c135e053f8adfd8645c025f4933f01e3c2036bd012496409c781249644925053f700b2b8097c154ed09bd04e7201afc081b5e80b4f50573969ea5a505ff454bc04170303903639042bc6825f3085fc04038161f960f941f2b8727c9a1e7d94005a1c0d1e903f0193c28bf1a097cc0a3f156f814dc0ebe03c7203076a243e03c702d38e92c8927a92d64498127b1407ce03cf20ea7018392ff7f83afe1fc3d88d80ece4812fc19de4a0f3e0237801d3e077fd5804fe036f0433b496928ccf84055f00ffb48448109c909a60affe00ef814fe34680977692d201b78d1a340143c4a3fc5d97001978083c038ed690303b608fe037780f9c175ed81260b5f25a0537876f80dde025f48e780dde03770117822bd0dffc5416d8067c103e03c7fb76aed42efd85da85dfb05cf810be2adf017fc52fe3a139701db80ffc8379c92c4ff9fbe045f834bc9018392ff6fb6d80c7c119e60d261a5f6e0321e108050860007f8505cf8533da097cc046e034702cb924b468cd5492d1a341524b2ad1a3468c9405ee4038e814f861d40aee4924844924a363ed85c1d90c3f0b70190f0840284218002bf05cf8117c0eee4060e480c1cc1e3edc0643c218001fe142100a0b9f017f815dc92498727c077f153f8107e2a1f030fc593e02ff8a67c0cdf165f 0x18791827174116cd1683158915291506143013e9138512d8120911c2119f10ee107a10200f720f3b0eda0eb70e6b0de90d740d010c890bf70bab0b7f0b5c0afe0a7f0a2009ef099a094608fc088907ce0750070906ca0696064105a0057d055a04e80490043d03d403ab02b3025a022801c0015e00f500af008c0069004600230000
def eyW: kD := .palette 13996 64 0x1c5685f601e1d9501ebc4a51205a724224ceb1c03bf30800d7e0222c880cddb4204377f58259db3aa700efd56066f2422694bfa00df8273c968053c01de4d1abf7424be019f00df8083c8082d4800fbe480bdc902b3d053e143fea01df005f905a9001f7c924046e4d15dc027fea029720b520005f81bdfa318c4046fc400cdc074f3e0748027f2c880a5c819aa201e38089c9ae8c631011bb8401b5e7c0e01dfc090337842be83fe02009fc0032fa9bbc24ce0477e01f3808bc078e480c1cd1bffc98477da7cee178035f8030764010fa97a94182e01c701cbbc31b05c1f8e42166ba4d5d22c486013fce064fc728bced8067f0060ef935803fe0105dbf4c746244e65be0a02d76290f8523c1cee04e7089306013b3da65804fe0bb7e9872009ce337c562f0a47839dc09ce1124b5804ecf6996013f8125c176fd31d0037cdb66fa86ae020f8497dd36cc4d4e2e0cc7434bb23b9bbb01ac6013f872ff880f0e5105e0377a4422c8017fccf4091ede244d0183cebcae9fd78674e9cf5dda8802df6eb95d32006f802bee81b5e9d629c731d0042e937d8a8d0006d724ce65df72401dfc60c57816058161ec0b02c0143ca15b806bf038f005ff773776150077c047e05d7269e7f302480a5e845d7152b74556920237708036b92142754e01df8649c23ded40076dc90017f09278295c05ee0af72505de400b9ee3600ff00efa2805bc2817dc078e426969a387c12ef0302817fabd004f8067c027f6dc3825de060502ff6a009f00c7b6012f8ec3c092e08a780db8089db0097da100a3c017ec08ce4d61953680b5fa24add2e9816dd92116ce6bc05af0417840be740e02d78119f962d60019f92ac60a40b6ec908b6735e02d7b200af0067b00a7f207f7ba7c5414f811fc043e072701e3a1d3f88036f0937836be18b0ea1511fe126f06d7c31610805447fb201d3b038390183927ba3eee1d6f9b6cdf5157f0017ec0c7fc4467b2334a3c380b7f012a268403979cd50233c206d76cf4dc03df6403a7038b90183927ba3eee1d8e36df37d42ef013bdb0171c0d4e480e9db70036cdb3649341f76020fba609872411fe08bf34e9cf1fec9e5014f900afb1124078e4046ed8780a601a8171da0197344dbf144f9615f805fc041f6403a7607072030724f747ddc3adb8db7cdf5157e0c8f840b01abc201507bc052f016b803bc01fe00cfa605cf6c1a48109cc1a49a20fc0e5e0567840078f0805447fc016b803bc01fe00cfa605cf6c1a48109cc1a49a20fc051e09472591347bfb7a9685f4292591017bce024bce22890453ce95ee8077e430193808fe02221b6f95254923adb8db6c030725534cf63134cf0cdb3014390db718036e35272ae3aba5e05e9e2924013fb2042bf2059fcf9bc8047cf611bf6075f00779680d1df27c9f2603b77c980b5d980bddb3b87802078c027fe4061762818140bfd5e8027c033e013f86bbd8519cfdfec47012a268403979cd5027381b5db3d37601df908017e4133e4b22017fa353d97803fe600d872d804d33eaf846fdb01c7c01de5a03477c9f27c980a5df27c9f2b1d6602f76cee1e0089d804ff065570008c804ae022b200f9f8f51405de4aa4c45189a67866d9809de2b2461b6b9571d5d2f02f4f1492009fc1fbe95a9d2b00015e03ef7c020f834fad8042e9326a0af23c4a96c7d09d3a6cdd619ba64b3bad09645ebababc06ef01c7807dc800cafd514d4f525b8b447f 0x26a926012553251524aa23ee2345227521a82162212720a220551f5c1f121dda1cfc1c7c1bd81b881aa51998190a18b3187917b4175916e6164b15d9155414e7140113bc131812a0123111de118810ea10760fe50f370e980e320d150c720c0d0b630b040a570a10095a07cc076e067505f405b2052404c30460035a01f700810000
def eyX: kD := .palette 14060 64 P8Digits.n16 0x4874480f4770463145f242d63fd23f4e3ec53e593b5a3aba3a2436d1360e35ad3514336232f332b3324d2f0c2b6d2a9029b72931288e28562833277c24fd2357220f211620751f661e0b1b5a18b01823167a158f1502148a13d2133c127610a9103b0e740ddc0d8c0bc90b7609900933082407d006320424032a01a60099003a0000
def eyY: kD := .palette 14124 64 P8Digits.n13 0x60285de15d3a5c775c3c5bc05b9d5adb594857b35606557b530650a04e524ddc4b9e4b1d49b247de4598442042cb421a408b40093eb93bee399c3880385037523536334f326f2f582b9e2851268325c9254621991df21dcf1d671d061987161a150d146412e41293117910bc0d970a84096c089b0878056503b502ca029a02230000
def eyZ: kD := .palette 14188 64 P8Digits.n15 0x4cfe4c3e4b39487f4830473046b6460745e644ed44b343a6437b430141f6414340853fbf3ea63bd23b7d3adb387438163574330f30ac304b2ffe2f092cd82aa92a552a0428da28882825278e26aa25f92528247423eb22c121bd1fdd1e781d7a1cee1ba31915164315fe141611a30f0d0c840a0d076a06a5040801c5012a00790000
def ez0: kD := .palette 14252 64 P8Digits.n12 0x680767a0675466c2630762af624561ad5e5b5a7c5a5259a955c0548c524a4e744a9649c84601445443e2402e3c8c39ac35e835573492344032f830d32fb52f7a2ed92e782abb2702260d22d01e121dd41a06195a166e15f41562137713121251117a10c90f650f1e0db20c280af309c9083d06b2065803f903ce019a007400300000
def ez1: kD := .palette 14316 64 0x10553b405afdc02672399ce7389a01b7223e8d04bf450d444074cbe045f82bbc969284af864fc164e4762b7a90992003e88510882b7c097e4e2b511df6c084d81696b50c1f28851852a8db55f1301a3d00adcb22474c7400fbc71501e3ba03a396449a7e1b8f240e4ec403076908243e1bdf014bf26b3f484d81696b4032e492d2112809f0103da00bfbd800cbc83eb0125c93f4078e01b764ad9ba6c057724224cea1c041f800cbfa1000e6ed0e080cde738d3a8cff2d357536fab38e09d1de2007f9c1f79f175a0aaed421d5c09271598085cd3499904930938089c1f8e029764d8a01c2ceec076ecfe8e924403bf5671c13a3bc400ff383ef3e2eb4155da843ab8124e28099cd34a8249849c044e0fc7014bb26c500e14d7a0603b767f376924403bf09a7b41fee4b111503859ddd3a602f774cfdaed803fc04ef8074f02afd0ceeb0099d9dd6775a86601980bddb10feace38274778801ff7b6b83ef3e2ea01f7ee4b081001b7004b10099cd34a82497b1c04ce02270493c8c06ef1b60297014bb26c79ae84b7a000efc03eedf1240baed0753f535749fdf40447e808044e03b702bbc8eec9c4446da5d1b78327de8db62446db1306d9be8c2c5fafceb694013e00bf0097e3039f818feaec28055dabb0a0140307621fc186f06d0245a61d48d51c0e8e84afa065efa0bdf8e51a9db00cfe7105efc728d4ed8067fcd814bd50573d281e016f01ebab00f7e03c7018393458f804be808ae41f58092e49fa03c700dbb256cdd3602bb921126750e020f84016f0213f403df80f1c060e4d163ff5f0169c0aeed454c816dc908933a870107fa80a1d8027cd4130e5125268d5f2081c5e346804c79d4497601dfb65e05b78081c9a2cfc820d5d4dbec049e40265e946f20835608776d28ff0aac524d44001de79b028a6698469f0502488c7b892ab111a340b08e2008aed00fb933c7faa95562926a2000efc13bcd8145334c234f828124463dc4956ec68d02c2388022bb403ee4cf1fe114f562acaae04ad1932aa6040006fd14cd30bebe0a1189118f712554ad1a0584700e5c75a025706ef9f41c4f7e05a74163fd6012f812de81a4f0669d62b349fe70363815dd88084e4060ed25a1349f93e75b006f8057d804bf00b5e6025013bb0163f15629501bbb468044770014bb0803cba7f001079e6c0444844066e4042e491d8d0809dc0e0ed9da7808641e3080fd10ff0010798000df80889c30a4066f4c042e491d8d0e007aee0029767ad9d538077f6b3a41ab043bb6947f6403a7bb00c8f39d388a46e77402e3d11fec829692201dfb59d004fe080dacd33cae9d301fbd334c9249a649e9834e8ba0323924694f053fe5016414b49100efdace8027f0406d6699e574e980bdc2d334c9249a649e9834e8ba0323924694f053fe5016252d34a01dfb59d004fb36e299e574e980a7c02bf4d6d249a649e98344ba032392673bfca031cc4705c2ff4203b3808ddadeb0240c0f74078efd576e8029e02914b49100efdace8027d9b59a6795d3a603f7a669924934c93d3069d17406472489b7c14fe0357829ff280be252d0500efb359d004fb36e299e574e980bdc2d35b49269d334fa629d12e8098e112673bfca02f894b491a00c7ded4e8027d9b59a6795d3a602f70b4cd3249269b4f1069d174064724885dc19ce038806aed0163c06ff9405a314b0e00efdace8027d91533cae9d300ef8077dba32af8f777753eee8e251a251a712e70191c9339dfe501a1f12969234018fbda9d004fb36b34cf2ba74c05ee16b14c9249a6d3c41a745d0191c922177067380e201abb4058f01bf600031ab926fa9808cd22d950087ded43eb6f8bc7336cd564bee8d4cf747ddd1f478277a3ac532d2da6d5e74e10e9b36d86c0198099cb2a0438ec046e01c70233b723eacdb6c74072fac050ee36ab4060edb62a2702c3c016bbe03938115e317dbb0173b038b8125dc6843fc1000002fd16131f20e1700e3b8477f201345818fe009bf1c5807dbe002decb89ea7c94a948077ed674013ecdae9d3a7cae9d301fbd334c9249a6d2d34e8ba032392673be95501252a5201dfb59d004fb36ba74e9f2ba74c07ef4cd3249269b4b4d3a2e80c8e491347c4d5d2aa032e8487c07de480c1c97fb7c94a948077ed674013ecdae9d3a7cae9d301fbd334c9249a6d2d34e8ba032392447ee04976221b0011bb5f2b209a06fe95501ba4a54a402beadace8027d9b5d3a74f95d3a602f70b4cd33189269b4b4d3a2e80c8e491147805bc0fef4174046f7795b009805ae4f445ae95b65fca00af20e1521894b491a0087ab6b3a009f66d6699e574e980bddad4cd3249269b4b4d3a2e80c8e4911fb8299c046fd60e3fca02d816bd5754d780f3e28ff8c045f0887c58167e073e0212df031fb019f981ec8d2f007de463b1e1f2b3c108040e588bf53c01fe01af8261dd00a1e4696300fbc8c76300fbb3350207ba6274fd4f007fa280 0x37693695364c35d9358935313337324131bd31982ff12e4d2d8d2cde2b0f293728a7282127d32786274226cc25e4256a24db246d240423bb23922355231621f020ba1f101dee1d1a1c581c1e1b1e1ad51a4a190517b9168a15ba14601326119710390ea20b2a0ad10a47092107ea078f05fd0408028a02580235020401da00e00000
def ez2: kD := .palette 14380 64 0x5b388004ee02df037fd18fc06df4a02c7037fd18fc046e013f80adc28c803fe5d00b9c80f1c04aff48065c86d5061c027f015b850013e03472c066e4060ed012bfd74cc086d4fd5c046e013f80d1cb037f8177db3fa7011b804ff1fd834067e017f024392c4047fa32bc0e3fc08a70a1482fb280083e140617008f93824924c4a89249249ed1d919f6d9008fe0341e8cef2c01f134366fb04ef7004fd21d8011f2f07a5d37c425842d1b89ee24f74c774ee3ce3468d096804d7ea743762f780b9e58013fca015f6f8c0359d0a900a3e83d6b7d403a25cdf61be753ef466879b43027638c437cdcdf36f92e6f8053347070da4dab4369368adfa0229e9045dc2c20c89b1423d3fe38095d9ad16f89203972d249683d9db6c040edb6ab6e22aff010df08060e934660127fd007fb4b4b40a8ede2004d17f59696b5a916caa5568c7d8f2c509938037e8017e029f480d7f75b44b6e927eb49bbf4923237071bb11e09d094e02576012f8037e8017e09f7644b7149242248c8dc1c6ec478274253beac025f09138037f04e2013eec40227e6ce25a343d0011bbe566757067b8b91c206f00e4e83af006fdd009fc01be010f04fbf52dc524908923167ba0d776b13f3bd8a43e33b01d0c804bc2a43a037f26854036e4e19b24b367ba63abb8f39ce34ee248081dfd7f580e1c72ae2a87067b8b91c206f00e4e83af006fdd009fe3020785495ba0bd7a3e3daadd7d8000af6c804bc2a4066f011b9386849687ba63a2b089cdb7d3b89743167ba0d776c013c02be020f870fee835ddac4fcef628519f0500f3f9101cbc90333926881f0b8f72500c7854876005fd808ddb11202e7e98eaee3ce3468d0927b4762f780b9ed80b8e06a724074edb802336d0924059f3f2f6020f8a85dfd7f599d5c19ee2e47081bc48c0303a0c9c80035e013fba74cd02e0cf717238415e003c7ea5054ed90006bd804be28f77c9fd7f5a3f1d617f6c042704239203a76dc0139b6d3b89341f76020f842dc036e7ba8045e152552805fd808dd80f1c068fd31d3bb8f38d1a34e238f6eec5ef0173c2f3f0177fcd802343d0011bbe566757067b8b91c206f00e4e83af006fdd009fc2bfe039724d6081c9da5916b50ade0387ba74c05eecca2e0cf717238325c078f001e3f5282a76c80035ec025fa2e9eea0117854ad4023e017f602377020042e95a0197e98e9ddc79c68d1a7100337017bb3abb81e1d7bae009fbd0bccdcc00bfbe0207854818ae019f8185117e0b8f8e0199e7e9fca8c01338073c032e064f38a493c4463adb466c08ae643701e3c027bd00347200bf0517f3e56bfbf00df806bff7aecc74e019796e500bfb011bb00db80c1daaf2e98e85adb68cdb4e01e380bdd9d5dc0f0ebdd7004fde85e66e6005fe8278f00ba85d57bde41dcdddcca803be147f080a5e07cf6964496a23be0e3774e980bdd9945c19ee2e47064b80f1e0c9a5bd4a0a9db2000d7b0097d5f0ee371802fed40d877ceec1f300f9dd6775a866019808dc8e7f7aaf7bd8b0357536fe2803efcaca02376b5c17603ba490ab1c15629c685a0146895334e9883df3f7736c27c70b03b7cdba43bfe0040f69bad800cbd5007780f5c044ed8013f6ad0e090e009de738fa71597c263e12e7657bb9b6836026787b05b0e0d9743178081e068fb5c17bf79dd2484de09a48121e99a65a040f3c678fa5d0efe0277a500f7daf2b2808ddad401ff01e1ad09bc1562738d0b00f1e99a2c40cc5c1d4e62e7097bb6da02276f9b7403378da0e9d970019f65b4dd6c0065ea803bc07ae030fb568704066f39c7d38d2ef01fee01b7abadf7b9b64bcd8099e1ec16c38365d0c5e0207b4083f6b82f7ef3fb1a34687b1a34e2d24924084e4924c2836e027fc48126e03b77cc03eecc03e776aeb50cc0330103909915f8fc658e003bc155e03c72c44814dd998dde0329e867ca866019856eeb50cc033629f8081f00a5eadae0bdfac05e7e2380c6ee99a1cb8083f12049bc3ad3e601f766afd7ceed5d6a198066020721322bf1f8cb12026b8119e1d69f300fbb357ebe70bad43300cc040e426457e3f1968087f8211c0baec8b5a013f6549a42ea03c75ec7b265a0325ec16fec68701e3dc48126f0ea79808ddaade776b941f2b0103909915f8fc6507d7850114fd7a967881678e6ab3c70eb2bce3300cc697e8f0f00bfc65000faf9cd2c118fd5ad696c0b2acab2a00bf652cab1540b4ec0cf6506d7f50aef37d420183b08fc040f07cfb9cd2c118fd5ad6969832acab2a5a59562a8169faafa3d95a94065f6bdf60407824b43d8d1a71696926e8065c038e49249c65c0f0e072717eb8179d91301bddc683a74a132c3f3e49021bfd2d24b7a909039f40081fc820fe08a7029ba4d082009f802bcb4b5b8a1203be80173f90643d815fd1c0e03c7 0x35fb359135343475339c332a32af326c31b931752ff62d9d2be12abc29e528a327ee260f25bb246424142399229221e82120206620111f701e471d471cc01be11a4419de1994183e16bf163e15d614e314ae13ea13c8125d10ce0fe80e400cc40be80b190a0a096e089a07bb070906bb05fd0515043903c902fb018f010e004f0000
def ez3: kD := .palette 14444 64 0x40dfe059784009cf0080f0ebf6fd0121c262eda74f93a7c4bdef202dddcca803bf4026704eb8037c025e528d1a34249e975459f908033e155004f8037e014fe050103b43d32334f4ba020bb146bc3bbe49c5240f6fdc49024b701f3a407f77cc062ec7b02c0233d0048187013ba48b33bfa129db011bb6e611611df01d3b2407f77cc062ec92523e2d23e49f3bacc03e6153a74e73fae9a127fc7a024f04f78037c049ed195202272e8082f418ff406bb8037c05dec40477a0c7c2aa1a097f24d23fe0c8f8750a1080453ff684a7c162e13428400a8ec337602570097c044e02572d031f9202878d1a340b47dfd5437e0089e004be051786289211201c78e623a2595a3fb80b7e009f029fd25006f92406afd60141a8fb8a01419768087e179f005780afcb41b0e5ad645b3e4ff50187e0008fa2fd3182261d52318f71ee2db9cd424db8e360002679f4b90e80027f2100dbc74033f0800bfcd490183901e3a2835b408f80a1c969690603969693408f808fc14ae480c1c9a3e7d9164012f8017a04844927946621a4f13ec5006cf0d4277a0041f1d0187e0007fc45038ba4aa5dc7b8b9003eee746d422721d0004fec8025f80023e05ef0273b90040f52808bf3e6f016fc050ec013e6a0687018392554a4d1abe0607e4ea6cf7c5c803ee6b08073c074e5d13d5d3202f7279009dd904d9f87e10159ee4542a95459f8ed3fbd808dd804bf080acf7261c3d66db3743870107e00aef7261c1d6f9b6cdf5079f96e804fe05d744c0c1f31c7b261c0313d059c05bf668f10c8c13a969d33aba00ef97b035bdba699e5745d12d2d259d164d629d16d89a64c080bbc65de03d792149ffa07d70183a2bbd1a00addd1a4804efd1f449a4aa93fd3db5451c7d6bea66886f36ce9586aacbd80dd45ed095711d75cc4a518aa5a57d64d5dac536b017268035bd6d01cbceb3c042f6d19b4c000af0113b4041e6b3bc01cf4953d2493dc1639dd89769a572310e1e6fb9a55327a01f7ac05641213a74e98acddc8835780175f886a081e99602d4d5904104e085780062f74e99014bbfadfcff4780c7e040f022bc80eb895c010bbe570747f095fc5ae492512491568c067f7f97c00af8037c027f668e0004fbe3827682eaa10019f2f6a74013e6b7b74d338e558a25aeb144b3a2c9ac1a2db369ba2f91017b8119c8b89c07af2425be8dd681d9c10ae0657269e2b5fa9e028b694700027df4670303c000bfa6b2c1597a4001ffc54c25c5400dbc7399c9ddcd39b6e61c570db8cab6df391cec4a7ce560b469c0197a74e916282c60b10fb8309c04ee0237205c7006f9f03d06ae009fc1cca00dfb5818b584f3c0a0e07c785c780b5ed80261e738d3807af3b13a12171f092f8065c0fee02e789421c3d8d0858d028159db66cf5f136fca7005fb6752009fe171edfaad18db220d019f9025024392c402277f5b00a6eaa86ae020f8193c076ec8119f16002176c032e025774e980c1e98c65c2033bfd08233e152f0633c0280191f8f00cdc1e1e165f09c38e924964d27ea700efda804fe047f6b67c2cbe11970103a22492c9a4fd1e01f700cbe0329e86775804ceceeb3bad43300cc05eed84dfc5a0ad81ad742060f010bcee202e77261b71cebb39c69dc49a1038083f089c40037e8017e48097e5ed0047ef70035769294495259b0113b3f5be00e8b022bb092f888fc10ae13ff1117815dc70afc8cc778e0bc424d9600dfa005f827dd912dc52490892152f153fb4269e135f058b85d4b603b87e4663b006f90087b0097c01bf400bf04fbb225b8a49211242a5e1d0f06bbb4e66fc8cc7600df2010f6012fb7180b5c80b5e18026ba53b14424f01428aae02dfc1ae994025ecfec65004f803be22c0a001be69d3bacf3a74fa25128d1a3468d19ce2e31ac1ae66fa319ce316da34630058e031711d38405e700bde09cf6a0217c3887400df007fbfb194013e00ef96b205000df34e9f2ba74f9ad8fa3468d1a339c5c635835cd3a319d28b6d1a31802c7603a724837ff0137f48104e02d79dd007cf3804ae901e1e0fc470137cb200eff4200dde025768131c2a20fc2b7c43a601c77c400ef96b3b40063c84e9d3ea011f468cdf32df37261c976096383a6d9be6df3a6df00a5d80e9c920e6f094fa4c902c5fba00b9e1c02b703e3c1f88e010f3db8c039e00ff89486a009f800cf96b205000df248401b76c7c634e71a73738b8c6b06b9a74e6674ac54e739f473850ce10209c090e05d76e5c56b6037f718073c01ff12928800cf88b028006f924200dbc1b399ac5d35835cd3a7333a533cba5065c055f0943a442202af9ca026f74c8eb78b175a03079d4052ef93014bb33e3fba02a78113c9047f8087c0d4e69d373c6f9089082f28121c9644b4046efb0df00a65b50d5c041f015b85076600b3e0727204a7a0a7dfd7c9d36f20a09b72d6b528e009cdb69d43476020f 0x36df367435da35443369331632163174310f30ce2ffb2f782f3a2eaa2df22d782c692bc02b602b0f2a3d296628bb283e2811274726fc26ba264b25c6254123d9230921911f8b1f071e5b1dcd1c201ba818e4188e171316e91630144e142b139f12f9121a104e0f0b0e040d600b6008fb0883065404710339025401cc011d00ab0000
def ez4: kD := .palette 14508 64 0x1ba176700db80f3d81b4f200e803f9ab208121d808be0f8edc5a5a9305ec0bd3834d1002fc025e00cfa9d9da0015ec961c12a0103b5521ba246353ee91b0e423a4800fbb3c53a010bd46ab056c1ca38bbdc700e0e770273a163c827401fe00cfc000bfc6022f45c3e2c07ae7a90603ba74c925b3e4899b09dd3b645f104ef00cbc043f807401dfd8a0ec0165c925a04d766e9d3a748b01588c51390f6807bd917c4104e8115d17921d0077f75c0329da127ed1cac40eaafdfba8175d0b3e01ef645ce80607c096f404ced07539629d47b163841082f4026ba5248011bbfaf963223624d74c7400df36d9be01ab9201b71d244ea1ce0041fa02c7a2e04b7b4fe7c0023f0097d9089d00cde1802bbf4c74212c5685d1f750107c5d3f0f4f20ba020f8451dbe21d3364ae9d0958033c033fcbd404cfdddd38023e010f34e9d3ac500724a6dc45fd2f9174759dab900d7c244ee99b2574c8d4880172f501339344068f58a00e46e736e22fe96da2d524224cea5c041f6f88645b20067a2c300577e98e80318ac03fe338f07c3bff3c8005bfc1800b1e8b812ded3f9f0008fc025f492aba922290083da28047ef7182c02076012bb5280009fea5ad892c233c55411334e24f1b6070701e3af75dc04560150097d1100027d244520107b45008fdee3058040ec02576802fc013fd4b58115e119e2aa0899b3a07701158054025f4440009f491148041ef050047ef7182c02076012bb4017e009fea5ac08af08cf155044cd9d03b808ac02a012fb482740a9ec032e03cf023fd225cf5151104e9491148041ed14023f7b8c166609804aed005f8027f15a046784678aa82acab36740ee022b6ca30025f643601ffb013f95582014b9200bf00f7b480cddb70032ecdb36cf14e9d54156559b016d3905a3bff3c029edd0033e03005fc86c7002bf00fbb4aecbd49880bdc038f0068e4901839010baacf8a002f7151b83b1c074f057ef01c8e60be9d838ddb91b8038767fef55b16d80e4e061f0147a125e335b3d6c046ebdef202dc4035fa02b7c45c096f69fcf80047e012fd00cfc046f117025bda7f3e0011f804bf4056f88b82ecbd05cfd113f0008fc025fa019f808de22e04b7a0ad76d115f0008fc025fa01401bf011bc45c000ff02f3ce48080ede5ac5007dd9b666e8780de78cc27f0077e110033f392b3601f7c4aee002f3b7c950047c053ede56d29b007dd9b666e8780de78cc27f0077e110033e59b2501e781b3db718d100fb9269272006f9b6f9bee248d69c0d8e480f1c078efc0f00a7b0107db012fc0dfe4e2924023e018f345df90363920307680c1dafc0f00db806dedba8073c0f5fdddd004afddd1f47d1b84383adb98ea1bb96019f8093d9360a2f805483f80e7fa006be2281e1c046e0197e4fa85446fc8c067e023788b82ecbd0363c0078ec1e74133e0011f804bf44108063e019f02a38067cd420a0d259b00bddf27cac5bae0b6781f7b168d40a3f81802be08a70a005077f5d3fad7407fd6080432290087f050047ef70937754ba0089ccbaf9124b408ce899e12015b9a41c0c7e09ef6c074ec638e8c07702f70d22150097c046f25a81e1d37ceb12fcec002c7a2e04b7ab817492e6f80047e012fa5494b2005fcc149780bcf58a0213e28053342d07050b8179e0c4d1ad00e3c303b43a129da47175804bf3b000b1e8b82ecbd5c0b84cde1028207c0023f0097da76010c8a4021f459d6cbdc24ddd52e802874af9124b40b4ecc078e6907031f827bdb01d3b110b82fdf160d26005e7302e2c3fa3b817b86910a804be8b008ea90087e5aceb65ee126eea97401139b5004fbe4492dfb80243b3c00d5cd20e063f04f7b603a76221705fbe2c1a4c00bce605c587f47702f70d22150097dac630033c05ae009f6020398c0207482843890413dc4884191628c02079e7fd9148043f00c300637a00c808ddb482a668046ee9d3a74cfd74e7a6eee8083e03e7024bc0b5135a5a1050841ad48b63421613d8d1005f0050f2100c7fe81f1cd4078e4060e49a1d3a74e99fae9d007e0d670203b4040f2816e3f0235e30263b7003917ece01afbb6a41090bc4a1005fec0f5e48047c031e49018380addfd74dbf5d01fe03378600c6fd0848db0ed74209a03972422514873894690c91a636a98d858a98dc44d8111c95fb3b00fb803bf43a90087f8d401ff8300517e977a118ec7d2497f61d1d638087ea20f04cb90103b5940924b588050f1a0554038f1a1ff9dce8027cb00cfc043e015f02d7c70042ed2692493ca38952f090f8265c8081dad2d812496e2b4050f1a0554038f1a200bf168a02ef48043e8a00ff97b84b1c584bb152c0925a05a7ac51ac5d2f501ff827bdb011384c638e8c0770115a442a012fd62915dad0d803efd30507d00ffe1b8f718e0b898e32903c24dc631a46dd3a66ca4dc68ccdb694900a74e9d629d10ddc58568bb2301df56012fce811dc03de4924924180e493021160afc75a79edd009fe061f8629a59100e3c73010115c8a7dd41405af46c27a0b2ac03d7451808db010bca236c046dc206068197bbe4174041f86289211201c78e6020273d628abde119f046384d028bc63adb4adb4b02b6c75b70818164be6700fb803be0647bb801a0f52a803eecdb3014519f0db7c06f3c6613f803bf088019f0323ddc00d07a95401f766d980a28cf86dbe0379e3309fc01df84b400cf805fd94132e0d4766d9b66d9b66eaeb3e22757e035ff0812fc059ec58b19566d9b3d6cf4b5ef780a7c019f00bfb28265c19cecdb36cdb36cdb375759f11851e0179c032ec9a07238081e3775b7c69826e00cf 0x3ef53e703e2c3be03baf3b1c39f638ec386f373d36cf35f03483335932793201306f2f0d2da82d2b2bc92a3b287a27c5275426d2264d25b5248a2352221b21a4212a2058200c1f7c1eba1dcf1d341b8f1b3c1aac195e18b316d214cf13d312da120d115a10890fba0e560c9b0b4209c807fc0777074205c1046a03810294013d0000
end j8
end
section
def P8.y43 : Nat := 0x46487560890dad5141959a2832b145065608a0cad5131958a2632b44446566888cac511195822232b44406560890bad51017594182ab203055654609aca0c13581261ab02483568c785ac18f0b58d1c0eb10341d614603ac40c0759d140eb1a281d630503acd0a07598140eb10281d674283ace8e0558d1006b301c05660300ac16015382902a701a054e0209a9c0291539a2a63074c21e98213c33a9bfd9f037fb3e69fee7c13fdcfa9bb99f36fef3e89ece7cd9d8cf903309f365613e2cac27cc1584f882b09f203613e708827cc1104f901209f181413e202827cd9084f982109f101213e0b66812cd01d9a02b34d992cc82c9a04934072680a4d32649320ae6811cd0e64154d0229a0533419905134082681322b7ed7d55fdaf814705f408e0be011c17ca3f7af847ef5f087dcbe40fb97c41f72fbee5e40840be282817c88842f8a0885f05ab4095680ead0155a6ac9564162d0245a038b4051698b20ad6811ad01b5a026b4b591ac82a5a044b40a56810ad0195a050b4081680c2d00bfe1f40ffc3e01ff87ccfbe8f91f7d1f23bfa3e277f47d23f78f947ef1f08fde3eb60407c28280f82d1a04a3407469a320b068120d01c1a02834c1920c82b1a0463406c696320a868110d01a1a50c8291a042340a0680c0d206439291ee52454a4e5948c92928a52414a472949a129302522f4247b8491509126121cc24a88496f092521232424b2849450920a1268c24c18480f05039122ea245c448d489225123ca24384488e892911271224094280885342428aa143922870450e5099c213383267244ce0899c813590267104ce26aaa4965491c69238524b2848e3092c6123832472448e2892c11238924b1248e0491c81238824b12055227144562889ca9038d2070a40e0c81c5103822071240e2082ca8f5951e71a3ce5079c60f58c1e7083d60c79c10f5821e7023ce207ac3d51e08a38e1071c98e5921c7223964471c40e3871a28d3841a7263564c69c50d3911ab2234e2069c34d1461c20c39318b2630e4862c90c38a18b1430e0861c88c5911871030e186aa2ce3059c98b593167222d64459c48b3881670b055147262964851c88a38914b2624e4449c68838c107262164c41c88838810b1020e343ac6873850e7281ce4c39c9073820eb221ce243ac8073950c70818e4c31c1865920c7041964432c8863890cb021964031c1813429c6053930a72414e082ac8853810ab2014e3421c6043930871010e5419c28339406b280ce4c1ac983383067040ce2419c803581aa0c15411c282394047080962c11c50258a0471208e2012c0813409c28138c02b1804e100ac98158b0272204e200aca80394007260162c01c8805910071200e2002c
end
section
def P8.y44 : Nat := 0x38488d650911acc92235ab263eb464c7d6a498fac4131f58b263ab40486d64090dac40f1b58a2632b104c656a098aad5901559a2426b30484d668709acc0e13590121eb504c35670885ac2110b59c2016b08402d650785ad60d0b59c1a16b28342d630685aca0a0b5992412b1064783ace8a07593220ab1644156a4882ad091055a3200ab063c15688482ac88905581120ab161015628182ac593035882606b30480d644481ac089035830e06b4a1405688280ad085015a00a02b082a14e104c29c0603338040767069004e0c2109c0a42138148127023104e046049cc2931be759f4be1f3e3573e7d2a024f992049f222093e2c2127c48424f8159a6cc8149a64c82b9a03734b991cc82a9a0453406a68094d2a645320a6680ccd26643320a2680c4d0109a44c8264c7bf2fa0dfe5f21bfcbe237f97d177dafa2e385f24762be60cc17c81982f982b05f45850be890817cc1102f941205f24240be404817c40482f82d5a04ab4075680aad3564ab20b168122d01c5a028b4c5922c81b5a026b4b591ac81a5a52c8195a022b4959050b408168082d0164c77f0fa0dfe1f21bfc3e237f87c06ff0fa1f7d1f305603e486c07c66f78f901201f181403e850207c168d0251a03a3405469a3251905834090680e0d0141a60c9064158d01b1a02634b1918c81a1a02434a1903234044680c0d2064dd291f6520eca4da9481529062520bca4e69488b290d65231ca4729498129282520ec241c84855091261214424b7849cb0924e1251424828485c89079122ea243d448b8890ed1244a2479448708925d1223a24a6449488934d1241a24e2449c28938112022140c53099c213393267244ce449ac893389267024ce2669a48e5091c992593247164962c91c19239224b144962891c11238924b1248e0491c48d2409a44e288ac1113912271244e048ac6903852072840e4882c510582207224162481c09058d1e7283d65079c60f58c1e7263ce2c7ac58f3831e7223ce247ac48f3811eb203ce1e69a38e5071c58e3831c7243962872c10e3891cb1238e0472c2101a70d3551871630e4861c10c3811870c355167162ce4859c50b382167022ce166a628e0c51c08a3901472a24e5049c20938b12714256084ac0893901271620e4841c508381107061ce0839c4873900e7101ce0e68618e0831c4863900c7281565029c60558c0a7081561029c1853820a7221564429c4853830870410e0c19c1033900670a08e3011c202584047260962c11c1825830471408e0812c10239104b2208e2411c0825810471008e0408a04e5009c20138302b0604e080ac8815910271204e040ac081388027015440072600e0c01c
end
section
def P8.y46 : Nat := 0x2654856a0b0fac6961d5852c3ab34546d60878daca1519590262eb104c5d6a0a09ad014135942626b304c4d650689ac80d1359c2622b384045604808acc10115aa1c22b5838356ac706ad50e0d5a91c1ab464425664804ad50e095a91212b061c2560c284acc96075a1120eb5438156a0702ac109035ac1c02b5638056a8700ad40e01584278a706900ce0c4119c184233830066705208ce086059c1003b380c0367306cc052049c06411380c0627013024e020549c04039399efd9f35cf33e679e67c567ccf89cf99f578e33e0f1c67d5638cfa9c719f598433eb20827c49464f9218a9f143153e688227c88844f8a0889f0a0913e6ca1a7d2200cf8259a03b3405669b32599039340526993208e680dcd0139a5cc8229a02534299043340666808cd0664144d0189a0213489904c98efe5f11dfcbe739b97cc7372fabc665f57040be6c8817c60502fadc4e5f06088be0b56812ad01d5a02ab4d592ac8145a036b404d696b20a968112d01a5a024b4a59032b4045692b263df87c4fde8faafbb1f103603e73dbc7cc7370f90d6e1f385423e504807cefaf8fadc4e1f5189c3e870307d54250f82d1a04a34074680a8d3464a320b068120d01c1a60c9064118d01b1a02634b1918c81a1a02434a1910c8211a0323404469232119040340406903201956ca47d9483b290ae5274ca43594965292c25206c946e849970902e1274c24d7849cd092061268424b0848d6890ed126aa24d3449c489381126848a59630b1c2163932c70659648b1c5163952ab1854e4caac99538b2ab2455644aac4955892a72054e4ca1c9143912871435526b284ce2c99c193392267144ce0899c89338926b124ce0499c4cd5492c61238b24b1648e0c92c19239224b1448e0892c11239124b124960491c48d240a644e0889c0913902271044e226a840e4c82c5905822070240e4082c8103941eb183ce2c79c10f3811e7203ce2079ca8e5951c71a3963471c28e5851c70638e2871c08e3901c70e3551ab2834e0c69c08d3901a71a30e5061c18c3921870230e186862ce4859c08b3901671a28e0c51c90a3811471028e1468a24e3049c2095841270624e0849c48939012b2024e204ac4093849a2413441c28838410b0820e0c41c8885911071220e0442c4083841a6873940e7081ce0c39c1073910e7073500c71a14e1029c1853820a72214e0a6aa1161021c98458308b0610e4422c884389087021160421c80439506b080ce4c1ac58358b067240d62819c103582067020d60419c403381822023810470804e2c0ac0813900270a00e4401c
end
section
def P8.y4b : Nat := 0x1196235a12c46b44488d608911ac116215a92e3ab325c75644b8eac0971d5a12a3ab325475644a8eac0951d5a1283ab22507568498ead1161b5a32436b445865684b0cad192175822822b024845604b07ac60e0d5881c1ab1a382d630705ac58e095881c12b3a341d630683aca9105590100ab302c0d660401ac1802d382901a70440b4e086069c0601d380981a710f4c20213c13a9fbd9f02ffb3eaaee67d13dccf9b3b19f267633e2cec67c40d84f992209f282413e4c4827c90904f911209f202413e202827d54044fa24089f428113e0b66812cd01d9a02b34d992cc82c9a04934072689320ae6811cd01b9a02734b991cc82a9a14c8289a04134099017fcbe2fbdd7d64102fa44205f40840be444117c16ad0255a03ab405569ab2559048b40516811ad02a5a044b406968092d29644b20856900105a217fc3e22ff87d03ff0f807fe1f33dfa3e0a1c07d44380f808701f590403e910807d02100f840601f0c03c64a307c50440f82d1a04a34074680a8d3464a320b068120d01c1a02834c190563408c680d8d0131a18c82a1a04434048684320a468108d0101a054a4b79488d290da52594a40b928dd0917a1206c248c84991092a2126bc24b7849cb0924e1259424d1849a1090b912072246b448d4890e1126aa24c5449a1210550b9c0973952cb2a58e50b2ca1638c2cb1858e10b1c1963822c70258e40b2c41658b1aa953812a72a51654a1c69458d2870a50e2ca1c0943882872a4ce2c99c1133812672a4965491c69238524b2848e3091c21259324b1648e0c91c112381247204962092c4952408a44e3089c99159222b2444e4489c44d1481c610393207244162068a3ce5079c98f3921eb243ce0879c3cd1471c20e3921cb2438e4472c88e3891cb1238e0472c08e3881c70a34e1069c98d3921ab2034e1461c20c3931872431618a8c345167082ce4c59c90b58a16b202ce1451c20a39214b2428e14a8a34d1271824e4c49c1895831272424e2849c8893901270a20e3041c9885931070620e4841c8883891072020e100aa1ce3039c9873830eb241d64039ca863830cb08482aca8438508b2810e1022c20439208b0410e4421c08438506b280d65019c20358b067240d6081ac103391067020d60419c803381aa0c15412ca8238504b280965011c60258404b0808e2c11c5023890470208e4011c095040aa04e140aca0138c027080562c09c18139202b0404e2409c081390027015550072800e4802c4005802a
end
section
def P8.y50 : Nat := 0x8478eac18f19599262eb564c4564c988ac593115832622b56484562c908ac591115832222b46404564c808ac590115832022b56384568c708ac4291e1ab202c35620585aca8a05588140ab1a1c15634302ac6850558a1602b102c0560d0129c18425382904a7041894e0801e9c0d025381144a70180d4e0209a9c0213539c4a630b4c4969883d308084f04e85ff67c5dfbcf923b19f147633e44ec67c49d8cf983309f305613e608827ca0904f931209f242413e444827c80904f8c0a09f141413e202827cc1084f951109f05b34096680ecd0159a6cc9664164d0249a0393405269932499400aa6900219a051340826813201ff97c04382fa04705f0a7bcbe60f797def2f204105f1a71cbe30e397cd9832f933065f1650cbe0b56812ad01d5a02ab4d59058b4091680e2d0145a62c916415ad0235a1ac82a5a044b4049694b2259052b40856808ad25642b267bf47d46180fa0c301f510403e810807d45cf0fad8101f408203e64c307cc9460f890841f05a34094680e8d0151a68c9464160d0241a03834050698324190563408c68098d2c646320a868110d01a1a02434a1910c8211a08c8101a3eca4bc94919293a6521cca4a294903291c652584a4a09495b092f2121542446849270920a1268424984492e892d91253224d5449c4890190a02214a1339326b064ce5092ca123842471648e0c91c512390247104962091c48d5489c29159422b2844e308ac99138b22b0644e488ac51138882a9038b2070a3ce5079c60f58c1e7163ce0c79c10f3811e7203ce207ac3cd4872c90e3911cb2238e1c69a34e3069c90d5921a7223564469c40d3869aa8c394187243164861c10c39118b2230e2061c30d180aa2ce1059c58b583167242d64859c50b59116b222ce245ac48b381167202ce3451c20a393147242964452c88a3881470a24e1049c98938b12b2424e284ac10939112712256044ac80938482288384107262164c41c58838310b0620e4841c8883881070a1ce1039c9873920e7141ce0839c8873900e70a18e1031c9065920c7221962031c2853840a72414e4429c4053950870a1165021c20458b0870610e2821c484581087101160808a0d61419ca0338406b160ce0c19c50338906b020ce201ac0c15411c68238504b0a08e5011c2025840471608e0c11c5023810472804e480ac5013950072800e4802c
end
section
def P8.y72 : Nat := 0x1498255a8303eb1460756a4c0eac5951d58b283ab5060656b0c08ad59811590141eb1a38356a0905acc120b5a01e16b303c2d640785ac40f0b5951c16b38382d6a0705ad00e0b5a01816b30302d640605ac40c0b5882212b081425608284ad498075850a0eb04141d614282ac185055820e06b42b4c4969883d301da602f4c8559909b31252620e4c05ff67c08304fa57df9f0afbf3e15b7a7c16cd0259a03b3405669b320b2680a4d02b9a027340aa68094d0299a023340a26825f7afa88205f1afbebe15f7d7cd1042f8255a03ab405569ab2559400ad6811ad0135a5ac8d64152d0225a052b408568142d0205a02ffa3e15f7c7d02080fa005834070680a0d306483281020050340d949192902a521cca4289488d2911652324a48294941290364a06c248c848170922a1214424188488b09192124142481849a1092c212054140e44898891291244a24974488e893111204a14054280885342443070660e08c1c8983903072a5ce10b9c1973822e7125ce2eaaa58e34b2c2163832c70458e04b1c5952c08a54e0ca9c5153902a70a50e0ca1c51438828b0a4ce5099c19338a267024ce4099c4c15091c1123812472048e2408a44e1089c9113902270a40e1081c91038a2072240e2081c28f3901e70f3478298e38b1cb1638e4871c10e3881c70e3470228d3841a70a30e4061c30d1808a2ce3059c58b392167022ce4059c2c11451c60a3851271824e1441c20838b1072420e2841c0883841a2013439ca0758c0e7261ce4839c8873890e7201d62039c1c13431c2863940cb0818e4c31c9063910c72a14e1429c1053900ab2014e2029c1550a6aa10e2c21c88438908b1210e4021c4045880870404406b160ce201ac0c15011c5023910472008e040aa04e5009ca8038d0070a00e5001c
end
end
end
