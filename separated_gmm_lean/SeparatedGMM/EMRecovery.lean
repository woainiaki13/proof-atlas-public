import SeparatedGMM.EMIteration
import SeparatedGMM.PopulationContraction
import SeparatedGMM.AffineReadout

/-! Public finite-sample schedule and accuracy of the observed spherical EM iteration. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.EMRecovery
open PhysicalPopulation ObservedEM EMSampling EMTransition EMIteration BasinInitialization
variable {k d : ℕ}

def iterations (d t : ℕ) := d*t
def units (d s t : ℕ) := 128*d*(factor d+1)*s*t*d
def samples (d k s R t : ℕ) := 100*k*(d+2)*(iterations d t+1)*(varCap d s R+1)*(units d s t)^2
def cutoff (d k s R t : ℕ) := 100*samples d k s R t*(iterations d t+1)*(d+2)^2
def squarings (d k s R t : ℕ) := precision d k s R (cutoff d k s R t) (units d s t)
def alpha (d t : ℕ) : ℝ := 1/(8*(t:ℝ)*d)
def level (d t j : ℕ) : ℝ := alpha d t + 1/(4*(2:ℝ)^j)

theorem budget_pos {d k s R t : ℕ} (hd : 0<d) (hk : 0<k) (hs : 0<s) (ht : 0<t) :
    0<units d s t ∧ 0<samples d k s R t ∧ 0<cutoff d k s R t := by
  have u : 0<units d s t := by dsimp [units]; positivity
  have n : 0<samples d k s R t := by dsimp [samples]; positivity
  exact ⟨u,n,by dsimp [cutoff]; positivity⟩

theorem population_input (p q : Parameters k d) {s R sep : ℕ} {D : ℝ} (hd : 1≤d)
    (ks : k≤s) (hs : 3≤s) (hR : 1≤R) (hc : separationConstant≤sep) (hp : p.Promised s R sep)
    (hD : 0≤D) (hD' : D≤1/2) (bas : InBasin p q D) : PopulationBound p q D := by
  intro i
  have h := true_moment_bounds p q hd ks hs hR hc hp hD hD' bas i
  have r (x : Point d) : raw p q i (.inl true) x = posterior q i x *
      ((∑ j,(x j-p.center i j)^2)/(p.scale i:ℝ)^2-d)/Real.sqrt d := by
    simp [raw,centerTest,radiusSq,z,div_pow,←Finset.sum_div,mul_div_assoc]
  exact ⟨by simpa [raw,centerTest,mass] using h.1,h.2.1,by simpa only [r,radial] using h.2.2⟩

theorem numeric {d k s R t : ℕ} (hd : 0<d) (hk : 0<k) (hs : 0<s) (ht : 0<t) :
    let U := units d s t
    let n := samples d k s R t
    let W := cutoff d k s R t
    let T := iterations d t
    (d:ℝ)*((factor d:ℝ)+1)/(U:ℝ) ≤ alpha d t/(16*s) ∧
    (k:ℝ)*(d+2)*varCap d s R/((n:ℝ)*(1/(U:ℝ))^2) + n*((d:ℝ)*(d+2)/(W:ℝ)^2) ≤
      2/(100*((T:ℝ)+1)) := by
  intro U n W T
  obtain ⟨hu,hn,hw⟩ := budget_pos (R:=R) hd hk hs ht
  have up : (0:ℝ)<U := by exact_mod_cast hu
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have wp : (0:ℝ)<W := by exact_mod_cast hw
  constructor
  · dsimp [U,units,alpha]; push_cast; field_simp; ring_nf; rfl
  · have nEq : (n:ℝ)=100*k*(d+2)*((T:ℝ)+1)*((varCap d s R:ℝ)+1)*(U:ℝ)^2 := by
      dsimp [n,samples,U,T]; push_cast; ring
    have wEq : (W:ℝ)=100*(n:ℝ)*((T:ℝ)+1)*(d+2)^2 := by dsimp [W,cutoff,n,T]; push_cast; ring
    have first : (k:ℝ)*(d+2)*varCap d s R/((n:ℝ)*(1/(U:ℝ))^2) ≤ 1/(100*((T:ℝ)+1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,nEq]
      field_simp; nlinarith [show (0:ℝ)≤100*k*(d+2)*((T:ℝ)+1) by positivity]
    have second : (n:ℝ)*((d:ℝ)*(d+2)/(W:ℝ)^2) ≤ 1/(100*((T:ℝ)+1)) := by
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      have w1 : (1:ℝ) ≤ W := by exact_mod_cast hw
      have sq := le_mul_of_one_le_right wp.le w1
      have a : (n:ℝ)*((d:ℝ)*(d+2))*(100*((T:ℝ)+1)) ≤ W := by
        rw [wEq]
        nlinarith [show (0:ℝ)≤n*(T:ℝ)*d by positivity,show (0:ℝ)≤n*d by positivity,
          show (0:ℝ)≤n*(T:ℝ) by positivity, np.le]
      nlinarith
    exact (add_le_add first second).trans_eq (by ring)

theorem level_bounds {d t : ℕ} (hd : 0<d) (ht : 0<t) (j : ℕ) :
    0≤level d t j ∧ level d t j + alpha d t ≤ 1/2 ∧
    (level d t j+alpha d t)/4 ≤ level d t (j+1) := by
  have dp : (1:ℝ)≤d := by exact_mod_cast hd
  have tp : (1:ℝ)≤t := by exact_mod_cast ht
  have a0 : 0≤alpha d t := by dsimp [alpha]; positivity
  have a1 : alpha d t ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [mul_le_mul tp dp zero_le_one (Nat.cast_nonneg t)]
  have pp : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
  have pp' : 0<(2:ℝ)^j := by positivity
  have a2 : 1/(4*(2:ℝ)^j) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold level
  refine ⟨by positivity,by linarith,?_⟩
  rw [pow_succ]; field_simp; nlinarith [mul_nonneg pp'.le a0]

theorem final_level {d t : ℕ} (hd : 0<d) (ht : 0<t) :
    level d t (iterations d t) ≤ 1/((t:ℝ)*d) := by
  have grow (b : ℕ) : b≤2^b := by
    induction b with
    | zero => simp
    | succ b ih => rw [pow_succ]; have := Nat.one_le_two_pow (n:=b); omega
  have e : (d:ℝ)*t ≤ 2^(iterations d t) := by exact_mod_cast grow (d*t)
  have v := one_div_le_one_div_of_le (show 0<(d:ℝ)*t by positivity) e
  dsimp [level,alpha]
  rw [show 1/(4*(2:ℝ)^iterations d t) = (1/(2:ℝ)^iterations d t)/4 by ring]
  apply (add_le_add_left (div_le_div_of_nonneg_right v (by norm_num : (0:ℝ)≤4)) _).trans
  field_simp; nlinarith [mul_pos (show 0<(t:ℝ) by positivity) (show 0<(d:ℝ) by positivity)]

def fitted (d k s R t : ℕ) (hk : 0<k) (hn : 0<samples d k s R t) (q : Parameters k d)
    (X : Fin (iterations d t) → Fin (samples d k s R t) → Point d) : Parameters k d :=
  run hk hn (squarings d k s R t) (iterations d t) q X

/-- A physical, fresh observed tape from a fixed aligned basin. -/
theorem aligned_failure (p q : Parameters k d) {s R sep t : ℕ}
    (hk : 0<k) (hd : 1≤d) (ks : k≤s) (hs : 3≤s) (hR : 1≤R) (ht : 1≤t)
    (hc : separationConstant≤sep) (hp : p.Promised s R sep) (bas : InBasin p q (1/4))
    (hn : 0<samples d k s R t) :
    (Sampling.tape (Empirical.batchLaw p.law (samples d k s R t)) (iterations d t)).real
      {X | ¬InBasin p (fitted d k s R t hk hn q X) (level d t (iterations d t))} ≤ 2/100 := by
  let T := iterations d t
  let U := units d s t
  let W := cutoff d k s R t
  have bounds := numeric (R:=R) hd hk (by omega : 0<s) ht
  obtain ⟨hu,_,hw⟩ := budget_pos (R:=R) hd hk (by omega : 0<s) ht
  have one (j) (Q : Parameters k d) (basin : InBasin p Q (level d t j)) :
      (Empirical.batchLaw p.law (samples d k s R t)).real
        {X | ¬InBasin p (step hk hn (squarings d k s R t) Q X) (level d t (j+1))} ≤
      2/(100*((T:ℝ)+1)) := by
    obtain ⟨pos,small,next⟩ := level_bounds hd ht j
    have ap : 0≤alpha d t := by dsimp [alpha]; positivity
    have pop := population_input p Q hd ks hs hR hc hp pos (by linarith) basin
    have B := one_failure (W:=W) p Q hk hd hn (by omega) hR hp pos ap small basin pop hu hw bounds.1
    apply (measureReal_mono ?_).trans (B.trans bounds.2)
    intro X bad ok; exact bad (basin_mono p _ ok next)
  have init : InBasin p q (level d t 0) := basin_mono p q bas (by
    simp only [level,pow_zero,mul_one]
    have z : 0≤alpha d t := by dsimp [alpha]; positivity
    linarith)
  have risk := iterate_failure p hk hn (squarings d k s R t) (level d t) (by positivity : 0≤2/(100*((T:ℝ)+1))) one T 0 q init
  simp only [Nat.zero_add] at risk
  apply risk.trans
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; ring_nf; norm_num

theorem alignLaw (p : Parameters k d) (τ : Equiv.Perm (Fin k)) : (align p τ).law=p.law :=
  Equiv.sum_comp τ (fun i => (p.weight i : ENNReal) •
    Measure.pi (fun j => ProbabilityTheory.gaussianReal (p.center i j) (p.scale i^2)))

theorem alignPromise (p : Parameters k d) (τ : Equiv.Perm (Fin k)) {s R sep : ℕ}
    (hp : p.Promised s R sep) : (align p τ).Promised s R sep :=
  ⟨fun i => hp.1 (τ i),fun i j => hp.2.1 (τ i) (τ j),fun i j h => hp.2.2 (τ i) (τ j) (τ.injective.ne h)⟩

theorem dist_symm (x y : Point d) : Parameters.dist₂ x y=Parameters.dist₂ y x := by
  unfold Parameters.dist₂
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem perm_accurate (p q : Parameters k d) (τ : Equiv.Perm (Fin k)) (hd : 1≤d)
    {t : ℕ} (ht : 1≤t) (b : InBasin (align p τ.symm) q (level d t (iterations d t))) :
    p.Accurate q t := by
  have sr : 1≤Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast (by simpa using hd : 1^2≤d))
  have each (i : Fin k) := b (τ i)
  simp only [align,Equiv.symm_apply_apply] at each
  apply Recovery.accurateOfSmallErrors hd ht p q τ _ (final_level hd ht)
  · exact fun i => (each i).1
  · intro i; rw [dist_symm]; exact (each i).2.1
  · intro i
    exact (le_mul_of_one_le_left (abs_nonneg _) sr).trans (each i).2.2

abbrev Tape (d k s R t : ℕ) := Fin (iterations d t) → Fin (samples d k s R t) → Point d
abbrev tapeLaw (p : Parameters k d) (s R t : ℕ) :=
  Sampling.tape (Empirical.batchLaw p.law (samples d k s R t)) (iterations d t)

/-- The saved pilot may retain its own order of components. The same permutation applies
to all coordinates of the final accuracy guarantee. -/
theorem from_permuted_basin (p q : Parameters k d) {s R sep t : ℕ}
    (hk : 0<k) (hd : 1≤d) (ks : k≤s) (hs : 3≤s) (hR : 1≤R) (ht : 1≤t)
    (hc : separationConstant≤sep) (hp : p.Promised s R sep) (τ : Equiv.Perm (Fin k))
    (bas : InBasin p (align q τ) (1/4)) (hn : 0<samples d k s R t) :
    (tapeLaw p s R t).real {X | ¬p.Accurate (fitted d k s R t hk hn q X) t} ≤ 2/100 := by
  have h : InBasin (align p τ.symm) q (1/4) := by
    intro i; simpa [align] using bas (τ.symm i)
  have b := aligned_failure (align p τ.symm) q hk hd ks hs hR ht hc (alignPromise p τ.symm hp) h hn
  rw [alignLaw] at b
  apply (measureReal_mono ?_).trans b
  intro X bad hgood; exact bad (perm_accurate p _ τ hd ht hgood)

variable {Ω : Type*} [MeasurableSpace Ω]
theorem measurableAccurate (p : Parameters k d) (t : ℕ) (q : Ω → Parameters k d) (mq : BorelParameters q) :
    MeasurableSet {x | p.Accurate (q x) t} := by
  unfold Parameters.Accurate
  rw [Set.setOf_exists]; apply MeasurableSet.iUnion; intro τ
  rw [Set.setOf_forall]; apply MeasurableSet.iInter; intro i
  have w := NNReal.continuous_coe.measurable.comp (mq.weight (τ i))
  have s := NNReal.continuous_coe.measurable.comp (mq.scale (τ i))
  have dist : Measurable (fun x => Parameters.dist₂ ((q x).center (τ i)) (p.center i)) := by
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_sum _ (fun j _ => ((((measurable_pi_apply j).comp (mq.center (τ i))).sub_const _).pow_const 2))
  exact (measurableSet_le ((w.sub_const _).abs) measurable_const).inter ((measurableSet_le dist measurable_const).inter
    (measurableSet_le ((s.sub_const _).abs) measurable_const))

def savedFailure (P : Parameters k d) (s R t : ℕ) (hk : 0<k) (hn : 0<samples d k s R t)
    (q : Ω → Parameters k d) : Set (Ω × Tape d k s R t) :=
  {x | (∃ τ, InBasin P (align (q x.1) τ) (1/4)) ∧
    ¬P.Accurate (fitted d k s R t hk hn (q x.1) x.2) t}

theorem savedFailureMeasurable (P : Parameters k d) (s R t : ℕ) (hk : 0<k)
    (hn : 0<samples d k s R t) (q : Ω → Parameters k d) (mq : BorelParameters q) :
    MeasurableSet (savedFailure P s R t hk hn q) := by
  have mp : BorelParameters (fun x : Ω × Tape d k s R t => q x.1) :=
    ⟨fun i => (mq.weight i).comp measurable_fst,fun i => (mq.center i).comp measurable_fst,
      fun i => (mq.scale i).comp measurable_fst⟩
  have ag : MeasurableSet {x : Ω × Tape d k s R t | ∃ τ,InBasin P (align (q x.1) τ) (1/4)} := by
    rw [Set.setOf_exists]; apply MeasurableSet.iUnion; intro τ
    apply basinMeasurable
    exact ⟨fun i => mp.weight (τ i),fun i => mp.center (τ i),fun i => mp.scale (τ i)⟩
  have B := run_borel hk hn (squarings d k s R t) (iterations d t) _ mp _ measurable_snd
  exact ag.inter (measurableAccurate P t _ B).compl

/-- The pilot estimate is a Borel function of any saved history. The block consumed by
refinement consists of independent, fresh draws from the true observation law. A good
saved pilot followed by failed refinement costs at most two percent in the joint law. -/
theorem from_saved_basin (P : Parameters k d) {s R sep t : ℕ}
    (hk : 0<k) (hd : 1≤d) (ks : k≤s) (hs : 3≤s) (hR : 1≤R) (ht : 1≤t)
    (hc : separationConstant≤sep) (hp : P.Promised s R sep)
    (hn : 0<samples d k s R t) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : Ω → Parameters k d) (mq : BorelParameters q) :
    (μ.prod (tapeLaw P s R t)).real {x : Ω × Tape d k s R t |
      (∃ τ, InBasin P (align (q x.1) τ) (1/4)) ∧
      ¬P.Accurate (fitted d k s R t hk hn (q x.1) x.2) t} ≤ 2/100 := by
  let E := {x : Ω × Tape d k s R t |
    (∃ τ, InBasin P (align (q x.1) τ) (1/4)) ∧ ¬P.Accurate (fitted d k s R t hk hn (q x.1) x.2) t}
  have mE : MeasurableSet E := savedFailureMeasurable P s R t hk hn q mq
  have b := HistoryPanels.integrateTraining μ (tapeLaw P s R t) E mE Set.univ MeasurableSet.univ
    (by norm_num : (0:ℝ)≤2/100) (by simp : μ.real Set.univᶜ ≤ 0) (fun a _ => by
      by_cases good : ∃ τ,InBasin P (align (q a) τ) (1/4)
      · obtain ⟨τ,hh⟩ := good
        exact (measureReal_mono (fun X h => h.2)).trans
          (from_permuted_basin P (q a) hk hd ks hs hR ht hc hp τ hh hn)
      · have emp : Prod.mk a ⁻¹' E=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr; intro X hx; exact good hx.1
        rw [emp]; norm_num)
  simpa [E] using b

/-- The saved history occupies a prefix. The remaining observations form successive
batches of equal public width. The refinement never reads the remaining coin stream. -/
def physicalTape (d k s R t prefixSize : ℕ)
    (h : History d (prefixSize+iterations d t*samples d k s R t)) : History d prefixSize × Tape d k s R t :=
  let both := AffineFit.pastAndFresh d prefixSize (iterations d t*samples d k s R t) h
  (both.1,TapeLayout.blocks (samples d k s R t) (iterations d t) both.2)

theorem physicalTapeLaw (P : Parameters k d) (s R t prefixSize : ℕ) :
    MeasurePreserving (physicalTape d k s R t prefixSize)
      (historyLaw P (prefixSize+iterations d t*samples d k s R t))
      ((historyLaw P prefixSize).prod (tapeLaw P s R t)) :=
  ((MeasurePreserving.id _).prod (TapeLayout.blocksLaw P.law _ _)).comp
    (AffineFit.pastAndFreshLaw P _ _)

/-- Refinement failure on the single physical observation-and-coin history, for any
Borel estimate saved from its prefix. -/
theorem physical_failure (P : Parameters k d) {s R sep t prefixSize : ℕ}
    (hk : 0<k) (hd : 1≤d) (ks : k≤s) (hs : 3≤s) (hR : 1≤R) (ht : 1≤t)
    (hc : separationConstant≤sep) (hp : P.Promised s R sep)
    (hn : 0<samples d k s R t) (q : History d prefixSize → Parameters k d) (mq : BorelParameters q) :
    (historyLaw P (prefixSize+iterations d t*samples d k s R t)).real
      (physicalTape d k s R t prefixSize ⁻¹' savedFailure P s R t hk hn q) ≤ 2/100 :=
  (congrArg ENNReal.toReal ((physicalTapeLaw P s R t prefixSize).measure_preimage
    (savedFailureMeasurable P s R t hk hn q mq).nullMeasurableSet)).trans_le
      (from_saved_basin P hk hd ks hs hR ht hc hp hn (historyLaw P prefixSize) q mq)

end SeparatedGMM.EMRecovery
