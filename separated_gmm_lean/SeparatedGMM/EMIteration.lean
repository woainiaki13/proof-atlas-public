import SeparatedGMM.EMTransition
import SeparatedGMM.BasinInitialization

/-! Borel dependence and ordered fresh batches for the physical observed EM procedure. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SeparatedGMM.EMIteration
open ObservedEM PhysicalPopulation EMSampling EMTransition BasinInitialization
variable {k d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem minimum_measurable (q : Ω → Parameters k d) (mq : BorelParameters q) (hk : 0<k) :
    Measurable (fun x => minimum (q x) hk) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have eq (x:Ω) : minimum (q x) hk = ⨅ j, ((q x).scale j:ℝ) := by
    apply le_antisymm
    · exact le_ciInf (fun j => minimum_le ..)
    · obtain ⟨j,h⟩ := minimum_exists (q x) hk
      rw [h]
      exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j
  simp_rw [eq]
  exact Measurable.iInf (fun j => NNReal.continuous_coe.measurable.comp (mq.scale j))

theorem step_borel (q : Ω → Parameters k d) (mq : BorelParameters q)
    (T : Ω → Fin n → Point d) (mT : Measurable T) (hk : 0<k) (hn : 0<n) (H : ℕ) :
    BorelParameters (fun x => step hk hn H (q x) (T x)) := by
  classical
  let h x := minimum (q x) hk
  let w x := resp H (q x) (h x)
  let m x := moments (w x) (q x) (T x)
  have mh := minimum_measurable q mq hk
  have ms (i : Fin k) : Measurable (fun x => ((q x).scale i:ℝ)) := NNReal.continuous_coe.measurable.comp (mq.scale i)
  have mw (i : Fin k) : Measurable (fun x => ((q x).weight i:ℝ)) := NNReal.continuous_coe.measurable.comp (mq.weight i)
  have mc (i : Fin k) (j : Fin d) := (measurable_pi_apply j).comp (mq.center i)
  have mx (a : Fin n) (j : Fin d) := (measurable_pi_apply j).comp ((measurable_pi_apply a).comp mT)
  have mz (i : Fin k) (a : Fin n) (j : Fin d) : Measurable (fun x => z (q x) i (T x a) j) :=
    ((mx a j).sub (mc i j)).div (ms i)
  have mr (i : Fin k) (a : Fin n) : Measurable (fun x => radiusSq (q x) i (T x a)) :=
    Finset.measurable_sum _ (fun j _ => (mz i a j).pow_const 2)
  have mk (i : Fin k) (a : Fin n) : Measurable (fun x => score H (q x) (h x) i (T x a)) :=
    ((mw i).mul ((mh.div (ms i)).pow_const d)).mul
      ((measurable_const.add (((mr i a).div_const 2).div_const _)).inv.pow_const _)
  have mresp (i : Fin k) (a : Fin n) : Measurable (fun x => w x i (T x a)) :=
    (mk i a).div (Finset.measurable_sum _ (fun j _ => mk j a))
  have ma (i : Fin k) : Measurable (fun x => (m x).mass i) :=
    (Finset.measurable_sum _ (fun a _ => mresp i a)).div_const _
  have mb (i : Fin k) (j : Fin d) : Measurable (fun x => (m x).first i j) :=
    (Finset.measurable_sum _ (fun a _ => (mresp i a).mul (mz i a j))).div_const _
  have m2 (i : Fin k) : Measurable (fun x => (m x).second i) :=
    (Finset.measurable_sum _ (fun a _ => (mresp i a).mul (mr i a))).div_const _
  have mv (i : Fin k) : Measurable (fun x => variance (q x) (m x) i) :=
    (((ms i).pow_const 2).div_const _).mul (((m2 i).div (ma i)).sub
      (Finset.measurable_sum _ (fun j _ => ((mb i j).div (ma i)).pow_const 2)))
  have loc (i : Fin k) (j : Fin d) : Measurable (fun x => location (q x) (m x) i j) :=
    (mc i j).add ((ms i).mul ((mb i j).div (ma i)))
  have ok : MeasurableSet {x | Accepted (q x) (m x)} := by
    exact ((MeasurableSet.iInter (fun i => measurableSet_lt (measurable_const (a:=(0:ℝ))) (ma i))).inter
      (MeasurableSet.iInter (fun i => measurableSet_lt (measurable_const (a:=(0:ℝ))) (mv i)))).congr (by ext; simp [Accepted])
  have wval (x : Ω) (i : Fin k) : ((step hk hn H (q x) (T x)).weight i:ℝ) =
      if Accepted (q x) (m x) then (m x).mass i else ((MachineOutput.fallbackParams k d hk).weight i:ℝ) := by
    by_cases b : Accepted (q x) (m x) <;> simp [step,update,m,h,w] at b ⊢ <;> simp [b]
  have sval (x : Ω) (i : Fin k) : ((step hk hn H (q x) (T x)).scale i:ℝ) =
      if Accepted (q x) (m x) then Real.sqrt (variance (q x) (m x) i) else ((MachineOutput.fallbackParams k d hk).scale i:ℝ) := by
    by_cases b : Accepted (q x) (m x) <;> simp [step,update,m,h,w] at b ⊢ <;> simp [b]
  have cval (x : Ω) (i : Fin k) (j : Fin d) : (step hk hn H (q x) (T x)).center i j =
      if Accepted (q x) (m x) then location (q x) (m x) i j else (MachineOutput.fallbackParams k d hk).center i j := by
    by_cases b : Accepted (q x) (m x) <;> simp [step,update,m,h,w] at b ⊢ <;> simp [b]
  constructor
  · intro i; apply Measurable.subtype_mk
    change Measurable (fun x => ((step hk hn H (q x) (T x)).weight i:ℝ))
    simp_rw [wval]; exact Measurable.ite ok (ma i) measurable_const
  · intro i; apply measurable_pi_lambda; intro j
    simp_rw [cval]; exact Measurable.ite ok (loc i j) measurable_const
  · intro i; apply Measurable.subtype_mk
    change Measurable (fun x => ((step hk hn H (q x) (T x)).scale i:ℝ))
    simp_rw [sval]; exact Measurable.ite ok (Real.continuous_sqrt.measurable.comp (mv i)) measurable_const

def run (hk : 0<k) (hn : 0<n) (H : ℕ) : (T : ℕ) → Parameters k d →
    (Fin T → Fin n → Point d) → Parameters k d
  | 0,q,_ => q
  | T+1,q,t => run hk hn H T (step hk hn H q (t 0)) (fun j => t j.succ)

theorem run_borel (hk : 0<k) (hn : 0<n) (H T : ℕ) (q : Ω → Parameters k d) (mq : BorelParameters q)
    (X : Ω → Fin T → Fin n → Point d) (mX : Measurable X) :
    BorelParameters (fun w => run hk hn H T (q w) (X w)) := by
  induction T generalizing q with
  | zero => exact mq
  | succ T ih =>
    exact ih _ (step_borel q mq _ ((measurable_pi_apply 0).comp mX) hk hn H) _
      (measurable_pi_lambda _ (fun j => (measurable_pi_apply j.succ).comp mX))

theorem basinMeasurable (p : Parameters k d) (q : Ω → Parameters k d) (mq : BorelParameters q) (D : ℝ) :
    MeasurableSet {x | InBasin p (q x) D} := by
  unfold InBasin
  rw [Set.setOf_forall]; apply MeasurableSet.iInter; intro i
  have w := NNReal.continuous_coe.measurable.comp (mq.weight i)
  have s := NNReal.continuous_coe.measurable.comp (mq.scale i)
  have dist : Measurable (fun x => Parameters.dist₂ (p.center i) ((q x).center i)) := by
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_sum _ (fun j _ => (measurable_const.sub ((measurable_pi_apply j).comp (mq.center i))).pow_const 2)
  exact (measurableSet_le ((w.sub_const _).abs) measurable_const).inter ((measurableSet_le dist measurable_const).inter
    (measurableSet_le (measurable_const.mul (((s.pow_const 2).sub_const _).abs)) measurable_const))

theorem borel_const (q : Parameters k d) : BorelParameters (fun _ : Ω => q) :=
  ⟨fun _ => measurable_const,fun _ => measurable_const,fun _ => measurable_const⟩

theorem basin_mono (p q : Parameters k d) {x y : ℝ} (h : InBasin p q x) (le : x≤y) :
    InBasin p q y := fun i => ⟨(h i).1.trans (mul_le_mul_of_nonneg_left le (p.weight i).coe_nonneg),
      (h i).2.1.trans (mul_le_mul_of_nonneg_left le (p.scale i).coe_nonneg),
      (h i).2.2.trans (mul_le_mul_of_nonneg_left le (sq_nonneg _))⟩

/-- Iterated integration over the actual product of independent batches. -/
theorem iterate_failure (p : Parameters k d) (hk : 0<k) (hn : 0<n) (H : ℕ)
    (D : ℕ → ℝ) {delta : ℝ} (dn : 0≤delta)
    (one : ∀ j (q : Parameters k d), InBasin p q (D j) →
      (Empirical.batchLaw p.law n).real {t | ¬InBasin p (step hk hn H q t) (D (j+1))} ≤ delta)
    (T j : ℕ) (q : Parameters k d) (bas : InBasin p q (D j)) :
    (Sampling.tape (Empirical.batchLaw p.law n) T).real
      {X | ¬InBasin p (run hk hn H T q X) (D (j+T))} ≤ T*delta := by
  let P := Empirical.batchLaw p.law n
  induction T generalizing j q with
  | zero =>
    have emp : {X : Fin 0 → Fin n → Point d | ¬InBasin p (run hk hn H 0 q X) (D (j+0))} = ∅ := by
      ext X; simp [run,bas]
    rw [emp]; simp
  | succ T ih =>
    let G := {t : Fin n → Point d | InBasin p (step hk hn H q t) (D (j+1))}
    let E := {x : (Fin n → Point d) × (Fin T → Fin n → Point d) |
      ¬InBasin p (run hk hn H T (step hk hn H q x.1) x.2) (D ((j+1)+T))}
    have mG : MeasurableSet G := basinMeasurable p _ (step_borel _ (borel_const q) _ measurable_id hk hn H) _
    have mE : MeasurableSet E := (basinMeasurable p _ (run_borel hk hn H T _
      (step_borel _ (borel_const q) _ measurable_fst hk hn H) _ measurable_snd) _).compl
    have risk := HistoryPanels.integrateTraining P (Sampling.tape P T) E mE G mG
      (mul_nonneg (Nat.cast_nonneg T) dn) (one j q bas) (fun t h => ih (j+1) (step hk hn H q t) h)
    let f (x : Fin (T+1) → Fin n → Point d) := (x 0, fun j : Fin T => x j.succ)
    have split : MeasurePreserving f (Sampling.tape P (T+1)) (P.prod (Sampling.tape P T)) := by
      simpa [f,MeasurableEquiv.piFinSuccAbove] using (measurePreserving_piFinSuccAbove (fun _ : Fin (T+1) => P) 0)
    have eq : {X | ¬InBasin p (run hk hn H (T+1) q X) (D (j+(T+1)))} = f ⁻¹' E := by
      ext X; simp [f,E,run,Nat.add_assoc,Nat.add_comm 1 T]
    rw [eq]
    exact (congrArg ENNReal.toReal (split.measure_preimage mE.nullMeasurableSet)).trans_le
      (risk.trans_eq (by push_cast; ring))

end SeparatedGMM.EMIteration
