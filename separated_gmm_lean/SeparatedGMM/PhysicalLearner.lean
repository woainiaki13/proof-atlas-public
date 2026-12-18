import SeparatedGMM.EMRecovery
import SeparatedGMM.FullInitialization

/-! The full observational learner: on a single original history, compute the
physical initialized parameters, then run the rational finite-sample refinement. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SeparatedGMM.PhysicalLearner
open EMRecovery PhysicalPopulation BasinInitialization
variable {k d s R t : ℕ}

def separation : ℕ := max ProjectedCoarse.fullSep separationConstant

abbrev size (A k d s R t : ℕ) (hk : 3≤k) (ks : k≤s) (hr : 1≤R) :=
  FullInitialization.budget A k d s R hk ks hr + iterations d t * samples d k s R t

def read (A k d s R t : ℕ) (hk : 3≤k) (hd : 1≤d) (ks : k≤s) (hr : 1≤R) (ht : 1≤t)
    (h : History d (size A k d s R t hk ks hr)) : Parameters k d :=
  let prefixSize := FullInitialization.budget A k d s R hk ks hr
  let q := FullInitialization.read A k d s R hk hd ks hr
  let x := physicalTape d k s R t prefixSize h
  fitted d k s R t (by omega) ((budget_pos (R:=R) hd (by omega : 0<k) (by omega : 0<s) ht).2.1)
    (q x.1) x.2

theorem read_borel (P : Parameters k d) (A : ℕ) (hk : 3≤k) (hd : 1≤d) (ks : k≤s) (hr : 1≤R) (ht : 1≤t) :
    BorelParameters (read A k d s R t hk hd ks hr ht) := by
  have ms := (physicalTapeLaw P s R t (FullInitialization.budget A k d s R hk ks hr)).measurable
  have mq := FullInitialization.readMeasurable A s R P hk hd ks hr
  exact EMIteration.run_borel _ _ _ _ _ ⟨fun i => (mq.weight i).comp ms.fst,
    fun i => (mq.center i).comp ms.fst,fun i => (mq.scale i).comp ms.fst⟩ _ ms.snd

/-- The same universal constants work for every promised mixture, and the reader’s
only data are the raw iid observations and fair bits in its finite history. -/
theorem failure :
    ∃ A : ℕ, 1≤A ∧ ∀ {k d s R t : ℕ} (P : Parameters k d) (hk : 3≤k) (hd : 1≤d)
      (ks : k≤s) (hr : 1≤R) (ht : 1≤t), P.Promised s R separation →
      (historyLaw P (size A k d s R t hk ks hr)).real
        {h | ¬P.Accurate (read A k d s R t hk hd ks hr ht h) t} ≤ 741/10000 := by
  obtain ⟨A,ha,init⟩ := FullInitialization.physicalBasin
  refine ⟨A,ha,?_⟩
  intro k d s R t P hk hd ks hr ht hp
  let M := FullInitialization.budget A k d s R hk ks hr
  let q := FullInitialization.read A k d s R hk hd ks hr
  let raw := historyLaw P (size A k d s R t hk ks hr)
  let split := physicalTape d k s R t M
  have kb : 0<k := by omega
  have sb : 0<s := by omega
  have nn := (budget_pos (R:=R) hd kb sb ht).2.1
  have mq := FullInitialization.readMeasurable A s R P hk hd ks hr
  have hp₀ := ProjectedCoarse.weaken P hp (le_max_left ProjectedCoarse.fullSep separationConstant)
  have hbad := init P hk hd ks hr hp₀
  let G := {h : History d M | ∃ τ, Basin P (q h) τ}
  have mg : MeasurableSet G := by
    unfold G; rw [setOf_exists]; exact MeasurableSet.iUnion fun τ => measurableBasin P q mq τ
  have pull := ((measurePreserving_fst (μ:=historyLaw P M) (ν:=tapeLaw P s R t)).comp
    (physicalTapeLaw P s R t M)).measureReal_preimage mg.compl.nullMeasurableSet
  have em := physical_failure P kb hd ks (by omega) hr ht (le_max_right ..) hp nn q mq
  have incl : {h | ¬P.Accurate (read A k d s R t hk hd ks hr ht h) t} ⊆
      (fun x => (split x).1) ⁻¹' Gᶜ ∪ split ⁻¹' savedFailure P s R t kb nn q := by
    intro h bad
    by_cases gc : (split h).1∈G
    · obtain ⟨τ,bas⟩ := gc
      exact Or.inr ⟨⟨τ,bas.1⟩,bad⟩
    · exact Or.inl gc
  apply (measureReal_mono (μ:=raw) incl).trans ((measureReal_union_le _ _).trans _)
  have prev := pull.trans_le hbad
  apply (add_le_add prev em).trans
  norm_num

theorem success :
    ∃ A : ℕ, 1≤A ∧ ∀ {k d s R t : ℕ} (P : Parameters k d) (hk : 3≤k) (hd : 1≤d)
      (ks : k≤s) (hr : 1≤R) (ht : 1≤t), P.Promised s R separation →
      let E := {h | P.Accurate (read A k d s R t hk hd ks hr ht h) t}
      MeasurableSet E ∧ (9259/10000:ENNReal) ≤ historyLaw P (size A k d s R t hk ks hr) E := by
  obtain ⟨A,ha,bnd⟩ := failure
  refine ⟨A,ha,?_⟩
  intro k d s R t P hk hd ks hr ht hp E
  have m : MeasurableSet E := measurableAccurate P t _ (read_borel P A hk hd ks hr ht)
  have bd := bnd P hk hd ks hr ht hp
  let μ := historyLaw P (size A k d s R t hk ks hr)
  change μ.real Eᶜ ≤ 741/10000 at bd
  rw [measureReal_compl m,measureReal_univ_eq_one] at bd
  refine ⟨m,?_⟩
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
  norm_num only [ENNReal.toReal_div,ENNReal.toReal_ofNat]
  change 9259/10000≤μ.real E
  linarith

end SeparatedGMM.PhysicalLearner
