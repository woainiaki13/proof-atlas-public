import SeparatedGMM.LearnerPadding
import SeparatedGMM.MachineStreamOrder

/-! The physical learner on the machine's noise-first input order. The
post-initialization batches read the unpermuted suffix of the same history. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SeparatedGMM.MachineOrderLearner
open EMRecovery BasinInitialization PhysicalLearner
variable {k d s R t n : ℕ}

def first (A k d s R : ℕ) (hk : 3≤k) (ks : k≤s) (hr : 1≤R) :
    History d (FullInitialization.budget A k d s R hk ks hr) →
    History d (FullInitialization.budget A k d s R hk ks hr) :=
  let B := ProjectedCoarse.stage k (min d k) s R hk ks hr
  let L := FullInitialization.layout k d s R B
  MachineStreamOrder.reorder L.raw
    (TapeLayout.nObs k L.scalars (GaussianTape.rejectCount k L.scalars))
    (TapeLayout.nBits L.scalars (GaussianTape.rootCount A k R L.scalars))

theorem firstLaw (A : ℕ) (P : Parameters k d) (hk : 3≤k) (ks : k≤s) (hr : 1≤R) :
    MeasurePreserving (first A k d s R hk ks hr)
      (historyLaw P (FullInitialization.budget A k d s R hk ks hr)) (historyLaw P _) :=
  MachineStreamOrder.reorderLaw P _ _ _

def read (A k d s R t n : ℕ) (hk : 3≤k) (hd : 1≤d) (ks : k≤s) (hr : 1≤R) (ht : 1≤t)
    (cap : size A k d s R t hk ks hr≤n) (h : History d n) : Parameters k d :=
  let M := FullInitialization.budget A k d s R hk ks hr
  let x := physicalTape d k s R t M (LearnerPadding.prefixHistory cap h)
  fitted d k s R t (by omega) (budget_pos (R:=R) hd (by omega : 0<k) (by omega : 0<s) ht).2.1
    (MachineStreamOrder.firstRead A k d s R hk hd ks hr x.1) x.2

/-- Reordering only the saved prefix gives identical success probability at
every padded length. -/
theorem same_probability (A : ℕ) (P : Parameters k d) (hk : 3≤k) (hd : 1≤d) (ks : k≤s)
    (hr : 1≤R) (ht : 1≤t) (cap : size A k d s R t hk ks hr≤n) :
    let E := {h | P.Accurate (read A k d s R t n hk hd ks hr ht cap h) t}
    MeasurableSet E ∧ historyLaw P n E = historyLaw P (size A k d s R t hk ks hr)
      {h | P.Accurate (PhysicalLearner.read A k d s R t hk hd ks hr ht h) t} := by
  intro E
  let M := FullInitialization.budget A k d s R hk ks hr
  let q := FullInitialization.read A k d s R hk hd ks hr
  let nn := (budget_pos (R:=R) hd (by omega : 0<k) (by omega : 0<s) ht).2.1
  let G := {x : History d M × Tape d k s R t | P.Accurate (fitted d k s R t (by omega) nn (q x.1) x.2) t}
  have mq := FullInitialization.readMeasurable A s R P hk hd ks hr
  have bq : BorelParameters (fun x : History d M × Tape d k s R t => q x.1) :=
    ⟨fun i => (mq.weight i).comp measurable_fst,fun i => (mq.center i).comp measurable_fst,
      fun i => (mq.scale i).comp measurable_fst⟩
  have mg : MeasurableSet G := measurableAccurate P t _ (EMIteration.run_borel _ _ _ _ _ bq _ measurable_snd)
  have split := physicalTapeLaw P s R t M
  have move := (((firstLaw A P hk ks hr).prod (MeasurePreserving.id (tapeLaw P s R t))).comp
    split).comp (LearnerPadding.prefixLaw P cap)
  exact ⟨move.measurable mg,(move.measure_preimage mg.nullMeasurableSet).trans
    (split.measure_preimage mg.nullMeasurableSet).symm⟩

theorem success :
    ∃ A : ℕ, 1≤A ∧ ∀ {k d s R t n : ℕ} (P : Parameters k d) (hk : 3≤k) (hd : 1≤d)
      (ks : k≤s) (hr : 1≤R) (ht : 1≤t) (cap : size A k d s R t hk ks hr≤n),
      P.Promised s R separation →
      let E := {h | P.Accurate (read A k d s R t n hk hd ks hr ht cap h) t}
      MeasurableSet E ∧ (9259/10000 : ENNReal) ≤ historyLaw P n E := by
  obtain ⟨A,ha,b⟩ := PhysicalLearner.success
  refine ⟨A,ha,?_⟩
  intro k d s R t n P hk hd ks hr ht cap hp E
  have eq := same_probability A P hk hd ks hr ht cap
  exact ⟨eq.1,(b P hk hd ks hr ht hp).2.trans_eq eq.2.symm⟩

theorem polynomial_success :
    ∃ A B a : ℕ, 1≤A ∧ 1≤B ∧ 1≤a ∧ ∀ {k d s R t : ℕ} (P : Parameters k d)
      (hk : 3≤k) (hd : 1≤d) (ks : k≤s) (hr : 1≤R) (ht : 3≤t),
      let n := B*(d+k+s+R+t)^a
      ∃ cap : size A k d s R t hk ks hr≤n,
        P.Promised s R separation →
        let E := {h | P.Accurate (read A k d s R t n hk hd ks hr (by omega) cap h) t}
        MeasurableSet E ∧ (9259/10000 : ENNReal) ≤ historyLaw P n E := by
  obtain ⟨A,hA,h⟩ := success
  obtain ⟨B,a,hB,ha,major⟩ := LearnerPadding.size_bound A
  refine ⟨A,B,a,hA,hB,ha,?_⟩
  intro k d s R t P hk hd ks hr ht n
  have tpos : 1≤t := by omega
  have cap := major hk hd ks hr tpos
  exact ⟨cap,h P hk hd ks hr tpos cap⟩

end SeparatedGMM.MachineOrderLearner
