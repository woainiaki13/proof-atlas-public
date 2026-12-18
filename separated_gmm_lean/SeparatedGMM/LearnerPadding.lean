import SeparatedGMM.PhysicalLearner
import SeparatedGMM.EMSchedule
import SeparatedGMM.InitializerResources
import SeparatedGMM.OutputRegion

/-! Prefix invariance of the full physical learner, including its fresh fair bits,
and the interface to the word-output success event of a finite register program. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SeparatedGMM.LearnerPadding
open PhysicalLearner
variable {k d s R t n : ℕ}

def prefixHistory {m n d : ℕ} (hm : m≤n) (h : History d n) : History d m :=
  (FreshBatches.pastTape hm h.1,FreshBatches.pastTape hm h.2)

theorem prefixLaw (P : Parameters k d) {m n : ℕ} (hm : m≤n) :
    MeasurePreserving (prefixHistory (d:=d) hm) (historyLaw P n) (historyLaw P m) :=
  (FreshBatches.prefixLaw P.law hm).prod (FreshBatches.prefixLaw fair hm)

def read (A k d s R t n : ℕ) (hk : 3≤k) (hd : 1≤d) (ks : k≤s) (hr : 1≤R) (ht : 1≤t)
    (cap : size A k d s R t hk ks hr ≤ n) (h : History d n) : Parameters k d :=
  PhysicalLearner.read A k d s R t hk hd ks hr ht (prefixHistory cap h)

/-- Additional observations and bits after the public prefix leave the measured success
probability exactly unchanged. -/
theorem same_probability (P : Parameters k d) (A : ℕ) (hk : 3≤k) (hd : 1≤d) (ks : k≤s)
    (hr : 1≤R) (ht : 1≤t) (cap : size A k d s R t hk ks hr ≤ n) :
    MeasurableSet {h | P.Accurate (read A k d s R t n hk hd ks hr ht cap h) t} ∧
    historyLaw P n {h | P.Accurate (read A k d s R t n hk hd ks hr ht cap h) t} =
      historyLaw P (size A k d s R t hk ks hr)
        {h | P.Accurate (PhysicalLearner.read A k d s R t hk hd ks hr ht h) t} := by
  have me := EMRecovery.measurableAccurate P t _ (read_borel P A hk hd ks hr ht)
  have tape := prefixLaw P cap
  exact ⟨tape.measurable me,tape.measure_preimage me.nullMeasurableSet⟩

theorem success :
    ∃ A : ℕ, 1≤A ∧ ∀ {k d s R t n : ℕ} (P : Parameters k d) (hk : 3≤k) (hd : 1≤d)
      (ks : k≤s) (hr : 1≤R) (ht : 1≤t) (cap : size A k d s R t hk ks hr≤n),
      P.Promised s R separation →
      let E := {h | P.Accurate (read A k d s R t n hk hd ks hr ht cap h) t}
      MeasurableSet E ∧ (9259/10000 : ENNReal) ≤ historyLaw P n E := by
  obtain ⟨A,ha,h⟩ := PhysicalLearner.success
  refine ⟨A,ha,?_⟩
  intro k d s R t n P hk hd ks hr ht cap hp E
  have eq := same_probability P A hk hd ks hr ht cap
  exact ⟨eq.1,(h P hk hd ks hr ht hp).2.trans_eq eq.2.symm⟩

/-- A compiler may return any proper parameter array off the physical success event.
On that event, it suffices for the returned words to witness accuracy. -/
theorem program_success (prog : Machine.Program) (P : Parameters k d) (A : ℕ)
    (hk : 3≤k) (hd : 1≤d) (ks : k≤s) (hr : 1≤R) (ht : 1≤t) (cap : size A k d s R t hk ks hr≤n)
    (actual : ∀ h : History d n, P.Accurate (read A k d s R t n hk hd ks hr ht cap h) t →
      ∃ q : Parameters k d, output prog k d s R t n h=some q.words ∧ P.Accurate q t) :
    historyLaw P n {h | P.Accurate (read A k d s R t n hk hd ks hr ht cap h) t} ≤
      historyLaw P n (good P prog s R t n) := measure_mono (fun h yes => actual h yes)

theorem refinement_size :
    ∃ K a : ℕ, ∀ (k d s R t : ℕ), 0<d →
      EMRecovery.iterations d t * EMRecovery.samples d k s R t ≤ K*(d+k+s+R+t)^a := by
  obtain ⟨K,a,B⟩ := MachineSchedule.polynomialBound EMSchedule.observations
  refine ⟨K,a,?_⟩
  intro k d s R t hd
  let x : Fin 5 → ℕ := ![d,k,s,R,t]
  have le := B (d+k+s+R+t) x (by omega) (fun j => by fin_cases j <;> dsimp [x] <;> omega)
  have batch : EMSchedule.batch.eval x=EMRecovery.samples d k s R t := by
    exact EMSchedule.bound_eq x .batch
  have rounds : EMSchedule.rounds.eval x=EMRecovery.iterations d t := rfl
  change EMSchedule.batch.eval x * EMSchedule.rounds.eval x ≤ _ at le
  rw [batch,rounds,Nat.mul_comm] at le
  exact le

theorem size_bound (A : ℕ) : ∃ B a : ℕ, 1≤B ∧ 1≤a ∧ ∀ {k d s R t : ℕ}
    (hk : 3≤k) (hd : 1≤d) (ks : k≤s) (hr : 1≤R) (ht : 1≤t),
    size A k d s R t hk ks hr ≤ B*(d+k+s+R+t)^a := by
  obtain ⟨C,b,cpos,bpos,ini⟩ := InitializerResources.budgetBound A
  obtain ⟨K,j,ref⟩ := refinement_size
  refine ⟨C+K,max b j,by omega,by omega,?_⟩
  intro k d s R t hk hd ks hr ht
  let S := d+k+s+R+t
  have sp : 1≤S := by dsimp [S]; omega
  have iv := ini k d s R hk ks hr
  have first : FullInitialization.budget A k d s R hk ks hr ≤ C*S^(max b j) :=
    iv.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp [S]; omega : k+d+s+R+1≤S) b).trans
      (Nat.pow_le_pow_right sp (le_max_left ..))))
  have second := (ref k d s R t hd).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right sp (le_max_right b j)))
  exact (Nat.add_le_add first second).trans_eq (Nat.add_mul _ _ _).symm

/-- A total parameter-valued reader on tapes of any public length. The guard inspects
only integer input sizes. -/
def reader (A k d s R t n : ℕ) (hk : 3≤k) (hd : 1≤d) (ks : k≤s) (hr : 1≤R) (ht : 1≤t)
    (h : History d n) : Parameters k d :=
  if cap : size A k d s R t hk ks hr≤n then read A k d s R t n hk hd ks hr ht cap h
  else MachineOutput.fallbackParams k d (by omega)

/-- The full observed statistical guarantee at one polynomial tape length, with the
same quantifier order for the public constants and the five inputs as the card. -/
theorem uniform_success :
    ∃ A B a : ℕ, 1≤A ∧ 1≤B ∧ 1≤a ∧ ∀ (k d s R t : ℕ) (hk : 3≤k) (hd : 1≤d)
      (ks : k≤s) (hr : 1≤R) (ht : 3≤t) (P : Parameters k d), P.Promised s R separation →
      let n := B*(d+k+s+R+t)^a
      let q := reader A k d s R t n hk hd ks hr (by omega)
      MeasurableSet {h | P.Accurate (q h) t} ∧
        (9259/10000 : ENNReal) ≤ historyLaw P n {h | P.Accurate (q h) t} := by
  obtain ⟨A,ha,suc⟩ := success
  obtain ⟨B,a,hb,he,maj⟩ := size_bound A
  refine ⟨A,B,a,ha,hb,he,?_⟩
  intro k d s R t hk hd ks hr ht P hp n q
  have ht' : 1≤t := by omega
  have cap := maj hk hd ks hr ht'
  simpa only [q,n,reader,dif_pos cap] using suc P hk hd ks hr ht' cap hp

end SeparatedGMM.LearnerPadding
