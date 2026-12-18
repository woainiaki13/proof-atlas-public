import SeparatedGMM.MachineAffineGuarantee
import SeparatedGMM.LowPhysical

/-! Couple the actual next raw sample rows to the mathematical low reader. In
full dimension the plane is deterministic, so the fresh panel occupies the tape
prefix. In thin dimension it follows the consumed sketch and covariance blocks. -/
noncomputable section
namespace SeparatedGMM.MachineAffineLowHistory
open Machine MeasureTheory MachineAffineHistory MachineAffineBatch AffineFit TapeLayout

def within (N S M : ℕ) : Fin (N+S+M) ≃ Fin (S+N+M) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (swapBlocks N S) (Equiv.refl (Fin M))).trans finSumFinEquiv)

@[simp] theorem withinLeft {N S M} (i : Fin (N+S)) :
    within N S M (Fin.castAdd M i)=Fin.castAdd M (swapBlocks N S i) := by simp [within]
@[simp] theorem withinRight {N S M} (i : Fin M) :
    within N S M (Fin.natAdd (N+S) i)=Fin.natAdd (S+N) i := by simp [within]

def reorder {d n m b : ℕ} (e : Fin m ≃ Fin b) (cap : b≤n) (h : History d n) : History d m :=
  (fun i=>h.1 ((e i).castLE cap),fun i=>h.2 ((e i).castLE cap))

theorem reorderLaw {d k n m b : ℕ} (θ : Parameters k d) (e : Fin m ≃ Fin b) (cap : b≤n) :
    MeasurePreserving (reorder e cap) (historyLaw θ n) (historyLaw θ m) := by
  have one {X} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
      MeasurePreserving (fun (h : Fin n → X) i=>h ((e i).castLE cap)) (Sampling.tape μ n) (Sampling.tape μ m) :=
    (measurePreserving_piCongrLeft (fun _ : Fin b=>μ) e).symm.comp (FreshBatches.prefixLaw μ cap)
  exact (one θ.law).prod (one fair)

def canonical {d n} (k N S M : ℕ) (cap : S+N+M≤n) (h : History d n) : History d (N+S+M) :=
  if d≤k then reorder (swapBlocks (N+S) M) (by omega) h else reorder (within N S M) cap h

theorem canonicalLaw {d k n} (θ : Parameters k d) (N S M : ℕ) (cap : S+N+M≤n) :
    MeasurePreserving (canonical (d:=d) k N S M cap) (historyLaw θ n) (historyLaw θ (N+S+M)) := by
  change MeasurePreserving (fun h=>canonical k N S M cap h) _ _
  by_cases h : d≤k <;> simp only [canonical,h,ite_true,ite_false] <;> exact reorderLaw _ _ _

private theorem thinPast {d k n N S M} (thin : ¬d≤k) (cap : S+N+M≤n) (h : History d n) :
    (pastAndFresh d (N+S) M (canonical k N S M cap h)).1 = reordered N S (by omega) h := by
  apply Prod.ext
  · funext i
    simp [canonical,thin,reorder,pastAndFresh,split,FreshBatches.pastTape,reordered,order]
    exact congrArg h.1 (Fin.ext rfl)
  · funext i
    simp [canonical,thin,reorder,pastAndFresh,split,FreshBatches.pastTape,reordered,order]
    apply congrArg h.2
    apply Fin.ext
    change (within N S M (Fin.castAdd M i)).val=(swapBlocks N S i).val
    rw [withinLeft]; rfl

private theorem panelRows {d k n N S M} (cap : S+N+M≤n) (h : History d n) :
    let start := if d≤k then 0 else S+N
    (pastAndFresh d (N+S) M (canonical k N S M cap h)).2=rows ⟨h.1,h.2⟩ start M (by change (if d≤k then 0 else S+N)+M≤n; split <;> omega) := by
  intro start
  funext i
  by_cases full : d≤k
  · change (canonical k N S M cap h).1 (Fin.natAdd (N+S) i)=_
    simp only [canonical,if_pos full,reorder,swapRight]
    apply congrArg h.1; apply Fin.ext
    simp [start,full]
  · change (canonical k N S M cap h).1 (Fin.natAdd (N+S) i)=_
    simp only [canonical,if_neg full,reorder,withinRight]
    apply congrArg h.1; apply Fin.ext
    simp [start,full]

/-- Equality of the mathematical low initializer evaluated at the permuted canonical
history and the centers obtained from the actual reference and subsequent rows. -/
theorem readEq {k d n} (A sc R : ℕ) (hk : 0<k) (hd : 0<d) (h : History d n)
    (cap : seedSize A k d R+AffineSampling.sampleSize k d sc R+LowInitializer.sampleCount k (min d k) sc≤n) :
    let N := AffineSampling.sampleSize k d sc R
    let S := seedSize A k d R
    let M := LowInitializer.sampleCount k (min d k) sc
    let st := MachineAffineReference.consumed A k d sc R
    let P := reference A k d sc R hk hd (reordered N S (by omega) h)
    let X := rows ⟨h.1,h.2⟩ st M (by change (if d≤k then 0 else S+N)+M≤n; split <;> omega)
    LowReadout.read A k d sc R hk hd (canonical k N S M cap h) =
      fun i=>liftCenter P (LowReadout.centers k sc (fun j=>project P.2 P.1 (X j)) i) := by
  intro N S M st P X
  let t := pastAndFresh d (N+S) M (canonical k N S M cap h)
  have eqP : reference A k d sc R hk hd t.1=P := by
    by_cases full : d≤k
    · simp [P,reference,full]
    · rw [show t.1=reordered N S (by omega) h from thinPast full cap h]
  have eqX : t.2=X := panelRows cap h
  change (fun i=>liftCenter (reference A k d sc R hk hd t.1)
    (LowReadout.centers k sc (fun j=>project (reference A k d sc R hk hd t.1).2
      (reference A k d sc R hk hd t.1).1 (t.2 j)) i))=_
  rw [eqP,eqX]
end SeparatedGMM.MachineAffineLowHistory
