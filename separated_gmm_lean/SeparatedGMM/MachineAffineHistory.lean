import SeparatedGMM.MachineAffineObserved
import SeparatedGMM.MachineTapeLayout

/-! Identify the two observable physical blocks used by the affine reader, and
prove that their reordering into the analytic reference history preserves its law. -/
noncomputable section
namespace SeparatedGMM.MachineAffineHistory
open Machine MeasureTheory MachineTapeLayout TapeLayout

def swapBlocks (N S : ℕ) : Fin (N+S) ≃ Fin (S+N) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

@[simp] theorem swapLeft {N S} (i : Fin N) : swapBlocks N S (Fin.castAdd S i)=Fin.natAdd S i := by
  simp [swapBlocks]
@[simp] theorem swapRight {N S} (i : Fin S) : swapBlocks N S (Fin.natAdd N i)=Fin.castAdd N i := by
  simp [swapBlocks]

def order {X : Type*} (N S : ℕ) (h : Fin (S+N) → X) (i : Fin (N+S)) := h (swapBlocks N S i)
theorem orderLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (N S : ℕ) :
    MeasurePreserving (order (X:=X) N S) (Sampling.tape μ (S+N)) (Sampling.tape μ (N+S)) := by
  exact (measurePreserving_piCongrLeft (fun _ : Fin (S+N) => μ) (swapBlocks N S)).symm

def reordered {d n : ℕ} (N S : ℕ) (cap : S+N≤n) (h : History d n) : History d (N+S) :=
  (order N S (FreshBatches.pastTape cap h.1),order N S (FreshBatches.pastTape cap h.2))

theorem reorderedLaw {k d n} (p : Parameters k d) (N S : ℕ) (cap : S+N≤n) :
    MeasurePreserving (reordered N S cap) (historyLaw p n) (historyLaw p (N+S)) :=
  ((orderLaw p.law N S).comp (FreshBatches.prefixLaw p.law cap)).prod
      ((orderLaw fair N S).comp (FreshBatches.prefixLaw fair cap))

theorem headObs {d n N S} (cap : S+N≤n) (h : History d n) (i : Fin N) :
    (reordered N S cap h).1 (Fin.castAdd S i) =
      h.1 ⟨S+i,(Nat.add_lt_add_left i.isLt S).trans_le cap⟩ := by
  simp [reordered,order,FreshBatches.pastTape]
  rfl

theorem tailHistory {d n N S} (cap : S+N≤n) (h : History d n) :
    (AffineFit.partition N S (reordered N S cap h)).2 =
      (FreshBatches.pastTape (Nat.le_trans (Nat.le_add_right S N) cap) h.1,
        FreshBatches.pastTape (Nat.le_trans (Nat.le_add_right S N) cap) h.2) := by
  apply Prod.ext
  all_goals funext i; simp [AffineFit.partition,reordered,order,split,FreshBatches.pastTape]; rfl

theorem prefixLayout {d n m k q L root} (mn : m≤n) (ho : nObs k q L≤m) (hb : nBits q root≤m)
    (h : History d n) :
    layout k q L root ho hb (FreshBatches.pastTape mn h.1, FreshBatches.pastTape mn h.2) =
      layout k q L root (ho.trans mn) (hb.trans mn) h := by
  have obs : FreshBatches.pastTape ho (FreshBatches.pastTape mn h.1) =
      FreshBatches.pastTape (ho.trans mn) h.1 := by funext i; rfl
  have bits : FreshBatches.pastTape hb (FreshBatches.pastTape mn h.2) =
      FreshBatches.pastTape (hb.trans mn) h.2 := by funext i; rfl
  simp only [layout,obs,bits]

theorem seedAt {d n k} (A scale R : ℕ) (hk : 0<k) (hd : 0<d)
    (h : History d n)
    (cap : AffineFit.seedSize A k d R + AffineSampling.sampleSize k d scale R ≤ n)
    (i : Fin d) (j : Fin k) :
    let N := AffineSampling.sampleSize k d scale R
    let S := AffineFit.seedSize A k d R
    let Q := d*k
    let L := GaussianTape.rejectCount k Q
    let root := GaussianTape.rootCount A k R Q
    let ho : nObs k Q L≤n := (Nat.le_add_right _ (nBits Q root)).trans ((Nat.le_add_right S N).trans cap)
    let hb : nBits Q root≤n := (Nat.le_add_left (nBits Q root) (nObs k Q L)).trans ((Nat.le_add_right S N).trans cap)
    (AffineFit.input A k d scale R hk hd (reordered N S cap h)).2 i j =
      GaussianTape.output hk ⟨0,hd⟩ R root L Q (GaussianTape.eta Q) (layout k Q L root ho hb h)
        ⟨i.val*k+j.val,indexBound i j⟩ := by
  intro N S Q L root ho hb
  let hs : S≤n := (Nat.le_add_right S N).trans cap
  let h₀ : History d S := (FreshBatches.pastTape hs h.1,FreshBatches.pastTape hs h.2)
  have tail : (AffineFit.partition N S (reordered N S cap h)).2 = h₀ := tailHistory cap h
  have phys : (AffineFit.input A k d scale R hk hd (reordered N S cap h)).2 = AffineFit.generated A k d R hk hd h₀ :=
    congrArg (AffineFit.generated A k d R hk hd) tail
  rw [phys]
  let idx : Fin Q := ⟨i.val*k+j.val,indexBound i j⟩
  calc
    _ = simulate k d R Q A hk hd h₀ idx := blocksApply k d _ i j
    _ = _ := by
      apply congrArg (fun z => GaussianTape.output hk ⟨0,hd⟩ R root L Q (GaussianTape.eta Q) z idx)
      exact prefixLayout hs (Nat.le_add_right (nObs k Q L) (nBits Q root))
        (Nat.le_add_left (nBits Q root) (nObs k Q L)) h

end SeparatedGMM.MachineAffineHistory
