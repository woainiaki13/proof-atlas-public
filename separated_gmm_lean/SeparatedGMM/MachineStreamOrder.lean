import SeparatedGMM.FullInitialization
import SeparatedGMM.MachineTapeLayout

/-! An explicit permutation of the physical raw observations and coin indices
puts the jointly generated Gaussian scalars first. The machine writes untouched
raw points immediately afterwards. No simulator coordinate is generated twice. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SeparatedGMM.MachineStreamOrder
open Machine PhysicalLayout FullInitialization
variable {k d n : ℕ}

def swapIndex (a b i : ℕ) := if i<a then b+i else if i<a+b then i-a else i

private theorem within {a b n i : ℕ} (cap : a+b≤n) (hi : i<n) : swapIndex a b i<n := by
  unfold swapIndex; split_ifs <;> omega

private theorem twice (a b i : ℕ) : swapIndex b a (swapIndex a b i)=i := by
  unfold swapIndex; split_ifs <;> omega

def exchange (a b n : ℕ) (cap : a+b≤n) : Fin n ≃ Fin n where
  toFun i := ⟨swapIndex a b i.val,within cap i.isLt⟩
  invFun i := ⟨swapIndex b a i.val,within (by omega) i.isLt⟩
  left_inv i := Fin.ext (twice a b i.val)
  right_inv i := Fin.ext (twice b a i.val)

theorem rereadLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a b n : ℕ) (cap : a+b≤n) :
    MeasurePreserving (fun x : Fin n → X => fun i => x (exchange a b n cap i))
      (Sampling.tape μ n) (Sampling.tape μ n) :=
  by
    convert measurePreserving_piCongrLeft (fun _ : Fin n => μ) (exchange a b n cap).symm using 1
    funext x i; simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]

/-- The outer source has raw+sim slots, sim=O+B. The simulator consumes
its first O observations and B coins. The following raw points are distinct
from those O; the unused observation suffix is allowed by the card's history. -/
def reorder (raw O B : ℕ) (h : History d (raw+(O+B))) : History d (raw+(O+B)) :=
  (fun i => h.1 (exchange raw O _ (by omega) i), fun i => h.2 (exchange raw (O+B) _ (by omega) i))

theorem reorderLaw (P : Parameters k d) (raw O B : ℕ) :
    MeasurePreserving (reorder (d:=d) raw O B) (historyLaw P (raw+(O+B))) (historyLaw P (raw+(O+B))) :=
  (rereadLaw P.law raw O _ (by omega)).prod (rereadLaw fair raw (O+B) _ (by omega))

theorem observed (raw O B : ℕ) (h : History d (raw+(O+B))) (i : Fin raw) :
    (AffineFit.partition raw (O+B) (reorder raw O B h)).1 i = h.1 ⟨O+i,by omega⟩ := by
  have eq : swapIndex raw O i = O+i := by simp [swapIndex,i.isLt]
  change h.1 ⟨_,_⟩=_
  exact congrArg h.1 (Fin.ext eq)

private theorem simObs (raw O B : ℕ) (h : History d (raw+(O+B))) (i : Fin O) :
    (AffineFit.partition raw (O+B) (reorder raw O B h)).2.1 ⟨i,by omega⟩ = h.1 ⟨i,by omega⟩ := by
  have e : swapIndex raw O (raw+i)=i := by unfold swapIndex; split_ifs <;> omega
  exact congrArg h.1 (Fin.ext e)
private theorem simBits (raw O B : ℕ) (h : History d (raw+(O+B))) (i : Fin B) :
    (AffineFit.partition raw (O+B) (reorder raw O B h)).2.2 ⟨i,by omega⟩ = h.2 ⟨i,by omega⟩ := by
  have e : swapIndex raw (O+B) (raw+i)=i := by unfold swapIndex; split_ifs <;> omega
  exact congrArg h.2 (Fin.ext e)

theorem simLayout (k q L root raw : ℕ)
    (h : History d (raw+(TapeLayout.nObs k q L+TapeLayout.nBits q root))) :
    let O := TapeLayout.nObs k q L
    let B := TapeLayout.nBits q root
    TapeLayout.layout k q L root (Nat.le_add_right ..) (Nat.le_add_left ..)
      (AffineFit.partition raw (O+B) (reorder raw O B h)).2 =
    TapeLayout.layout k q L root (show O≤raw+(O+B) by omega) (show B≤raw+(O+B) by omega) h := by
  intro O B
  have eo : FreshBatches.pastTape (Nat.le_add_right O B) (AffineFit.partition raw (O+B) (reorder raw O B h)).2.1 =
      FreshBatches.pastTape (show O≤raw+(O+B) by omega) h.1 := funext (simObs raw O B h)
  have eb : FreshBatches.pastTape (Nat.le_add_left B O) (AffineFit.partition raw (O+B) (reorder raw O B h)).2.2 =
      FreshBatches.pastTape (show B≤raw+(O+B) by omega) h.2 := funext (simBits raw O B h)
  unfold TapeLayout.layout; rw [eo,eb]

def firstRead (A k d s R : ℕ) (hk : 3≤k) (hd : 0<d) (ks : k≤s) (hr : 1≤R)
    (h : History d (budget A k d s R hk ks hr)) : Parameters k d :=
  let B := ProjectedCoarse.stage k (min d k) s R hk ks hr
  let L := FullInitialization.layout k d s R B
  let O := TapeLayout.nObs k L.scalars (GaussianTape.rejectCount k L.scalars)
  let G := TapeLayout.nBits L.scalars (GaussianTape.rootCount A k R L.scalars)
  read A k d s R hk hd ks hr (reorder L.raw O G h)

theorem firstBasin :
    ∃ A : ℕ, 1≤A ∧ ∀ {k d s R : ℕ} (P : Parameters k d) (hk : 3≤k) (hd : 0<d) (ks : k≤s) (hr : 1≤R),
      P.Promised s R ProjectedCoarse.fullSep →
      (historyLaw P (budget A k d s R hk ks hr)).real {h | ¬∃ τ, BasinInitialization.Basin P (firstRead A k d s R hk hd ks hr h) τ}≤541/10000 := by
  obtain ⟨A,hA,cap⟩ := physicalBasin
  refine ⟨A,hA,?_⟩
  intro k d s R P hk hd ks hr hp
  let B := ProjectedCoarse.stage k (min d k) s R hk ks hr
  let L := FullInitialization.layout k d s R B
  let O := TapeLayout.nObs k L.scalars (GaussianTape.rejectCount k L.scalars)
  let G := TapeLayout.nBits L.scalars (GaussianTape.rootCount A k R L.scalars)
  let q := read A k d s R hk hd ks hr
  have mb : MeasurableSet {h | ∃ τ,BasinInitialization.Basin P (q h) τ} := by
    rw [Set.setOf_exists]; exact MeasurableSet.iUnion (fun τ => BasinInitialization.measurableBasin P q (readMeasurable A s R P hk hd ks hr) τ)
  exact ((reorderLaw P L.raw O G).measureReal_preimage mb.compl.nullMeasurableSet).le.trans (cap P hk hd ks hr hp)

end SeparatedGMM.MachineStreamOrder
