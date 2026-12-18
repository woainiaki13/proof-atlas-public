import SeparatedGMM.MachineGaussianBatch
import SeparatedGMM.TapeLayout

/-! The block order of the probability theorem agrees coordinate-by-coordinate
with the order written by the finite register program. -/
namespace SeparatedGMM.MachineTapeLayout
open Machine MachineCompiler MachineGaussianBatch MachinePilot TapeLayout

theorem indexBound {q m : ℕ} (i : Fin q) (j : Fin m) :
    (i:ℕ)*m+j<q*m := calc
  (i:ℕ)*m+j < (i:ℕ)*m+m := Nat.add_lt_add_left j.isLt _
  _ = ((i:ℕ)+1)*m := (Nat.succ_mul ..).symm
  _ ≤ q*m := Nat.mul_le_mul_right m i.isLt

theorem blocksApply {X : Type*} [MeasurableSpace X] (m q : ℕ) (x : Fin (q*m) → X)
    (i : Fin q) (j : Fin m) : blocks m q x i j=x ⟨(i:ℕ)*m+j,indexBound i j⟩ := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simp only [blocks,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_apply_same]
      rfl
    · simp only [blocks,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk]
      rw [←Fin.succAbove_last_apply r,Fin.insertNth_apply_succAbove,ih,Fin.succAbove_last_apply]
      rfl

def history {d n} (tape : Tape d n) : History d n := (tape.observations,tape.bits)

theorem blockLayout {d n} (tape : Tape d n) (k q L root : ℕ)
    (ho : nObs k q L≤n) (hb : nBits q root≤n) (i : Fin q) :
    (layout k q L root ho hb (history tape)).2 i =
      slice tape ((34000*k+34000*k)+(i:ℕ)*(L+L)) ((i:ℕ)*root^2) root L := by
  apply Prod.ext
  · funext j
    change blocks _ q _ i j=_
    rw [blocksApply]
    have ok := (indexBound i j).trans_le hb
    simp [slice,ok,history,FreshBatches.pastTape]
  · funext j
    change blocks _ q _ i j=_
    rw [blocksApply]
    have h := indexBound i j
    have ok : (34000*k+34000*k)+((i:ℕ)*(L+L)+(j:ℕ))<n :=
      (Nat.add_lt_add_left h _).trans_le ho
    simp only [add_assoc] at ok
    simp [slice,add_assoc,ok,history,FreshBatches.pastTape,split]

theorem pilotLayout {d n} (tape : Tape d n) (k q L root : ℕ)
    (ho : nObs k q L≤n) (hb : nBits q root≤n) :
    (layout k q L root ho hb (history tape)).1 =
      observations tape 0 (34000*k+34000*k) (by unfold nObs at ho; omega) := by
  funext i
  simp [layout,split,FreshBatches.pastTape,observations,history]
  rfl

/-- Starting immediately after the pilot, the finite loop produces exactly
the vector appearing in the product-law guarantee, on every tape. -/
theorem canonicalBatch {d n} (xs : List Bool) (tape : Tape d n) (k q L root R base : ℕ)
    (hk : 0<k) (hd : 0<d) (hr : 0<root) (η : ℝ) (he : 0≤η)
    (ho : nObs k q L≤n) (hb : nBits q root≤n) (s : State)
    (sc : s.samples=34000*k+34000*k) (bc : s.coins=0) (cnt : s.ints 38=q)
    (ptr : 10<s.ints 37) (endPtr : s.ints 37+q≤base)
    (st : Storage s base root L k R η
      (GaussianTape.pilot hk ⟨0,hd⟩ ((layout k q L root ho hb (history tape)).1))) :
    ∃ t c, Executes xs tape batch s t c ∧ c≤(MachineGaussian.cost d root L+184)*q+8 ∧
      (∀ i : Fin q, t.reals (s.ints 37+i)=GaussianTape.output hk ⟨0,hd⟩ R root L q η
        (layout k q L root ho hb (history tape)) i) ∧ t.samples=nObs k q L ∧ t.coins=nBits q root ∧ t.outputRev=s.outputRev := by
  obtain ⟨t,c,run,bound,vals,_,samp,coin,_,_,out,_⟩ := batchExec xs tape base root L k R η _ hd hr he q s st cnt
    ptr endPtr (by simpa [sc] using ho) (by simpa [bc] using hb)
  refine ⟨t,c,run,bound,fun i => ?_,by simpa [sc] using samp,by simpa [bc] using coin,out⟩
  rw [vals,sc,bc,zero_add]
  change _=GaussianTape.reader _ _ _ _ _ _ _ _
  rw [blockLayout]

end SeparatedGMM.MachineTapeLayout
