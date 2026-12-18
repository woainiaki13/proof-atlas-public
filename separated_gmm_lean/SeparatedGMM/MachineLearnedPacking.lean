import SeparatedGMM.RecursiveLayerData
import SeparatedGMM.MachinePackedLayer
import SeparatedGMM.MachineUpperFrame

/-! Solve the observed covariance and form the exact dense next-level matrix
with the run-time width guard, including discarded columns and padding. -/
noncomputable section
namespace SeparatedGMM.MachineLearnedPacking
open Machine MachineSigns MachineCompiler MachineOutput MachineGaussianBatch MachineWriteColumn MachinePackScan MachineSelectedArray MachinePackedLayer
  Training RecursiveTraining JacobiLoop TensorProgram TensorPacked RecursiveLayerData

theorem coeffEq {r j N} (c : Schedule) (p : RecursiveTraining.State r j) (rows : Batch r N) (hd : 2≤r*p.1) :
    coeff (columns hd (solve p.2 hd c rows).1 (solve p.2 hd c rows).2) c.threshold c.width=nextMatrix c p rows := by
  let R := solve p.2 hd c rows
  let L := columns hd R.1 R.2
  have len : (kept c.threshold L).length=(selected R.2 c.threshold).card := keepLen .. 
  change coeff L c.threshold c.width=_
  rw [nextMatrix,dif_pos hd]
  change _=if (selected R.2 c.threshold).card≤c.width then dense (c.width+1) (jacobiCoeff hd R.1 (selected R.2 c.threshold)) else _
  funext b i k
  by_cases fit : (selected R.2 c.threshold).card≤c.width
  · rw [if_pos fit]
    by_cases hb : b.val<(selected R.2 c.threshold).card
    · have bound : b.val<(kept c.threshold L).length := len ▸ hb
      simp only [coeff,len.le.trans fit,if_true,bound,dif_pos,dense,hb]
      exact packedEq hd R.1 R.2 c.threshold ⟨b,hb⟩ i k
    · simp [coeff,len,fit,dense,hb]
  · simp [coeff,len,fit]

def code := Stmt.seq MachineJacobiTraining.code MachinePackedLayer.code

structure Input (s : Machine.State) (r h A U P M θPtr : ℕ) : Prop where
  shape : Shape s r h (M+1) (2*(r*h))
  cnt : s.ints 32=r*h
  gram : s.ints 45=A
  basis : s.ints 46=U
  packed : s.ints 47=P
  diag : s.ints 48=2*(r*h+1)
  thresh : s.ints 49=θPtr
  words : s.ints 36=MachinePackedLayer.words r (M+1)
  width : s.ints 33=M

structure Memory (q A U P θPtr : ℕ) : Prop where
  tlow : 30≤θPtr
  ta : θPtr<A
  aTop : A+2*(q*q)≤U
  aDiag : A+q*(2*(q+1))<P
  uTop : U+2*q+q*(2*q)+2≤P

theorem execute {d l r j N} (xs : List Bool) (tape : Tape d l) (s : Machine.State) (c : Schedule)
    (p : RecursiveTraining.State r j) (rows : Batch r N) (hd : 2≤r*p.1) (hh : p.1≤c.width+1)
    (A U P θPtr : ℕ) (inputs : Input s r p.1 A U P c.width θPtr) (mem : Memory (r*p.1) A U P θPtr)
    (th : s.reals θPtr=c.threshold) (gram : MachineJacobiPlane.Stored s A (asMatrix (covariance p.2 hd c rows)))
    (un : s.ints 699=U) (an : s.ints 701=A) (dim : s.ints 700=r*p.1) (level : s.ints 697=c.sweeps) :
    ∃ t cost, Executes xs tape code s t cost ∧
      cost≤MachineJacobiTraining.cap (r*p.1) A U c.sweeps+MachinePackedLayer.cost r p.1 c.width (r*p.1) (2*(r*p.1)) (2*(r*p.1+1)) ∧
      t.ints 30= (RecursiveTraining.step c p rows).1 ∧ MachinePackedLayer.stored t P (nextMatrix c p rows) ∧
      (∀ i, 30 ≤ i → i < A → t.reals i=s.reals i) ∧
      (∀ i,P+MachinePackedLayer.words r (c.width+1) ≤ i → t.reals i=s.reals i) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let q := r*p.1
  let R := solve p.2 hd c rows
  let L := columns hd R.1 R.2
  obtain ⟨tl,ta,aTop,aDiag,uTop⟩ := mem
  obtain ⟨v,ck,run_,bd,fr,diag,basis⟩ := MachineTrainingSolve.executeRaw xs tape s p.2 hd c rows A U (by omega) (by omega) (.inl aTop) gram un an dim level
  have vi (k : ℕ) (lt : k<50) := fr.ints k (by omega) (by omega) (by omega) (by omega) (by omega)
  have shp : Shape v r p.1 (c.width+1) (2*q) := by
    obtain ⟨i,ii,iii,iv⟩ := inputs.shape; constructor <;> rw [vi _ (by decide)] <;> assumption
  have len : L.length=q := by simp [L,MachineSelectedArray.columns,q]; omega
  have th' : realReg v 49=c.threshold := by
    change v.reals (v.ints 49)=_
    rw [vi _ (by decide),inputs.thresh,fr.cells _ (by omega) (Or.inl ta) (Or.inl (by omega)),th]
  obtain ⟨t,ct,pack,bd',rank_,slab,_,cells,ts,tc,to_⟩ := MachinePackedLayer.execute xs tape L v A U P c.width (2*q) (2*(q+1)) c.threshold
    shp (by rw [vi _ (by decide),inputs.cnt,len]) ((vi _ (by decide)).trans inputs.gram) ((vi _ (by decide)).trans inputs.basis)
    ((vi _ (by decide)).trans inputs.packed) ((vi _ (by decide)).trans inputs.diag) th' hh (by omega)
    (by rw [vi _ (by decide),inputs.thresh]; omega) (by rw [vi _ (by decide),inputs.thresh]; omega) (by omega) (by omega)
    (by rwa [len]) (by rwa [len]) (weights v A U hd R.1 R.2 diag basis)
    ((vi _ (by decide)).trans inputs.words) ((vi _ (by decide)).trans inputs.width)
  rw [len] at bd'
  refine ⟨t,_,run_.seq pack,Nat.add_le_add bd bd',?_,?_,
    fun i lo hi=>(cells _ (by omega) (Or.inl (by omega))).trans (fr.cells _ (by omega) (Or.inl hi) (Or.inl (by omega))),
    ?_,ts.trans fr.samples,tc.trans fr.coins,to_.trans fr.output⟩
  · rw [rank_,afterWidth,dif_pos hd]; simp only [rank,L,keepLen,R]
  · exact coeffEq c p rows hd ▸ slab
  · intro i hi
    change U+2*q+q*(2*q)+2≤P at uTop
    have square : q*(2*q)=2*(q*q) := by ring
    exact (cells _ (by omega) (Or.inr hi)).trans (fr.cells _ (by omega) (Or.inr (by omega)) (Or.inr (by change U+2*(q*q) ≤ i; omega)))

end SeparatedGMM.MachineLearnedPacking
