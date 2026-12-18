import SeparatedGMM.MachinePackScan
import SeparatedGMM.MachineTrainingSolve

/-! Numerical order and coordinate layout of the retained-column scan match
the dense padded data of the compact recursive tensor program. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineSelectedArray
open Machine MachineTensorRow MachinePackScan MachineJacobiPlane JacobiLoop RecursiveTraining TensorProgram TensorPacked Training Capture

def columns {r h} (hd : 2≤r*h) (B : OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2)))) (a : Idx (r*h-2) → ℝ) :
    List (Column r h) := (List.finRange (2+(r*h-2))).map (fun b=>(a (finSumFinEquiv.symm b),fun i j=>B (finSumFinEquiv.symm b) ((slots r h hd).symm (i,j))))

theorem keptMap {ι r h} (l : List ι) (a : ι → ℝ) (v : ι → Fin r → Fin h → ℂ) (θ : ℝ) :
    kept θ (l.map (fun i=>(a i,v i)))=(l.filter (fun i=>decide (θ<a i))).map (fun i=>(a i,v i)) := by
  induction l with
  | nil=>rfl
  | cons b l ih=> by_cases hit : θ<a b <;> simpa [kept,hit] using ih

theorem keepLen {r h} (hd : 2≤r*h) (B : OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2)))) (a : Idx (r*h-2) → ℝ) (θ : ℝ) :
    (kept θ (columns hd B a)).length=(selected a θ).card := by
  unfold columns; rw [keptMap,List.length_map]; exact TensorColumnSelection.len a θ

theorem counted {r h} (L : List (Column r h)) (θ : ℝ) :
    MachineColumnCount.count (L.map Prod.fst) θ=(kept θ L).length := by
  induction L with
  | nil=>rfl
  | cons k l ih=>by_cases hit : θ<k.1 <;> simp [MachineColumnCount.count,kept,hit] at ih ⊢ <;> omega

theorem packedEq {r h} (hd : 2≤r*h) (B : OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2)))) (a : Idx (r*h-2) → ℝ) (θ : ℝ)
    (b : Fin (selected a θ).card) (i : Fin r) (k : Fin K) :
    packWord ((kept θ (columns hd B a))[b]'(by rw [keepLen]; exact b.isLt)).2 i k =
      pad K (jacobiCoeff hd B (selected a θ) b i) k := by
  simp only [columns,keptMap,Fin.getElem_fin,List.getElem_map]
  by_cases hk : k.val<h
  · simp only [packWord,hk,dif_pos,pad]
    unfold jacobiCoeff; rw [TensorColumnSelection.ordinal]; rfl
  · simp [packWord,hk,pad]

theorem weights {r h} (s : State) (A U : ℕ) (hd : 2≤r*h) (B : OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2)))) (a : Idx (r*h-2)→ℝ)
    (diag : ∀ i,s.reals (address A i i)=a i) (matrix : ∀ i b,MachineJacobiStride.word s (address U i b)=B b i) :
    MachinePackScan.stored s A U (2*(r*h)) (2*((r*h)+1)) (columns hd B a) := by
  have dim : MachineJacobiPivot.width (r*h-2)=r*h := by unfold MachineJacobiPivot.width; omega
  have field (b : Fin (columns hd B a).length) (bn : b.val<2+(r*h-2)) :
      (columns hd B a)[b]=(a (finSumFinEquiv.symm ⟨b.val,bn⟩),fun i k=>B (finSumFinEquiv.symm ⟨b.val,bn⟩) ((slots r h hd).symm (i,k))) := by
    change (List.map _ (List.finRange (2+(r*h-2))))[b.val]'(b.isLt)=_
    rw [List.getElem_map,List.getElem_finRange]; rfl
  constructor
  · intro b
    have bn : b.val<2+(r*h-2) := by simpa [columns] using b.isLt
    let i := finSumFinEquiv.symm (⟨b.val,bn⟩:Fin (2+(r*h-2)))
    have ix : index i=b.val := by simp [index,i]
    rw [field b bn]
    have eq := diag i
    unfold address at eq; rw [dim,ix] at eq
    simpa [i,show A+b.val*(2*(r*h+1))=A+2*(b.val*(r*h)+b.val) by ring] using eq
  · intro b i k
    have bn : b.val<2+(r*h-2) := by simpa [columns] using b.isLt
    let col := finSumFinEquiv.symm (⟨b.val,bn⟩:Fin (2+(r*h-2)))
    let row := (slots r h hd).symm (i,k)
    have bx : index col=b.val := by simp [index,col]
    have rx : index row=i.val*h+k.val := by
      unfold index row slots; simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [field b bn]
    have eq := matrix row col
    unfold address at eq; rw [dim,rx,bx] at eq
    simpa [col,row,show U+2*b.val+(i.val*h+k.val)*(2*(r*h))=
      U+2*((i.val*h+k.val)*(r*h)+b.val) by ring,atCell,MachineJacobiStride.word] using eq

end SeparatedGMM.MachineSelectedArray
