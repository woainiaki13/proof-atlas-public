import SeparatedGMM.MachineHaarBank

/-! Direct finite-array coordinates of the physical high-dimensional decoder.
The same rows and scalar coordinates feed the scale seed, cached rotation,
training views and fresh test panels. -/
namespace SeparatedGMM.MachineAffineHighRows
open MachinePhysicalOffsets
variable {k p r n N T H : ℕ}
local notation "A" => HighPhysical.layout k p r n N T H

def extend {α : Type*} [Zero α] {m : ℕ} (f : Fin m→α) (j : ℕ) := if h : j<m then f ⟨j,h⟩ else 0

theorem extendAt {α : Type*} [Zero α] {m : ℕ} (f : Fin m→α) (i : ℕ) (h : i<m) : extend f i=f ⟨i,h⟩ := by simp [extend,h]

theorem extended (X : Fin (A).raw→Point p) (g : Fin (A).scalars→ℝ) :
    (A).decode (X,g)=atOffset A (extend X) (extend g) 0 0 := by
  unfold atOffset
  congr 1
  apply Prod.ext <;> funext i <;> simp [extend]

theorem rawCount : (A).raw=highRaw k H n N T := (highCounts k p r H n N T).1
theorem scalarCount : (A).scalars=highNormals p r H n N := (highCounts k p r H n N T).2

theorem seedRoom : p*p≤(A).scalars := by
  rw [scalarCount];exact Nat.le_add_right _ _

theorem initialRoom : 3400*k+3400*k≤(A).raw := by
  rw [rawCount]; unfold highRaw; omega

theorem initial (X : Fin (A).raw→Point p) (g : Fin (A).scalars→ℝ) (i : Fin (3400*k+3400*k)) :
    ((A).decode (X,g)).1.1 i=X (i.castLE initialRoom) := by
  rw [extended X g,highBlock]; exact extendAt X i (i.isLt.trans_le initialRoom)

theorem seedNormal (X : Fin (A).raw→Point p) (g : Fin (A).scalars→ℝ) (i : Fin (p*p)) :
    ((A).decode (X,g)).1.2 i=g (i.castLE seedRoom) := by
  rw [extended X g,highBlock]; exact extendAt g i (i.isLt.trans_le seedRoom)

theorem seedQ (X : Fin (A).raw→Point p) (g : Fin (A).scalars→ℝ) (l : ℕ) :
    SeededPhysical.seedQ ((A).decode (X,g)).1 l=HaarGS.fromTape p (fun i=>g (i.castLE seedRoom)) := by
  unfold SeededPhysical.seedQ
  congr 1;funext i;exact seedNormal X g i

theorem trainIndex (l : Fin H) (j : Fin n) (u : Fin N) (side : Fin 2) :
    trainPoint k n N T l j u side<(A).raw := (MachineHaarPhysical.trainBound k l j u side).trans_le rawCount.ge
theorem testIndex (l : Fin H) (j : Fin T) :
    testPoint k n N T l j<(A).raw := (MachineHaarPhysical.testBound k l j).trans_le rawCount.ge
theorem noiseIndex (l : Fin H) (j : Fin n) (u : Fin N) (i : Fin (r+r)) :
    perturbation p r n N l j u i<(A).scalars := (MachineHaarBank.perturbBound p l j u i).trans_le scalarCount.ge

theorem trainLeft (X : Fin (A).raw→Point p) (g : Fin (A).scalars→ℝ) (l : Fin H) (j : Fin n) (u : Fin N) :
    ((((A).decode (X,g)).2 l).1 j u).1.1=X ⟨_,trainIndex l j u 0⟩ := by
  rw [extended X g,highBlock]; exact extendAt X (trainPoint k n N T l j u 0) (trainIndex l j u 0)
theorem trainRight (X : Fin (A).raw→Point p) (g : Fin (A).scalars→ℝ) (l : Fin H) (j : Fin n) (u : Fin N) :
    ((((A).decode (X,g)).2 l).1 j u).1.2=X ⟨_,trainIndex l j u 1⟩ := by
  rw [extended X g,highBlock]; exact extendAt X (trainPoint k n N T l j u 1) (trainIndex l j u 1)
theorem test (X : Fin (A).raw→Point p) (g : Fin (A).scalars→ℝ) (l : Fin H) (j : Fin T) :
    (((A).decode (X,g)).2 l).2 j=X ⟨_,testIndex l j⟩ := by
  rw [extended X g,highBlock];simp [extend,testIndex l j]
theorem noise (X : Fin (A).raw→Point p) (g : Fin (A).scalars→ℝ) (l : Fin H) (j : Fin n) (u : Fin N) (i : Fin (r+r)) :
    ((((A).decode (X,g)).2 l).1 j u).2 i=g ⟨_,noiseIndex l j u i⟩ := by
  rw [extended X g,highBlock];simp [extend,noiseIndex l j u i]

end SeparatedGMM.MachineAffineHighRows
