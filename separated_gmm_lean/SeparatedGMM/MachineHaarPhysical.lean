import SeparatedGMM.MachineHaarProject
import SeparatedGMM.MachinePhysicalOffsets

/-! A shared cached rotation of every physical row in the high-dimensional
branch. Training, testing and the seed use the row ordering in highBlock. -/
namespace SeparatedGMM.MachineHaarPhysical
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAffinePower (inVec apart)
open MachinePhysicalOffsets
open MachineHaarCache (QR)

def code := Stmt.seq MachineHaarCache.code MachineHaarProject.code
def cost (p m : ℕ) := MachineHaarCache.cost p+MachineHaarProject.cost p m

theorem costEq (p m : ℕ) : cost p m =
    152*p^3+408*p^2+368*p+184+(120*p^2+136*p+64)*m := by
  rw [cost,MachineHaarCache.costEq,MachineHaarProject.costEq]; ring

structure Saved {p m} (L : MachineHaarCache.Layout p) (P : MachineHaarProject.Layout L m)
    (s t : State) (g : Fin (p*p) → ℝ) : Prop where
  rotation : QR t L g
  zero : inVec t L.origin (0 : Point p)
  frame : MachineHaarCache.Frame s t
  memory : ∀ j, 9≤j → (j<L.rotation ∨ L.rotation+p*p≤j) → (j<L.origin ∨ L.origin+p≤j) →
    (j<P.output ∨ P.output+m*p≤j) → t.reals j=s.reals j

private theorem apartAt {a b m n : ℕ} (h : apart a m b n) (i : ℕ) (hi : i<m) :
    a+i<b ∨ b+n≤a+i := by unfold apart at h; omega

theorem run {d n p m} (xs : List Bool) (tape : Tape d n) (s : State) (L : MachineHaarCache.Layout p)
    (P : MachineHaarProject.Layout L m) (g : Fin (p*p) → ℝ) (X : Fin m → Point p) (ports : MachineHaarProject.Ports P s)
    (seed : ∀ i : Fin (p*p),s.reals (L.seed+i)=g i) (raw : ∀ i : Fin m,inVec s (P.input+i.val*p) (X i))
    (inQR : apart P.input (m*p) L.rotation (p*p)) (inZero : apart P.input (m*p) L.origin p) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost p m ∧ Saved L P s t g ∧
      (∀ i : Fin m,inVec t (P.output+i.val*p) (TensorPhysicalArray.rotated (HaarGS.fromTape p g) (X i))) := by
  obtain ⟨a,c,cache_,cap,qr,z,fr,mem⟩ := MachineHaarCache.run xs tape s L g ports.toPorts seed
  have ap : MachineHaarProject.Ports P a := ⟨⟨(fr.regs _ (by omega)).trans ports.dim,(fr.regs _ (by omega)).trans ports.seed,
    (fr.regs _ (by omega)).trans ports.rotation,(fr.regs _ (by omega)).trans ports.origin⟩,
    (fr.regs _ (by omega)).trans ports.input,(fr.regs _ (by omega)).trans ports.count,(fr.regs _ (by omega)).trans ports.output⟩
  have vals (i : Fin m) (j : Fin p) : a.reals (P.input+i.val*p+j)=X i j := by
    have off := MachineTapeLayout.indexBound i j
    have lo := P.inLo
    have pre := mem (P.input+(i.val*p+j)) (by omega) (apartAt inQR _ off) (apartAt inZero _ off)
    rw [←Nat.add_assoc] at pre
    exact pre.trans (raw i j)
  obtain ⟨t,project_,bank,tf,tm⟩ := MachineHaarProject.run xs tape a L P g X ap qr z vals
  refine ⟨t,_,cache_.seq project_,Nat.add_le_add_right cap _,⟨?_,?_,
    ⟨⟨tf.samples.trans fr.samples,tf.coins.trans fr.coins,tf.output.trans fr.output,tf.inputPos.trans fr.inputPos⟩,
      fun j hj=>(tf.regs j hj).trans (fr.regs j hj)⟩,
    fun j lo nq nz no_=>(tm j lo no_).trans (mem j lo nq nz)⟩,bank⟩
  · intro i j
    have off := MachineTapeLayout.indexBound i j
    have lo := L.qrLo
    have keep := tm (L.rotation+(i.val*p+j)) (by omega) (apartAt P.qrOut _ off)
    rw [←Nat.add_assoc] at keep
    exact keep.trans (qr i j)
  · intro j
    exact (tm (L.origin+j) (by have := L.zeroLo; omega) (apartAt P.zeroOut _ j.isLt)).trans (z j)

theorem trainBound (k : ℕ) {H n N T} (l : Fin H) (j : Fin n) (u : Fin N) (side : Fin 2) :
    trainPoint k n N T l j u side < highRaw k H n N T := by
  have a := MachineTapeLayout.indexBound u side
  have b := Nat.mul_le_mul_right (N*2) j.isLt
  have c := Nat.mul_le_mul_right (n*(N*2)+T) l.isLt
  rw [Nat.succ_mul] at b c
  unfold trainPoint highRaw; omega

theorem testBound (k : ℕ) {H n N T} (l : Fin H) (j : Fin T) :
    testPoint k n N T l j < highRaw k H n N T := by
  have c := Nat.mul_le_mul_right (n*(N*2)+T) l.isLt
  rw [Nat.succ_mul] at c
  have h := j.isLt
  unfold testPoint highRaw; omega

/-- The high-block layout uses the initial p² normals for Q, and the subsequent
normal cells for training perturbations. Every training side and test point
is stored under the same Q. Their order is the one in the physical decoder. -/
theorem highExec {d n p k H levels samples tests} (xs : List Bool) (tape : Tape d n) (s : State)
    (L : MachineHaarCache.Layout p) (P : MachineHaarProject.Layout L (highRaw k H levels samples tests))
    (X : ℕ → Point p) (g : ℕ → ℝ) (ports : MachineHaarProject.Ports P s)
    (seed : ∀ i : Fin (p*p),s.reals (L.seed+i)=g i.val)
    (raw : ∀ i : Fin (highRaw k H levels samples tests),inVec s (P.input+i.val*p) (X i.val))
    (inQR : apart P.input (highRaw k H levels samples tests*p) L.rotation (p*p))
    (inZero : apart P.input (highRaw k H levels samples tests*p) L.origin p) :
    let G := fun i : Fin (p*p)=>g i.val
    let Q := HaarGS.fromTape p G
    ∃ t c, Executes xs tape code s t c ∧ c≤cost p (highRaw k H levels samples tests) ∧ Saved L P s t G ∧
      (∀ (l : Fin H) (j : Fin levels) (u : Fin samples) (side : Fin 2),
        let idx := trainPoint k levels samples tests l j u side
        inVec t (P.output+idx*p) (TensorPhysicalArray.rotated Q (X idx))) ∧
      (∀ (l : Fin H) (j : Fin tests),
        let idx := testPoint k levels samples tests l j
        inVec t (P.output+idx*p) (TensorPhysicalArray.rotated Q (X idx))) := by
  intro G Q
  obtain ⟨t,c,ex,cap,saved,bank⟩ := run xs tape s L P G (fun i=>X i.val) ports seed raw inQR inZero
  exact ⟨t,c,ex,cap,saved,fun l j u side=>bank ⟨_,trainBound k l j u side⟩,
    fun l j=>bank ⟨_,testBound k l j⟩⟩

end SeparatedGMM.MachineHaarPhysical
