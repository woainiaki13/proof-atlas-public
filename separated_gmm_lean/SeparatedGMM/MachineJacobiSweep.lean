import SeparatedGMM.MachineJacobiPass

/-! One bounded machine program implements a complete complex Hermitian Jacobi
step on the two physical matrices. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineJacobiSweep
open Machine MachineCompiler MachineSigns MachineEMArith MachineEMLoops JacobiLoop
open MachineBasinNearest (Atom block runBlock blockExec)
open MachineJacobiPlane (Stored index)
open MachineJacobiStride (word active)
open MachineJacobiPivot (width)
open MachineJacobiPrepare (coeff target)
variable {m : ℕ}

def flipOps : List Atom := [.lit (ptr 0) 0,.sub (ptr 10) (ptr 0) (ptr 10)]
def code := Stmt.seq MachineJacobiPrepare.code (.seq (MachineJacobiPass.code false 805 806)
  (.seq (MachineJacobiPass.code false 803 804) (.seq (block flipOps) (MachineJacobiPass.code true 807 808))))

def cap (n a u : ℕ) := MachineJacobiPrepare.cap n a u+3*((112*n+872)*n+72)+16

structure Frame (s t : State) (a u n : ℕ) : Prop extends MachineBasinNearest.IO s t where
  ints : ∀ j, j<703 → ¬active j → t.ints j=s.ints j
  cells : ∀ j, 22<j → (j<a ∨ a+2*(n*n)≤j) → (j<u ∨ u+2*(n*n)≤j) → t.reals j=s.reals j

theorem Frame.fixed {s t : State} {a u n : ℕ} (h : Frame s t a u n) (f : Fixed s) : Fixed t := by
  intro j hj;have le : ptr j≤224 := by unfold ptr;omega
  exact (h.ints _ (by omega) (by unfold active;omega)).trans (f j hj)

private theorem prepStored {s t : State} (f : MachineJacobiPrepare.Frame s t) (a : ℕ) (lo : 22<a)
    {A : Mat m} (h : Stored s a A) : Stored t a A := by
  intro i j; rw [←h i j]
  have high : 22<MachineJacobiPlane.address a i j := by unfold MachineJacobiPlane.address;omega
  simp [word,f.cells _ high,f.cells _ (by omega : 22<MachineJacobiPlane.address a i j+1)]

private theorem passCoeff {s t : State} {b n : ℕ} (h : MachineJacobiPass.Frame s t b n) (lo : 22<b) :
    coeff t=coeff s := by obtain ⟨l,r,p⟩ := h.coeff lo;rw [coeff,coeff,l,r,p]

private theorem flipped (s : State) (f : Fixed s) :
    let t := runBlock flipOps s
    Jacobi.jacobiMatrix (t.reals 7) (t.reals 8) (conj (word t 9))=coeff s ∧
    t.ints=s.ints ∧ ∀ j,22<j →t.reals j=s.reals j := by
  intro t
  have ph : conj (word t 9)=word s 9 := by
    apply Complex.ext <;> simp [word,t,flipOps,runBlock,Atom.act,realReg,setR,write,f 0 (by decide),f 10 (by decide)]
  refine ⟨?_,rfl,?_⟩
  · rw [ph];simp [t,coeff,flipOps,runBlock,Atom.act,setR,write,f 0 (by decide),f 10 (by decide)]
  · intro j hj;simp [t,flipOps,runBlock,Atom.act,setR,write,f 0 (by decide),f 10 (by decide),
      show j≠0 by omega,show j≠10 by omega]

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (A U : Mat m) (a u : ℕ)
    (al : 22<a) (ul : 22<u) (sep : a+2*(width m*width m)≤u ∨ u+2*(width m*width m)≤a)
    (stA : Stored s a A) (stU : Stored s u U) (fx : Fixed s)
    (un : s.ints 699=u) (an : s.ints 701=a) (dim : s.ints 700=width m) (sq : s.ints 702=width m*width m) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap (width m) a u ∧ Frame s t a u (width m) ∧
      Stored t a (next A) ∧ Stored t u (U*rotation A) := by
  let i := (pivot A).1
  let j := (pivot A).2
  let B := target A
  have ne : i≠j := (pivotSpec A).1
  obtain ⟨v,c₁,e₁,k₁,p,theta,vv⟩ := MachineJacobiPrepare.execute xs tape s A a u al stA fx un an dim sq
  have vf : Fixed v := fun b hb => (p.ints _ (by unfold ptr;omega)).trans (fx b hb)
  have dimV : v.ints 700=width m := (p.ints _ (by decide)).trans dim
  have vA := prepStored p a al stA
  have vU := prepStored p u ul stU
  obtain ⟨w,c₂,e₂,k₂,f₂,wU'⟩ := MachineJacobiPass.execute xs tape v false u 805 806 U i j ne ul vf vU
    (by decide) (by decide) vv.uci vv.ucj dimV vv.twice
  have wU : Stored w u (JacobiArray.right U i j B) := by
    change Stored w u (JacobiArray.right U i j (coeff v)) at wU'; rwa [theta] at wU'
  have wA := f₂.other al sep.symm vA
  have wi (k : ℕ) (hk : k=700 ∨ 800≤k) : w.ints k=v.ints k :=
    f₂.ints k (by unfold active;omega) (by omega)
  have dimW := (wi 700 (by omega)).trans dimV
  have twW := (wi 809 (by omega)).trans vv.twice
  obtain ⟨z,c₃,e₃,k₃,f₃,zA'⟩ := MachineJacobiPass.execute xs tape w false a 803 804 A i j ne al (f₂.fixed vf) wA
    (by decide) (by decide) ((wi 803 (by omega)).trans vv.aci) ((wi 804 (by omega)).trans vv.acj) dimW twW
  have wB : coeff w=B := (passCoeff f₂ ul).trans theta
  have zA : Stored z a (JacobiArray.right A i j B) := by
    change Stored z a (JacobiArray.right A i j (coeff w)) at zA'; rwa [wB] at zA'
  have zU := f₃.other ul sep wU
  have zB := (passCoeff f₃ al).trans wB
  let g := runBlock flipOps z
  obtain ⟨gB,gI,gR⟩ := flipped z (f₃.fixed (f₂.fixed vf))
  have flipFrame : MachineJacobiPrepare.Frame z g :=
    ⟨MachineBasinNearest.runIO flipOps z,fun k _ => congrFun gI k,gR⟩
  have gA := prepStored flipFrame a al zA
  have gU := prepStored flipFrame u ul zU
  have gi (k : ℕ) (hk : k=700 ∨ 800≤k) : g.ints k=v.ints k :=
    (congrFun gI k).trans ((f₃.ints k (by unfold active;omega) (by omega)).trans (wi k hk))
  have gf : Fixed g := fun b hb => (congrFun gI _).trans ((f₃.fixed (f₂.fixed vf)) b hb)
  obtain ⟨t,c₄,e₄,k₄,f₄,tA'⟩ := MachineJacobiPass.execute xs tape g true a 807 808
    (JacobiArray.right A i j B) i j ne al gf gA (by decide) (by decide)
    ((gi 807 (by omega)).trans vv.ari) ((gi 808 (by omega)).trans vv.arj)
    ((gi 700 (by omega)).trans dimV) ((gi 809 (by omega)).trans vv.twice)
  have tA : Stored t a (JacobiArray.left (JacobiArray.right A i j B) i j B) := by
    change Stored t a (JacobiArray.left _ i j (Jacobi.jacobiMatrix (g.reals 7) (g.reals 8) (conj (word g 9)))) at tA'
    rwa [show Jacobi.jacobiMatrix (g.reals 7) (g.reals 8) (conj (word g 9))=B from gB.trans zB] at tA'
  have tU := f₄.other ul sep gU
  have equal := JacobiArray.sweep A U
  change (JacobiArray.left (JacobiArray.right A i j B) i j B,JacobiArray.right U i j B) = _ at equal
  have le : 112≤112*width m := by unfold width;omega
  have bound : 56*2+872≤112*width m+872 := by omega
  have k4 := Nat.mul_le_mul_right (width m) bound
  change c₂≤(56*(2*width m)+872)*width m+72 at k₂
  change c₃≤(56*(2*width m)+872)*width m+72 at k₃
  change c₄≤(56*2+872)*width m+72 at k₄
  have twice : 56*(2*width m)=112*width m := by ring
  rw [twice] at k₂ k₃
  have kb₄ := k₄.trans (Nat.add_le_add_right k4 72)
  refine ⟨t,_,e₁.seq (e₂.seq (e₃.seq ((blockExec xs tape flipOps z).seq e₄))),?_,
    ⟨p.toIO.trans (f₂.toIO.trans (f₃.toIO.trans (flipFrame.toIO.trans f₄.toIO))),?_,?_⟩,?_,?_⟩
  · change c₁+(c₂+(c₃+(16+c₄)))≤_;unfold cap
    omega
  · intro k hk ka
    exact (f₄.ints k ka (by omega)).trans ((congrFun gI k).trans ((f₃.ints k ka (by omega)).trans
      ((f₂.ints k ka (by omega)).trans (p.ints k hk))))
  · intro k hk ha hu
    have good : MachineJacobiStride.safeCell k := .inr (.inr (.inr (.inr hk)))
    exact (f₄.cells k good ha).trans ((gR k hk).trans ((f₃.cells k good ha).trans
      ((f₂.cells k good hu).trans (p.cells k hk))))
  · have eqA : JacobiArray.left (JacobiArray.right A i j B) i j B=next A := congrArg Prod.fst equal
    rwa [eqA] at tA
  · have eqU : JacobiArray.right U i j B=U*rotation A := congrArg Prod.snd equal
    rwa [eqU] at tU

end SeparatedGMM.MachineJacobiSweep
