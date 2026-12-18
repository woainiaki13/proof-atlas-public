import SeparatedGMM.MachineAnnulusCopy
import SeparatedGMM.MachinePackedLayer

/-! Copy a trained slab from Jacobi scratch into the permanent contiguous
prefix before reusing the covariance/solver workspace at the next level. -/
noncomputable section
namespace SeparatedGMM.MachineLayerCommit
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorNetwork MachineTensorRow

theorem copyDown {d n l} (xs : List Bool) (tape : Tape d n) (s : State) (len : s.ints 418=l)
    (order : s.ints 423≤s.ints 416) :
    ∃ t, Executes xs tape MachineAnnulusCopy.command s t (48*l+8) ∧ (∀ i<l,t.reals (s.ints 423+i)=s.reals (s.ints 416+i)) ∧
      (∀ j,j<s.ints 423 ∨ s.ints 423+l≤j → t.reals j=s.reals j) ∧ t.ints 423=s.ints 423+l ∧
      (∀ j,j≠416 → j≠418 → j≠423 → t.ints j=s.ints j) ∧ MachineAnnulusScan.IO s t := by
  induction l generalizing s with
  | zero=>exact ⟨s,.untilDone (g:=.zero 418) len,fun _ hi=>by omega,fun _ _=>rfl,rfl,fun _ _ _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  | succ l ih=>
    let a := setI s 418 l
    let b := setR a 423 (a.reals (a.ints 416))
    let e := assigned b [.inc 416,.inc 423]
    have dec_ : Executes xs tape (.prim (.dec 418) rfl) s a 8 := by apply Executes.prim; simp [a,Machine.step,place,setI,len]
    have cp : Executes xs tape (.prim (.copy 423 416) rfl) a b 8 := .prim rfl
    have ptr : e.ints 423=s.ints 423+1 := rfl
    have src : e.ints 416=s.ints 416+1 := rfl
    have mem (j : ℕ) (out : j≠s.ints 423) : e.reals j=s.reals j := by
      change write s.reals (s.ints 423) _ j=_; simp [write,out]
    obtain ⟨t,ex,vals,keep,p,regs,io⟩ := ih e rfl (by omega)
    have nz : ¬(Guard.zero 418).holds s := by change s.ints 418≠0; omega
    refine ⟨t,?_,?_,fun j esc=>(keep _ (by omega)).trans (mem _ (by omega)),by omega,?_,⟨io.samples,io.coins,io.inputPos,io.output⟩⟩
    · convert Executes.untilIter nz (dec_.seq (cp.seq (assignmentsExec xs tape [.inc 416,.inc 423] b))) ex using 1
      change _=8+(8+(8+16))+8+(48*l+8); omega
    · intro i hi; cases i with
      | zero=>
        simp only [Nat.add_zero]; rw [keep _ (Or.inl (by omega))]
        change write s.reals (s.ints 423) (s.reals (s.ints 416)) (s.ints 423)=_; simp [write]
      | succ i=>have v := vals i (by omega); rw [src,ptr,mem _ (by omega)] at v; simpa +arith using v
    · intro j h1 h2 h3; simpa [e,b,a,assigned,Assignment.act,setR,setI,write,h1,h2,h3] using regs j h1 h2 h3

open TensorProgram MachinePackScan
theorem append {r K} (l : List (Coeff r K K)) (a : Coeff r K K) (s t : State) (C P : ℕ)
    (old : Matrices s C l) (slab : MachinePackedLayer.stored s P a)
    (copy : ∀ j < MachinePackedLayer.words r K,t.reals (C+2*(l.length*K*r*K)+j)=s.reals (P+j))
    (low : ∀ j,j<C+2*(l.length*K*r*K) → t.reals j=s.reals j) :
    Matrices t C (l++[a]) := by
  intro d b i k
  by_cases prev : d.val<l.length
  · let q : Fin l.length := ⟨d,prev⟩
    let rb : Fin (l.length*K) := ⟨d*K+b,MachineTapeLayout.indexBound q b⟩
    let ci : Fin (l.length*K*r) := ⟨(rb:ℕ)*r+i,MachineTapeLayout.indexBound rb i⟩
    have bound := MachineTapeLayout.indexBound ci k
    change coeffOffset K r d b i k<l.length*K*r*K at bound
    unfold cell atCell
    rw [low _ (by omega), low _ (by omega)]
    simpa only [Fin.getElem_fin,List.getElem_append_left prev] using old q b i k
  · have eq : d.val=l.length := by have := d.isLt; simp only [List.length_append,List.length_singleton] at this; omega
    have bz := MachineTapeLayout.indexBound b i
    let ix : Fin (K*r) := ⟨b.val*r+i.val,bz⟩
    have sz := MachineTapeLayout.indexBound ix k
    change (b.val*r+i.val)*K+k.val<K*r*K at sz
    have words : MachinePackedLayer.words r K=2*(K*r*K) := by unfold MachinePackedLayer.words size; ring
    have start : C+2*coeffOffset K r d b i k=C+2*(l.length*K*r*K)+2*((b.val*r+i.val)*K+k.val) := by
      unfold coeffOffset; rw [eq]; ring
    have slabEq : slabPos P r K b+2*(i.val*K+k.val)=P+2*((b.val*r+i.val)*K+k.val) := by unfold slabPos size; ring
    have end1 : C+2*coeffOffset K r d b i k+1=C+2*(l.length*K*r*K)+(2*((b.val*r+i.val)*K+k.val)+1) := by omega
    have hcell := slab b i k
    unfold cell atCell at hcell ⊢
    rw [slabEq] at hcell
    rw [end1,start,copy _ (by rw [words]; omega),copy _ (by rw [words]; omega),Fin.getElem_fin,List.getElem_append_right (by omega)]
    simpa [eq,Nat.add_assoc] using hcell

end SeparatedGMM.MachineLayerCommit
