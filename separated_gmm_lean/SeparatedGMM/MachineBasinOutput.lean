import SeparatedGMM.MachineBasinGroup
import SeparatedGMM.MachineBasinProject

/-! Store a component weight and standard deviation with literal guards before
division and square root. The zero- and one-member variance convention agrees
with the proper estimator on every tape. -/
noncomputable section
open scoped BigOperators
namespace SeparatedGMM.MachineBasin
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch AffineSampling

def putWeight : RBlock := .ops [.div 543 524 545]
def defaultScale : RBlock := .ops [.lit 543 1]
def putScale : RBlock := .le 524 528 defaultScale <| .seq
  (.ops [.sub 530 524 528,.mul 530 530 544,.div 530 531 530])
  (.le 530 529 defaultScale (.ops [.root 543 530]))

theorem weightSpec (s : State) (h : ColPointers s) (den : s.ints 545=20) (hn : s.reals 20≠0) :
    putWeight.valid s ∧ (putWeight.run s).reals (s.ints 543)=s.reals 11/s.reals 20 ∧
    ∀ j,j≠s.ints 543 → (putWeight.run s).reals j=s.reals j := by
  simp [putWeight,RBlock.run,RBlock.valid,validOps,evalOps,RealOp.eval,RealOp.ok,setR,write,realReg,h.count,den,hn]
  intro j ne; simp [ne]

theorem scaleSpec {d N} (s : State) (h : ColPointers s) (hd : 0<d) (G : Finset (Fin N)) (X : Fin N → Point d)
    (dp : s.ints 544=18) (dim : s.reals 18=(d:ℝ)) (unit : s.reals 15=1) (zero : s.reals 16=0)
    (count : s.reals 11=(G.card:ℝ)) (energy : s.reals 19=BasinScatter.centerEnergy G X)
    (ptr : 32≤s.ints 543) :
    putScale.valid s ∧ (putScale.run s).reals (s.ints 543)=(BasinInitialization.safeScale (BasinScatter.variance G X):ℝ) ∧
    ∀ j,j≠s.ints 543 → j≠17 → (putScale.run s).reals j=s.reals j := by
  obtain ⟨⟨_,hc,_,_,_,ho⟩,hz,ht,he⟩ := h
  have ne (j : ℕ) (hj : j<32) : s.ints 543≠j := by omega
  have keep : ∀ j,j≠s.ints 543 → j≠17 → (putScale.run s).reals j=s.reals j := by
    intro j dest tmp
    apply (putScale.frame s).2.2
    intro p hp
    simp [putScale,defaultScale,RBlock.writes,RealOp.dest] at hp
    rcases hp with rfl|rfl|rfl <;> first | exact dest | rwa [ht]
  rw [scalarValue]
  by_cases small : (G.card:ℝ)≤1
  · refine ⟨?_,?_,keep⟩ <;>
      simp [putScale,defaultScale,RBlock.valid,RBlock.run,validOps,evalOps,RealOp.eval,RealOp.ok,setR,realReg,write,hc,ho,unit,count,small]
  · have denom : ((G.card:ℝ)-1)*(d:ℝ)≠0 := mul_ne_zero (sub_ne_zero.mpr (ne_of_gt (lt_of_not_ge small))) (by exact_mod_cast hd.ne')
    let v := BasinScatter.centerEnergy G X/(((G.card:ℝ)-1)*d)
    have comm : BasinScatter.centerEnergy G X/((d:ℝ)*((G.card:ℝ)-1))=v := by dsimp [v];rw [mul_comm]
    rw [if_neg small,comm]
    rcases le_or_gt v 0 with neg|pos
    · refine ⟨?_,?_,keep⟩ <;>
        simp [putScale,defaultScale,RBlock.valid,RBlock.run,validOps,evalOps,RealOp.eval,RealOp.ok,setR,realReg,write,hc,ho,hz,ht,he,dp,unit,zero,count,energy,dim,denom,small,v,neg]
    · refine ⟨?_,?_,keep⟩ <;>
        simp [putScale,defaultScale,RBlock.valid,RBlock.run,validOps,evalOps,RealOp.eval,RealOp.ok,setR,realReg,write,hc,ho,hz,ht,he,dp,unit,zero,count,energy,dim,denom,small,v,not_le.mpr pos,pos.le]

end SeparatedGMM.MachineBasin
