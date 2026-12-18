import SeparatedGMM.MachineTrainingConstants
import SeparatedGMM.MachineTrainingStageABI
import SeparatedGMM.MachineAffineFrame

/-! Preserve the computed clipping radius and threshold in the outer arena,
and form the batch normalization from the public integer row count. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingSpill
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineTrainingStage

def routes : List Assignment := [.const 52 20,.const 53 21,.const 54 9,.const 55 8]
def inverse := Stmt.branch (.zero 1041) (.prim (.literal 1618 0) rfl) (.prim (.div 1618 54 55) rfl)
def code := Stmt.seq (MachineCast.cast 1041 8) (.seq (assignments routes) (.seq (.prim (.copy 1617 52) rfl)
  (.seq (.prim (.copy 1622 53) rfl) inverse)))

structure Frame (s t : State) (z : Layout) : Prop extends MachineBasinNearest.IO s t where
  ints : ∀ j, 55<j → t.ints j=s.ints j
  real : ∀ j, 9<j → j≠z.H → j≠z.I → j≠z.θ → t.reals j=s.reals j

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (z : Layout)
    (clip threshold : ℝ) (N : ℕ) (hN : s.ints 1041=N) (hv : s.reals 20=clip) (tv : s.reals 21=threshold)
    (hH : s.ints 1617=z.H) (hI : s.ints 1618=z.I) (hθ : s.ints 1622=z.θ)
    (lh : 30≤z.H) (lt : 30≤z.θ) (hi : z.H≠z.I) (ht : z.H≠z.θ) (it : z.I≠z.θ) :
    ∃ t k, Executes xs tape code s t k ∧ k≤32*N+120 ∧ t.reals z.H=clip ∧ t.reals z.I=(N:ℝ)⁻¹ ∧
      t.reals z.θ=threshold ∧ Frame s t z := by
  obtain ⟨a,cast_,eight,one,_,ar,as_,ac,ao⟩ := MachineCast.castExec xs tape s 1041 8 (by decide)
  have ai (i : ℕ) (hh : 56 ≤ i) := MachineUpperFrame.keep cast_ (by decide : MachineUpperFrame.privateBelow 56 (MachineCast.cast 1041 8)) hh
  let b := assigned a routes
  let c := setR b 1617 (b.reals (b.ints 52))
  let v := setR c 1622 (c.reals (c.ints 53))
  have ch : Executes xs tape (.prim (.copy 1617 52) rfl) b c 8 := .prim rfl
  have cv : Executes xs tape (.prim (.copy 1622 53) rfl) c v 8 := .prim rfl
  have high (i : ℕ) (hh : 56 ≤ i) : b.ints i=s.ints i := by
    simp [b,routes,assigned,Assignment.act,setI,write,show i≠52 by omega,show i≠53 by omega,show i≠54 by omega,
      show i≠55 by omega,ai _ hh]
  have bh : b.ints 1617=z.H := (high _ (by decide)).trans hH
  have bt : b.ints 1622=z.θ := (high _ (by decide)).trans hθ
  have wi : v.ints 1618=z.I := (high _ (by decide)).trans hI
  have wn : v.ints 1041=N := (high _ (by decide)).trans hN
  have clip0 : b.reals (b.ints 52)=clip := (ar 20 (by decide) (by decide)).trans hv
  have thresh0 : c.reals (c.ints 53)=threshold := by
    change write a.reals (b.ints 1617) _ 21=_
    rw [bh]; simpa [write,show 21≠z.H by omega] using (ar 21 (by decide) (by decide)).trans tv
  have vm (i : ℕ) : v.reals i=if i=z.θ then threshold else if i=z.H then clip else a.reals i := by
    change write (write a.reals (b.ints 1617) _) (b.ints 1622) _ i=_
    rw [bh,bt,clip0,thresh0]; rfl
  let t := setR v 1618 (N:ℝ)⁻¹
  have dest (i : ℕ) : t.reals i=if i=z.I then (N:ℝ)⁻¹ else v.reals i := by change write v.reals (v.ints 1618) _ i=_; rw [wi]; rfl
  obtain ⟨k,inv_,bound⟩ : ∃ k, Executes xs tape inverse v t k ∧ k≤24 := by
    by_cases emp : N=0
    · have gate : (Guard.zero 1041).holds v := wn.trans emp
      have lit : Executes xs tape (.prim (.literal 1618 0) rfl) v t 8 := by
        apply Executes.prim; simp [Machine.step,place,t,setR,emp]
      exact ⟨_,.yes gate lit,by decide⟩
    · have gate : ¬(Guard.zero 1041).holds v := by change v.ints 1041≠0; omega
      have den : realReg v 55=(N:ℝ) := by
        change v.reals 8=_; rw [vm]; simpa [show 8≠z.θ by omega,show 8≠z.H by omega,hN] using eight
      have unit : realReg v 54=1 := by change v.reals 9=_; simpa [vm,show 9≠z.H by omega,show 9≠z.θ by omega] using one
      have div_ := MachineEMKernel.divExec xs tape v 1618 54 55 (by rw [den]; exact_mod_cast emp)
      rw [den,unit,one_div] at div_
      exact ⟨24,.no gate div_,by decide⟩
  have ex : Executes xs tape code s t _ := cast_.seq ((assignmentsExec xs tape routes a).seq (ch.seq (cv.seq inv_)))
  refine ⟨t,_,ex,?_,by simp [dest,vm,hi,ht],by simp [dest],by simp [dest,vm,Ne.symm it],?_,⟩
  · change 32*s.ints 1041+48+(8*4+(8+(8+k)))≤_; omega
  · exact ⟨⟨as_,ac,ao,MachineAffineFrame.inputPos ex (by decide)⟩,fun i hh=>MachineUpperFrame.keep ex (by decide : MachineUpperFrame.privateBelow 56 code) (by omega),
      fun i large h₁ h₂ h₃=>by simpa only [dest,vm,if_neg h₁,if_neg h₂,if_neg h₃] using ar i (by omega) (by omega)⟩

end SeparatedGMM.MachineTrainingSpill
