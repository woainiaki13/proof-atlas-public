import SeparatedGMM.MachineBasinGroup
import SeparatedGMM.MachineNearestScalar
import SeparatedGMM.MachineFrame
import SeparatedGMM.LowReadout

/-! Read a binary membership row as the two labels 0 and 1, and evaluate its
coordinate means with the existing guarded division program. -/
namespace SeparatedGMM.MachineAffineReadoutMean
open Machine MachineCompiler MachineBasin MachineBasinNearest
open AffineSampling

def label {m} (S : Finset (Fin m)) (i : Fin m) : Fin 2 := if i∈S then 1 else 0
theorem labelFiber {m} (S : Finset (Fin m)) : fiber (label S) 1=S := by
  ext i
  by_cases h : i∈S <;> simp [fiber,label,h]

def setup : List Atom := [.num 523 10,.num 524 11,.num 525 12,.num 526 13,.num 527 14,
  .num 528 15,.num 529 16,.num 530 17,.num 531 19,.mov 521 458,.mov 532 464,.mov 536 452,
  .mov 533 451,.mov 534 463,.lit 523 1,.lit 528 1,.lit 529 0]
def code := Stmt.seq (block setup) allColumns
def cap (p m : ℕ) := 136+((112*m+152)*p+8)

structure Frame (s t : State) (b p : ℕ) : Prop where
  regs : ∀ j, j<520 → t.ints j=s.ints j
  mem : ∀ j, 30≤j → (j<b ∨ b+p≤j) → t.reals j=s.reals j
  io : Stable s t

/-- The guarded mean sets every coordinate to zero when the membership row is empty. -/
theorem meanExec {d n p m} (xs : List Bool) (tape : Tape d n) (s : State)
    (X : Fin m → Point p) (S : Finset (Fin m)) (src mask dst : ℕ)
    (ms : 32≤mask) (ss : 32≤src) (ds : 32≤dst) (md : mask+m≤dst) (sd : src+p*m≤dst)
    (dim : s.ints 452=p) (size : s.ints 451=m) (ma : s.ints 463=mask)
    (sr : s.ints 458=src) (dt : s.ints 464=dst)
    (member : ∀ i : Fin m,s.reals (mask+i)=if i∈S then 1 else 0)
    (data_ : ∀ a : Fin p,∀ i : Fin m,s.reals (src+a.val*m+i)=X i a) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap p m ∧
      (∀ j : Fin p,t.reals (dst+j)=meanU S X j) ∧ Frame s t dst p := by
  let a := runBlock setup s
  have ptr : ColPointers a := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  have keep (j : ℕ) (hj : 30≤j) : a.reals j=s.reals j := by
    simp [a,setup,runBlock,Atom.act,MachineSigns.setR,MachineInput.setI,write,show j≠10 by omega,show j≠15 by omega,show j≠16 by omega]
  have lab (j : Fin m) : a.reals (a.ints 534+j.val)=((label S j).val:ℝ) := by
    change a.reals (s.ints 463+j.val)=_
    rw [ma,keep _ (by omega),member]
    by_cases h : j∈S <;> simp [label,h]
  have xx (z : Fin p) (j : Fin m) : a.reals (a.ints 521+z.val*m+j.val)=X j z := by
    change a.reals (s.ints 458+z.val*m+j.val)=_
    rw [sr,keep _ (by omega),data_]
  have ap : a.ints 532=dst := dt
  have am : a.ints 534=mask := ma
  have ax : a.ints 521=src := sr
  obtain ⟨t,c,ht,bound,ans⟩ := allColumnsExec xs tape p (label S) 1 a X ptr
    (by norm_num [a,setup,runBlock,Atom.act,MachineSigns.setR,MachineInput.setI,write])
    (by norm_num [a,setup,runBlock,Atom.act,MachineSigns.setR,MachineInput.setI,write]) size
    (by norm_num [a,setup,runBlock,Atom.act,MachineSigns.setR,MachineInput.setI,write])
    (by rwa [am]) (by rwa [ax]) (by rwa [ap]) dim (by rwa [am,ap]) (by rwa [ax,ap]) lab xx
  have run := (blockExec xs tape setup s).seq ht
  have stable := runIO setup s
  refine ⟨t,_,run,by change 136+c≤_; unfold cap; omega,?_,⟨?_,?_,?_⟩⟩
  · simpa only [center,labelFiber,ap] using ans.mean
  · intro j hj; exact MachineFrame.intsKeep (cmd:=code) run (lo:=520) (by decide) hj
  · intro j hj om
    exact (ans.other j (Or.inr (by omega)) (by omega) (by omega) (by rwa [ap])).trans (keep j hj)
  · exact ⟨ans.stable.samples.trans stable.samples,ans.stable.coins.trans stable.coins,
      ans.stable.output.trans stable.output,ans.stable.input.trans stable.inputPos⟩

/-- The numerical value required from a selected row, including a padded empty row. -/
theorem centerEq {k p m} (scale : ℕ) (X : Fin m → Point p) (j : Fin k) :
    meanU (LowReadout.groupAt scale (fun i=>vec (X i)) j) X=LowReadout.centers k scale X j := rfl

end SeparatedGMM.MachineAffineReadoutMean
