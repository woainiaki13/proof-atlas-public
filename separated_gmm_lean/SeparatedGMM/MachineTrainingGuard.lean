import SeparatedGMM.MachineTrainingSolve
import SeparatedGMM.MachinePublicNat

/-! The two total fallback branches of compact training, including the empty
matrix and a counted set of retained columns exceeding the public rank cap. -/
namespace SeparatedGMM.MachineTrainingGuard
open Machine MachineCompiler MachineInput MachineOutput MachineNatural MachinePublicNat
open MachineBasinNearest (Atom block runBlock blockExec)
open Training RecursiveTraining

def width (dim count cap : ℕ) := if dim<2 then 0 else if count≤cap then count else 0
def setup (dim : ℕ) : List Atom := [.mov 823 dim,.dec 823]
def code (dim count out : ℕ) := Stmt.seq (block (setup dim)) (.branch (.zero 823) (clear out)
  (leBranch count 1230 (copyI out count) (clear out)))

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (dim count out : ℕ)
    (hc : count≠823 ∧ count≠824 ∧ count≠825) :
    ∃ t c, Executes xs tape (code dim count out) s t c ∧ c≤32*s.ints 1230+80 ∧
      t.ints out=width (s.ints dim) (s.ints count) (s.ints 1230) ∧
      (∀ j,j≠out → (j<823 ∨ 825<j) → t.ints j=s.ints j) ∧ SameData s t := by
  let a := runBlock (setup dim) s
  have flag : a.ints 823=s.ints dim-1 := by simp [a,setup,runBlock,Atom.act,setI,write]
  have ai (j : ℕ) (h : j≠823) : a.ints j=s.ints j := by simp [a,setup,runBlock,Atom.act,setI,write,h]
  by_cases bad : s.ints dim<2
  · have on_ : a.ints 823=0 := by omega
    let t := setI a out 0
    have reset : Executes xs tape (clear out) a t 8 := .prim rfl
    refine ⟨t,_,(blockExec xs tape (setup dim) s).seq (.yes (g:=.zero 823) on_ reset),by change 16+(8+8)≤_;omega,?_,?_,.refl _⟩
    · simp [t,setI,write,width,bad]
    · intro j jo jr;simpa [t,setI,write,jo] using ai j (by omega)
  · have off : a.ints 823≠0 := by omega
    obtain ⟨v,ev,diff,vi,vd⟩ := subExec xs tape 824 count 1230 825 (by decide) hc.2.2 a
    rw [ai _ hc.1,ai _ (by decide)] at diff
    have countV : v.ints count=s.ints count := (vi count hc.2.1 hc.2.2).trans (ai _ hc.1)
    have vI (j : ℕ) (jr : j<823 ∨ 825<j) := (vi j (by omega) (by omega)).trans (ai j (by omega))
    by_cases ok : s.ints count≤s.ints 1230
    · have zero : v.ints 824=0 := by omega
      let t := setI v out (v.ints count)
      have pos : Executes xs tape (copyI out count) v t 8 := .prim rfl
      refine ⟨t,_,(blockExec xs tape (setup dim) s).seq (.no (g:=.zero 823) off
        (ev.seq (.yes (g:=.zero 824) zero pos))),?_,?_,?_,vd⟩
      · change 16+(8+(32*a.ints 1230+24+(8+8))+8)≤_;rw [ai _ (by decide)];omega
      · simp [t,setI,write,width,bad,ok,countV]
      · intro j jo jr;simpa [t,setI,write,jo] using vI j jr
    · have nz : v.ints 824≠0 := by omega
      let t := setI v out 0
      have reset : Executes xs tape (clear out) v t 8 := .prim rfl
      refine ⟨t,_,(blockExec xs tape (setup dim) s).seq (.no (g:=.zero 823) off
        (ev.seq (.no (g:=.zero 824) nz reset))),?_,?_,?_,vd⟩
      · change 16+(8+(32*a.ints 1230+24+(8+8+8))+8)≤_;rw [ai _ (by decide)];omega
      · simp [t,setI,write,width,bad,ok]
      · intro j jo jr;simpa [t,setI,write,jo] using vI j jr

theorem agreement {r j N} (state : RecursiveTraining.State r j) (c : Schedule) (rows : Batch r N) (count : ℕ)
    (found : ∀ hd : 2≤r*state.1, count=(selected (solve state.2 hd c rows).2 c.threshold).card) :
    width (r*state.1) count c.width=(RecursiveTraining.step c state rows).1 := by
  unfold width RecursiveTraining.step
  by_cases hd : 2≤r*state.1
  · rw [if_neg (by omega),dif_pos hd,found hd]
    simp only [assemble]
    split <;> rfl
  · simp [hd,show r*state.1<2 by omega]

end SeparatedGMM.MachineTrainingGuard
