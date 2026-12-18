import SeparatedGMM.MachineGridCutoffs
import SeparatedGMM.MachineAffineFrame
import SeparatedGMM.MachineUpperFrame

/-! The threshold and inverse-scale tables of one phase. Both are derived
from the same positive nominal scale, in the order used by PhysicalGrid. -/
namespace SeparatedGMM.MachineGridScales
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineSigns

def route : List Assignment := [.const 50 0,.const 51 1,.copy 55 16,.copy 56 18]
def one := Stmt.prim (.literal 50 1) rfl
def invert := Stmt.prim (.div 50 50 17) rfl
def half := Stmt.prim (.literal 51 (1/2)) rfl
def inverseTable := Stmt.seq (assignments route) (.seq one (.seq invert (.seq half MachineGeometric.code)))

theorem inverseExec {d obs J} (xs : List Bool) (tape : Tape d obs) (s : State) (D : ℕ) (base : ℝ)
    (bp : realReg s 17=base) (src : 30≤s.ints 17) (pos : 0<base)
    (dest : s.ints 16=D) (lo : 30≤D) (cnt : s.ints 18=J+1) :
    ∃ t, Executes xs tape inverseTable s t (48*(J+1)+64) ∧
      (∀ i : Fin (J+1),t.reals (D+i)=(PhysicalEdge.grid base i)⁻¹) ∧
      (∀ j,30≤j → (j<D ∨ D+(J+1)≤j) → t.reals j=s.reals j) ∧
      (∀ j,j<50 ∨ 56<j → t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  let a := assigned s route
  let b := setR a 50 1
  let u := setR b 50 base⁻¹
  let v := setR u 51 (1/2)
  have eb : Executes xs tape one a b 8 := by apply Executes.prim; simp [step,place,b,setR]
  have ep : realReg b 17=base := by
    change write s.reals 0 1 (s.ints 17)=base
    simp [write,show s.ints 17≠0 by omega]; exact bp
  have eu : Executes xs tape invert b u 8 := by
    apply Executes.prim
    change (if realReg b 17=0 then _ else _) = _
    rw [ep,if_neg pos.ne']; simp [u,place,b,setR,a,route,assigned,Assignment.act,setI,write,show s.ints 17≠0 by omega,show s.reals (s.ints 17)=base from bp]
  have ev : Executes xs tape half u v 8 := by apply Executes.prim; norm_num [step,place,v,setR]
  obtain ⟨t,ht,values,mem,ints,io,co,out⟩ := MachineGeometric.execute xs tape (J+1) v D base⁻¹ (1/2)
    cnt dest rfl rfl (by omega) (by simp [v,u,b,setR,a,route,assigned,Assignment.act,setI,write])
    (by simp [v,u,b,setR,a,route,assigned,Assignment.act,setI,write])
  have run : Executes xs tape inverseTable s t (48*(J+1)+64) := by
    convert (assignmentsExec xs tape route s).seq (eb.seq (eu.seq (ev.seq ht))) using 1
    change _=32+(8+(8+(8+_))); omega
  refine ⟨t,run,?_,?_,?_,io,co,out,MachineAffineFrame.inputPos run (by decide)⟩
  · intro i; rw [values]; simp [PhysicalEdge.grid,mul_inv_rev]; ring
  · intro j jl hi
    rw [mem j (by omega) hi]
    simp [v,u,b,setR,a,route,assigned,Assignment.act,setI,write,show j≠0 by omega,show j≠1 by omega]
  · intro j hj
    rw [ints j (by omega) (by omega)]
    simp [v,u,b,setR,a,route,assigned,Assignment.act,setI,write,show j≠50 by omega,show j≠51 by omega,
      show j≠55 by omega,show j≠56 by omega]

def code := Stmt.seq MachineGridCutoffs.code inverseTable
def cost (n G : ℕ) := 64*n+48*G+280+(48*G+64)

theorem execute {d obs n J} (xs : List Bool) (tape : Tape d obs) (s : State) (D T : ℕ) (base : ℝ)
    (bp : realReg s 17=base) (src : 30≤s.ints 17) (pos : 0<base) (before : s.ints 17<T)
    (iv : s.ints 16=D) (th : s.ints 39=T) (lo : 30≤T) (apart : T+(J+1)≤D)
    (nr : s.ints 46=n) (cnt : s.ints 18=J+1) :
    ∃ t, Executes xs tape code s t (cost n (J+1)) ∧
      (∀ i : Fin (J+1),t.reals (T+i)=MachineGridTest.cutoff n (PhysicalEdge.grid base i)) ∧
      (∀ i : Fin (J+1),t.reals (D+i)=(PhysicalEdge.grid base i)⁻¹) ∧
      (∀ j,30≤j → (j<T ∨ T+(J+1)≤j) → (j<D ∨ D+(J+1)≤j) → t.reals j=s.reals j) ∧
      (∀ j,j<50 ∨ 100≤j → t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  obtain ⟨a,ha,ta,am,ai,ac,ab,ao⟩ := MachineGridCutoffs.execute xs tape s T base bp th lo nr cnt
  have b17 := ai 17 (by decide)
  have bs : realReg a 17=base := by unfold realReg; rw [b17,am _ src (Or.inl before)]; exact bp
  obtain ⟨t,ht,iv',tm,_,tc,tb,to_,ti⟩ := inverseExec xs tape a D base bs (b17 ▸ src) pos
    ((ai 16 (by decide)).trans iv) (by omega) ((ai 18 (by decide)).trans cnt)
  have run := ha.seq ht
  refine ⟨t,run,fun i=>(tm _ (by omega) (Or.inl (by have := i.isLt; omega))).trans (ta i),iv',
    fun j jl jt jd=>(tm j jl jd).trans (am j jl jt),?_,tc.trans ac,tb.trans ab,to_.trans ao,
    ti.trans (MachineAffineFrame.inputPos ha (by decide))⟩
  intro j hj
  exact hj.elim (MachineFrame.intsKeep run (lo:=50) (by decide)) (MachineUpperFrame.keep run (bound:=100) (by decide))

end SeparatedGMM.MachineGridScales
