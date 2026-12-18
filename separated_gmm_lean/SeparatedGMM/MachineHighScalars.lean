import SeparatedGMM.MachineHighScalarLayout
import SeparatedGMM.MachineBasinCore

/-! Durable storage for scale recursion, clipping, Jacobi retention,
graph tests, and the final high-dimensional merge. -/
noncomputable section
namespace SeparatedGMM.MachineHighScalars
open Machine MachineCompiler MachineInput MachineBasin MachineGaussianBatch MachineSigns MachineHighScalarLayout

def casts : List (ℕ×ℕ) := [(1024,2),(1030,3)]
def ptrs : List Assignment := [.const 840 2,.const 841 3,.const 842 4,.const 843 5,.const 844 6,
  .const 845 7,.const 846 8,.const 848 20,.const 849 21]
def ops_ : List RealOp := [.cp 1074 848,.cp 1075 849,.cp 1077 840,.root 1076 840,
  .root 842 841,.lit 1078 0,.lit 1072 16,.mul 1072 1072 842,
  .lit 1079 ScheduledBands.multiplier,.mul 1079 1079 842,
  .lit 843 PhaseBudget.aspect,.mul 843 843 841,.div 843 843 840,.root 843 843,.cp 1081 843,
  .lit 844 1,.add 1071 844 843,.lit 845 85,.mul 845 845 843,.sub 845 844 845,
  .lit 846 2,.root 846 846,.mul 1080 846 845]
def code := Stmt.seq (MachinePublicConversions.convertList casts) (.seq (assignments ptrs) (ops ops_))

structure Values (s : State) (b p n : ℕ) (clip theta : ℝ) : Prop where
  ratio : s.reals (b+1)=1+Real.sqrt ((PhaseBudget.aspect:ℝ)*n/p)
  merge : s.reals (b+2)=16*Real.sqrt n
  clipped : s.reals (b+4)=clip
  cutoff : s.reals (b+5)=theta
  radius : s.reals (b+6)=Real.sqrt p
  group : s.reals (b+7)=(p:ℝ)
  zero : s.reals (b+8)=0
  initial : s.reals (b+9)=ScheduledBands.multiplier*Real.sqrt n
  noise : s.reals (b+10)=Real.sqrt 2*(1-Screen.lowerSlack 16*Real.sqrt ((PhaseBudget.aspect:ℝ)*n/p))
  e : s.reals (b+11)=Real.sqrt ((PhaseBudget.aspect:ℝ)*n/p)

set_option maxHeartbeats 1600000 in
theorem execute {d m} (xs : List Bool) (tape : Tape d m) (s : State) (b x p n : ℕ) (hp : 0<p)
    (slot : layout s b x) (lo : 32≤b) (dim : s.ints 1024=p) (lvl : s.ints 1030=n) :
    ∃ t, Executes xs tape code s t ((32*p+48+(32*n+48))+(8*ptrs.length+8*ops_.length)) ∧
      Values t b p n (s.reals 20) (s.reals 21) ∧
      (∀ j,9<j → (j<b ∨ b+12 ≤ j) → t.reals j=s.reals j) ∧
      (∀ i,i<49 ∨ (52 ≤ i ∧ i<840) ∨ 849 < i → t.ints i=s.ints i) ∧ Stable s t := by
  obtain ⟨u,eu,uv,ui,ur,us,uc,uo⟩ := MachinePublicConversions.calcExec xs tape casts (by simp [casts]) (by simp [casts]) (by decide) s
  let v := assigned u ptrs
  have ev := assignmentsExec xs tape ptrs u
  have v2 : v.reals 2=(p:ℝ) := (uv (1024,2) (by decide)).trans (by rw [dim])
  have v3 : v.reals 3=(n:ℝ) := (uv (1030,3) (by decide)).trans (by rw [lvl])
  have reg (i : ℕ) (h : i<49 ∨ (52 ≤ i ∧ i<840) ∨ 849 < i) : v.ints i=s.ints i := by
    rw [show v.ints i=u.ints i by
      have ne (j : ℕ) (l : 840 ≤ j) (r : j≤849) : i≠j := by omega
      simp (disch := decide) [v,ptrs,assigned,Assignment.act,setI,write,ne]]
    exact ui i (by omega)
  have low (j : ℕ) (h : 9<j) : v.reals j=s.reals j := ur j (by omega) (by simp [casts];omega)
  have ptr (i : ℕ) (l : 840 ≤ i) (h : i≤846) : v.ints i=i-838 := by interval_cases i <;> rfl
  have v848 : v.ints 848=20 := rfl
  have v849 : v.ints 849=21 := rfl
  have public_ (i : ℕ) (h : 1070 ≤ i) (he : i≤1085) (ne : i≠1073) : v.ints i=b+(i-1070) := by
    rw [reg i (by omega)]
    simpa only [Nat.add_sub_of_le h,if_neg (show i-1070≠3 by omega)] using slot (i-1070) (by omega)
  have ppos : (0:ℝ)<p := by exact_mod_cast hp
  have qpos : (0:ℝ)≤(PhaseBudget.aspect:ℝ)*n/p := by positivity
  have diff (i j : ℕ) (lim : i≤21) : i≠b+j := by omega
  have other (i j : ℕ) (lim : i≤21) : b+j≠i := by omega
  have nz : b≠0 := by omega
  have safe : validOps v ops_ := by
    simp (disch := decide) [ops_,validOps,RealOp.ok,RealOp.eval,setR,realReg,write,ptr,v848,v849,public_,diff,other,nz,v2,v3,ppos.ne',qpos]
  let t := evalOps v ops_
  have ex := opsExec xs tape ops_ v safe
  obtain ⟨ti,fr,cells⟩ := opsFrame ops_ v
  have out : Values t b p n (s.reals 20) (s.reals 21) := by
    constructor <;> simp (disch := decide) [t,ops_,evalOps,RealOp.eval,setR,realReg,write,ptr,v848,v849,public_,diff,other,nz,v2,v3,low,
      Screen.lowerSlack,Screen.activeSlack,Screen.radiusSlack] <;> norm_num
  have fee : MachinePublicConversions.cost s casts=(32*p+48+(32*n+48)) := by simp [MachinePublicConversions.cost,casts,dim,lvl]
  rw [fee] at eu
  refine ⟨t,eu.seq (ev.seq ex),out,?_,fun i h=>(congrFun ti i).trans (reg i h),fr.samples.trans us,
    fr.coins.trans uc,fr.output.trans uo,MachineAffineFrame.inputPos (eu.seq (ev.seq ex)) (by decide)⟩
  intro i hi h
  refine (cells i ?_).trans (low i hi)
  intro a ha; simp only [ops_,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := decide) [RealOp.dest,public_,ptr] <;> omega

end SeparatedGMM.MachineHighScalars
