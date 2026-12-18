import SeparatedGMM.MachineBandEnvironment
import SeparatedGMM.MachineSavedReadout

/-! Complete high-dimensional countdown and final materialization. Original
affine frame pointers are saved once in private words across all graph kernels. -/
noncomputable section
namespace SeparatedGMM.MachineBandLoop
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineBasin
open MachineObservedPhases MachineBandEnvironment MachinePilotAssembly PhaseRecovery

def push : List Assignment := [.copy 1086 188,.copy 1087 193]
def pop : List Assignment := [.copy 188 1086,.copy 193 1087]
def saved (s : State) := assigned s push
def cmd (phase : Stmt) := Stmt.seq (assignments push) (.seq (program phase) (.seq (assignments pop) MachineSavedReadout.code))
def cost (phase L k d p count : ℕ) := 16+((32+((phase+40)*(L+1)+8))+(16+MachineSavedReadout.cost k d p count))

structure Plane {d p} (s : State) (b : ℕ) (U : AffineFit.Plane d p) : Prop where
  originLo : 128 ≤ s.ints 188
  basisLo : 128 ≤ s.ints 193
  originEnd : s.ints 188+d ≤ b
  basisEnd : s.ints 193+p*d ≤ b
  origin : ∀ j : Fin d,s.reals (s.ints 188+j.val)=U.1 j
  basis : ∀ i : Fin p,∀ j : Fin d,s.reals (s.ints 193+i.val*d+j.val)=U.2 i j

theorem execute {D n k d p m} (xs : List Bool) (tape : Tape D n) (s : State) (b L : ℕ)
    (f e rad merge : ℝ) (h : ℕ) (reader : ℕ → List (Estimate (Vec p)) → Panel (Vec p) m)
    (U : AffineFit.Plane d p) (frame : Plane s b U) (k_ : s.ints 1=k) (d_ : s.ints 0=d) (p_ : s.ints 1024=p)
    (last : s.ints 1043=L) (bLo : 32 ≤ b) (ports : Fixed (addresses b) s) (seed : s.reals b=f)
    (mul : s.reals (b+1)=1+e) (threshold : s.ints 1072=b+2) (val : s.reals (b+2)=merge)
    (phase : Stmt) (cap : ℕ)
    (one : Step xs tape (addresses b) f e rad h (L+1) reader (Memory b (saved s)) phase cap) :
    let F := history reader rad h (L+1)
    ∃ t c, Executes xs tape (cmd phase) s t c ∧ c ≤ cost cap L k d p F.length ∧
      Materialized t U (fun i=>AffineFit.liftCenter U (HighReadout.centers k F merge i)) ∧
      (∀ i,i<5 ∨ i=1064 ∨ i=1065 → t.ints i=s.ints i) ∧ Stable s t := by
  intro F
  let a := saved s
  have ep := assignmentsExec xs tape push s
  have savedPort (i : ℕ) (l : i≠1086) (r : i≠1087) : a.ints i=s.ints i := by
    simp [a,saved,push,assigned,Assignment.act,setI,write,l,r]
  have fa : Fixed (addresses b) a := ports
  obtain ⟨v,cv,ev,fee,result,env,io⟩ := MachineObservedPhases.run xs tape (addresses b) f e rad h L reader
    (Memory b a) phase cap one (closed b a) (by simp [addresses]) (.inl (by simp [addresses]))
    a fa last seed mul (.refl ..)
  let w := assigned v pop
  have er := assignmentsExec xs tape pop v
  have keep (i : ℕ) (l : i≠188) (r : i≠193) : w.ints i=v.ints i := by
    simp [w,pop,assigned,Assignment.act,setI,write,l,r]
  have un (i : ℕ) (hi : held i) (l : i≠1086) (r : i≠1087) :
      v.ints i=s.ints i := (env.ints _ hi).trans (savedPort _ l r)
  have wo : w.ints 188=s.ints 188 := env.ints 1086 (by decide)
  have wu : w.ints 193=s.ints 193 := env.ints 1087 (by decide)
  have eq (i : ℕ) (lo : 30 ≤ i) (hi : i < b+12) (diff : i≠b) : w.reals i=s.reals i := env.cells _ lo hi diff
  have data_ : w.ints 1069=b+16 := result.ports.1
  have mr : w.ints 1072=b+2 := (un _ (by decide) (by decide) (by decide)).trans threshold
  obtain ⟨t,ct,et,lim,buf,post,streams⟩ := MachineSavedReadout.execute xs tape w U F merge
    ((un 0 (by decide) (by decide) (by decide)).trans d_)
    ((un 1 (by decide) (by decide) (by decide)).trans k_)
    ((un 1024 (by decide) (by decide) (by decide)).trans p_)
    result.count (data_ ▸ result.saved) (by rw [mr,eq _ (by omega) (by omega) (by omega)];exact val)
    (wo ▸ frame.originLo) (wu ▸ frame.basisLo)
    (by rw [wo,data_];have := frame.originEnd;omega) (by rw [wu,data_];have := frame.basisEnd;omega)
    (by rw [mr];omega) (by rw [mr,data_];omega)
    (by intro j;rw [wo,eq _ (by have := frame.originLo;omega) (by have := frame.originEnd;have := j.isLt;omega)
        (by have := frame.originEnd;have := j.isLt;omega)];exact frame.origin j)
    (by intro i j;have ij := MachineTapeLayout.indexBound i j
        rw [wu,eq _ (by have := frame.basisLo;omega) (by have := frame.basisEnd;omega) (by have := frame.basisEnd;omega)]
        exact frame.basis i j)
  refine ⟨t,_,ep.seq (ev.seq (er.seq et)),?_,buf,?_,?_⟩
  · change 16+(cv+(16+ct))≤_;unfold cost;omega
  · intro i hi
    exact (post i hi).trans ((keep i (by omega) (by omega)).trans (un i (by unfold held;omega) (by omega) (by omega)))
  · exact (show Stable s a from ⟨rfl,rfl,rfl,rfl⟩).trans (io.trans ((show Stable v w from ⟨rfl,rfl,rfl,rfl⟩).trans streams))
end SeparatedGMM.MachineBandLoop
