import SeparatedGMM.MachineHighLiftOut
import SeparatedGMM.MachineSavedMaskRecord
import SeparatedGMM.MachineObservedPhases

/-! Final deduplication and ambient lift from the actual persistent history.
The temporary merge and lift arrays are allocated past its final row. -/
noncomputable section
namespace SeparatedGMM.MachineSavedReadout
open Machine MachineCompiler MachineInput MachineSchedule MachinePublicTape MachineNatural MachineGaussianBatch MachineBasin
open MachinePilotAssembly MachineGroupRecords PhaseRecovery

def prepare : List Assignment := [.copy 1090 1068,.copy 1091 1024,.copy 1092 1069,.copy 1093 1072,.copy 1094 1]
def heap : Expr 1095 := .plus (.var 1092) (.times (.var 1090) (.plus (.var 1091) (.nat 1)))
def code := Stmt.seq (assignments prepare) (.seq (compileExpr 1095 heap) (.seq MachineGroupMerge.program MachineHighLiftOut.program))

def cost (k d p m : ℕ) :=
  let x : Fin 1095 → ℕ := fun i=>if i.val=1090 then m else if i.val=1091 then p else 0
  40+(heap.cost.eval x+(MachineGroupMerge.budget ![m,p,0,0,k,0]+MachineHighLiftOut.cost k p d))

private def regs (i : ℕ) : Bool :=
  decide (i=188 ∨ i=193 ∨ i=1024 ∨ i=1064 ∨ i=1065)

set_option maxRecDepth 40000 in
private theorem preserved : MachineBasinRegisters.safe regs MachineGroupMerge.program=true := by decide

theorem execute {D n k d p} (xs : List Bool) (tape : Tape D n) (s : State) (U : AffineFit.Plane d p)
    (F : List (Estimate (Vec p))) (merge : ℝ) (hd : s.ints 0=d) (hk : s.ints 1=k) (hp : s.ints 1024=p)
    (count : s.ints 1068=F.length) (saved : stores s.reals (s.ints 1069) (words F))
    (md : s.reals (s.ints 1072)=merge) (olo : 128≤s.ints 188) (ulo : 128≤s.ints 193)
    (od : s.ints 188+d≤s.ints 1069) (ud : s.ints 193+p*d≤s.ints 1069)
    (dlo : 32≤s.ints 1072) (mlo : s.ints 1072<s.ints 1069)
    (os : ∀ j : Fin d,s.reals (s.ints 188+j.val)=U.1 j)
    (us : ∀ i : Fin p,∀ j : Fin d,s.reals (s.ints 193+i.val*d+j.val)=U.2 i j) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost k d p F.length ∧
      Materialized t U (fun i=>AffineFit.liftCenter U (HighReadout.centers k F merge i)) ∧
      (∀ i,i<5 ∨ i=1064 ∨ i=1065 → t.ints i=s.ints i) ∧ Stable s t := by
  let a := assigned s prepare
  have ea := assignmentsExec xs tape prepare s
  let dst := s.ints 1069+F.length*(p+1)
  have ax : a.ints 1090=F.length := count
  have ay : a.ints 1091=p := hp
  have az : a.ints 1092=s.ints 1069 := rfl
  have av : a.ints 1093=s.ints 1072 := rfl
  have ak : a.ints 1094=k := hk
  obtain ⟨b,eb,vals,bi,bd⟩ := compileExprExec xs tape heap 1095 (by decide) (fun i=>a.ints i) a (fun _=>rfl)
  have bo : b.ints 1095=dst := by simpa [heap,Expr.eval,ax,ay,az,dst] using vals
  have hold (i : ℕ) (h : i<1090) : b.ints i=s.ints i := by
    rw [bi i (by omega)];simp [a,prepare,assigned,Assignment.act,setI,write,show i≠1090 by omega,show i≠1091 by omega,
      show i≠1092 by omega,show i≠1093 by omega,show i≠1094 by omega]
  have keepR : b.reals=s.reals := bd.1
  have raw := MachineSavedMaskRecord.atPack F s.reals saved
  have m0 := (bi _ (by decide)).trans ax
  have m1 := (bi _ (by decide)).trans ay
  have m2 := (bi _ (by decide)).trans az
  have m3 := (bi _ (by decide)).trans av
  have m4 := (bi _ (by decide)).trans ak
  obtain ⟨u,cu,eu,bu,frame,centers⟩ := MachineGroupMerge.execute xs tape b F merge k (s.ints 1069) (s.ints 1072) dst
    m0 m1 m2 m3 m4 bo (by omega) dlo (by dsimp [dst];omega) (le_refl _) (keepR ▸ md)
    (fun i j=>(congrFun keepR _).trans ((raw i).1 j)) (fun i=>(congrFun keepR _).trans (raw i).2)
  have protect (i : ℕ) (h : regs i=true) : u.ints i=s.ints i := by
    rw [MachineBasinRegisters.intsKeep eu preserved h]
    simp [regs] at h;exact hold i (by omega)
  have lower (i : ℕ) (h : i<5) := (frame.inputs i (by omega)).trans (hold i (by omega))
  have u188 := protect 188 (by decide)
  have u193 := protect 193 (by decide)
  have u1024 := protect 1024 (by decide)
  have cap : dst+k*p≤u.ints 1127 := by rw [frame.count]; exact MachineHighLiftOut.countAfter ..
  have fO (j : Fin d) : u.reals (u.ints 188+j.val)=U.1 j := by
    rw [u188,frame.prefixData _ (by omega) (by dsimp [dst];omega),keepR];exact os j
  have fU (i : Fin p) (j : Fin d) : u.reals (u.ints 193+i.val*d+j.val)=U.2 i j := by
    rw [u193,frame.prefixData _ (by omega) (by have := MachineTapeLayout.indexBound i j;dsimp [dst];omega),keepR];exact us i j
  obtain ⟨t,et,mat,ui,uio⟩ := MachineHighLiftOut.execute xs tape u U (HighReadout.centers k F merge)
    ((lower 0 (by decide)).trans hd) ((lower 1 (by decide)).trans hk) (u1024.trans hp)
    (by rwa [u188]) (by rwa [u193]) (by rw [frame.output];dsimp [dst];omega)
    (by rw [u188,frame.output];dsimp [dst];omega) (by rw [u193,frame.output];dsimp [dst];omega)
    (by rwa [frame.output]) (by rw [frame.output];exact centers) fO fU
  have fee : heap.cost.eval (fun i=>a.ints i)=
      heap.cost.eval (fun i=>if i.val=1090 then F.length else if i.val=1091 then p else 0) := by
    simp [heap,Expr.eval,Expr.cost,ax,ay]
  rw [fee] at eb
  have mergeCost : MachineGroupMerge.budget (MachineGroupMerge.arguments b)=MachineGroupMerge.budget ![F.length,p,0,0,k,0] := by
    have z : MachineGroupMerge.budget (MachineGroupMerge.arguments b)=
        MachineGroupMerge.budget ![b.ints 1090,b.ints 1091,0,0,b.ints 1094,0] := rfl
    rw [z,m0,m1,m4]
  rw [mergeCost] at bu
  refine ⟨t,_,ea.seq (eb.seq (eu.seq et)),?_,mat,?_,
    uio.samples.trans (frame.io.samples.trans bd.2.2.1),uio.coins.trans (frame.io.coins.trans bd.2.2.2.1),
    uio.output.trans (frame.io.output.trans bd.2.2.2.2),uio.input.trans (frame.io.inputPos.trans bd.2.1)⟩
  · apply Nat.add_le_add_left;apply Nat.add_le_add_left;exact Nat.add_le_add_right bu _
  · intro i h;rw [ui i h];rcases h with h|h|h
    · exact lower i h
    · subst i;exact protect _ (by decide)
    · subst i;exact protect _ (by decide)
end SeparatedGMM.MachineSavedReadout
