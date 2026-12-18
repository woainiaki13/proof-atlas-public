import SeparatedGMM.TrainingArray
import SeparatedGMM.MachineTensorNorm
import SeparatedGMM.MachineFrame

/-! Compute the exact per-view radial clipping multiplier on its stored
complex feature vector, including zero vectors and equality at the clip cap. -/
noncomputable section
namespace SeparatedGMM.MachineClipGain
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineTensorNetwork

def route : List Assignment := [.copy 81 21,.copy 80 20,.const 28 0]
def choose := Stmt.branch (.le 28 22) (.prim (.literal 23 1) rfl) (.prim (.div 23 22 28) rfl)
def code := Stmt.seq (assignments route) (.seq MachineTensorNorm.code (.seq (.prim (.sqrt 28 28) rfl) choose))

theorem execute {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (V H G : ℕ) (x : Fin m → ℂ) (cap : ℝ)
    (dim : s.ints 20=m) (vp : s.ints 21=V) (hp : s.ints 22=H) (gp : s.ints 23=G)
    (lo : 30≤V) (lh : 30≤H) (_lg : 30≤G) (vec : Vector s V x) (rd : s.reals H=cap) (capNonneg : 0≤cap) :
    ∃ t c, Executes xs tape code s t c ∧ c≤(MachineTensorNorm.stepCost+24)*m+112 ∧
      t.reals G=TrainingArray.gain cap x ∧ (∀ j,j<50 → j≠28 → t.ints j=s.ints j) ∧
      (∀ j,30≤j → j≠G → t.reals j=s.reals j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s route
  obtain ⟨u,run,v,fr,us,uc,uo⟩ := MachineTensorNorm.scoreExec xs tape a V (by exact vp) (by exact dim) lo
  have route_ := assignmentsExec xs tape route s
  have ui (j : ℕ) (hj : j<50) : u.ints j=a.ints j := MachineFrame.intsKeep run (lo:=50) (by decide) hj
  have ai (j : ℕ) (hj : j<50) (nn : j≠28) : a.ints j=s.ints j := by
    simp [a,route,assigned,Assignment.act,setI,write,nn,show j≠80 by omega,show j≠81 by omega]
  have uz : u.ints 28=0 := (ui 28 (by decide)).trans rfl
  have uh := (ui 22 (by decide)).trans ((ai 22 (by decide) (by decide)).trans hp)
  have ug := (ui 23 (by decide)).trans ((ai 23 (by decide) (by decide)).trans gp)
  have sv : u.reals 0=∑ i,‖x i‖^2 := v.trans (Finset.sum_congr rfl (fun i _=>congrArg (fun a : ℂ=>‖a‖^2) (vec i)))
  have nn : 0≤u.reals 0 := sv ▸ Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let b := setR u 28 (Real.sqrt (u.reals 0))
  have root : Executes xs tape (.prim (.sqrt 28 28) rfl) u b 8 := by
    apply Executes.prim; simp [Machine.step,place,b,setR,uz,nn.not_gt]
  have br (j : ℕ) (lj : 30≤j) : b.reals j=s.reals j := by
    change write u.reals (u.ints 28) _ j=_
    rw [uz,write,if_neg (by omega)]; exact fr j lj
  have r0 : realReg b 28=TrainingArray.magnitude x := by simp [b,setR,realReg,uz,write,TrainingArray.magnitude,sv]
  have rh : realReg b 22=cap := by change b.reals (u.ints 22)=_; rw [uh,br _ lh,rd]
  have test : (Guard.le 28 22).holds b ↔ TrainingArray.magnitude x≤cap := by
    change realReg b 28≤realReg b 22 ↔ _; rw [r0,rh]
  by_cases ok : TrainingArray.magnitude x≤cap
  · let t := setR b 23 1
    have put : Executes xs tape (.prim (.literal 23 1) rfl) b t 8 := by apply Executes.prim; simp [Machine.step,place,t,setR]
    refine ⟨t,_,route_.seq (run.seq (root.seq (.yes (test.mpr ok) put))),?_,
      by simp [t,setR,show b.ints 23=G from ug,TrainingArray.gain,write,ok],
      fun j hj n28=>(ui j hj).trans (ai j hj n28),?_,us,uc,uo⟩
    · change 8*3+(_+(8+(8+8)))≤_; omega
    · intro j lj ng; simp [t,setR,show b.ints 23=G from ug,write,ng,br j lj]
  · have positive : 0<TrainingArray.magnitude x := capNonneg.trans_lt (lt_of_not_ge ok)
    let t := setR b 23 (cap/TrainingArray.magnitude x)
    have put : Executes xs tape (.prim (.div 23 22 28) rfl) b t 8 := by
      apply Executes.prim
      change (if realReg b 28=0 then .fault else Machine.Step.next (setR b 23 (realReg b 22/realReg b 28)))=_
      simp [t,r0,rh,positive.ne']
    refine ⟨t,_,route_.seq (run.seq (root.seq (.no (test.not.mpr ok) put))),?_,
      by simp [t,setR,show b.ints 23=G from ug,TrainingArray.gain,write,ok],
      fun j hj n28=>(ui j hj).trans (ai j hj n28),?_,us,uc,uo⟩
    · change 8*3+(_+(8+(8+8+8)))≤_; omega
    · intro j lj ng; simp [t,setR,show b.ints 23=G from ug,write,ng,br j lj]

end SeparatedGMM.MachineClipGain
