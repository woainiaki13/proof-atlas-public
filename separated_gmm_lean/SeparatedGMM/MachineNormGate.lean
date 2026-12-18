import SeparatedGMM.MachineScoreGrid

/-! The fresh-pair Euclidean cutoff uses a guarded square root and an inclusive
comparison, retaining the prior screen bit on equality. -/
noncomputable section
namespace SeparatedGMM.MachineNormGate
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineTensorNetwork MachineTensorScore

def route : List Assignment := [.copy 80 41,.copy 81 42]
def check := Stmt.branch (.le 28 27) .skip (.prim (.iconst 37 0) rfl)
def code := Stmt.seq (assignments route) (.seq MachineTensorNorm.code (.seq (.prim (.sqrt 28 28) rfl) check))

theorem execute {d n r} (xs : List Bool) (tape : Tape d n) (s : Machine.State) (W : ℕ) (w : Fin r → ℂ)
    (cut : ℝ) (dim : s.ints 41=r) (wp : s.ints 42=W) (wLo : 30≤W) (vec : Vector s W w)
    (zp : s.ints 28=0) (sc : 30≤s.ints 27) (cap : realReg s 27=cut) :
    ∃ t c, Executes xs tape code s t c ∧ c≤(MachineTensorNorm.stepCost+24)*r+104 ∧
      t.ints 37=(if Real.sqrt (∑ i,‖w i‖^2)≤cut then s.ints 37 else 0) ∧
      (∀ j, j<50 → j≠37 → t.ints j=s.ints j) ∧ (∀ j, 30≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s route
  obtain ⟨u,score,val,fr,us,uc,uo⟩ := MachineTensorNorm.scoreExec xs tape a W (by exact wp) (by exact dim) wLo
  have read := assignmentsExec xs tape route s
  have run := read.seq score
  have keep (j : ℕ) (hj : j<50) : u.ints j=s.ints j := MachineFrame.intsKeep run (lo:=50) (by decide) hj
  have rp : u.ints 28=0 := (keep 28 (by decide)).trans zp
  have val' : u.reals 0=∑ i,‖w i‖^2 := by
    rw [val]
    exact Finset.sum_congr rfl (fun i _=>congrArg (fun v : ℂ=>‖v‖^2) (vec i))
  have nn : 0≤u.reals 0 := val' ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let b := setR u 28 (Real.sqrt (u.reals 0))
  have root : Executes xs tape (.prim (.sqrt 28 28) rfl) u b 8 := by
    apply Executes.prim; simp [Machine.step,place,b,setR,rp,nn.not_gt]
  have reals (j : ℕ) (hj : 30≤j) : b.reals j=s.reals j := by
    change write u.reals (u.ints 28) _ j=s.reals j
    rw [rp,write,if_neg (by omega)]
    exact fr j hj
  have test : (Guard.le 28 27).holds b ↔ Real.sqrt (∑ i,‖w i‖^2)≤cut := by
    change b.reals (u.ints 28)≤b.reals (u.ints 27) ↔ _
    rw [rp,keep 27 (by decide),reals _ sc,←cap]
    change write u.reals (u.ints 28) _ 0≤_ ↔ _
    simp [rp,write,val',realReg]
  by_cases ok : Real.sqrt (∑ i,‖w i‖^2)≤cut
  · refine ⟨b,_,read.seq (score.seq (root.seq (.yes (test.mpr ok) (.skip _)))),?_,?_,fun j hj _=>keep j hj,reals,us,uc,uo⟩
    · change 8*2+(_+(8+(8+0)))≤_; omega
    · simpa [ok] using keep 37 (by decide)
  · let t := setI b 37 0
    have clear : Executes xs tape (.prim (.iconst 37 0) rfl) b t 8 := .prim rfl
    refine ⟨t,_,read.seq (score.seq (root.seq (.no (test.not.mpr ok) clear))),?_,by simp [t,setI,write,ok],
      fun j hj n37=>by simpa [t,setI,write,n37] using keep j hj,reals,us,uc,uo⟩
    change 8*2+(_+(8+(8+8+8)))≤_; omega

end SeparatedGMM.MachineNormGate
