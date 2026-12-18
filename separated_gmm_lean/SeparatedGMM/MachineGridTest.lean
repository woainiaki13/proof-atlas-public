import SeparatedGMM.MachineNormGate
import SeparatedGMM.MachineAtScale

/-! Execute the full observable fresh-pair predicate, including both endpoint
screens, the pair radius, the inclusive norm cap, and every strict model score.
The inputs are stored projected endpoints, interleaved signal, saved Jacobi
coefficients, and the cutoffs of the current public dyadic grid. -/
noncomputable section
namespace SeparatedGMM.MachineGridTest
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachinePairStats
  MachineTensorNetwork MachineTensorScore MachineScoreGrid TensorProgram TensorPacked TensorPhysicalArray
  RecursiveTraining Training Capture PhysicalSplit PhysicalEdge

def code := Stmt.seq MachineMask.code (.seq MachineNormGate.code (.seq (.prim (.icopy 38 18) rfl) MachineScoreGrid.code))
def cutoff (n : ℕ) (scale : ℝ) := ((1/4:ℝ)^n/4)*(scale^n)^2

theorem execute {d r m H J n N obs} {X : Type*} (xs : List Bool) (tape : Machine.Tape d obs) (s : Machine.State)
    (c : Schedule) (read : Fin (J+1) → X → TrainingViews.View r)
    (Q : Rotation d) (h : (r+r)+m≤d) (screen : PhysicalMask.Mask m H) (base : ℝ) (basePos : 0<base)
    (batch : GridTraining.Tape X n N) (row : Point d × Point d)
    (A B W C P O T : ℕ) (mb : MachineAtScale.MaskBank s screen A B r) (loA : 30≤A) (loB : 30≤B)
    (rdA : reads s A (rotated Q row.1)) (rdB : reads s B (rotated Q row.2))
    (pub : Inputs s (c.width+1) r n W C P O) (zp : s.ints 28=0)
    (st : s.ints 29=stride (c.width+1) r n) (tp : s.ints 39=T) (ct : s.ints 18=J+1)
    (capLo : 30≤s.ints 27) (cap : realReg s 27=normCut screen.b d n)
    (loT : 30≤T) (safeT : T+(J+1)≤P) (loC : 30≤C) (loW : 30≤W)
    (safeC : C+(J+1)*stride (c.width+1) r n≤P) (safeW : W+2*r≤P) (safeP : P+2*(c.width+1)≤O)
    (rdT : ∀ i : Fin (J+1),s.reals (T+i)=cutoff n (grid base i))
    (mat : ∀ i : Fin (J+1), Matrices s (C+i*stride (c.width+1) r n)
      (trained c (GridTraining.readTape (read i) batch)))
    (vec : Vector s W (signalDiff h (rotated Q row.1) (rotated Q row.2))) :
    ∃ t cost, Executes xs tape code s t cost ∧
      cost≤MachinePairStats.cost MachineRealFold.sqDist m+MachineMask.scanCost m*H+
        (MachineTensorNorm.stepCost+24)*r+(MachineScoreGrid.stepCost (c.width+1) r n+24)*(J+1)+160 ∧
      t.ints 37=(GridTraining.test c read Q h screen base batch row).toNat ∧
      (∀ j, 30≤j → j<P → t.reals j=s.reals j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  classical
  let x := rotated Q row.1
  let y := rotated Q row.2
  let w := signalDiff h x y
  let D := fun i : Fin (J+1)=>trained c (GridTraining.readTape (read i) batch)
  let valT := fun i : Fin (J+1)=>cutoff n (grid base i)
  obtain ⟨a,ac,arun,ab,af,f⟩ := MachineMask.maskExec xs tape screen (panelRows h x) (panelRows h y) s mb.size mb.dim
    (by rw [mb.x]; omega) (by rw [mb.y]; omega) mb.center mb.radii mb.limit
    (mb.x ▸ MachineAtScale.panelAt s A x h rdA) (mb.y ▸ MachineAtScale.panelAt s B y h rdB) mb.centersAt mb.radiiAt mb.limitAt
  have ai (j : ℕ) (hj : j<50) (away : j<33 ∨ 38<j) := f.regs j hj (by omega) (by omega) (by omega) (by omega) (by omega)
  have va := vecTransport (P:=P) (fun j lo _=>f.reals j lo) loW safeW vec
  have capA : realReg a 27=normCut screen.b d n := by change a.reals (a.ints 27)=_; rw [ai 27 (by decide) (by decide),f.reals _ capLo]; exact cap
  obtain ⟨b,bc,brun,bb,bf,bi,br,bs,bcoins,bo⟩ := MachineNormGate.execute xs tape a W w (normCut screen.b d n)
    ((ai _ (by decide) (by decide)).trans pub.dim) ((ai _ (by decide) (by decide)).trans pub.signal) loW va
    ((ai _ (by decide) (by decide)).trans zp) (by rwa [ai _ (by decide) (by decide)]) capA
  let u := setI b 38 (b.ints 18)
  have urun : Executes xs tape (.prim (.icopy 38 18) rfl) b u 8 := .prim rfl
  have ui (j : ℕ) (hj : j<50) (away : j<33 ∨ 38<j) : u.ints j=s.ints j := by
    simp [u,setI,write,show j≠38 by omega,bi j hj (by omega),ai j hj away]
  have ur (j : ℕ) (lo : 30≤j) : u.reals j=s.reals j := (br j lo).trans (f.reals j lo)
  have pubU : Inputs u (c.width+1) r n W C P O := by
    cases pub; constructor <;> rw [ui _ (by decide) (by decide)] <;> assumption
  have count : u.ints 38=J+1 := by simp [u,setI,write,bi 18 (by decide) (by decide),ai 18 (by decide) (by decide),ct]
  have len (i : Fin (J+1)) : (D i).length=n := lengthData ..
  have mu (i : Fin (J+1)) : Matrices u (C+i*stride (c.width+1) r n) (D i) := by
    have hh := Nat.mul_le_mul_right (stride (c.width+1) r n) i.isLt
    rw [Nat.succ_mul] at hh
    exact matTransport (fun j lo _=>ur j lo) (by omega) (P:=P) (by rw [len]; omega) (mat i)
  obtain ⟨t,run,flag,ft⟩ := scanExec xs tape u D len w valT W C P O T pubU (by omega)
    ((ui _ (by decide) (by decide)).trans st) ((ui _ (by decide) (by decide)).trans zp)
    ((ui _ (by decide) (by decide)).trans tp) count (fun i=>(ur _ (by omega)).trans (rdT i)) loT safeT loC loW safeC safeW safeP mu
    (vecTransport (fun j lo _=>ur j lo) loW safeW vec)
  refine ⟨t,_,arun.seq (brun.seq (urun.seq run)),by omega,?_,fun j lo hi=>(ft.reals j lo hi).trans (ur j lo),
    ft.samples.trans (bs.trans f.samples),ft.coins.trans (bcoins.trans f.coins),ft.output.trans (bo.trans f.output)⟩
  rw [flag,show u.ints 37=b.ints 37 by rfl,bf,af,testEq]
  let goodScale (a : Fin (J+1)) := (∑ b,‖evaluate (D a) (fun i=>(grid base a:ℂ)⁻¹*w i) b‖^2)<(1/4:ℝ)^n/4
  have same (i : Fin (J+1)) : MachineScoreGrid.good (D i) w (valT i) ↔ goodScale i := by
    have pos : 0<grid base i := mul_pos basePos (pow_pos (by norm_num) _)
    simpa [goodScale,MachineScoreGrid.good,len,valT,cutoff] using (TensorScoreScale.rescaled (D i) w pos ((1/4:ℝ)^n/4)).symm
  have all : ((List.finRange (J+1)).all (fun i=>decide (goodScale i)))=true ↔ ∀ i, MachineScoreGrid.good (D i) w (valT i) := by
    simp only [List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]; exact forall_congr' (fun i=>(same i).symm)
  change _=((mask screen (panelRows h x) (panelRows h y) && decide (Real.sqrt (∑ i,‖w i‖^2)≤normCut screen.b d n)) &&
    (List.finRange (J+1)).all (fun i=>decide (goodScale i))).toNat
  by_cases h1 : ∀ i, MachineScoreGrid.good (D i) w (valT i)
  · rw [if_pos h1,all.mpr h1,Bool.and_true]
    by_cases h2 : Real.sqrt (∑ i,‖w i‖^2)≤normCut screen.b d n <;> simp [h2]
  · rw [if_neg h1,Bool.eq_false_iff.mpr (all.not.mpr h1),Bool.and_false,Bool.toNat_false]

end SeparatedGMM.MachineGridTest
