import SeparatedGMM.MachineStageRoutes

noncomputable section
namespace SeparatedGMM.MachineTrainingStage
open Machine MachineCompiler MachineInput MachineNatural MachineGaussianBatch MachineTrainingBatch MachineTensorNetwork MachinePackedLayer
open Training TensorProgram TensorPacked RecursiveTraining RecursiveLayerData

structure Selection (s t : Machine.State) (z : Layout) (r h K : ℕ) : Prop where
  regs : ∀ i, 1000 ≤ i → i < 1698 → t.ints i=s.ints i
  low : ∀ i, 30 ≤ i → i < z.P → i≠z.G1 → i≠z.G2 → i≠z.G → t.reals i=s.reals i
  high : ∀ i, z.D+words r K ≤ i → t.reals i=s.reals i
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  out : t.outputRev=s.outputRev

def selCap (z : Layout) (r h j N M sw : ℕ) :=
  let q := r*h
  let K := M+1
  1000+(40+32*h)*r+32*q+96*(K+h+1)+MachineZeroPlane.cost q+MachineTrainingBatch.per K r j h*N+
    MachineJacobiTraining.cap q z.A z.U sw+MachinePackedLayer.cost r h M q (2*q) (2*(q+1))+40*words r K

theorem selectExec {d n r j N} (xs : List Bool) (tape : Tape d n) (s : Machine.State) (z : Layout)
    (c : Schedule) (old : Fin j → Batch r N) (rows : Batch r N)
    (pt : Ports s z r (RecursiveTraining.run c j old).1 j N c.width c.sweeps)
    (mem : Memory z r (RecursiveTraining.run c j old).1 (c.width+1) j N)
    (args : CovArgs s z r (RecursiveTraining.run c j old).1 j N (c.width+1))
    (raw : Rows s z.T z.W z.V rows) (mat : Matrices s z.C (trained c old)) (hv : s.reals z.H=c.clip)
    (iv : s.reals z.I=(N:ℝ)⁻¹) (tv : s.reals z.θ=c.threshold) (hn : 0≤c.clip) :
    ∃ t k, Executes xs tape select s t k ∧ k≤selCap z r (RecursiveTraining.run c j old).1 j N c.width c.sweeps ∧
      t.ints 30=(RecursiveTraining.step c (RecursiveTraining.run c j old) rows).1 ∧
      MachinePackedLayer.stored t z.D (nextMatrix c (RecursiveTraining.run c j old) rows) ∧
      Selection s t z r (RecursiveTraining.run c j old).1 (c.width+1) := by
  let p := RecursiveTraining.run c j old
  let h := p.1
  have b := mem.buf
  have pA : z.P≤z.A := by have := b.seed; have := b.x; have := b.y; have := b.out; omega
  have aD := mem.aDiag
  have hpD : z.P≤z.D := by omega
  have thp : z.θ<z.P := by have := mem.θhigh; have := b.g12; have := b.g2; have := b.before; omega
  have flag : s.ints 31=r*h-1 := args.flag
  by_cases hd : 2≤r*h
  · have nz : ¬(Guard.zero 31).holds s := by change s.ints 31≠0; omega
    obtain ⟨u,c₁,gram_,b₁,gram,_,uLow,uHigh,us,uc,uo⟩ := MachineCovariance.execute xs tape s c old rows
      z.T z.W z.V z.C z.P z.O z.X z.Y z.A z.H z.G1 z.G2 z.G z.I hd (RecursiveLayerData.width c old) b
      args.pre args.w args.v args.gram args.tags args.count args.stride mem.cg mem.wg mem.vg mem.tg mem.tagTop mem.xTop mem.yTop raw mat hv iv hn
    have ui (i : ℕ) (lo : 1000 ≤ i) := MachineUpperFrame.keep gram_ (by decide : MachineUpperFrame.privateBelow 1000 MachineCovariance.code) lo
    have up : Ports u z r h j N c.width c.sweeps := fun i lo hi=>(ui i (by omega)).trans (pt i lo hi)
    obtain ⟨v,c₂,route_,b₂,ports,vi,vdata⟩ := packingExec xs tape u z r h j N c.width c.sweeps up
    have gV : MachineJacobiPlane.Stored v z.A (JacobiLoop.asMatrix (covariance p.2 hd c rows)) := by intro i k; simpa only [MachineJacobiStride.word,vdata.1] using gram i k
    have tv' : v.reals z.θ=c.threshold := by
      rw [vdata.1,uLow _ mem.θlo thp (by have := mem.θhigh; omega) (by have := mem.θhigh; have := b.g12; omega)
        (by have := mem.θhigh; have := b.g12; have := b.g2; omega),tv]
    obtain ⟨t,c₃,solve_,b₃,rank_,slab,tLow,tHigh,ts,tc,to_⟩ := MachineLearnedPacking.execute xs tape v c p rows hd (RecursiveLayerData.width c old)
      z.A z.U z.D z.θ ports.pack ⟨mem.θlo,by omega,mem.aTop,mem.aDiag,mem.uTop⟩ tv' gV ports.u ports.a ports.dim ports.sweeps
    have ti (i : ℕ) (lo : 1000 ≤ i) := MachineUpperFrame.keep solve_ (by decide : MachineUpperFrame.privateBelow 1000 MachineLearnedPacking.code) lo
    refine ⟨t,_,.no nz (gram_.seq (route_.seq solve_)),?_,rank_,slab,
      ⟨fun i lo hi=>(ti i lo).trans ((vi i lo hi).trans (ui i lo)),
       fun i lo hi a b g=>(tLow i lo (by omega)).trans ((congrFun vdata.1 i).trans (uLow i lo hi a b g)),?_,
       ts.trans (vdata.2.2.1.trans us),tc.trans (vdata.2.2.2.1.trans uc),to_.trans (vdata.2.2.2.2.trans uo)⟩⟩
    · change 8+(c₁+(c₂+c₃))+8≤_; unfold selCap; change c₁≤MachineZeroPlane.cost (r*h)+MachineTrainingBatch.per (c.width+1) r j h*N+8 at b₁
      change c₃≤MachineJacobiTraining.cap (r*h) z.A z.U c.sweeps+MachinePackedLayer.cost r h c.width (r*h) (2*(r*h)) (2*(r*h+1)) at b₃
      change _≤1000+(40+32*h)*r+32*(r*h)+96*(c.width+1+h+1)+_+_+_+_+_
      dsimp only [h,p] at b₁ b₂ b₃ ⊢
      omega
    · intro i hi
      have au := mem.aTop
      have ud := mem.uTop
      exact (tHigh i hi).trans ((congrFun vdata.1 i).trans (uHigh i (by omega)))
  · have empty : (Guard.zero 31).holds s := by change s.ints 31=0; omega
    let a := assigned s nullRoutes
    have p64 : a.ints 64=z.D := pt 1616 (by decide) (by decide)
    have p65 : a.ints 65=words r (c.width+1) := pt 1625 (by decide) (by decide)
    obtain ⟨t,zero_,blank,fr,ti,ts,tc,to_⟩ := MachineTensorSeed.zeroExec xs tape (words r (c.width+1)) z.D a p65 p64
    have ex := (assignmentsExec xs tape nullRoutes s).seq zero_
    refine ⟨t,_,.yes empty ex,?_,?_,?_,
      ⟨fun i lo hi=>MachineUpperFrame.keep ex (by decide : MachineUpperFrame.privateBelow 1000 nullCode) lo,
       fun i _ hi _ _ _=>fr i (Or.inl (by omega)),fun i hi=>fr i (Or.inr hi),ts,tc,to_⟩⟩
    · change 8+(8*3+(40*words r (c.width+1)+8))≤_; simp only [selCap]; omega
    · rw [ti 30 (by decide) (by decide),afterWidth,dif_neg hd]; rfl
    · change ¬2≤r*(RecursiveTraining.run c j old).1 at hd
      simp only [nextMatrix,dif_neg hd]; exact forZero t z.D blank

end SeparatedGMM.MachineTrainingStage
