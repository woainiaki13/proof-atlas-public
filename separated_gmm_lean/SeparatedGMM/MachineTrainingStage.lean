import SeparatedGMM.MachineStageSelection
import SeparatedGMM.MachineAffineFrame

/-! The complete physical execution of a recursive training level. The formal
output augments the exact previously trained coefficient table. Scratch use,
all-tape resource bounds and each unaffected outer bank are explicit. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingStage
open Machine MachineCompiler MachineInput MachineNatural MachineGaussianBatch MachineTrainingBatch MachineTensorNetwork MachinePackedLayer
open Training TensorProgram TensorPacked RecursiveTraining RecursiveLayerData

structure Frame (s t : Machine.State) (z : Layout) (r j K : ℕ) : Prop where
  regs : ∀ i, 1000 ≤ i → i < 1698 ∨ 1700 ≤ i → t.ints i=s.ints i
  low : ∀ i, 30 ≤ i → i < z.P → i≠z.G1 → i≠z.G2 → i≠z.G →
    i < cursor z j r K ∨ cursor z j r K+words r K ≤ i → t.reals i=s.reals i
  high : ∀ i, z.D+words r K ≤ i → t.reals i=s.reals i
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  inputPos : t.inputPos=s.inputPos
  output : t.outputRev=s.outputRev

theorem execute {d n r j N} (xs : List Bool) (tape : Tape d n) (s : Machine.State) (z : Layout)
    (c : Schedule) (old : Fin j → Batch r N) (rows : Batch r N)
    (pt : Ports s z r (RecursiveTraining.run c j old).1 j N c.width c.sweeps)
    (mem : Memory z r (RecursiveTraining.run c j old).1 (c.width+1) j N)
    (raw : Rows s z.T z.W z.V rows) (mat : Matrices s z.C (trained c old))
    (hv : s.reals z.H=c.clip) (iv : s.reals z.I=(N:ℝ)⁻¹) (tv : s.reals z.θ=c.threshold) (hn : 0≤c.clip) :
    ∃ t k, Executes xs tape code s t k ∧ k≤cap z r (RecursiveTraining.run c j old).1 j N c.width c.sweeps ∧
      t.ints 30=(RecursiveTraining.step c (RecursiveTraining.run c j old) rows).1 ∧
      Matrices t z.C (trained c old ++ [nextMatrix c (RecursiveTraining.run c j old) rows]) ∧ Frame s t z r j (c.width+1) := by
  let h := (RecursiveTraining.run c j old).1
  let K := c.width+1
  let size := words r K
  let dest := cursor z j r K
  have len : (trained c old).length=j := lengthData ..
  obtain ⟨u,ck,setup_,bound,args,ui,ud⟩ := setupExec xs tape s z r h j N c.width c.sweeps pt
  have up : Ports u z r h j N c.width c.sweeps := fun i lo hi=>(ui i (by omega) (by omega)).trans (pt i lo hi)
  have urows : Rows u z.T z.W z.V rows :=
    ⟨fun i=>(congrFun ud.1 _).trans (raw.tags i),fun i=>payloadAt (fun k _ _=>congrFun ud.1 k) (fun k _ _=>congrFun ud.1 k) (raw.views i)⟩
  have umat : Matrices u z.C (trained c old) := matAt (fun k _ _=>congrFun ud.1 k) mat
  obtain ⟨v,ct,select_,cb,rank_,slab,vf⟩ := selectExec xs tape u z c old rows up mem args urows umat
    ((congrFun ud.1 _).trans hv) ((congrFun ud.1 _).trans iv) ((congrFun ud.1 _).trans tv) hn
  have vp : Ports v z r h j N c.width c.sweeps := fun i lo hi=>(vf.regs i (by omega) (by omega)).trans (up i lo hi)
  let w := assigned v commits
  have src : w.ints 416=z.D := vp 1616 (by decide) (by decide)
  have dst : w.ints 423=dest := vp 1624 (by decide) (by decide)
  have count : w.ints 418=size := vp 1625 (by decide) (by decide)
  have end_ : dest+size≤z.P := mem.cursorEnd
  have pA : z.P≤z.A := by have := mem.buf.seed; have := mem.buf.x; have := mem.buf.y; have := mem.buf.out; omega
  have ad := mem.aDiag
  obtain ⟨t,commit_,copy,fr,_,ti,io⟩ := MachineLayerCommit.copyDown xs tape w count (by omega)
  rw [dst,src] at copy
  rw [dst] at fr
  have ex : Executes xs tape code s t _ := setup_.seq (select_.seq ((assignmentsExec xs tape commits v).seq commit_))
  have vmat : Matrices w z.C (trained c old) := by
    apply matAt (s:=u) _ umat; intro i lo hi
    rw [len] at hi
    exact vf.low i (by have := mem.buf.lc; omega) (by have := mem.buf.coeff; omega)
      (by have := mem.cg; have := mem.buf.g12; have := mem.buf.g2; omega)
      (by have := mem.cg; have := mem.buf.g2; omega) (by have := mem.cg; omega)
  have wi (i : ℕ) (lo : 1000 ≤ i) : w.ints i=v.ints i := by
    simp [w,commits,assigned,Assignment.act,setI,write,show i≠416 by omega,show i≠418 by omega,show i≠423 by omega]
  refine ⟨t,_,ex,?_,(ti 30 (by decide) (by decide) (by decide)).trans rank_,?_,⟨?_,?_,?_,
    io.samples.trans (vf.samples.trans ud.2.2.1),io.coins.trans (vf.coins.trans ud.2.2.2.1),
    MachineAffineFrame.inputPos ex (by decide),io.output.trans (vf.out.trans ud.2.2.2.2)⟩⟩
  · change ck+(ct+(8*3+(48*size+8)))≤_
    change ct≤selCap z r h j N c.width c.sweeps at cb
    change _≤cap z r h j N c.width c.sweeps
    unfold selCap at cb; unfold cap; dsimp only at cb ⊢; dsimp [size,K]; omega
  · apply MachineLayerCommit.append (trained c old) _ w t z.C z.D vmat slab
    · intro a ha; rw [len]; exact copy a ha
    · intro i hi; rw [len] at hi; exact fr i (Or.inl hi)
  · intro i lo gap
    rcases gap with hi|hi
    · exact (ti _ (by omega) (by omega) (by omega)).trans ((wi i lo).trans ((vf.regs i lo hi).trans (ui i lo hi)))
    · exact MachineUpperFrame.keep ex (by decide : MachineUpperFrame.privateBelow 1700 code) hi
  · intro i lo hi g1 g2 g gap
    exact (fr i gap).trans ((vf.low i lo hi g1 g2 g).trans (congrFun ud.1 _))
  · intro i hi
    exact (fr i (Or.inr (by change z.D+size ≤ i at hi; omega))).trans ((vf.high i hi).trans (congrFun ud.1 i))

end SeparatedGMM.MachineTrainingStage
