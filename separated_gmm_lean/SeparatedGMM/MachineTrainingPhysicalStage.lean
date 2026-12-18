import SeparatedGMM.MachineTrainingRowsHeader
import SeparatedGMM.MachineTrainingRowsStage

/-! The arithmetic high-branch recursive training level with physical
address preparation, observed rows, guarded covariance, solver and commit. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingPhysicalStage
open Machine MachineCompiler MachineInput MachineTensorNetwork TensorPacked TensorProgram Training
  RecursiveTraining RecursiveLayerData MachineTrainingRowsPorts MachineTrainingRowsData MachineTrainingStage PhysicalSplit
  MachinePhysicalOffsets TensorPhysicalArray
open MachineAffinePower (inVec)
variable {d obs k p r m H N levels phases tests J depth : ℕ}

def code (src : ℕ → ℕ) := Stmt.seq (MachineTrainingRowsHeader.code src) MachineTrainingRowsStage.code
def stable (i : ℕ) := MachineTrainingRowsStage.stable i ∧ (i < 1650 ∨ 1670 ≤ i)

structure Frame (s t : Machine.State) (L : Arena p r m H N) (z : Layout) (dep K : ℕ) :
    Prop extends MachineAffineTranspose.Streams s t where
  ints : ∀ i,stable i → t.ints i=s.ints i
  low : ∀ i,30 ≤ i → MachineTrainingRows.Outside L N i → i < z.P → i ≠ z.G1 → i ≠ z.G2 → i ≠ z.G → 
    i < cursor z dep r K ∨ cursor z dep r K+MachinePackedLayer.words r K ≤ i → t.reals i=s.reals i
  high : ∀ i,MachineTrainingRows.Outside L N i → z.D+MachinePackedLayer.words r K ≤ i → t.reals i=s.reals i

theorem execute (xs : List Bool) (tape : Tape d obs) (s : Machine.State) (c : Schedule) (old : Fin depth → Batch r N)
    (L : Arena p r m H N) (z : Layout) (screen : PhysicalMask.Mask m H) (Q : Rotation p) (hp : r+r+m ≤ p)
    (base : ℝ) (a : Fin (J+1)) (hk : 0 < k) (phase : Fin phases) (level : Fin levels) (dep : level.val=depth)
    (raw : ℕ → Point p) (gauss : ℕ → ℝ) (rot normal : ℕ) (src : ℕ → ℕ)
    (apart : ∀ i < 20,src i < 1650 ∨ 1670 ≤ src i)
    (bank : ∀ i : Fin 20,s.ints (src i)=MachineTrainingRowsHeader.vals L k levels tests phase depth rot normal i)
    (xr : L.rotated=rot+trainPoint k levels N tests phase level 0 0*p)
    (ng : L.noise=normal+perturbation p r levels N phase level 0 0)
    (read : ∀ (u : Fin N) (side : Fin 2),let idx := trainPoint k levels N tests phase level u side
      inVec s (rot+idx*p) (rotated Q (raw idx)))
    (gmem : ∀ i : Fin (highNormals p r phases levels N),s.reals (normal+i)=gauss i.val)
    (M : MachineTrainingRowsPhysical.MaskData s L screen base a)
    (pt : Ports s z r (RecursiveTraining.run c depth old).1 depth N c.width c.sweeps)
    (mem : Memory z r (RecursiveTraining.run c depth old).1 (c.width+1) depth N)
    (tag : z.T=L.tags) (plus : z.W=L.plus) (minus : z.V=L.minus)
    (coeffApart : z.C+2*(depth*(c.width+1)*r*(c.width+1)) ≤ L.tags ∨ L.minus+N*(2*r) ≤ z.C)
    (mat : Matrices s z.C (trained c old)) (hv : s.reals z.H=c.clip) (iv : s.reals z.I=(N:ℝ)⁻¹)
    (tv : s.reals z.θ=c.threshold) (hn : 0 ≤ c.clip) :
    let t := atOffset (HighPhysical.layout k p r levels N tests phases) raw gauss 0 0
    let points := (HighPhysical.inject hk (t.2 phase)).1 level
    let views := fun u => PhysicalGrid.atScale screen Q hp base a (points u)
    ∃ v clocks,Executes xs tape (code src) s v clocks ∧ clocks ≤ 
      MachineTrainingRowsHeader.charge (MachineTrainingRowsHeader.vals L k levels tests phase depth rot normal)+
      MachineTrainingRowsStage.cost L z (RecursiveTraining.run c depth old).1 depth c.width c.sweeps ∧
      v.ints 30=(RecursiveTraining.step c (RecursiveTraining.run c depth old) views).1 ∧
      Matrices v z.C (trained c old ++ [nextMatrix c (RecursiveTraining.run c depth old) views]) ∧
      Frame s v L z depth (c.width+1) := by
  intro t points views
  obtain ⟨u,eh,ports,ui,ud⟩ := MachineTrainingRowsHeader.execute xs tape s L src k levels tests phase depth rot normal
    apart bank (by rwa [←dep]) (by rwa [←dep])
  have srcs := MachineTrainingRowsPhysical.inputs s L screen Q base a hk phase level raw gauss rot normal xr ng read gmem M
  have pe : points=(fun i : Fin N => MachineTrainingRowsPhysical.row hk phase level i raw gauss levels N tests r) :=
    funext (fun i=>MachineTrainingRowsPhysical.layoutEq hk phase level i r tests raw gauss)
  have input : Inputs u L screen Q base a points := by
    rw [pe];exact srcs.carry (fun i _ _=>congrFun ud.1 i)
  obtain ⟨v,ck,ev,cb,rank_,stored,fr⟩ := MachineTrainingRowsStage.execute xs tape u c old L z screen Q hp base a points ports
    input (fun i lo hi=>(ui i (Or.inl (by omega))).trans (pt i lo hi)) mem tag plus minus coeffApart
    (MachineTrainingBatch.matAt (fun i _ _=>congrFun ud.1 i) mat) ((congrFun ud.1 _).trans hv)
    ((congrFun ud.1 _).trans iv) ((congrFun ud.1 _).trans tv) hn
  refine ⟨v,_,eh.seq ev,Nat.add_le_add_left cb _,rank_,stored,⟨⟨fr.samples.trans ud.2.2.1,fr.coins.trans ud.2.2.2.1,
    fr.output.trans ud.2.2.2.2,fr.inputPos.trans ud.2.1⟩,?_,?_,?_⟩⟩
  · intro i hi;exact (fr.ints i hi.1).trans (ui i (by unfold stable MachineTrainingRowsStage.stable at hi;omega))
  · intro i lo out top h1 h2 h3 kept;exact (fr.low i lo out top h1 h2 h3 kept).trans (congrFun ud.1 i)
  · intro i out hi;exact (fr.high i out hi).trans (congrFun ud.1 i)

end SeparatedGMM.MachineTrainingPhysicalStage
