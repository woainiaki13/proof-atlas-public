import SeparatedGMM.MachineScalePhysical
import SeparatedGMM.MachineTrainingRowsHeader

/-! Initialize a scale directly from the phase, Haar, grid and allocator ports.
The header calculates the first physical pair/noise positions. The counted
training loop advances both by the public level strides. -/
noncomputable section
namespace SeparatedGMM.MachineScalePublic
open Machine MachineCompiler MachineInput MachineOutput MachineGaussianBatch MachineNatural MachineTrainingRowsPorts
open MachineScaleControl MachineScaleTraining MachineTrainingStage MachineTrainingRowsPhysical RecursiveTraining TensorPacked
open PhysicalSplit MachinePhysicalOffsets TensorPhysicalArray MachinePairStats MachineTensorNetwork
open MachineAffinePower (inVec)

def src := MachineTrainingRowsHeader.physicalSources 1066
def resets : List Assignment := [.const 1604 0]
def copies : List Assignment := [.copy 1800 1705,.copy 1801 1706]
def prep := Stmt.seq (assignments resets) (.seq (MachineTrainingRowsHeader.code src) (assignments copies))
def code := Stmt.seq prep MachineScaleTraining.code

def Input {p r m H N} (L : Arena p r m H N) (k n tests phase rot normal : ℕ) (s : Machine.State) :=
  ∀ i : Fin 20, i.val≠9 → s.ints (src i)=MachineTrainingRowsHeader.vals L k n tests phase 0 rot normal i

theorem prepare {d obs p r m H N} (xs : List Bool) (tape : Tape d obs) (s : Machine.State)
    (L : Arena p r m H N) (k n tests phase rot normal : ℕ) (bank : Input L k n tests phase rot normal s)
    (xr : L.rotated=rot+trainPoint k n N tests phase 0 0 0*p) (ng : L.noise=normal+perturbation p r n N phase 0 0 0) :
    ∃ t, Executes xs tape prep s t (8+(MachineTrainingRowsHeader.charge (MachineTrainingRowsHeader.vals L k n tests phase 0 rot normal)+16)) ∧
      rowStatic L t ∧ t.ints 1800=L.rotated ∧ t.ints 1801=L.noise ∧
      (∀ j, (j<1650 ∧ j≠1604) ∨ (1740≤j ∧ j≠1800 ∧ j≠1801) → t.ints j=s.ints j) ∧ SameData s t := by
  let v := assigned s resets
  have ports (i : Fin 20) : v.ints (src i)=MachineTrainingRowsHeader.vals L k n tests phase 0 rot normal i := by
    by_cases h : i.val=9
    · have e : i=9 := Fin.ext h
      subst i; rfl
    · have away := (by decide : ∀ a : Fin 20, a.val≠9 → src a≠1604) i h
      simpa [v,resets,assigned,Assignment.act,setI,write,away] using bank i h
  have apart : ∀ i<20,src i<1650 ∨ 1670≤src i := by intro i h;interval_cases i <;> decide
  obtain ⟨u,eu,uf,ui,ud⟩ := MachineTrainingRowsHeader.execute xs tape v L src k n tests phase 0 rot normal apart ports xr ng
  let t := assigned u copies
  have keep (i : ℕ) (a : i≠1800) (b : i≠1801) : t.ints i=u.ints i := by
    simp [t,copies,assigned,Assignment.act,setI,write,a,b]
  refine ⟨t,(assignmentsExec xs tape resets s).seq (eu.seq (assignmentsExec xs tape copies u)),?_,?_,?_,?_,
    ((assignedData resets s).trans ud).trans (assignedData copies u)⟩
  · intro i _ _ _; exact (keep _ (by omega) (by omega)).trans (uf i)
  · exact uf 5
  · exact uf 6
  · intro i h; exact (keep _ (by omega) (by omega)).trans ((ui i (by omega)).trans (by
      change (write s.ints 1604 0) i=_
      simp [write,show i≠1604 by omega]))

theorem execute {d obs p r m H N n k J phases tests} (xs : List Bool) (tape : Tape d obs) (s : Machine.State)
    (L : Arena p r m H N) (z : Layout) (c : Schedule) (b : Banks L z n (c.width+1))
    (screen : PhysicalMask.Mask m H) (Q : Rotation p) (hd : r+r+m≤p) (base : ℝ) (scale : Fin (J+1))
    (hk : 0<k) (l : Fin phases) (X : ℕ→Point p) (gauss : ℕ→ℝ) (rot normal : ℕ)
    (xr : L.rotated=rot+trainPoint k n N tests l 0 0 0*p) (ng : L.noise=normal+perturbation p r n N l 0 0 0)
    (srcs : Input L k n tests l rot normal s) (ss : stageStatic z r N c.width c.sweeps s) (cp : s.ints 2005=z.C)
    (mem : ∀ i : Fin n, ∀ h≤c.width+1,Memory z r h (c.width+1) i.val N)
    (bank : ∀ (i : Fin n) (u : Fin N) (side : Fin 2), let j := trainPoint k n N tests l i u side
      inVec s (rot+j*p) (rotated Q (X j)))
    (gm : ∀ i : Fin (highNormals p r phases n N),s.reals (normal+i)=gauss i.val)
    (mask : MaskData s L screen base scale)
    (hv : s.reals z.H=c.clip) (iv : s.reals z.I=(N:ℝ)⁻¹) (tv : s.reals z.θ=c.threshold) (hn : 0≤c.clip) :
    let raw := atOffset (HighPhysical.layout k p r n N tests phases) X gauss 0 0
    let v := fun i u => PhysicalGrid.atScale screen Q hd base scale ((HighPhysical.inject hk (raw.2 l)).1 i u)
    ∃ t k',Executes xs tape code s t k' ∧ k'≤8+(MachineTrainingRowsHeader.charge (MachineTrainingRowsHeader.vals L k n tests l 0 rot normal)+16)+MachineScaleTraining.cost c b ∧
      Matrices t z.C (trained c v) ∧ t.ints 1601=(RecursiveTraining.run c n v).1 ∧
      (∀ j,j<7 ∨ j=379 ∨ (1000 ≤ j ∧ j<1600) ∨ 2000 ≤ j → t.ints j=s.ints j) ∧
      (∀ j,Protected L z n (c.width+1) j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.inputPos=s.inputPos ∧ t.outputRev=s.outputRev := by
  intro raw v
  obtain ⟨u,eu,ur,xp,gp,ui,ud⟩ := prepare xs tape s L k n tests l rot normal srcs xr ng
  have masks : MaskData u L screen base scale := ⟨fun i j => (congrFun ud.1 _).trans (mask.center i j),
    fun i => (congrFun ud.1 _).trans (mask.radii i),(congrFun ud.1 _).trans mask.limit,(congrFun ud.1 _).trans mask.gain,
    (congrFun ud.1 _).trans mask.inv⟩
  have up : stageStatic z r N c.width c.sweeps u := fun i lo hi a b c d => (ui i (by omega)).trans (ss i lo hi a b c d)
  have ip : s.ints 2006=L.inv := srcs 13 (by decide)
  have np : s.ints 1030=n := srcs 5 (by decide)
  obtain ⟨t,k',et,cb,mt,rank_,fr⟩ := MachineScalePhysical.execute xs tape u L z c b screen Q hd base scale hk l X gauss rot normal
    xr ng ur up xp gp ((ui _ (by decide)).trans ip) ((ui _ (by decide)).trans cp) ((ui _ (by decide)).trans np)
    mem (fun i a b j => (congrFun ud.1 _).trans (bank i a b j)) (fun j => (congrFun ud.1 _).trans (gm j))
    masks ((congrFun ud.1 _).trans hv) ((congrFun ud.1 _).trans iv) ((congrFun ud.1 _).trans tv) hn
  have whole := eu.seq et
  refine ⟨t,_,whole,Nat.add_le_add_left cb _,mt,rank_,?_,fun j hj => (fr.real j hj).trans (congrFun ud.1 j),
    fr.samples.trans ud.2.2.1,fr.coins.trans ud.2.2.2.1,fr.inputPos.trans ud.2.1,fr.output.trans ud.2.2.2.2⟩
  intro j h
  rcases h with lo|lo|lo|hi
  · exact MachineBasinRegisters.intsKeep whole (keep:=fun a=>decide (a<7 ∨ a=379)) (by decide) (by simp [lo])
  · exact MachineBasinRegisters.intsKeep whole (keep:=fun a=>decide (a<7 ∨ a=379)) (by decide) (by simp [lo])
  · exact (fr.reg _ (by unfold Persistent;omega)).trans (ui _ (by omega))
  · exact (fr.reg _ (outerPersistent hi)).trans (ui _ (by omega))

end SeparatedGMM.MachineScalePublic
