import SeparatedGMM.MachinePhaseLayout

/-! The same phase arena meets the memory contracts of the trained dyadic grid,
every recursive rank and depth, and the saved-history mask. -/
namespace SeparatedGMM.MachinePhaseLayout
open Machine MachineTrainingRowsPorts MachineGroupGraph

structure MaskBounds (a : Sizes ℕ) (b : Plan ℕ) : Prop where
  scalars : 30≤b.scalar
  old : a.past+a.H*(a.p+1)≤b.scalar
  unpack : b.scalar+5≤b.unpacked
  radii : b.unpacked+a.H*a.p≤b.radii
  centers : b.radii+a.H≤b.centers
  transposed : b.centers+a.H*a.m≤b.transpose
  thresholds : b.transpose+a.T*a.p≤b.cutoffs
  inverse : b.cutoffs+(a.J+1)=b.inverse
  constants : b.inverse+(a.J+1)=b.clip
  gains : b.theta<b.g1 ∧ b.clip<b.g1 ∧ b.reciprocal<b.g1
  before : b.g1<b.g2 ∧ b.g2<b.g ∧ b.g<b.tags

theorem maskBounds (a : Sizes ℕ) (v : Valid a) : MaskBounds a (layout a) := by
  have h := v.history
  have p := v.past
  have x := Nat.mul_le_mul_right (a.p+1) h
  have y := Nat.mul_le_mul_right a.p h
  have z := Nat.mul_le_mul_right a.m h
  constructor <;> simp only [layout] <;> omega

def graph {p X T} (M : Model p X) (a : Sizes ℕ) (v : Valid a) (e : modelSizes M T a) : Layout M T := by
  obtain ⟨dim,r,m,h,J,_,t,K,n⟩ := e
  let b := layout a
  have row := (testEnd _ v).1
  have lo := v.past
  have rot := v.rotLo
  have hc := Nat.mul_le_mul_right a.m v.history
  have cap := v.history
  have thr : M.stride=b.stride := by simp only [Model.stride,MachineScoreGrid.stride,Model.width,b,layout,K,r,n]
  refine ⟨b.panel,b.adj,b.centers,b.radii,b.scalar+2,b.scalar+3,b.signal,b.coeff,b.work,b.next,b.cutoffs,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [←dim,←r,←m,←h,←J,←t,thr,Model.width,←K,b,layout] at * <;> omega

theorem grids {p X T} (M : Model p X) (a : Sizes ℕ) (v : Valid a) (e : modelSizes M T a) :
    MachineGridTraining.Geometry (graph M a v e) := by
  obtain ⟨dim,r,m,h,J,_,t,K,n⟩ := e
  have row := (testEnd _ v).1
  have hc := Nat.mul_le_mul_right a.m v.history
  have cap := v.history
  constructor <;> simp only [graph,←dim,←t,←m,←h,←J,layout] at * <;> omega

def stage (a : Sizes ℕ) (i : ℕ) : MachineTrainingStage.Layout :=
  let b := layout a
  ⟨b.tags,b.plus,b.minus,b.coeff+i*b.stride,b.seed,b.output,b.x,b.y,b.matrix,b.vectors,b.packed,
    b.clip,b.reciprocal,b.g1,b.g2,b.g,b.theta⟩

private theorem cursorBound (a : Sizes ℕ) (j : Fin a.levels) :
    2*((j.val*(a.M+1))*a.r*(a.M+1))+MachinePackedLayer.words a.r (a.M+1)≤(layout a).stride := by
  let K := a.M+1
  have h := Nat.mul_le_mul_right (2*(K*a.r*K)) j.isLt
  rw [Nat.succ_mul] at h
  change 2*((j.val*K)*a.r*K)+K*(2*(a.r*K))≤2*((a.levels*K)*a.r*K)
  ring_nf at h ⊢; exact h

theorem stageMemory (a : Sizes ℕ) (v : Valid a) (i : Fin (a.J+1)) (j : Fin a.levels)
    (h : ℕ) (hh : h≤a.M+1) : MachineTrainingStage.Memory (stage a i) a.r h (a.M+1) j a.N := by
  let K := a.M+1
  let b := layout a
  have s := cursorBound a j
  have block := Nat.mul_le_mul_right b.stride i.isLt
  rw [Nat.succ_mul] at block
  have dep := Nat.mul_le_mul_right K j.isLt.le
  have wid := Nat.mul_le_mul_left a.r hh
  have w2 := Nat.mul_le_mul wid (Nat.mul_le_mul_left 2 wid)
  have diag := Nat.mul_le_mul wid (Nat.mul_le_mul_left 2 (Nat.add_le_add_right wid 1))
  have ds : 2*(a.r*K)*(a.r*K+1)=(a.r*K)*(2*(a.r*K+1)) := by ring
  have sq : 2*((a.r*h)*(a.r*h))≤2*(a.r*K)*(a.r*K+1) := by
    rw [←Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 wid) (wid.trans (Nat.le_succ _))
  have lo := v.past
  change 2*((j.val*K)*a.r*K)+MachinePackedLayer.words a.r K≤b.stride at s
  have cur : i.val*b.stride+2*((j.val*K)*a.r*K)+MachinePackedLayer.words a.r K≤(a.J+1)*b.stride := by omega
  constructor
  · constructor
    all_goals simp only [MachineTrainingStage.cursor,stage,b,layout,K] at * <;> omega
  all_goals simp only [MachineTrainingStage.cursor,stage,b,layout,K] at * <;> omega

theorem trainingLimit (a : Sizes ℕ) (v : Valid a) (j : Fin a.levels) :
    (layout a).rx+j.val*(a.N*(a.p+a.p))+a.N*(a.p+a.p)≤a.past ∧
    (layout a).rg+j.val*(a.N*(a.r+a.r))+a.N*(a.r+a.r)≤a.past := by
  have lv := Nat.mul_le_mul_right (a.N*2) j.isLt
  have ph := Nat.mul_le_mul_right (a.levels*(a.N*2)+a.T) v.phase
  rw [Nat.succ_mul] at lv ph
  have b : 6800*a.k+a.phase*(a.levels*(a.N*2)+a.T)+j.val*(a.N*2)+a.N*2≤
      MachinePhysicalOffsets.highRaw a.k (a.last+1) a.levels a.N a.T := by
    unfold MachinePhysicalOffsets.highRaw; omega
  have bp := Nat.mul_le_mul_right a.p b
  rw [Nat.add_mul,Nat.add_mul] at bp
  have eq : a.N*(a.p+a.p)=a.N*2*a.p := by ring
  have e2 : j.val*(a.N*(a.p+a.p))=j.val*(a.N*2)*a.p := by ring
  have lv' := Nat.mul_le_mul_right (a.N*(a.r+a.r)) j.isLt
  have ph' := Nat.mul_le_mul_right (a.levels*(a.N*(a.r+a.r))) v.phase
  rw [Nat.succ_mul] at lv' ph'
  have ge := v.normalEnd
  unfold MachinePhysicalOffsets.highNormals at ge
  constructor
  · change a.rot+_*a.p+j.val*(a.N*(a.p+a.p))+a.N*(a.p+a.p)≤a.past
    rw [e2,eq]; exact (show _≤a.rot+_ by omega).trans v.rotEnd
  · simp only [layout]; omega

def rows (a : Sizes ℕ) (v : Valid a) (i : Fin (a.J+1)) (j : Fin a.levels) : Arena a.p a.r a.m a.H a.N := by
  let b := layout a
  have th := trainingLimit a v j
  have hh := v.history
  have hc := Nat.mul_le_mul_right a.m hh
  have lo := v.past
  have rl := v.rotLo
  have gl := v.normalLo
  have idx := i.isLt
  refine ⟨b.rx+j.val*(a.N*(a.p+a.p)),b.rg+j.val*(a.N*(a.r+a.r)),b.scalar+4,b.inverse+i.val,
    b.centers,b.radii,b.scalar+2,b.tags,b.plus,b.minus,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [b,layout] at * <;> omega

end SeparatedGMM.MachinePhaseLayout
