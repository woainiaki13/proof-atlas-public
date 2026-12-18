import SeparatedGMM.MachinePhaseLayoutGeometry
import SeparatedGMM.MachineTrainingRowsPhysical

/-! Each allocated source pointer selects the matching original or rotated
phase packet. The same fresh training coordinates are reused at every scale. -/
namespace SeparatedGMM.MachinePhaseLayout
open Machine MachinePhysicalOffsets MachineTrainingRowsPorts MachineTrainingRowsPhysical PhysicalSplit

theorem validFromCache (a : Sizes ℕ) (j : a.phase<a.last+1) (h : a.H≤(a.last+1)*a.T)
    (lo : 30≤a.normal) (normals : a.normal+highNormals a.p a.r (a.last+1) a.levels a.N≤a.raw)
    (orig : a.raw+highRaw a.k (a.last+1) a.levels a.N a.T*a.p≤a.rot)
    (cache : a.rot+highRaw a.k (a.last+1) a.levels a.N a.T*a.p≤a.past) : Valid a :=
  ⟨j,h,by omega,by omega,by omega,lo,by omega,cache,by omega⟩

theorem panelStart (a : Sizes ℕ) :
    (layout a).panel=a.rot+testPoint a.k a.levels a.N a.T a.phase 0*a.p ∧
    (layout a).unrotated=a.raw+testPoint a.k a.levels a.N a.T a.phase 0*a.p := by
  constructor <;> simp only [layout,testPoint] <;> ring

theorem rowStarts (a : Sizes ℕ) (v : Valid a) (i : Fin (a.J+1)) (j : Fin a.levels) :
    (rows a v i j).rotated=a.rot+trainPoint a.k a.levels a.N a.T a.phase j 0 0*a.p ∧
    (rows a v i j).noise=a.normal+perturbation a.p a.r a.levels a.N a.phase j 0 0 := by
  constructor <;> simp only [rows,layout,trainPoint,perturbation] <;> ring

theorem trainingInputs (a : Sizes ℕ) (v : Valid a) (s : State) (i : Fin (a.J+1)) (j : Fin a.levels)
    (mask : PhysicalMask.Mask a.m a.H) (Q : Rotation a.p) (base : ℝ) (hk : 0<a.k) (X : ℕ→Point a.p) (gs : ℕ→ℝ)
    (bank : ∀ (u : Fin a.N) (side : Fin 2), let x := trainPoint a.k a.levels a.N a.T a.phase j u side
      MachineAffinePower.inVec s (a.rot+x*a.p) (TensorPhysicalArray.rotated Q (X x)))
    (noise : ∀ b : Fin (highNormals a.p a.r (a.last+1) a.levels a.N),s.reals (a.normal+b)=gs b.val)
    (screen : MaskData s (rows a v i j) mask base i) :
    MachineTrainingRowsData.Inputs s (rows a v i j) mask Q base i
      (fun u=>row hk a.phase j u X gs a.levels a.N a.T a.r) :=
  inputs s (rows a v i j) mask Q base i hk (⟨a.phase,v.phase⟩ : Fin (a.last+1)) j X gs a.rot a.normal
    (rowStarts a v i j).1 (rowStarts a v i j).2 bank noise screen

end SeparatedGMM.MachinePhaseLayout
