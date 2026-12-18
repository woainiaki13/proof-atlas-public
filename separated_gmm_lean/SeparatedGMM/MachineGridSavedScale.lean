import SeparatedGMM.MachineGridSingleFrame
import SeparatedGMM.MachineScaleTraining

/-! Preserve the outer input and graph pointer while the single-scale
register machine uses its private training ports. -/
namespace SeparatedGMM.MachineGridSavedScale
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineScaleControl MachineScaleTraining
def save : List Assignment := [.copy 1950 0,.copy 1951 1,.copy 1952 2,.copy 1953 3,.copy 1954 4,.copy 1955 5,.copy 1956 6,.copy 1957 379]
def restore : List Assignment := [.copy 0 1950,.copy 1 1951,.copy 2 1952,.copy 3 1953,.copy 4 1954,.copy 5 1955,.copy 6 1956,.copy 379 1957]
def code := Stmt.seq (assignments save) (.seq MachineScaleTraining.code (assignments restore))

theorem saveInt (s : State) {j} (hj : j<1950 ∨ 1957<j) : (assigned s save).ints j=s.ints j := by
  have ne (v : ℕ) (l : 1950≤v) (h : v≤1957) : j≠v := by omega
  simp (disch:=omega) [save,assigned,Assignment.act,setI,write,ne]

theorem restoreInt (s : State) {j} (hj : 7≤j ∧ j≠379) : (assigned s restore).ints j=s.ints j := by
  have ne (v : ℕ) (l : v<7) : j≠v := by omega
  simp (disch:=omega) [restore,assigned,Assignment.act,setI,write,ne,hj.2]

theorem restoreLow (s t : State) (keep : ∀ j,1950≤j → j≤1957 → t.ints j=(assigned s save).ints j)
    {j : ℕ} (hj : j<7 ∨ j=379) : (assigned t restore).ints j=s.ints j := by
  obtain hj|rfl := hj
  · interval_cases j
    · exact keep 1950 (by decide) (by decide)
    · exact keep 1951 (by decide) (by decide)
    · exact keep 1952 (by decide) (by decide)
    · exact keep 1953 (by decide) (by decide)
    · exact keep 1954 (by decide) (by decide)
    · exact keep 1955 (by decide) (by decide)
    · exact keep 1956 (by decide) (by decide)
  · exact keep 1957 (by decide) (by decide)

end SeparatedGMM.MachineGridSavedScale
