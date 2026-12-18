import SeparatedGMM.MachineTrainingRowsPhysical

/-! Verify all level-local physical panel bounds once from the global
Haar/normal buffers and the controller's three training output intervals. -/
namespace SeparatedGMM.MachineTrainingRowsArena
open MachineTrainingRowsPorts MachinePhysicalOffsets
variable {k p r m H phases levels N tests : ℕ}

structure Heap (k p r m H phases levels N tests : ℕ) where
  rot : ℕ
  normals : ℕ
  gain : ℕ
  inv : ℕ
  centers : ℕ
  radii : ℕ
  limit : ℕ
  tags : ℕ
  plus : ℕ
  minus : ℕ
  rotLo : 30 ≤ rot
  normalLo : 30 ≤ normals
  gainLo : 30 ≤ gain
  invLo : 30 ≤ inv
  centersLo : 30 ≤ centers
  radiiLo : 30 ≤ radii
  limitLo : 30 ≤ limit
  rotEnd : rot+highRaw k phases levels N tests*p ≤ tags
  normalEnd : normals+highNormals p r phases levels N ≤ tags
  gainEnd : gain < tags
  invEnd : inv < tags
  centerEnd : centers+H*m ≤ tags
  radiusEnd : radii+H ≤ tags
  limitEnd : limit < tags
  tagEnd : tags+N ≤ plus
  plusEnd : plus+N*(2*r) ≤ minus

theorem trainEnd (phase : Fin phases) (level : Fin levels) (k N tests : ℕ) :
    trainPoint k levels N tests phase level 0 0+N*2 ≤ highRaw k phases levels N tests := by
  have b := Nat.mul_le_mul_right (N*2) level.isLt
  have c := Nat.mul_le_mul_right (levels*(N*2)+tests) phase.isLt
  rw [Nat.succ_mul] at b c
  unfold trainPoint highRaw;omega

theorem perturbEnd (phase : Fin phases) (level : Fin levels) (p r N : ℕ) :
    perturbation p r levels N phase level 0 0+N*(r+r) ≤ highNormals p r phases levels N := by
  have b := Nat.mul_le_mul_right (N*(r+r)) level.isLt
  have c := Nat.mul_le_mul_right (levels*(N*(r+r))) phase.isLt
  rw [Nat.succ_mul] at b c
  unfold perturbation highNormals;omega

def atLevel (L : Heap k p r m H phases levels N tests) (phase : Fin phases) (level : Fin levels) :
    Arena p r m H N where
  rotated := L.rot+trainPoint k levels N tests phase level 0 0*p
  noise := L.normals+perturbation p r levels N phase level 0 0
  gain := L.gain
  inv := L.inv
  centers := L.centers
  radii := L.radii
  limit := L.limit
  tags := L.tags
  plus := L.plus
  minus := L.minus
  rotatedLo := by have := L.rotLo;omega
  noiseLo := by have := L.normalLo;omega
  gainLo := L.gainLo
  invLo := L.invLo
  centersLo := L.centersLo
  radiiLo := L.radiiLo
  limitLo := L.limitLo
  rotEnd := by
    have h := Nat.mul_le_mul_right p (trainEnd phase level k N tests)
    rw [Nat.add_mul] at h
    rw [show N*2*p=N*(p+p) by ring] at h
    have := L.rotEnd;omega
  noiseEnd := by have h := perturbEnd phase level p r N; have := L.normalEnd;omega
  gainEnd := L.gainEnd
  invEnd := L.invEnd
  centerEnd := L.centerEnd
  radiusEnd := L.radiusEnd
  limitEnd := L.limitEnd
  tagEnd := L.tagEnd
  plusEnd := L.plusEnd

end SeparatedGMM.MachineTrainingRowsArena
