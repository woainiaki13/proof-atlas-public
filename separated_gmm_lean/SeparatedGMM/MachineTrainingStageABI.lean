import SeparatedGMM.MachineCovariance
import SeparatedGMM.MachineLayerCommit
import SeparatedGMM.MachineLayerVars
import SeparatedGMM.RecursiveLayerData

/-! Stable ports and literal register code of one complete recursive
training stage. The caller lays out the physical row banks and a single
contiguous permanent coefficient table for all levels. -/
namespace SeparatedGMM.MachineTrainingStage
open Machine MachineCompiler MachineGaussianBatch MachineLayerVars

structure Layout where
  T : ℕ
  W : ℕ
  V : ℕ
  C : ℕ
  P : ℕ
  O : ℕ
  X : ℕ
  Y : ℕ
  A : ℕ
  U : ℕ
  D : ℕ
  H : ℕ
  I : ℕ
  G1 : ℕ
  G2 : ℕ
  G : ℕ
  θ : ℕ

def cursor (z : Layout) (j r K : ℕ) := z.C+2*(j*K*r*K)

def env (z : Layout) (r h j N M sweeps i : ℕ) : ℕ :=
  if i=1600 then r else
  if i=1601 then h else
  if i=1602 then M+1 else
  if i=1603 then M else
  if i=1604 then j else
  if i=1605 then N else
  if i=1606 then z.T else
  if i=1607 then z.W else
  if i=1608 then z.V else
  if i=1609 then z.C else
  if i=1610 then z.P else
  if i=1611 then z.O else
  if i=1612 then z.X else
  if i=1613 then z.Y else
  if i=1614 then z.A else
  if i=1615 then z.U else
  if i=1616 then z.D else
  if i=1617 then z.H else
  if i=1618 then z.I else
  if i=1619 then z.G1 else
  if i=1620 then z.G2 else
  if i=1621 then z.G else
  if i=1622 then z.θ else
  if i=1623 then sweeps else
  if i=1624 then cursor z j r (M+1) else
  if i=1625 then MachinePackedLayer.words r (M+1) else
  0

def Ports (s : State) (z : Layout) (r h j N M sweeps : ℕ) :=
  ∀ i, 1600 ≤ i → i ≤ 1625 → s.ints i=env z r h j N M sweeps i

structure Memory (z : Layout) (r h K j N : ℕ) : Prop where
  buf : MachineGramObservation.Buffers r h K j z.W z.V z.C z.P z.O z.X z.Y z.A z.H z.G1 z.G2 z.G z.I
  cg : z.G<z.C
  wg : z.G<z.W
  vg : z.G<z.V
  tg : z.G<z.T
  tagTop : z.T+N≤z.P
  xTop : z.W+N*(2*r)+2*r≤z.P
  yTop : z.V+N*(2*r)+2*r≤z.P
  cursorEnd : cursor z j r K+MachinePackedLayer.words r K≤z.P
  θlo : 30≤z.θ
  θhigh : z.θ<z.G1
  aTop : z.A+2*((r*h)*(r*h))≤z.U
  aDiag : z.A+(r*h)*(2*(r*h+1))<z.D
  uTop : z.U+2*(r*h)+(r*h)*(2*(r*h))+2≤z.D

def setup : List Op := [
  .mul 18 1600 1601,.mov 31 18,.dec 31,.mov 40 1602,.mov 41 1600,.mov 43 1609,.mov 44 1610,
  .mov 45 1611,.mov 46 1604,.mov 49 1601,.mov 8 1621,.mov 26 1607,.mov 27 1608,.mov 10 1612,
  .mov 11 1613,.mov 12 1614,.mov 13 1617,.mov 14 1619,.mov 15 1620,.mov 16 1621,.mov 17 1618,
  .mov 35 1606,.mov 38 1605,.mov 34 1600,.add 34 1600]

def packing : List Op := [
  .mul 700 1600 1601,.mov 41 1600,.mov 42 1601,.mov 43 700,.add 43 700,.sub 44 1602 1601,.add 44 44,
  .mov 32 700,.mov 45 1614,.mov 46 1615,.mov 47 1616,.mov 48 43,.inc 48,.inc 48,.mov 49 1622,
  .mov 36 1625,.mov 33 1603,.mov 699 1615,.mov 701 1614,.mov 697 1623]

def nullRoutes : List Assignment := [.copy 64 1616,.copy 65 1625,.const 30 0]
def nullCode := Stmt.seq (assignments nullRoutes) MachineTensorSeed.zeroWords
def productive := Stmt.seq MachineCovariance.code (.seq (cmd packing) (.seq MachineJacobiTraining.code MachinePackedLayer.code))
def select := Stmt.branch (.zero 31) nullCode productive
def commits : List Assignment := [.copy 416 1616,.copy 418 1625,.copy 423 1624]
def commit := Stmt.seq (assignments commits) MachineAnnulusCopy.command
def code := Stmt.seq (cmd setup) (.seq select commit)

/-- A public upper bound after substituting bounds for the active width and
depth. The two terms for the solver count level and matrix dimension. -/
def cap (z : Layout) (r h j N M sweeps : ℕ) :=
  let q := r*h
  let K := M+1
  (40+32*h)*r+32*r+3000+32*(r*h)+96*(K+h+1)+
    MachineZeroPlane.cost q + MachineTrainingBatch.per K r j h*N+
    MachineJacobiTraining.cap q z.A z.U sweeps+MachinePackedLayer.cost r h M q (2*q) (2*(q+1))+
    100*MachinePackedLayer.words r K+(40+32*h)*r

end SeparatedGMM.MachineTrainingStage
