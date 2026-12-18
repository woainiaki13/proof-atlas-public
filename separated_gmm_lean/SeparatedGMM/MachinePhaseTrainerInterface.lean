import SeparatedGMM.MachinePhaseTrainerGrid
import SeparatedGMM.MachineBandEnvironment
import SeparatedGMM.MachineSavedMaskLayout
import SeparatedGMM.MachineTrainingSpill
import SeparatedGMM.MachineBasinRegisters

/-! Source data required before a phase materializes its mask and trains the grid.
The source contains only public dimensions, memory values and physical addresses. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseTrainer
open Machine MachineCompiler MachineSigns MachinePhaseLayout MachineGroupGraph MachineGroupRecords
open MachineAffinePower (inVec)
structure Start {k p} (x : Context k p) (s : State) (Q : MachineHaarCache.Layout p) : Prop where
  dimension : x.design.m=p-(x.design.r+x.design.r)
  inputs : ∀ i : Fin 17,i.val≠3 → s.ints (Ports.input i)=Ports.values x.sizes i
  depthPos : 0<x.design.n
  clipNonneg : 0≤x.design.C.c.clip
  cache : Cache x s
  haar : MachineHaarCache.Ports Q s
  qr : MachineHaarCache.QR s Q (fun i=>x.gauss i)
  zero : inVec s Q.origin (0 : Point p)
  rotation : x.rotation=HaarGS.fromTape p (fun i=>x.gauss i)
  qrLo : 30≤Q.rotation
  zeroLo : 30≤Q.origin
  qrEnd : Q.rotation+p*p≤x.past
  zeroEnd : Q.origin+p≤x.past
  stored : stores s.reals x.past (words x.saved)
  clip : s.reals 20=x.design.C.c.clip
  threshold : s.reals 21=x.design.C.c.threshold
  bandLo : 30≤s.ints 1070
  epsLo : 30≤s.ints 1081
  baseLo : 30≤s.ints 1083
  baseHi : s.ints 1083<x.past
  bandHi : s.ints 1070<x.past
  epsHi : s.ints 1081<x.past
  band : realReg s 1070=x.band
  eps : realReg s 1081=x.design.C.e
  base : realReg s 1083=x.model.base

abbrev held (j : ℕ) := MachineBandEnvironment.held j ∨ j=1066 ∨ j=1067 ∨ j=1068

structure Frame {k p} (x : Context k p) (s t : State) : Prop extends MachineAffineTranspose.Streams s t where
  ints : ∀ i,held i → t.ints i=s.ints i
  mem : ∀ i : ℕ, 30 ≤ i → i < x.plan.scalar → t.reals i=s.reals i
  group : t.ints 2102=x.plan.transpose ∧ t.ints 2103=x.plan.unrotated ∧ t.ints 2104=x.plan.tail ∧ t.ints 2105=x.plan.end_

def code := Stmt.seq (.seq Ports.program MachineTrainingSpill.code) (.seq MachineSavedMaskBank.code gridCode)

def cost {k p} (x : Context k p) (v : Valid x.sizes) (hn : 0<x.design.n) :=
  Ports.headerCost.eval (Ports.values x.sizes)+((32*x.design.N+120)+
    (MachineSavedMaskBank.cost p x.design.n x.design.r x.design.m x.saved.length+gridCost x v hn))

end SeparatedGMM.MachinePhaseTrainer
