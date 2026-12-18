import SeparatedGMM.MachineSavedMaskBank
import SeparatedGMM.MachinePhaseLayout

/-! The mask arena occupies the five scalar slots, unpacked points, radii and
screening coordinates allocated by the shared phase address plan. -/
namespace SeparatedGMM.MachineSavedMaskLayout
open MachinePhaseLayout

def fromPlan (a : Sizes ℕ) (v : Valid a) (Q : MachineHaarCache.Layout a.p)
    (qr : 30≤Q.rotation) (zero : 30≤Q.origin) (qrEnd : Q.rotation+a.p*a.p≤a.past) (zeroEnd : Q.origin+a.p≤a.past) :
    MachineSavedMaskBank.Layout a.p a.m a.H Q := by
  let W:=layout a
  let cap:=(a.last+1)*a.T
  have cap_ : a.H≤cap:=v.history
  have ptr : W.scalar=a.past+cap*(a.p+1):=rfl
  have p1 : W.unpacked=W.scalar+5:=rfl
  have p2 : W.radii=W.unpacked+cap*a.p:=rfl
  have p3 : W.centers=W.radii+cap:=rfl
  have hist:=Nat.mul_le_mul_right (a.p+1) cap_
  have point:=Nat.mul_le_mul_right a.p cap_
  exact ⟨W.scalar,W.unpacked,W.centers,W.radii,a.past,by have := v.past;omega,qr,zero,
    by omega,by omega,v.past,by omega,by omega,by omega,by omega⟩

end SeparatedGMM.MachineSavedMaskLayout
