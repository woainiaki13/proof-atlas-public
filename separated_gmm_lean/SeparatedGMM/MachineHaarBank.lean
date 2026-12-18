import SeparatedGMM.MachineHaarLayout
import SeparatedGMM.MachineHaarScreen
import SeparatedGMM.MachineAtScale

/-! Physical high-block coordinates for tensor training and graph testing.
This interface reads every semantic value from an ordinary machine bank. -/
namespace SeparatedGMM.MachineHaarBank
open Machine MachineCompiler MachineSigns
open MachineAffinePower (inVec apart)
open MachinePhysicalOffsets MachineHaarLayout
open MachinePairStats (reads)

def observations (s : State) (raw p : ℕ) (i : ℕ) : Point p := fun j=>s.reals (raw+i*p+j)
def normals (s : State) (seed : ℕ) (i : ℕ) := s.reals (seed+i)

theorem perturbBound (p : ℕ) {r H n N} (l : Fin H) (j : Fin n) (u : Fin N) (a : Fin (r+r)) :
    perturbation p r n N l j u a < highNormals p r H n N := by
  have i := MachineTapeLayout.indexBound u a
  have b := Nat.mul_le_mul_right (N*(r+r)) j.isLt
  have c := Nat.mul_le_mul_right (n*(N*(r+r))) l.isLt
  rw [Nat.succ_mul] at b c
  unfold perturbation highNormals; omega

/-- Normal-bank prefix, all rotated training sides and graph rows, and
unchanged real/imaginary perturbation coordinates in the schedule's order. -/
theorem runFrame {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k p r H levels sampleCount tests raw seed : ℕ)
    (lo : 9≤seed) (gap : seed+highNormals p r H levels sampleCount≤raw) (dim : s.ints 1240=p) (normal : s.ints 1241=seed)
    (points : s.ints 1244=raw) (ct : s.ints 1245=highRaw k H levels sampleCount tests) :
    let M := highRaw k H levels sampleCount tests
    let X := observations s raw p
    let g := normals s seed
    let record := atOffset (HighPhysical.layout k p r levels sampleCount tests H) X g 0 0
    let Q := SeededPhysical.seedQ record.1 0
    ∃ t c, Executes xs tape MachineHaarLayout.code s t c ∧ c≤setupCost s+MachineHaarPhysical.cost p M ∧
      (∀ (l : Fin H) (lv : Fin levels) (u : Fin sampleCount),
        let a := trainPoint k levels sampleCount tests l lv u 0
        let b := trainPoint k levels sampleCount tests l lv u 1
        reads t (out raw M p+a*p) (TensorPhysicalArray.rotated Q (((record.2 l).1 lv u).1.1)) ∧
        reads t (out raw M p+b*p) (TensorPhysicalArray.rotated Q (((record.2 l).1 lv u).1.2)) ∧
        reads t (seed+perturbation p r levels sampleCount l lv u 0) ((record.2 l).1 lv u).2) ∧
      (∀ (l : Fin H) (j : Fin tests),
        reads t (out raw M p+testPoint k levels sampleCount tests l j*p) (TensorPhysicalArray.rotated Q ((record.2 l).2 j))) ∧
      (∀ i : Fin p,inVec t (base raw M p+i.val*p) (Q i)) ∧ inVec t (zeroBase raw M p) (0 : Point p) ∧
      (∀ z, 9≤z → z<base raw M p → t.reals z=s.reals z) ∧
      (∀ j, j<240 ∨ (340≤j ∧ j<1242) → t.ints j=s.ints j) ∧ MachineAffineTranspose.Streams s t ∧
      t.ints 1240=p ∧ t.ints 1241=seed ∧ t.ints 1242=base raw M p ∧ t.ints 1243=zeroBase raw M p ∧
      t.ints 1244=raw ∧ t.ints 1245=M ∧ t.ints 1246=out raw M p := by
  intro M X g record Q
  have gap' : seed+p*p≤raw := by unfold highNormals at gap; omega
  obtain ⟨t,c,ex,cap,bank,cache_,zero,mem,regs,streams,ports⟩ := MachineHaarLayout.run xs tape s p M raw seed lo gap'
    dim normal points ct (fun i=>g i.val) (fun i=>X i.val) (fun _=>rfl) (fun _ _=>rfl)
  have row := highBlock k p r H levels sampleCount tests X g
  change record=_ at row
  have eqQ : Q=HaarGS.fromTape p (fun i=>g i.val) := by change SeededPhysical.seedQ record.1 0=_; rw [row]; rfl
  refine ⟨t,c,ex,cap,?_,?_,fun i=>eqQ ▸ cache_ i,zero,mem,regs,streams,ports.dim,ports.seed,ports.rotation,ports.origin,ports.input,ports.count,ports.output⟩
  · intro l lv u
    dsimp only
    rw [row,eqQ]
    refine ⟨bank ⟨_,MachineHaarPhysical.trainBound k l lv u 0⟩,bank ⟨_,MachineHaarPhysical.trainBound k l lv u 1⟩,?_⟩
    intro a
    have ih := perturbBound p l lv u a
    change t.reals (seed+perturbation p r levels sampleCount l lv u 0+a.val)=g (perturbation p r levels sampleCount l lv u a)
    have off : seed+perturbation p r levels sampleCount l lv u 0+a.val=seed+perturbation p r levels sampleCount l lv u a := by
      unfold perturbation; omega
    rw [off]; exact mem _ (by omega) (by unfold base; omega)
  · intro l j; rw [row,eqQ]
    exact bank ⟨_,MachineHaarPhysical.testBound k l j⟩

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k p r H levels sampleCount tests raw seed : ℕ)
    (lo : 9≤seed) (gap : seed+highNormals p r H levels sampleCount≤raw) (dim : s.ints 1240=p) (normal : s.ints 1241=seed)
    (points : s.ints 1244=raw) (ct : s.ints 1245=highRaw k H levels sampleCount tests) :
    let M := highRaw k H levels sampleCount tests
    let X := observations s raw p
    let g := normals s seed
    let record := atOffset (HighPhysical.layout k p r levels sampleCount tests H) X g 0 0
    let Q := SeededPhysical.seedQ record.1 0
    ∃ t c, Executes xs tape MachineHaarLayout.code s t c ∧ c≤setupCost s+MachineHaarPhysical.cost p M ∧
      (∀ (l : Fin H) (lv : Fin levels) (u : Fin sampleCount),
        let a := trainPoint k levels sampleCount tests l lv u 0
        let b := trainPoint k levels sampleCount tests l lv u 1
        reads t (out raw M p+a*p) (TensorPhysicalArray.rotated Q (((record.2 l).1 lv u).1.1)) ∧
        reads t (out raw M p+b*p) (TensorPhysicalArray.rotated Q (((record.2 l).1 lv u).1.2)) ∧
        reads t (seed+perturbation p r levels sampleCount l lv u 0) ((record.2 l).1 lv u).2) ∧
      (∀ (l : Fin H) (j : Fin tests),
        reads t (out raw M p+testPoint k levels sampleCount tests l j*p) (TensorPhysicalArray.rotated Q ((record.2 l).2 j))) ∧
      (∀ i : Fin p,inVec t (base raw M p+i.val*p) (Q i)) ∧ inVec t (zeroBase raw M p) (0 : Point p) ∧
      (∀ z, 9≤z → z<base raw M p → t.reals z=s.reals z) ∧
      (∀ j, j<240 ∨ (340≤j ∧ j<1242) → t.ints j=s.ints j) ∧ MachineAffineTranspose.Streams s t := by
  dsimp only
  obtain ⟨t,c,ex,cap,train,test,qr,z,mem,regs,streams,_⟩ := runFrame xs tape s k p r H levels sampleCount tests raw seed lo gap dim normal points ct
  exact ⟨t,c,ex,cap,train,test,qr,z,mem,regs,streams⟩

/-- Direct cached-center interface of the accepted-pair screen. -/
theorem savedExec {d n p r m} (xs : List Bool) (tape : Tape d n) (s : State) (L : MachineHaarCache.Layout p)
    (g : Fin (p*p) → ℝ) (past : List (PhaseRecovery.Estimate (AffineSampling.Vec p))) (dim : r+r+m≤p)
    (qr : MachineHaarCache.QR s L g) (zero : inVec s L.origin (0 : Point p)) (ports : MachineHaarCache.Ports L s)
    (rr : s.ints 1203=r) (mm : s.ints 1204=m) (rows : s.ints 1245=past.length)
    (raw : ∀ i : Fin past.length,inVec s (s.ints 1244+i.val*p) (past.get i).center.ofLp)
    (inLo : 9≤s.ints 1244) (outLo : 9≤s.ints 1246)
    (inOut : apart (s.ints 1244) (past.length*p) (s.ints 1246) (past.length*m))
    (qrOut : apart L.rotation (p*p) (s.ints 1246) (past.length*m)) (zeroOut : apart L.origin p (s.ints 1246) (past.length*m)) :
    ∃ t, Executes xs tape MachineHaarScreen.code s t (MachineHaarScreen.cost p r m past.length) ∧
      MachineMask.centersAt t (s.ints 1246) (SavedPhase.centers (HaarGS.fromTape p g) dim past) ∧
      (∀ j, 9≤j → (j<s.ints 1246 ∨ s.ints 1246+past.length*m≤j) → t.reals j=s.reals j) ∧
      (∀ j, j<240 ∨ (340≤j ∧ j≠1252 ∧ j≠1253 ∧ j≠1254) → t.ints j=s.ints j) ∧ MachineAffineTranspose.Streams s t :=
  MachineHaarScreen.run xs tape s L g _ dim qr zero ports rr mm rows raw inLo outLo inOut qrOut zeroOut

end SeparatedGMM.MachineHaarBank
