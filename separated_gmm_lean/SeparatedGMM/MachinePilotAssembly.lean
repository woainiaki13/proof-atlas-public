import SeparatedGMM.MachineBasinPilot
import SeparatedGMM.MachineStagedInput

/-! The branch-independent original-space pilot uses the next actual source
rows and writes exactly the parameter array analyzed under the prefix law. -/
noncomputable section
namespace SeparatedGMM.MachinePilotAssembly
open Machine MachineCompiler MachineAffineBatch MachineBasinDispatch BasinInitialization

structure Materialized {d p k : ℕ} (s : State) (U : AffineFit.Plane d p) (c : Fin k → Point d) : Prop where
  dim : s.ints 0=d
  components : s.ints 1=k
  rank : s.ints 665=p
  coarseLo : 128≤s.ints 666
  originLo : 128≤s.ints 667
  matrixLo : 128≤s.ints 668
  heapLo : 128≤s.ints 669
  coarseEnd : s.ints 666+k*d≤s.ints 669
  originEnd : s.ints 667+d≤s.ints 669
  matrixEnd : s.ints 668+p*d≤s.ints 669
  coarse : rowMajor s (s.ints 666) c
  origin : ∀ j : Fin d,s.reals (s.ints 667+j.val)=U.1 j
  matrix : ∀ i : Fin p, ∀ j : Fin d,s.reals (s.ints 668+i.val*d+j.val)=U.2 i j

theorem run {d n p k S : ℕ} (xs : List Bool) (tape : Tape d n) (s : State)
    (U : AffineFit.Plane d p) (c : Fin k → Point d) (store : Materialized s U c)
    (weightBound : s.ints 2=S) (hk : 0<k) (hw : 0<S) (hd : 0<d)
    (cap : s.samples+pilotSize k S p≤n) (X : Fin (pilotSize k S p) → Point d)
    (observed : rows tape s.samples _ cap=X) :
    let base := (layoutOf (arguments s)).result
    ∃ t charge, Executes xs tape MachineBasinPilot.program s t charge ∧ charge≤MachineBasinPilot.bound (arguments s) ∧
      MachineBasinFit.Result t base (estimate (Matrix.of U.2) U.1 hk (pilotPositive hk hw) c X) ∧
      MachineBasinPilot.Final s t base k d (pilotSize k S p) := by
  obtain ⟨sd,sk,sp,co,oo,mo,ho,ce,oe,me,cc,oc,mc⟩ := store
  subst k p S
  have safe : Ordered (layoutOf (arguments s)) (s.ints 1) d (s.ints 665) (pilotSize (s.ints 1) (s.ints 2) (s.ints 665)) := by
    unfold layoutOf
    change Ordered (contiguous (s.ints 666) (s.ints 667) (s.ints 668) (s.ints 669) (s.ints 0) _) _ _ _ _
    rw [sd]; exact contiguousOrdered _ _ _ _ _ _ _ _ co oo mo ho ce oe me
  obtain ⟨t,ch,ex,b,v,f⟩ := MachineBasinPilot.execute xs tape s sd hd hk hw (Matrix.of U.2) U.1 c safe cap cc oc mc
  rw [observed] at v
  exact ⟨t,ch,ex,b,v,f⟩

attribute [local irreducible] FullInitialization.fitted FullInitialization.coarse
theorem fromBranch {k d S R : ℕ} (A : ℕ) (hk : 3≤k) (hd : 0<d) (ks : k≤S) (hr : 1≤R)
    (xs : List Bool) (tape : Tape d (FullInitialization.budget A k d S R hk ks hr)) (s : State) :
    let B := ProjectedCoarse.stage k (min d k) S R hk ks hr
    let L := FullInitialization.prefixLayout k d S R B
    let N := pilotSize k S (min d k)
    let w := MachineStagedInput.readPhase (MachineStagedInput.extended L N) A k R (by omega) hd tape
    Materialized s (FullInitialization.fitted k d S R B w.1) (FullInitialization.coarse k d S R B w.1) →
    s.ints 2=S →
    (∀ (cap : s.samples+N≤FullInitialization.budget A k d S R hk ks hr), rows tape s.samples N cap=w.2) →
    s.samples+N≤FullInitialization.budget A k d S R hk ks hr →
    ∃ t charge, Executes xs tape MachineBasinPilot.program s t charge ∧ charge≤MachineBasinPilot.bound (arguments s) ∧
      MachineBasinFit.Result t (t.ints 9) (MachineStreamOrder.firstRead A k d S R hk hd ks hr (MachineTapeLayout.history tape)) ∧
      MachineBasinPilot.Final s t (t.ints 9) k d N ∧ 22<t.ints 9 := by
  intro B L N w buf weight fresh cap
  obtain ⟨t,ch,ex,b,v,f⟩ := run xs tape s _ _ buf weight (by omega) (by omega) hd cap w.2 (fresh cap)
  rw [←f.buffer] at v
  have V : MachineBasinFit.Result t (t.ints 9)
      (FullInitialization.estimateFrom k d S R hk ks B w) := v
  have lo := buf.heapLo
  have safe : 22<t.ints 9 := by
    rw [f.buffer]
    change 22<s.ints 669+_+_+_+_; omega
  exact ⟨t,ch,ex,b,V,f.buffer.symm ▸ f,safe⟩

end SeparatedGMM.MachinePilotAssembly
