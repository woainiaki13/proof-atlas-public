import SeparatedGMM.MachineAffineGlobalFitThin

/-! Dispatch of the shared-cache plane fit at its public dimension cutoff. -/
namespace SeparatedGMM.MachineAffineGlobalFit
open Machine MachineCompiler MachineInput MachineSchedule MachineGaussianBatch MachineAffinePower
open MachineAffineGramDispatch (dispatch)
open MachineAffineTranspose (Streams)

def fullPorts : List Assignment := [.copy 240 0,.copy 258 1024,.copy 259 188,.copy 263 193]
def full := Stmt.seq (assignments fullPorts) MachineAffineGramIdentity.fullReference
def branch := dispatch full thin
noncomputable def branchCost (d k scale R : ℕ) :=
  32*(d+k)+112+16+(32+MachineAffineGramIdentity.referenceCost d (min d k))+
    observedCost d (AffineSampling.sampleSize k d scale R)+
    numericalCost d (min d k) (AffineFit.steps d R (AffineFit.tolerance scale))

theorem branchExec {d n k scale R} (xs : List Bool) (tape : Tape d n) (s : State)
    (L : Layout d (min d k) (AffineSampling.sampleSize k d scale R)) (xd : IdealPlane.Input k d scale R)
    (hk : 0<k) (hd : 0<d) (pos : 0<AffineSampling.sampleSize k d scale R)
    (P : Ports L s (AffineFit.steps d R (AffineFit.tolerance scale)))
    (dim : s.ints 0=d) (rank : s.ints 1=k)
    (raw : ∀ z : Fin (AffineSampling.sampleSize k d scale R),∀ j : Fin d,s.reals (L.raw+z.val*d+j)=xd.1 z j)
    (seed : ∀ i : Fin d,∀ j : Fin (min d k),s.reals (L.seed+i.val*min d k+j)=xd.2 i j) :
    ∃ t c, Executes xs tape branch s t c ∧ c≤branchCost d k scale R ∧
      inVec t L.origin (IdealPlane.plane k d scale R xd).1 ∧
      (∀ i : Fin (min d k),inVec t (L.basis+i.val*d) ((IdealPlane.plane k d scale R xd).2 i)) ∧
      (∀ j,10<j → j<L.heap → t.reals j=s.reals j) ∧ Streams s t := by
  let x : Fin 5→ℕ := fun i=>s.ints i
  obtain ⟨a,ha,fr⟩ := MachineAffineGramDispatch.prepareExec xs tape s x (fun _=>rfl)
  have cost : MachineAffineGramDispatch.prepareCost.eval x=32*(d+k)+112 := by
    change 32*(s.ints 0+s.ints 1)+112=_; rw [dim,rank]
  rw [cost] at ha
  have P' := P.transfer fun j hj=>MachineUpperFrame.keep ha (bound:=54) (by decide) (by omega)
  have dim' := (fr.ints 0 (by decide)).trans dim
  have orig := L.originEnd
  have cov := L.covEnd
  have src := L.srcEnd
  have temp := L.tempEnd
  have pow_ := L.poweredEnd
  have heap := L.heapEnd
  have tr := L.tranEnd
  by_cases h : d≤k
  · let u := assigned a fullPorts
    obtain ⟨t,ht,orig',basis,mem,st,bc,out⟩ := MachineAffineGramIdentity.fullReferenceExec xs tape u
      1 scale R hk hd h default L.origin L.basis dim' P'.width P'.origin P'.basis (Or.inl (by omega))
    have ef : Executes xs tape full a t (32+MachineAffineGramIdentity.referenceCost d (min d k)) :=
      (assignmentsExec xs tape fullPorts a).seq ht
    have run := MachineAffineGramDispatch.dispatchLow (high:=thin) ha fr (by rwa [dim,rank]) ef
    refine ⟨t,_,run,by unfold branchCost; omega,?_,?_,fun j jl jh=>(mem j (Or.inl (by omega))
      (Or.inl (by omega))).trans (fr.reals j (by omega) (by omega) (by omega)),
      ⟨st.trans fr.streams.samples,bc.trans fr.streams.coins,out.trans fr.streams.output,
        (MachineAffineFrame.inputPos ef (by decide)).trans fr.streams.inputPos⟩⟩
    · simpa only [IdealPlane.plane,AffineFit.reference,if_pos h] using orig'
    · simpa only [IdealPlane.plane,AffineFit.reference,if_pos h] using basis
  · have ra (z : Fin _) (j : Fin d) := (fr.reals (L.raw+z.val*d+j.val) (by have := L.rawLo; omega)
        (by have := L.rawLo; omega) (by have := L.rawLo; omega)).trans (raw z j)
    have se (i : Fin d) (j : Fin (min d k)) := (fr.reals (L.seed+i.val*min d k+j.val) (by have := L.seedLo; omega)
        (by have := L.seedLo; omega) (by have := L.seedLo; omega)).trans (seed i j)
    obtain ⟨t,c,ht,cap,orig',basis,mem,st⟩ := thinExec xs tape a L scale R hd (Nat.min_le_left _ _) pos xd.1 xd.2 P' dim' ra se
    have run := MachineAffineGramDispatch.dispatchHigh (low:=full) ha fr (by rw [dim,rank]; omega) ht
    refine ⟨t,_,run,by unfold branchCost; omega,?_,?_,fun j jl jh=>(mem j jl jh).trans
      (fr.reals j (by omega) (by omega) (by omega)),⟨st.samples.trans fr.streams.samples,
       st.coins.trans fr.streams.coins,st.output.trans fr.streams.output,st.inputPos.trans fr.streams.inputPos⟩⟩
    · simpa only [IdealPlane.plane,if_neg h] using orig'
    · simpa only [IdealPlane.plane,if_neg h] using basis

theorem branchInts {d n xs} {tape : Tape d n} {s t c} (h : Executes xs tape branch s t c) {j : ℕ}
    (hj : j<7 ∨ (185≤j ∧ j≤197) ∨ 1024≤j) : t.ints j=s.ints j :=
  MachineBasinRegisters.intsKeep h (keep:=fun z=>decide (z<7 ∨ (185≤z ∧ z≤197) ∨ 1024≤z))
    (by decide) (by simpa using hj)

end SeparatedGMM.MachineAffineGlobalFit
