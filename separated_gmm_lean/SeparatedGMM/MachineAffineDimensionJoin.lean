import SeparatedGMM.MachineAffineLowCoarse
import SeparatedGMM.MachineEMOuter

/-! The actual public dimension flag connects the low continuation to the
high program, using one instruction sequence for all dimensions. -/
noncomputable section
namespace SeparatedGMM.MachineAffineDimensionJoin
open Machine MachineCompiler MachineOuterResources MachineJointResources MachineOuterInitializer

def code (highCode : Stmt) := MachineDimensionDispatch.dispatch MachineAffineLowCached.code highCode

theorem select {k d sc R n} (xs : List Bool) (tape : Tape d n) (hk : 3≤k) (hd : 0<d) (ks : k≤sc) (hr : 1≤R)
    (highCode : Stmt) (H : ℕ) (trained : ProjectedCoarse.high (min d k) sc R → Coarse hk ks hr xs tape highCode H) :
    Coarse hk ks hr xs tape (code highCode) (MachineAffineLowCoarse.cap k d sc R hk ks hr+H+16) := by
  intro s ready
  by_cases high : ProjectedCoarse.high (min d k) sc R
  · obtain ⟨t,c,ex,cap,buf,reg,bit,obs,stable⟩ := trained high s ready
    have go : ¬(Guard.zero 1028).holds s := by
      change s.ints 1028≠0; rw [ready.public_.flag,if_pos high]; decide
    exact ⟨t,_,Executes.no go ex,by omega,buf,reg,bit,obs,stable⟩
  · obtain ⟨t,c,ex,cap,buf,reg,bit,obs,stable⟩ := MachineAffineLowCoarse.coarseLow xs tape hk hd ks hr high s ready
    have go : (Guard.zero 1028).holds s := by
      change s.ints 1028=0; rw [ready.public_.flag,if_neg high]
    exact ⟨t,_,Executes.yes go ex,by omega,buf,reg,bit,obs,stable⟩

/-- Required contract only for input sizes where the public flag requests the
high branch. Its operation exponent is uniform over the contents of memory. -/
def High (A : ℕ) (cmd : Stmt) (K e : ℕ) : Prop :=
  ∀ {k d sc R t : ℕ} (hk : 3≤k) (_hd : 1≤d) (ks : k≤sc) (hr : 1≤R) (_ht : 3≤t)
    (_high : ProjectedCoarse.high (min d k) sc R) (tape : Tape d (FullInitialization.budget A k d sc R hk ks hr)),
    Coarse hk ks hr (unaryInput k d sc R t) tape cmd (K*(d+k+sc+R+t)^e)

private theorem weaken {d n k sc R} {hk : 3≤k} {ks : k≤sc} {hr : 1≤R} {xs : List Bool} {tape : Tape d n}
    {cmd : Stmt} {a b : ℕ} (run : Coarse hk ks hr xs tape cmd a) (le : a≤b) : Coarse hk ks hr xs tape cmd b := by
  intro s ready
  obtain ⟨t,c,ex,cap,post⟩ := run s ready
  exact ⟨t,c,ex,cap.trans le,post⟩

theorem coarse_of_high (A : ℕ) (cmd : Stmt) (K e : ℕ) (trained : High A cmd K e) :
    ∃ B a : ℕ, MachineEMOuter.Coarse A (code cmd) B a := by
  have highPoly : Poly (fun x=>K*(size x)^e) := (Bounded.base gauge).scaledPower K e
  obtain ⟨B,a,h⟩ := (MachineAffineLowCoarse.bound.addition highPoly).addition (Bounded.numeral 16)
  refine ⟨B,a,?_⟩
  intro k d sc R t hk hd ks hr ht tape
  let x : Input := ⟨d,k,sc,R,t,hk,ks,hr,ht⟩
  exact weaken (select _ tape hk hd ks hr cmd (K*(d+k+sc+R+t)^e) (fun high=>trained hk hd ks hr ht high tape)) (h x)

theorem uniform_of_high (trained : ∀ A : ℕ,1≤A → ∃ cmd K e,High A cmd K e) : UniformRecovery := by
  apply MachineEMOuter.uniform_of_coarse
  intro A ha
  obtain ⟨cmd,K,e,high⟩ := trained A ha
  obtain ⟨B,a,both⟩ := coarse_of_high A cmd K e high
  exact ⟨code cmd,B,a,both⟩
end SeparatedGMM.MachineAffineDimensionJoin
