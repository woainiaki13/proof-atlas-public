import SeparatedGMM.MachineHighLift
import SeparatedGMM.MachineGroupMerge
import SeparatedGMM.MachineBasinRegisters

/-! Relocate the merged projected centers and fitted plane to the actual
multi-row lift and return the materialized ambient pilot ABI. -/
noncomputable section
namespace SeparatedGMM.MachineHighLiftOut
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineBasin MachinePilotAssembly
open MachineGroupMerge

def init : List Assignment := [.copy 610 0,.copy 611 1024,.copy 612 1121,.copy 613 188,.copy 614 193,.copy 615 1127,
  .inc 615,.copy 665 1024,.copy 666 615,.copy 667 188,.copy 668 193,.copy 809 1]
def program := Stmt.seq (assignments init) (.seq MachineHighLift.loop (.prim (.icopy 669 615) rfl))
def cost (k p d : ℕ) := 8*init.length+((MachineHighLift.per p d*k+8)+8)

theorem execute {D n k d p} (xs : List Bool) (tape : Tape D n) (s : State) (U : AffineFit.Plane d p) (Y : Fin k → Point p)
    (hd : s.ints 0=d) (hk : s.ints 1=k) (hp : s.ints 1024=p)
    (olo : 128≤s.ints 188) (ulo : 128≤s.ints 193) (dst : 128≤s.ints 1121)
    (oe_ : s.ints 188+d≤s.ints 1121) (ue : s.ints 193+p*d≤s.ints 1121)
    (ysEnd : s.ints 1121+k*p≤s.ints 1127)
    (ys : MachineAffineBatch.rowMajor s (s.ints 1121) Y)
    (os : ∀ j : Fin d,s.reals (s.ints 188+j.val)=U.1 j)
    (us : ∀ i : Fin p,∀ j : Fin d,s.reals (s.ints 193+i.val*d+j.val)=U.2 i j) :
    ∃ t, Executes xs tape program s t (cost k p d) ∧ Materialized t U (fun i=>AffineFit.liftCenter U (Y i)) ∧
      (∀ i,i<5 ∨ i=1064 ∨ i=1065 → t.ints i=s.ints i) ∧ Stable s t := by
  let a := assigned s init
  have ea := assignmentsExec xs tape init s
  have a615 : a.ints 615=s.ints 1127+1 := rfl
  have a612 : a.ints 612=s.ints 1121 := rfl
  have a613 : a.ints 613=s.ints 188 := rfl
  have a614 : a.ints 614=s.ints 193 := rfl
  obtain ⟨v,ev,vals,mem,ptr,stable⟩ := MachineHighLift.run xs tape k a U Y hd hp hk
    (by rw [a612];omega) (by rw [a613];omega) (by rw [a614];omega) (by rw [a615];omega)
    (by rw [a612,a615];omega) (by rw [a613,a615];omega) (by rw [a614,a615];omega) ys os us
  let t := setI v 669 (v.ints 615)
  have et : Executes xs tape (.prim (.icopy 669 615) rfl) v t 8 := .prim rfl
  have fp (i : ℕ) (h : i<5 ∨ (665 ≤ i ∧ i≤668) ∨ i=1064 ∨ i=1065) : t.ints i=a.ints i := by
    have safe : MachineBasinRegisters.safe (fun j=>decide (j<5 ∨ (665 ≤ j ∧ j≤668) ∨ j=1064 ∨ j=1065)) MachineHighLift.loop := by decide
    exact (show t.ints i=v.ints i by simp [t,setI,write,show i≠669 by omega]).trans
      (MachineBasinRegisters.intsKeep ev safe (by simpa using h))
  have t665 : t.ints 665=p := (fp _ (by decide)).trans hp
  have t666 : t.ints 666=a.ints 615 := fp _ (by decide)
  have t667 : t.ints 667=s.ints 188 := fp _ (by decide)
  have t668 : t.ints 668=s.ints 193 := fp _ (by decide)
  have t669 : t.ints 669=a.ints 615+k*d := by simpa [t,setI,write] using ptr
  have keep (i : ℕ) (h : i<5 ∨ i=1064 ∨ i=1065) : t.ints i=s.ints i := by
    rw [fp i (by omega)]
    have range (j : ℕ) (l : 610 ≤ j) (r : j≤809) : i≠j := by omega
    simp (disch := decide) [a,init,assigned,Assignment.act,setI,write,range]
  refine ⟨t,ea.seq (ev.seq et),⟨(keep _ (by decide)).trans hd,(keep _ (by decide)).trans hk,t665,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    keep,stable.samples,stable.coins,stable.output,stable.input⟩
  · rw [t666,a615];omega
  · rwa [t667]
  · rwa [t668]
  · rw [t669,a615];omega
  · rw [t666,t669]
  · rw [t667,t669,a615];omega
  · rw [t668,t669,a615];omega
  · rw [t666];exact vals
  · intro j;rw [t667]; change v.reals _=_
    rw [mem _ (by omega) (Or.inl (by rw [a615];omega))];exact os j
  · intro i j;rw [t668];change v.reals _=_
    rw [mem _ (by omega) (Or.inl (by rw [a615];have := MachineTapeLayout.indexBound i j;omega))];exact us i j

theorem countAfter (m p k heap : ℕ) : heap+k*p≤countBase m p k heap := by
  unfold countBase destBase oldBase radBase auxBase adjBase flagBase;omega

end SeparatedGMM.MachineHighLiftOut
