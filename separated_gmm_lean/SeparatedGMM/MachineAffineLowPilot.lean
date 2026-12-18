import SeparatedGMM.MachineAffineLow
import SeparatedGMM.MachinePilotAssembly

/-! Handoff of completed low-dimensional rough centers and the fitted plane to the
common original-space pilot on the physical machine. -/
namespace SeparatedGMM.MachineAffineLowPilot
open Machine MachineCompiler MachineInput MachineSchedule MachineGaussianBatch MachineNatural
open MachineAffineLowLayout MachineAffineFresh MachineAffineThin MachineAffineTranspose MachineAffineSchedule MachineAffineSpatial
open MachineAffinePower (inVec)

def handoffPorts : List Assignment := [.copy 665 206,.copy 666 219,.copy 667 200,.copy 668 201,.copy 669 219]
def handoff := Stmt.seq (assignments handoffPorts) (.seq (mul 670 1 0 671 672) (add 669 670 673))
def handoffCost (d k : ℕ) := 40+((40+32*d)*k+24+(32*(k*d)+16))

theorem originLo {d k sc R} (hd : 0<d) (hs : 0<sc) (hr : 0<R) :
    128≤MachineAffineSchedule.means d k (AffineSampling.sampleSize k d sc R) := by
  have den : 0<AffineSampling.toleranceDen sc R := by unfold AffineSampling.toleranceDen; positivity
  have gr : 1000≤AffineSampling.groupSize k d sc R := calc
    _ ≤ 1000*(1+k+k*d*(d+3)) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos den 2)
  have n : 1000≤AffineSampling.sampleSize k d sc R := gr.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<2*sc))
  have span := n.trans (Nat.le_mul_of_pos_left _ hd)
  dsimp [MachineAffineSchedule.means,transposed,base]; omega

theorem handoffExec {d n k N m p} (xs : List Bool) (tape : Tape d n) (s : State)
    (pk : p≤k) (dim : s.ints 0=d) (comps : s.ints 1=k) (lo : 128≤MachineAffineSchedule.means d k N)
    (P : AffineFit.Plane d p) (centers : Fin k → Point d)
    (vals : ∀ i : Fin k,inVec s ((numbers d k N m p).result+i.val*d) (centers i))
    (ref : ReferenceOut (k:=k) s N P) (book : Book s (numbers d k N m p)) (f : Stored s d k N m p) :
    ∃ t, Executes xs tape handoff s t (handoffCost d k) ∧ MachinePilotAssembly.Materialized t P centers ∧
      (∀ j, j<665 ∨ 673<j → t.ints j=s.ints j) ∧ Streams s t := by
  let a := assigned s handoffPorts
  have x : a.ints 0=d := dim
  have y : a.ints 1=k := comps
  obtain ⟨b,hb,v,bi,bs⟩ := mulExec xs tape 670 1 0 671 672 a (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [x,y] at hb v
  obtain ⟨t,ht,u,ti,ts⟩ := addExec xs tape 669 670 673 b (by decide)
  rw [v] at ht u
  have ex := (assignmentsExec xs tape handoffPorts s).seq (hb.seq ht)
  have heap : t.ints 669=(numbers d k N m p).result+k*d := by
    rw [u,bi _ (by decide) (by decide) (by decide)]; exact congrArg (·+k*d) book.result
  have port (j : ℕ) (l : j<669) : t.ints j=a.ints j :=
    (ti j (by omega) (by omega)).trans (bi j (by omega) (by omega) (by omega))
  have rank : t.ints 665=p := (port 665 (by decide)).trans f.rank
  have co : t.ints 666=(numbers d k N m p).result := (port 666 (by decide)).trans book.result
  have o : t.ints 667=MachineAffineSchedule.means d k N := (port 667 (by decide)).trans f.origin
  have bptr : t.ints 668=basis d k N := (port 668 (by decide)).trans f.basis_
  have ob : MachineAffineSchedule.means d k N+d≤basis d k N := by dsimp [basis,powered,work,source,cov]; omega
  have br : basis d k N+p*d≤(numbers d k N m p).result := by
    have mult := Nat.mul_le_mul_right d pk
    dsimp [numbers,buffers,metric,distanceBase,projectedBase,rawBase]; omega
  have mem : t.reals=s.reals := ts.1.trans bs.1
  refine ⟨t,ex,⟨(port 0 (by decide)).trans x,(port 1 (by decide)).trans y,rank,by rw [co]; omega,
    by rw [o]; omega,by rw [bptr]; omega,by rw [heap]; omega,by rw [co,heap],by rw [o,heap]; omega,
    by rw [bptr,heap]; omega,?_,?_,?_⟩,?_,⟨ts.2.2.1.trans bs.2.2.1,ts.2.2.2.1.trans bs.2.2.2.1,
      ts.2.2.2.2.trans bs.2.2.2.2,ts.2.1.trans bs.2.1⟩⟩
  · intro i j; rw [mem,co]; exact vals i j
  · intro j; rw [mem,o]; exact ref.origin j
  · intro i j; rw [mem,bptr]; exact ref.basis_ i j
  · intro j hj
    have neq (z : ℕ) (h₁ : 665≤z) (h₂ : z≤673) : j≠z := by omega
    simp [ti _ (neq _ (by decide) (by decide)) (neq _ (by decide) (by decide)),bi _ (neq _ (by decide) (by decide))
      (neq _ (by decide) (by decide)) (neq _ (by decide) (by decide)),a,handoffPorts,assigned,Assignment.act,setI,write,neq]
end SeparatedGMM.MachineAffineLowPilot
