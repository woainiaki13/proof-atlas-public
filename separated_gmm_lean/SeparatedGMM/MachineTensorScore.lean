import SeparatedGMM.MachineTensorSeed
import SeparatedGMM.MachineFrame

/-! A uniform register program for the score entering the actual fresh-pair
test. Its inputs are the selected Jacobi coefficients and the physical signal.
It initializes all workspace and executes every tensor level and final norm. -/
noncomputable section
namespace SeparatedGMM.MachineTensorScore
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorRow MachineTensorNetwork
  TensorProgram TensorPacked RecursiveTraining Training Capture

def addresses : List Assignment := [
  .copy 80 40,.copy 82 41,.copy 83 42,.copy 50 43,.copy 51 43,.inc 51,.copy 81 44,
  .copy 62 45,.copy 63 45,.inc 63,.copy 59 46,.const 60 0,.const 61 1]

def code := Stmt.seq (assignments addresses) (.seq MachineTensorSeed.code (.seq network MachineTensorNorm.code))
def work (K r j : ℕ) := 104+(112*K+56)+((levelCost K r+24)*j+8)+((MachineTensorNorm.stepCost+24)*K+56)

structure Inputs (s : Machine.State) (K r j W C P O : ℕ) : Prop where
  width : s.ints 40=K
  dim : s.ints 41=r
  signal : s.ints 42=W
  coeff : s.ints 43=C
  seed : s.ints 44=P
  next : s.ints 45=O
  depth : s.ints 46=j

theorem packedExec {d n r K} (xs : List Bool) (tape : Tape d n) (D : List (Coeff r K K)) (W C P O : ℕ)
    (s : Machine.State) (w : Fin r → ℂ) (pub : Inputs s K r D.length W C P O) (hk : 0<K)
    (cLo : 30≤C) (wLo : 30≤W) (safeC : C+2*((D.length*K)*r*K)≤P) (safeW : W+2*r≤P)
    (safeP : P+2*K≤O) (mat : Matrices s C D) (vec : Vector s W w) :
    ∃ t, Executes xs tape code s t (work K r D.length) ∧ t.reals 0=∑ b, ‖evaluate D w b‖^2 ∧
      (∀ j, j<50 → t.ints j=s.ints j) ∧ (∀ j, 30≤j → j<P → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s addresses
  have ap : MachineTensorLayer.Layout a K r W P C O := by
    constructor <;> simp [a,assigned,addresses,Assignment.act,setI,write,pub.width,pub.dim,pub.signal,pub.coeff,pub.seed,pub.next]
  have an : a.ints 59=D.length := pub.depth
  obtain ⟨b,seed,seeded,br,bi,bs,bc,bo⟩ := MachineTensorSeed.seedExec xs tape K P a ap.Kreg ap.prev hk
  have bp : MachineTensorLayer.Layout b K r W P C O := by
    cases ap; constructor <;> rw [bi _ (by decide) (by decide) (by decide)] <;> assumption
  have before (j : ℕ) (h : j<P) : b.reals j=s.reals j := br j (Or.inl h)
  have readBack (j : ℕ) (h : j+1<P) : atCell b j=atCell s j := by simp [atCell,before j (by omega),before (j+1) h]
  have mat' : Matrices b C D := by
    intro u b i j
    let bb : Fin (D.length*K) := ⟨(u:ℕ)*K+b,MachineTapeLayout.indexBound u b⟩
    let ii : Fin (D.length*K*r) := ⟨(bb:ℕ)*r+i,MachineTapeLayout.indexBound bb i⟩
    have lim := MachineTapeLayout.indexBound ii j
    change coeffOffset K r u b i j < D.length*K*r*K at lim
    rw [cell,readBack _ (by omega)]
    exact mat u b i j
  have vec' : Vector b W w := by intro i; rw [cell,readBack _ (by omega)]; exact vec i
  obtain ⟨u,run,ul,ur,us,uc,uo,v⟩ := runNetwork xs tape D W w wLo P C O b (TensorPacked.seed K) bp
    ((bi 59 (by decide) (by decide) (by decide)).trans an) (by omega) cLo (by omega) (by omega) safeP
    (by omega) mat' vec' seeded
  have endLo : 30≤endPrevious P O K D.length := by cases D <;> simp [endPrevious] <;> omega
  obtain ⟨t,norm,value,tr,ts,tc,to_⟩ := MachineTensorNorm.scoreExec xs tape u _ ul.prev ul.Kreg endLo
  have ex := (assignmentsExec xs tape addresses s).seq (seed.seq (run.seq norm))
  have charging : 8*addresses.length+(112*K+56+((levelCost K r+24)*D.length+8+((MachineTensorNorm.stepCost+24)*K+56)))=work K r D.length := by
    unfold work; change 8*13+_=_; omega
  rw [charging] at ex
  refine ⟨t,ex,?_,fun j hj=>MachineFrame.intsKeep ex (lo:=50) (by decide) hj,?_,
    ts.trans (us.trans bs),tc.trans (uc.trans bc),to_.trans (uo.trans bo)⟩
  · rw [value]
    exact Finset.sum_congr rfl (fun i _=>congrArg (fun z : ℂ=>‖z‖^2) (v i))
  · intro j jlo low
    exact (tr j jlo).trans ((ur j jlo (Or.inl (by omega))).trans (before j low))

/-- The concrete score equals the score used by GridTraining.test for the
actual observed batches, including every width-cap and null-frame branch. -/
theorem trainedExec {d n r j N} (xs : List Bool) (tape : Tape d n) (c : Schedule) (z : Fin j → Batch r N)
    (w : V (Fin r)) (W C P O : ℕ) (s : Machine.State) (pub : Inputs s (c.width+1) r j W C P O)
    (cLo : 30≤C) (wLo : 30≤W) (safeC : C+2*((j*(c.width+1))*r*(c.width+1))≤P)
    (safeW : W+2*r≤P) (safeP : P+2*(c.width+1)≤O)
    (mat : Matrices s C (trained c z)) (vec : Vector s W w) :
    ∃ t, Executes xs tape code s t (work (c.width+1) r j) ∧ t.reals 0=RecursiveTraining.score (run c j z) w ∧
      (∀ i, i<50 → t.ints i=s.ints i) ∧ (∀ i, 30 ≤ i → i<P → t.reals i=s.reals i) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  have len : (trained c z).length=j := lengthData .. 
  obtain ⟨t,run',val,ti,tr,ts,tc,to_⟩ := packedExec xs tape (trained c z) W C P O s w (by simpa [len] using pub)
    (by omega) cLo wLo (by simpa [len] using safeC) safeW safeP mat vec
  rw [len] at run'
  exact ⟨t,run',val.trans (scoreEq c z w).symm,ti,tr,ts,tc,to_⟩

end SeparatedGMM.MachineTensorScore
