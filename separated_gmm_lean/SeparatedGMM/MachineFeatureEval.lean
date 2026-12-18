import SeparatedGMM.MachineTensorScore
import SeparatedGMM.MachineScoreGrid

/-! Expose the compact feature vector itself for use by the training
covariance pass. Every Jacobi level runs in the same physical network as the
fresh-pair scalar score. -/
noncomputable section
namespace SeparatedGMM.MachineFeatureEval
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineTensorRow MachineTensorNetwork MachineTensorScore
  TensorProgram TensorPacked RecursiveTraining Training Capture

def code := Stmt.seq (assignments addresses) (.seq MachineTensorSeed.code network)
def cost (K r j : ℕ) := 104+(112*K+56)+((levelCost K r+24)*j+8)

theorem evaluateExec {d n r K} (xs : List Bool) (tape : Tape d n) (D : List (Coeff r K K)) (W C P O : ℕ)
    (s : Machine.State) (w : Fin r → ℂ) (pub : Inputs s K r D.length W C P O) (hk : 0<K)
    (cLo : 30≤C) (wLo : 30≤W) (safeC : C+2*((D.length*K)*r*K)≤P) (safeW : W+2*r≤P)
    (safeP : P+2*K≤O) (mat : Matrices s C D) (vec : Vector s W w) :
    ∃ t, Executes xs tape code s t (cost K r D.length) ∧ Vector t (endPrevious P O K D.length) (evaluate D w) ∧
      t.ints 81=endPrevious P O K D.length ∧
      (∀ j,j<50 → t.ints j=s.ints j) ∧ (∀ j,30≤j → j<P ∨ O+2*(D.length*K)≤j → t.reals j=s.reals j) ∧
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
  have ex := (assignmentsExec xs tape addresses s).seq (seed.seq run)
  have charging : 8*addresses.length+(112*K+56+((levelCost K r+24)*D.length+8))=cost K r D.length := by
    unfold cost; change 8*13+_=_; omega
  rw [charging] at ex
  refine ⟨u,ex,v,ul.prev,fun j hj=>MachineFrame.intsKeep ex (lo:=50) (by decide) hj,?_,us.trans bs,uc.trans bc,uo.trans bo⟩
  intro j low outside
  exact (ur j low (by omega)).trans (br j (by omega))

theorem trainedCoordinates {r j N} (c : Schedule) (t : Fin j → Batch r N) (w : V (Fin r)) :
    evaluate (trained c t) w=pad (c.width+1) ((run c j t).2.eval w) := by
  rw [trained,evaluateEq (stored c j t).width]
  exact congrArg (pad (c.width+1)) (funext (fun i=>(stored c j t).equals w i))

end SeparatedGMM.MachineFeatureEval
