import SeparatedGMM.MachineTrainingProducts

/-! Evaluate all previously trained padded layers, then tensor the observed
complex view with exactly the active prefix of its compact feature vector. -/
noncomputable section
namespace SeparatedGMM.MachineLiftFeature
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineTensorNetwork MachineTensorRow MachineTensorScore
  MachineBilinearCell MachineBilinearPlane MachineTrainingProducts TensorProgram TensorPacked TrainingArray

def setup : List Assignment := [.copy 70 42,.copy 71 42,.copy 72 81,.copy 73 81,.copy 74 9,.copy 75 8,.copy 76 41,.copy 77 49]
def code := Stmt.seq MachineFeatureEval.code (.seq (assignments setup) (MachineBilinearPlane.code tensor))
def cost (K r j h : ℕ) := MachineFeatureEval.cost K r j+64+((per tensor h+24)*r+8)

theorem endBounds (P O K j : ℕ) (sep : P+2*K≤O) :
    P≤endPrevious P O K j ∧ endPrevious P O K j+2*K≤max O (O+2*(j*K)) := by
  cases j with
  | zero => simp [endPrevious,sep]
  | succ j => simp [endPrevious,Nat.succ_mul]; omega

theorem execute {d n r K h} (xs : List Bool) (tape : Tape d n) (s : State) (D : List (Coeff r K K))
    (W C P O Z G : ℕ) (w : Fin r → ℂ) (pub : Inputs s K r D.length W C P O)
    (cnt : s.ints 49=h) (dest : s.ints 9=Z) (dummy : s.ints 8=G) (hk : 0<K) (hh : h≤K)
    (loC : 30≤C) (loW : 30≤W) (loG : 30≤G) (safeC : C+2*((D.length*K)*r*K)≤P) (safeW : W+2*r≤P)
    (safeP : P+2*K≤O) (safeZ : O+2*(D.length*K)+2≤Z) (safeG : G<Z)
    (mat : Matrices s C D) (vec : Vector s W w) :
    ∃ t, Executes xs tape code s t (cost K r D.length h) ∧
      Vector t Z (flattenFeature w (fun i : Fin h=>evaluate D w (i.castLE hh))) ∧
      (∀ i,i<50 → t.ints i=s.ints i) ∧
      (∀ i,30 ≤ i → (i < P ∨ O+2*(D.length*K) ≤ i) → (i < Z ∨ Z+2*(r*h) ≤ i) → t.reals i=s.reals i) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let F := endPrevious P O K D.length
  obtain ⟨a,run,v,p81,ai,ar,as_,ac,ao⟩ := MachineFeatureEval.evaluateExec xs tape D W C P O s w pub hk loC loW safeC safeW safeP mat vec
  change a.ints 81=F at p81
  let b := assigned a setup
  have bi (j : ℕ) (hj : j<50) : b.ints j=s.ints j := by
    have less (k : ℕ) (hk : 70≤k) : j≠k := by omega
    simp [b,setup,assigned,Assignment.act,setI,write,less 70 (by decide),less 71 (by decide),less 72 (by decide),less 73 (by decide),
      less 74 (by decide),less 75 (by decide),less 76 (by decide),less 77 (by decide),ai j hj]
  have bank : Bank b W W F F Z G h := by
    constructor <;> simp [b,setup,assigned,Assignment.act,setI,write,p81,ai 42 (by decide),ai 9 (by decide),
      ai 8 (by decide),ai 49 (by decide),pub.signal,dest,dummy,cnt]
  have bc : b.ints 76=r := by simp [b,setup,assigned,Assignment.act,setI,write,ai 41 (by decide),pub.dim]
  have bounds := endBounds P O K D.length safeP
  change P≤F ∧ F+2*K≤_ at bounds
  have upper : F+2*K≤O+2*(D.length*K) := by omega
  have bw : Vector b W w := MachineScoreGrid.vecTransport (P:=P) (fun i lo hi=>ar i lo (Or.inl hi)) loW safeW vec
  have bf : Vector b F (fun i : Fin h=>evaluate D w (i.castLE hh)) := fun i=>v (i.castLE hh)
  obtain ⟨t,tail,out,f⟩ := productExec xs tape b W F Z G w _ bank
    ⟨loW,loW,by omega,by omega,loG,by omega,by omega,by omega,by omega,safeG⟩ bc bw bf
  refine ⟨t,?_,out,fun i hi=>(f.regs i hi).trans (bi i hi),fun i lo e1 e2=>(f.reals i lo e2).trans (ar i lo e1),
    f.samples.trans as_,f.coins.trans ac,f.output.trans ao⟩
  convert run.seq ((assignmentsExec xs tape setup a).seq tail) using 1
  unfold cost; change _=_+(8*8+_); omega

end SeparatedGMM.MachineLiftFeature
