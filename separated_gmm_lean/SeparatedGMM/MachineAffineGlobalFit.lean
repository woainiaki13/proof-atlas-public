import SeparatedGMM.MachineAffineGlobalFitCost
import SeparatedGMM.MachinePhysicalOffsets

/-! A single no-read register program fits the affine reference plane from
the two shared physical input arrays and returns the pointers to its origin,
basis and first free cell. -/
namespace SeparatedGMM.MachineAffineGlobalFit
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineAffinePower MachinePublicTape
open MachineAffineTranspose (Streams)

def code := Stmt.seq prepare branch
def args (d k scale R aux raw normals : ℕ) : Fin 7→ℕ := ![d,k,scale,R,aux,raw,normals]

def cached (k d scale R normals : ℕ) (s : State) : IdealPlane.Input k d scale R :=
  (fun i j=>s.reals (rawBase normals+i.val*d+j.val),fun i j=>s.reals (30+i.val*min d k+j.val))

structure Result {d p N steps} (L : Layout d p N) (s t : State) (plane : AffineFit.Plane d p) : Prop where
  ports : Ports L t steps
  origin : inVec t L.origin plane.1
  basis : ∀ i : Fin p,inVec t (L.basis+i.val*d) (plane.2 i)
  cache : ∀ j,10<j → j<L.heap → t.reals j=s.reals j
  public_ : ∀ j : Fin 7,t.ints j=s.ints j
  metadata : ∀ j,1024≤j → t.ints j=s.ints j
  streams : Streams s t

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k scale R aux raw normals : ℕ)
    (hk : 0<k) (hd : 0<d) (sc : 0<scale) (pos : 0<AffineSampling.sampleSize k d scale R)
    (rc : AffineSampling.sampleSize k d scale R≤raw) (gc : d*min d k≤normals)
    (regs : ∀ j : Fin 7,s.ints j=args d k scale R aux raw normals j) (width : s.ints 1024=min d k) :
    let N := AffineSampling.sampleSize k d scale R
    let L := allocate d k raw normals N rc gc
    let P := IdealPlane.plane k d scale R (cached k d scale R normals s)
    ∃ t c, Executes xs tape code s t c ∧ c≤publicCost.eval (args d k scale R aux raw normals) ∧
      Result (steps:=AffineFit.steps d R (AffineFit.tolerance scale)) L s t P := by
  intro N L P
  let x := args d k scale R aux raw normals
  have en : countExpr.eval x=N := countEval x
  have rc' : countExpr.eval x≤x 5 := en ▸ rc
  obtain ⟨a,ha,ports,pub,md,sd⟩ := prepareExec xs tape s x regs rfl sc width rc' gc
  have pa : Ports L a (AffineFit.steps d R (AffineFit.tolerance scale)) := by
    simpa only [L,en] using ports
  let xd := cached k d scale R normals s
  have row (z : Fin N) (j : Fin d) : a.reals (L.raw+z.val*d+j)=xd.1 z j := congrFun sd.1 _
  have gauss (i : Fin d) (j : Fin (min d k)) : a.reals (L.seed+i.val*min d k+j)=xd.2 i j := congrFun sd.1 _
  obtain ⟨t,c,ht,cap,o,u,m,io⟩ := branchExec xs tape a L xd hk hd pos pa (pub 0) (pub 1) row gauss
  refine ⟨t,_,ha.seq ht,(Nat.add_le_add_left cap _).trans (publicCostBound x sc),?_⟩
  exact ⟨pa.transfer (fun j hj=>branchInts ht (by omega)),o,u,fun j jl jh=>(m j jl jh).trans (congrFun sd.1 j),
    fun j=>(branchInts ht (Or.inl j.isLt)).trans ((pub j).trans (regs j).symm),
    fun j hj=>(branchInts ht (Or.inr (Or.inr hj))).trans (md j hj),
    ⟨io.samples.trans sd.2.2.1,io.coins.trans sd.2.2.2.1,io.output.trans sd.2.2.2.2,io.inputPos.trans sd.2.1⟩⟩

theorem cachedPrefix (k d scale R : ℕ) (A : ProjectedCoarse.Stage k (min d k)) (s : State) :
    (MachinePhysicalInput.readBank (FullInitialization.prefixLayout k d scale R A) s).1 =
      cached k d scale R (FullInitialization.prefixLayout k d scale R A).scalars s := by
  rw [MachinePhysicalOffsets.bankAt]
  unfold FullInitialization.prefixLayout IdealPlane.layout
  simp only [MachinePhysicalOffsets.pairAt]
  apply Prod.ext
  · funext i j; simp [MachinePhysicalOffsets.atOffset,PhysicalLayout.draws,cached,rawBase]
  · funext i j; dsimp only; rw [MachinePhysicalOffsets.arrayAt]
    simp [MachinePhysicalOffsets.atOffset,PhysicalLayout.normals,PhysicalLayout.draws,cached,Nat.add_assoc]

theorem cachedFull (k d scale R : ℕ) (A : ProjectedCoarse.Stage k (min d k)) (s : State) :
    (MachinePhysicalInput.readBank (FullInitialization.layout k d scale R A) s).1.1 =
      cached k d scale R (FullInitialization.layout k d scale R A).scalars s := by
  rw [MachinePhysicalOffsets.bankAt,MachinePhysicalOffsets.fullBlock]
  apply Prod.ext
  · rfl
  · funext i j; simp [cached,Nat.add_assoc]

theorem prefixRoom (k d scale R : ℕ) (A : ProjectedCoarse.Stage k (min d k)) :
    let B := FullInitialization.prefixLayout k d scale R A
    AffineSampling.sampleSize k d scale R≤B.raw ∧ d*min d k≤B.scalars := by
  change _≤_+d*0+(_+0) ∧ _≤(0+d*(min d k))+(0+_)
  simp [PhysicalLayout.draws,PhysicalLayout.normals]

/-- Every cached coordinate survives, including all points and Gaussian scalars
that the subsequent initializer still needs. -/
theorem bankPreserved {d p N steps} {Y : Type*} [MeasurableSpace Y] (B : PhysicalLayout.Layout d Y)
    {L : Layout d p N} {s t : State} {plane} (h : Result (steps:=steps) L s t plane)
    (fits : 30+B.scalars+B.raw*d≤L.heap) :
    MachinePhysicalInput.readBank B t=MachinePhysicalInput.readBank B s := by
  apply congrArg B.decode
  apply Prod.ext
  · funext i j
    have ij := MachineTapeLayout.indexBound i j
    exact h.cache _ (by omega) (by omega)
  · funext i
    have := i.isLt
    exact h.cache _ (by omega) (by omega)

theorem prefixExecute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k scale R aux : ℕ)
    (A : ProjectedCoarse.Stage k (min d k)) (hk : 0<k) (hd : 0<d) (sc : 0<scale) (hr : 0<R)
    (regs : let B := FullInitialization.prefixLayout k d scale R A
            ∀ j : Fin 7,s.ints j=args d k scale R aux B.raw B.scalars j) (width : s.ints 1024=min d k) :
    let B := FullInitialization.prefixLayout k d scale R A
    let N := AffineSampling.sampleSize k d scale R
    let L := allocate d k B.raw B.scalars N (prefixRoom k d scale R A).1 (prefixRoom k d scale R A).2
    let P := FullInitialization.fitted k d scale R A (MachinePhysicalInput.readBank B s)
    ∃ t c, Executes xs tape code s t c ∧ c≤publicCost.eval (args d k scale R aux B.raw B.scalars) ∧
      Result (steps:=AffineFit.steps d R (AffineFit.tolerance scale)) L s t P ∧
      MachinePhysicalInput.readBank B t=MachinePhysicalInput.readBank B s := by
  intro B N L P
  have pos : 0<N := by dsimp [N,AffineSampling.sampleSize,AffineSampling.groupSize,AffineSampling.toleranceDen]; positivity
  obtain ⟨t,c,ht,cap,h⟩ := execute xs tape s k scale R aux B.raw B.scalars hk hd sc pos
    (prefixRoom k d scale R A).1 (prefixRoom k d scale R A).2 regs width
  have hp : P=IdealPlane.plane k d scale R (cached k d scale R B.scalars s) :=
    congrArg (IdealPlane.plane k d scale R) (cachedPrefix k d scale R A s)
  exact ⟨t,c,ht,cap,hp.symm ▸ h,bankPreserved B h (le_refl _)⟩

end SeparatedGMM.MachineAffineGlobalFit
