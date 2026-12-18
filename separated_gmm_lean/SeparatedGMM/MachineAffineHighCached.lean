import SeparatedGMM.MachineAffineHighProject
import SeparatedGMM.MachineAffineHighRotation

/-! The common fitted reference, full rectangular projection, and one shared
Haar rotation, together with the preserved source tape and the first free cell. -/
namespace SeparatedGMM.MachineAffineHighCached
open Machine MachineCompiler MachineAffineGlobalFit MachineAffineTranspose
open MachineAffinePower (inVec)
open MachinePhysicalInput ProjectedCoarse MachineHaarLayout

def code := Stmt.seq MachineAffineGlobalFit.code (.seq MachineAffineHighProject.code MachineAffineHighRotation.code)
def charge (k d sc R aux raw normals M : ℕ) :=
  let p := min d k
  publicCost.eval (args d k sc R aux raw normals)+
    (MachineAffineHighProject.cost d p (AffineSampling.sampleSize k d sc R) M+MachineAffineHighRotation.cost p M)

def seedArray {k d sc R} {A : Stage k (min d k)} (w : FullInitialization.Prefix k d sc R A)
    (room : min d k*min d k≤A.scalars) (i : Fin (min d k*min d k)) := w.2.2 (i.castLE room)

structure Result {k d sc R} (A : Stage k (min d k)) (w : FullInitialization.Prefix k d sc R A)
    (room : min d k*min d k≤A.scalars) (raw origin basis : ℕ) (s : State) : Prop where
  projected : MachineAffineHighProject.Result A w raw origin basis s
  qrPort : s.ints 1242=base raw A.raw (min d k)
  zeroPort : s.ints 1243=zeroBase raw A.raw (min d k)
  rotatedPort : s.ints 1246=out raw A.raw (min d k)
  rotation : ∀ i : Fin (min d k),inVec s (base raw A.raw (min d k)+i.val*min d k) (HaarGS.fromTape (min d k) (seedArray w room) i)
  zero : inVec s (zeroBase raw A.raw (min d k)) (0 : Point (min d k))
  rotated : ∀ i : Fin A.raw,inVec s (out raw A.raw (min d k)+i.val*min d k)
    (TensorPhysicalArray.rotated (HaarGS.fromTape (min d k) (seedArray w room))
      ((FullInitialization.projectBatch (FullInitialization.fitted k d sc R A w) A w.2).1 i))

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k sc R aux : ℕ)
    (A : Stage k (min d k)) (w : FullInitialization.Prefix k d sc R A)
    (hk : 0<k) (hd : 0<d) (hs : 0<sc) (hr : 0<R)
    (room : min d k*min d k≤A.scalars)
    (regs : let B := FullInitialization.prefixLayout k d sc R A
            ∀ j : Fin 7,s.ints j=args d k sc R aux B.raw B.scalars j)
    (width : s.ints 1024=min d k) (bank : readBank (FullInitialization.prefixLayout k d sc R A) s=w) :
    let B := FullInitialization.prefixLayout k d sc R A
    let N := AffineSampling.sampleSize k d sc R
    let L := allocate d k B.raw B.scalars N (prefixRoom k d sc R A).1 (prefixRoom k d sc R A).2
    ∃ t c, Executes xs tape code s t c ∧ c≤charge k d sc R aux B.raw B.scalars A.raw ∧
      Result A w room L.tail L.origin L.basis t ∧
      (∀ j,30≤j → j<30+B.scalars+B.raw*d → t.reals j=s.reals j) ∧
      readBank B t=w ∧ (∀ j,j<7 ∨ (1024≤j ∧ j<1240) ∨ 1300≤j → t.ints j=s.ints j) ∧ Streams s t := by
  intro B N L
  let p := min d k
  let P := FullInitialization.fitted k d sc R A w
  let M := A.raw
  let raw := L.tail
  let seed := 30+d*p
  have hg : B.scalars=d*p+A.scalars := (MachineAffineHighProject.counts k d sc R A).2
  have he : 30+B.scalars+B.raw*d≤raw := by
    dsimp [raw,L,allocate,tailBase,basisBase,poweredBase,tempBase,seedWork,matrixBase,meanBase,heapBase,rawBase];omega
  have horg : 30+B.scalars+B.raw*d≤L.origin := Nat.le_add_right _ _
  have ho : L.origin+d≤L.basis := by
    dsimp [L,allocate,basisBase,poweredBase,tempBase,seedWork,matrixBase];omega
  have hbas : L.basis+p*d≤raw := L.basisEnd
  have slo : 9≤seed := by unfold seed;omega
  change p*p≤A.scalars at room
  have gap : seed+p*p≤raw := by unfold seed; omega
  obtain ⟨u,cu,eu,fu,fit,ub⟩ := prefixExecute xs tape s k sc R aux A hk hd hs hr regs width
  rw [bank] at fit ub
  obtain ⟨v,ev,vb,vm,vi,vs⟩ := MachineAffineHighProject.afterFit xs tape s u k sc R aux A w
    (fun i=>(fit.public_ i).trans (regs i)) ub fit
  change ∀ j,9≤j → j<raw → v.reals j=u.reals j at vm
  let panel := FullInitialization.projectBatch P A w.2
  obtain ⟨t,ct,et,ft,rot⟩ := MachineAffineHighRotation.runFrame xs tape v p M raw seed slo gap
    vb.dimPort vb.seedPort vb.rawPort vb.countPort (seedArray w room) panel.1
    (fun i=>vb.normals (i.castLE room)) vb.projected
  have keep (j : ℕ) (lo : 9≤j) (hi : j<base raw M p) := rot.memory j lo (Or.inl hi)
  have mem (j : ℕ) (lo : 30≤j) (hi : j<30+B.scalars+B.raw*d) : t.reals j=s.reals j :=
    (keep j (by omega) (by unfold base;omega)).trans ((vm j (by omega) (by omega)).trans (fit.cache j (by omega) hi))
  have tb : readBank B t=w := by
    rw [←bank]; apply congrArg B.decode; apply Prod.ext
    · funext i j; have ij := MachineTapeLayout.indexBound i j; exact mem _ (by omega) (by omega)
    · funext i; exact mem _ (by omega) (by have := i.isLt; omega)
  refine ⟨t,_,eu.seq (ev.seq et),Nat.add_le_add fu (Nat.add_le_add_left ft _),
    ⟨⟨rot.ports.dim,rot.ports.seed,rot.ports.input,rot.ports.count,
    (rot.ints _ (Or.inl (by decide))).trans vb.originPort,(rot.ints _ (Or.inl (by decide))).trans vb.basisPort,
    ?_,?_,?_,?_⟩,rot.ports.rotation,rot.ports.origin,rot.ports.output,rot.rotation,rot.zero,rot.rotated⟩,
    mem,tb,?_,?_,?_,?_,?_⟩
  · intro j;exact (keep _ (by omega) (by unfold base; have := j.isLt;omega)).trans (vb.originAt j)
  · intro i j;have ij : i.val*d+j.val<p*d := MachineTapeLayout.indexBound i j
    exact (keep _ (by omega) (by unfold base;omega)).trans (vb.basisAt i j)
  · intro i j;have ij : i.val*p+j.val<M*p := MachineTapeLayout.indexBound i j
    exact (keep _ (by omega) (by unfold base;change raw+i.val*p+j.val<raw+M*p;omega)).trans (vb.projected i j)
  · intro i
    have hi : 30+d*p+i.val<30+B.scalars := by rw [hg];have := i.isLt;omega
    exact (keep (30+d*p+i.val) (by omega) (by unfold base;omega)).trans (vb.normals i)
  · intro j hj
    have h : MachineAffineHighRotation.fixed j := by rcases hj with a|b|c <;> unfold MachineAffineHighRotation.fixed <;> omega
    refine (rot.ints j h).trans ((vi j hj).trans ?_)
    rcases hj with a|b|c
    · exact fit.public_ ⟨j,a⟩
    · exact fit.metadata j b.1
    · exact fit.metadata j (by omega)
  · exact rot.streams.samples.trans (vs.samples.trans fit.streams.samples)
  · exact rot.streams.coins.trans (vs.coins.trans fit.streams.coins)
  · exact rot.streams.output.trans (vs.output.trans fit.streams.output)
  · exact rot.streams.inputPos.trans (vs.inputPos.trans fit.streams.inputPos)
end SeparatedGMM.MachineAffineHighCached
