import SeparatedGMM.MachineConcretePhaseSource
import SeparatedGMM.MachineAffineHighPrefix
import SeparatedGMM.MachineBandLoop

/-! Physical input to the phase countdown, after affine projection, the common
Haar rotation, scale seeding, and the two frame-pointer saves. -/
noncomputable section
namespace SeparatedGMM.MachineHighPrepared
open Machine MachineOuterResources MachineConcretePhase MachineAffineHighPrefix MachineAffineHighCached
open MachineAffineGlobalFit MachineHaarLayout MachineBandPreparation MachineGaussianBatch

abbrev Stage (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) := choice u.hk u.ks u.hr hi
abbrev Word (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) := FullInitialization.Prefix u.k u.d u.s u.R (Stage u hi)
abbrev B (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) := FullInitialization.prefixLayout u.k u.d u.s u.R (Stage u hi)
abbrev frame (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) :=
  allocate u.d u.k (B u hi).raw (B u hi).scalars (AffineSampling.sampleSize u.k u.d u.s u.R)
    (prefixRoom u.k u.d u.s u.R (Stage u hi)).1 (prefixRoom u.k u.d u.s u.R (Stage u hi)).2
abbrev X (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) (w : Word u hi) := points u.hk u.ks u.hr hi w
abbrev G (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) (w : Word u hi) := MachineAffineHighPrefix.normals u.hk u.ks u.hr hi w
abbrev Cached (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) (w : Word u hi) (s : State) :=
  MachineAffineHighCached.Result (Stage u hi) w (seedRoom u.hk u.ks u.hr hi) (frame u hi).tail (frame u hi).origin (frame u hi).basis s

variable {u : Input} {hi : ProjectedCoarse.high (p u) u.s u.R} {w : Word u hi} {s t : State}

theorem counts (u : Input) (hi : ProjectedCoarse.high (p u) u.s u.R) :
    (Stage u hi).raw=count u hi ∧ (Stage u hi).scalars=MachineConcretePhase.normals u hi :=
  MachinePhysicalOffsets.highCounts u.k (p u) (Plan u hi).r (Plan u hi).L (Plan u hi).n (Plan u hi).N (Plan u hi).T

theorem obs (c : Cached u hi w s) : MachineAffineBatch.rowMajor s (s.ints 1244) (fun i : Fin (3400*u.k+3400*u.k)=>X u hi w i.val) := by
  intro i
  rw [c.projected.rawPort]
  have room : 3400*u.k+3400*u.k ≤ count u hi := by dsimp [count,MachinePhysicalOffsets.highRaw];omega
  exact (flatRows u.hk u.ks u.hr hi c 0).1 ⟨i.val,i.isLt.trans_le room⟩ |>.1

theorem seed_eq (w : Word u hi) : seedArray w (seedRoom u.hk u.ks u.hr hi) = fun j=>G u hi w j.val := by
  funext j
  exact (MachineAffineHighRows.extendAt _ _ (j.isLt.trans_le (seedRoom u.hk u.ks u.hr hi))).symm

theorem scalar_eq (c : Cached u hi w s) : scalarBase s=out (frame u hi).tail (Stage u hi).raw (p u)+(Stage u hi).raw*p u := by
  unfold scalarBase
  rw [c.rotatedPort,c.projected.countPort,c.projected.dimPort]
  rfl

theorem geom (hd : 1≤u.d) :
    128≤(frame u hi).origin ∧ (frame u hi).origin+u.d ≤ (frame u hi).basis ∧
    (frame u hi).basis+p u*u.d ≤ (frame u hi).tail ∧ 30+u.d*p u+(Stage u hi).scalars≤(frame u hi).tail := by
  let N := AffineSampling.sampleSize u.k u.d u.s u.R
  have hk := u.hk
  have ks := u.ks
  have hr := u.hr
  have hs : 0<u.s := by omega
  have den : 0<AffineSampling.toleranceDen u.s u.R := by unfold AffineSampling.toleranceDen;positivity
  have n1 : 1000≤AffineSampling.groupSize u.k u.d u.s u.R := calc
    _ ≤ 1000*(1+u.k+u.k*u.d*(u.d+3)) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos den 2)
  have n2 : 1000≤N := n1.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<2*u.s))
  have nc := n2.trans (Nat.le_mul_of_pos_right N hd)
  have sizes := (MachineAffineHighProject.counts u.k u.d u.s u.R (Stage u hi)).2
  change (B u hi).scalars=u.d*p u+(Stage u hi).scalars at sizes
  refine ⟨?_,?_,(frame u hi).basisEnd,?_⟩
  · change 128≤heapBase u.d (B u hi).raw (B u hi).scalars+u.d*N
    rw [Nat.mul_comm u.d N];omega
  · change (frame u hi).origin+u.d≤basisBase u.d u.k (B u hi).raw (B u hi).scalars N
    dsimp [frame,allocate,basisBase,poweredBase,tempBase,seedWork,matrixBase,N];omega
  · dsimp only [frame,allocate,tailBase,basisBase,poweredBase,tempBase,seedWork,matrixBase,meanBase,heapBase,MachineAffineGlobalFit.rawBase]
    omega

theorem plane (hd : 1≤u.d) (c : Cached u hi w s) (keep : ∀j,kept j→t.ints j=s.ints j)
    (cells : ∀j,30≤j→j<scalarBase s→t.reals j=s.reals j) :
    MachineBandLoop.Plane t (scalarBase s) (FullInitialization.fitted u.k u.d u.s u.R (Stage u hi) w) := by
  have ⟨orig,ob,bas,_⟩ := geom (u:=u) (hi:=hi) hd
  have o := (keep 188 (by decide)).trans c.projected.originPort
  have b := (keep 193 (by decide)).trans c.projected.basisPort
  have end_ : (frame u hi).tail≤scalarBase s := by rw [scalar_eq c];unfold out zeroBase base;omega
  refine ⟨by rw [o];assumption,by rw [b];omega,by rw [o];omega,by change t.ints 193+p u*u.d≤_;rw [b];omega,?_,?_⟩
  · intro j;rw [o,cells _ (by omega) (by have :=j.isLt;omega)];exact c.projected.originAt j
  · intro i j
    have ij := MachineTapeLayout.indexBound i j
    change i.val*u.d+j.val<p u*u.d at ij
    rw [b,cells _ (by omega) (by omega)];exact c.projected.basisAt i j

private theorem saved_i (t : State) (j : ℕ) (a : j≠1086) (b : j≠1087) : (MachineBandLoop.saved t).ints j=t.ints j := by
  simp [MachineBandLoop.saved,MachineBandLoop.push,MachineGaussianBatch.assigned,MachineGaussianBatch.Assignment.act,MachineInput.setI,write,a,b]

private theorem saved_header {k q R z b raw} {hk : 0<k} {xs : GlobalBands.Raw k q} (head : Header (R:=R) t b raw z hk xs) :
    Header (R:=R) (MachineBandLoop.saved t) b raw z hk xs := by
  refine ⟨?_,head.record,head.seed,?_,head.width,head.sweeps,head.gridExponent,head.degree⟩
  · intro i bound;rw [saved_i _ _ (by omega) (by omega)];exact head.layout _ bound
  · obtain ⟨h1,h2,h4,h5,h6,h7,h8,h9,h10,h11⟩ := head.constants
    exact ⟨h1,h2,h4,h5,h6,h7,h8,h9,h10,h11⟩

def source (hd : 1≤u.d) (c : Cached u hi w s)
    (pu : Public s (p u) u.k u.s u.R (z u) (Stage u hi).raw)
    (hl : s.ints 1043=(Plan u hi).L-1) (hj : s.ints 1044=(Plan u hi).J)
    (head : Header (R:=u.R) t (scalarBase s) (s.ints 1244) (z u) (show 0<u.k by have := u.hk;omega) (fun i=>X u hi w i.val))
    (keep : ∀j,kept j→t.ints j=s.ints j) (cells : ∀j,30≤j→j<scalarBase s→t.reals j=s.reals j) :
    Source u hi (scalarBase s) (X u hi w) (G u hi w) (MachineBandLoop.saved t) := by
  let r := MachineBandLoop.saved t
  have ck := counts u hi
  have pl : 128≤(frame u hi).tail := rawLo u.hk u.ks u.hr hi hd
  have gap := (geom (u:=u) (hi:=hi) hd).2.2.2
  have keep' (i : ℕ) (h : kept i) : r.ints i=s.ints i :=
    (saved_i _ _ (by unfold kept at h;omega) (by unfold kept at h;omega)).trans (keep _ h)
  have srcp : r.ints 1244=(frame u hi).tail := (keep' _ (by decide)).trans c.projected.rawPort
  have rotp : r.ints 1246=out (frame u hi).tail (Stage u hi).raw (p u) := (keep' _ (by decide)).trans c.rotatedPort
  have np : r.ints 1241=30+u.d*p u := (keep' _ (by decide)).trans c.projected.seedPort
  have sb := scalar_eq c
  have sr : p u*p u≤(Stage u hi).scalars := seedRoom u.hk u.ks u.hr hi
  let lay := cache (frame u hi).tail (30+u.d*p u) (Stage u hi).raw (p u) (by omega) (by omega)
  have rlo : 30≤r.ints 1244 := by rw [srcp];omega
  have vlo : 30≤r.ints 1246 := by rw [rotp];unfold out zeroBase base;omega
  have nlo : 30≤r.ints 1241 := by rw [np];omega
  have rend : r.ints 1244+count u hi*p u≤scalarBase s := by rw [srcp,←ck.1,sb];unfold out zeroBase base;omega
  have vend : r.ints 1246+count u hi*p u≤scalarBase s := by rw [rotp,sb,ck.1]
  have nend : r.ints 1241+MachineConcretePhase.normals u hi≤scalarBase s := by rw [np,←ck.2,sb];unfold out zeroBase base;omega
  have qor : 30≤lay.rotation := by dsimp [lay,cache,base];omega
  have zor : 30≤lay.origin := by dsimp [lay,cache,zeroBase,base];omega
  have qend : lay.rotation+p u*p u≤scalarBase s := by rw [sb];dsimp [lay,cache,out,zeroBase,base];omega
  have zend : lay.origin+p u≤scalarBase s := by rw [sb];dsimp [lay,cache,out,zeroBase,base];omega
  have mem (i : ℕ) (lo : 30 ≤ i) (en : i<scalarBase s) : r.reals i=s.reals i := cells _ lo en
  have rows := flatRows u.hk u.ks u.hr hi c 0
  have eqQ := (Q u.hk u.ks u.hr hi w 0).trans (congrArg (HaarGS.fromTape (p u)) (seed_eq w))
  refine ⟨by rw [sb];unfold out zeroBase base;omega,?_,?_,(keep' _ (by decide)).trans hl,(keep' _ (by decide)).trans hj,
    rlo,vlo,nlo,rend,vend,nend,?_,?_,?_,lay,?_,qor,zor,qend,zend,?_,?_⟩
  · rw [keep' _ (by decide)];exact saved_header head
  · obtain ⟨pa,ka,ra,za,levels,aspect,batch,radius,panel,dim,tot⟩ := pu
    constructor <;> first | (rw [keep' _ (by decide)];assumption) | exact (keep' _ (by decide)).trans (tot.trans ck.1)
  · intro i a
    have ij := MachineTapeLayout.indexBound i a
    change i.val*p u+a.val<count u hi*p u at ij
    change r.reals (r.ints 1244+i.val*p u+a.val)=_
    rw [mem _ (by omega) (by omega),srcp];exact (rows.1 i).1 a
  · intro i a
    have ij := MachineTapeLayout.indexBound i a
    change i.val*p u+a.val<count u hi*p u at ij
    change r.reals (r.ints 1246+i.val*p u+a.val)=_
    rw [mem _ (by omega) (by omega),rotp]
    exact ((rows.1 i).2 a).trans (congrArg (fun q=>TensorPhysicalArray.rotated q (X u hi w i.val) a) eqQ)
  · intro i
    have lt := i.isLt
    change r.reals (r.ints 1241+i.val)=_
    rw [mem _ (by omega) (by omega),np];exact rows.2 i
  · exact ⟨(keep' _ (by decide)).trans c.projected.dimPort,np,(keep' _ (by decide)).trans c.qrPort,(keep' _ (by decide)).trans c.zeroPort⟩
  · intro i j
    have ij := MachineTapeLayout.indexBound i j
    change i.val*p u+j.val<p u*p u at ij
    change r.reals (lay.rotation+i.val*p u+j.val)=_
    rw [mem _ (by omega) (by omega)]
    exact (c.rotation i j).trans (congrArg (fun g=>HaarGS.fromTape (p u) g i j) (seed_eq w))
  · intro j
    change r.reals (lay.origin+j.val)=_
    rw [mem _ (by omega) (by have :=j.isLt;omega)];exact c.zero j

end SeparatedGMM.MachineHighPrepared
