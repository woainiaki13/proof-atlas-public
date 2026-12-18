import SeparatedGMM.MachineAffineHighRows
import SeparatedGMM.MachineAffineHighResources
import SeparatedGMM.MachineOuterInitializer
import SeparatedGMM.MachineBandPreparation

/-! Concrete high-branch entry from the physical outer source. The first scale,
all training pairs, Gaussian perturbations, and graph panels are indexed into
the same original fitted-and-projected input as the high physical decoder. -/
noncomputable section
namespace SeparatedGMM.MachineAffineHighPrefix
open Machine MachineCompiler ProjectedCoarse MachinePhysicalOffsets MachineAffineGlobalFit
open MachineAffineTranspose MachinePhysicalInput MachineHaarLayout MachineAffineHighCached

variable {k d sc R : ℕ}
abbrev choice (hk : 3≤k) (ks : k≤sc) (hr : 1≤R) (h : high (min d k) sc R) := highStage hk ks hr h
abbrev design_ (hk : 3≤k) (ks : k≤sc) (hr : 1≤R) (h : high (min d k) sc R) := design hk ks hr h
variable (hk : 3≤k) (ks : k≤sc) (hr : 1≤R) (h : high (min d k) sc R)
local notation "Pdim" => min d k
local notation "HiStage" => choice hk ks hr h
local notation "Des" => design_ hk ks hr h
abbrev layout_ := HighPhysical.layout k Pdim (Des).r (Des).n (Des).N (Des).T (Des).L
local notation "Env" => layout_ hk ks hr h
local notation "Word" => FullInitialization.Prefix k d sc R HiStage

def record (w : Word) := (Env).decode (FullInitialization.projectBatch (FullInitialization.fitted k d sc R HiStage w) HiStage w.2)

theorem seedRoom : Pdim*Pdim≤(HiStage).scalars :=
  MachineAffineHighRows.seedRoom (k:=k) (r:=(Des).r) (n:=(Des).n) (N:=(Des).N) (T:=(Des).T) (H:=(Des).L)

theorem Q (w : Word) (l : ℕ) : SeededPhysical.seedQ (record hk ks hr h w).1 l =
    HaarGS.fromTape Pdim (seedArray w (seedRoom hk ks hr h)) := by
  exact MachineAffineHighRows.seedQ (k:=k) (p:=Pdim) (r:=(Des).r) (n:=(Des).n) (N:=(Des).N) (T:=(Des).T) (H:=(Des).L) (FullInitialization.projectBatch (FullInitialization.fitted k d sc R HiStage w) HiStage w.2).1 w.2.2 l

def points (w : Word) := MachineAffineHighRows.extend
  (FullInitialization.projectBatch (FullInitialization.fitted k d sc R HiStage w) HiStage w.2).1
def normals (w : Word) := MachineAffineHighRows.extend w.2.2

theorem flatRecord (w : Word) : record hk ks hr h w=atOffset Env (points hk ks hr h w) (normals hk ks hr h w) 0 0 :=
  MachineAffineHighRows.extended (k:=k) (p:=Pdim) (r:=(Des).r) (n:=(Des).n) (N:=(Des).N) (T:=(Des).T) (H:=(Des).L) _ _

theorem flatRows {t : State} {w : Word} {raw origin basis}
    (res : MachineAffineHighCached.Result HiStage w (seedRoom hk ks hr h) raw origin basis t) (l : ℕ) :
    (∀ i : Fin (highRaw k (Des).L (Des).n (Des).N (Des).T),
      MachinePairStats.reads t (raw+i.val*Pdim) (points hk ks hr h w i.val) ∧
      MachinePairStats.reads t (out raw (HiStage).raw Pdim+i.val*Pdim)
        (TensorPhysicalArray.rotated (SeededPhysical.seedQ (record hk ks hr h w).1 l) (points hk ks hr h w i.val))) ∧
    (∀ i : Fin (highNormals Pdim (Des).r (Des).L (Des).n (Des).N),t.reals (30+d*Pdim+i.val)=normals hk ks hr h w i.val) := by
  have m : (HiStage).raw=highRaw k (Des).L (Des).n (Des).N (Des).T := (highCounts k Pdim (Des).r (Des).L (Des).n (Des).N (Des).T).1
  have g : (HiStage).scalars=highNormals Pdim (Des).r (Des).L (Des).n (Des).N := (highCounts k Pdim (Des).r (Des).L (Des).n (Des).N (Des).T).2
  constructor
  · intro i;have ix : i.val<(HiStage).raw := i.isLt.trans_le m.ge
    rw [Q hk ks hr h w l]
    simp only [points,MachineAffineHighRows.extend,dif_pos ix]
    exact ⟨res.projected.projected ⟨_,ix⟩,res.rotated ⟨_,ix⟩⟩
  · intro i;have ix : i.val<(HiStage).scalars := i.isLt.trans_le g.ge
    simp only [normals,MachineAffineHighRows.extend,dif_pos ix]
    exact res.projected.normals ⟨_,ix⟩

theorem initialRows {t : State} {w : Word} {raw origin basis}
    (res : MachineAffineHighCached.Result HiStage w (seedRoom hk ks hr h) raw origin basis t) :
    MachineAffineBatch.rowMajor t raw (record hk ks hr h w).1.1 := by
  intro i j
  let x := FullInitialization.projectBatch (FullInitialization.fitted k d sc R HiStage w) HiStage w.2
  rw [show (record hk ks hr h w).1.1 i=x.1 (i.castLE (MachineAffineHighRows.initialRoom (p:=Pdim) (r:=(Des).r)
    (n:=(Des).n) (N:=(Des).N) (T:=(Des).T) (H:=(Des).L))) from MachineAffineHighRows.initial x.1 x.2 i]
  exact res.projected.projected (i.castLE (MachineAffineHighRows.initialRoom (p:=Pdim) (r:=(Des).r) (n:=(Des).n) (N:=(Des).N) (T:=(Des).T) (H:=(Des).L))) j

theorem trainRows {t : State} {w : Word} {raw origin basis}
    (res : MachineAffineHighCached.Result HiStage w (seedRoom hk ks hr h) raw origin basis t)
    (l : Fin (Des).L) (j : Fin (Des).n) (u : Fin (Des).N) :
    let b := record hk ks hr h w
    let q := SeededPhysical.seedQ b.1 l
    let row := (b.2 l).1 j u
    let st := out raw (HiStage).raw Pdim
    MachinePairStats.reads t (st+trainPoint k (Des).n (Des).N (Des).T l j u 0*Pdim) (TensorPhysicalArray.rotated q row.1.1) ∧
      MachinePairStats.reads t (st+trainPoint k (Des).n (Des).N (Des).T l j u 1*Pdim) (TensorPhysicalArray.rotated q row.1.2) ∧
      MachinePairStats.reads t (30+d*Pdim+perturbation Pdim (Des).r (Des).n (Des).N l j u 0) row.2 := by
  let x := FullInitialization.projectBatch (FullInitialization.fitted k d sc R HiStage w) HiStage w.2
  dsimp only
  rw [Q hk ks hr h w l]
  have left := MachineAffineHighRows.trainLeft (k:=k) (p:=Pdim) (r:=(Des).r) (T:=(Des).T) x.1 x.2 l j u
  have right := MachineAffineHighRows.trainRight (k:=k) (p:=Pdim) (r:=(Des).r) (T:=(Des).T) x.1 x.2 l j u
  change (((record hk ks hr h w).2 l).1 j u).1.1=_ at left
  change (((record hk ks hr h w).2 l).1 j u).1.2=_ at right
  rw [left,right]
  let idx (side : Fin 2) : Fin (HiStage).raw := ⟨_,MachineAffineHighRows.trainIndex (k:=k) (p:=Pdim) (r:=(Des).r) (T:=(Des).T) l j u side⟩
  refine ⟨res.rotated (idx 0),res.rotated (idx 1),?_⟩
  intro i
  have nh := MachineAffineHighRows.noise (k:=k) (p:=Pdim) (r:=(Des).r) (T:=(Des).T) x.1 x.2 l j u i
  change (((record hk ks hr h w).2 l).1 j u).2 i=_ at nh
  rw [nh]
  have off : 30+d*Pdim+perturbation Pdim (Des).r (Des).n (Des).N l j u 0+i.val=30+d*Pdim+perturbation Pdim (Des).r (Des).n (Des).N l j u i := by
    unfold perturbation;omega
  rw [off];exact res.projected.normals ⟨_,MachineAffineHighRows.noiseIndex (k:=k) (p:=Pdim) (r:=(Des).r) (T:=(Des).T) l j u i⟩

theorem testRows {t : State} {w : Word} {raw origin basis}
    (res : MachineAffineHighCached.Result HiStage w (seedRoom hk ks hr h) raw origin basis t) (l : Fin (Des).L) (j : Fin (Des).T) :
    let b := record hk ks hr h w
    MachinePairStats.reads t (out raw (HiStage).raw Pdim+testPoint k (Des).n (Des).N (Des).T l j*Pdim)
      (TensorPhysicalArray.rotated (SeededPhysical.seedQ b.1 l) ((b.2 l).2 j)) := by
  dsimp only
  rw [Q hk ks hr h w l]
  let x := FullInitialization.projectBatch (FullInitialization.fitted k d sc R HiStage w) HiStage w.2
  have ix := MachineAffineHighRows.test (k:=k) (p:=Pdim) (r:=(Des).r) (n:=(Des).n) (N:=(Des).N) x.1 x.2 l j
  change ((record hk ks hr h w).2 l).2 j=_ at ix
  rw [ix];exact res.rotated ⟨_,MachineAffineHighRows.testIndex (k:=k) (p:=Pdim) (r:=(Des).r) (n:=(Des).n) (N:=(Des).N) l j⟩

theorem testRaw {t : State} {w : Word} {raw origin basis}
    (res : MachineAffineHighCached.Result HiStage w (seedRoom hk ks hr h) raw origin basis t) (l : Fin (Des).L) (j : Fin (Des).T) :
    MachinePairStats.reads t (raw+testPoint k (Des).n (Des).N (Des).T l j*Pdim) (((record hk ks hr h w).2 l).2 j) := by
  let x := FullInitialization.projectBatch (FullInitialization.fitted k d sc R HiStage w) HiStage w.2
  have ix := MachineAffineHighRows.test (k:=k) (p:=Pdim) (r:=(Des).r) (n:=(Des).n) (N:=(Des).N) x.1 x.2 l j
  change ((record hk ks hr h w).2 l).2 j=_ at ix
  rw [ix];exact res.projected.projected ⟨_,MachineAffineHighRows.testIndex (k:=k) (p:=Pdim) (r:=(Des).r) (n:=(Des).n) (N:=(Des).N) l j⟩

theorem bandPublic {s t : State} {w : Word} {raw origin basis} (ready : MachineOuterInitializer.Ready (d:=d) hk ks hr s)
    (res : MachineAffineHighCached.Result HiStage w (seedRoom hk ks hr h) raw origin basis t)
    (keep : ∀ i,i<7 ∨ (1024 ≤ i ∧ i<1240) ∨ 1300 ≤ i → t.ints i=s.ints i) :
    MachineBandPreparation.Public t Pdim k sc R (z sc R) (HiStage).raw :=
  ⟨(keep _ (by decide)).trans ready.public_.dims,(keep _ (by decide)).trans ready.k_,
    (keep _ (by decide)).trans ready.R_,(keep _ (by decide)).trans ready.public_.log,
    (keep _ (by decide)).trans ready.public_.sizes.n,(keep _ (by decide)).trans ready.public_.sizes.an,
    (keep _ (by decide)).trans (ready.public_.bands.N h),(keep _ (by decide)).trans (ready.public_.bands.r h),
    (keep _ (by decide)).trans ready.public_.sizes.T,res.projected.dimPort,res.projected.countPort⟩

theorem startBounds {t : State} {w : Word} {raw origin basis}
    (res : MachineAffineHighCached.Result HiStage w (seedRoom hk ks hr h) raw origin basis t) (lo : 32≤raw) :
    30≤t.ints 1244 ∧ 32≤MachineBandPreparation.scalarBase t ∧
      t.ints 1244+(3400*k+3400*k)*Pdim≤MachineBandPreparation.scalarBase t := by
  have span : (3400*k+3400*k)*Pdim≤(HiStage).raw*Pdim := Nat.mul_le_mul_right Pdim
    (MachineAffineHighRows.initialRoom (p:=Pdim) (r:=(Des).r) (n:=(Des).n) (N:=(Des).N) (T:=(Des).T) (H:=(Des).L))
  unfold MachineBandPreparation.scalarBase
  rw [res.rotatedPort,res.projected.dimPort,res.projected.countPort,res.projected.rawPort]
  unfold out zeroBase base;omega

theorem rawLo (hd : 0<d) :
    let B := FullInitialization.prefixLayout k d sc R HiStage
    let N := AffineSampling.sampleSize k d sc R
    128≤tailBase d k B.raw B.scalars N := by
  intro B N
  have hs : 0<sc := by omega
  have den : 0<AffineSampling.toleranceDen sc R := by unfold AffineSampling.toleranceDen;positivity
  have count : 1000≤AffineSampling.groupSize k d sc R := calc
    _ ≤ 1000*(1+k+k*d*(d+3)) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos den 2)
  have fit : 1000≤N := count.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<2*sc))
  have cells := fit.trans (Nat.le_mul_of_pos_left N hd)
  dsimp [tailBase,basisBase,poweredBase,tempBase,seedWork,matrixBase,meanBase,heapBase,MachineAffineGlobalFit.rawBase]
  omega

theorem execute {n} (xs : List Bool) (tape : Tape d n) (s : State) (hd : 0<d)
    (ready : MachineOuterInitializer.Ready (d:=d) hk ks hr s) :
    let B := FullInitialization.prefixLayout k d sc R HiStage
    let w := readBank B s
    let N := AffineSampling.sampleSize k d sc R
    let L := allocate d k B.raw B.scalars N (prefixRoom k d sc R HiStage).1 (prefixRoom k d sc R HiStage).2
    ∃ t c,Executes xs tape MachineAffineHighCached.code s t c ∧ c≤charge k d sc R 0 B.raw B.scalars (HiStage).raw ∧
      MachineAffineHighCached.Result HiStage w (seedRoom hk ks hr h) L.tail L.origin L.basis t ∧
      (∀ j,30≤j → j<30+B.scalars+B.raw*d → t.reals j=s.reals j) ∧ readBank B t=w ∧
      (∀ j,j<7 ∨ (1024≤j ∧ j<1240) ∨ 1300 ≤ j → t.ints j=s.ints j) ∧ Streams s t := by
  intro B w N L
  have sw : stage k Pdim sc R hk ks hr=HiStage := dif_pos h
  have rr := ready.raw;have gn := ready.normal;rw [sw] at rr gn
  have regs (i : Fin 7) : s.ints i=args d k sc R (s.ints 4) B.raw B.scalars i := by
    fin_cases i
    exacts [ready.d_,ready.k_,ready.s_,ready.R_,rfl,rr,gn]
  rw [←MachineAffineHighResources.independent k d sc R (s.ints 4)]
  exact MachineAffineHighCached.execute xs tape s k sc R (s.ints 4) HiStage w (by omega) hd (by omega) hr
    (seedRoom hk ks hr h) regs ready.public_.dims rfl

theorem polynomial : ∃ C e : ℕ,∀ {k d sc R a : ℕ} (hk : 3≤k) (ks : k≤sc) (hr : 1≤R) (_ha : 3≤a)
    (h : high (min d k) sc R),
    let A := choice hk ks hr h
    let B := FullInitialization.prefixLayout k d sc R A
    let N := AffineSampling.sampleSize k d sc R
    let raw := tailBase d k B.raw B.scalars N
    max (charge k d sc R 0 B.raw B.scalars A.raw) (MachineAffineHighRotation.endAt raw A.raw (min d k))≤
      C*(d+k+sc+R+a)^e := by
  obtain ⟨C,e,bnd⟩ := MachineAffineHighResources.chargeBound.addition MachineAffineHighResources.endBound
  refine ⟨C,e,?_⟩
  intro k d sc R a hk ks hr ha h A B N raw
  let i : MachineOuterResources.Input := ⟨d,k,sc,R,a,hk,ks,hr,ha⟩
  have sw : stage k (min d k) sc R hk ks hr=A := dif_pos h
  have hc := bnd i
  dsimp only [MachineOuterResources.prefixRaw,MachineOuterResources.prefixScalars,MachineAffineHighResources.rawBase,
    MachineAffineHighResources.stageCount,MachineOuterResources.p,MachineOuterResources.gauge,
    MachineOuterResources.size,i] at hc
  rw [sw] at hc
  exact (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans hc

end SeparatedGMM.MachineAffineHighPrefix
