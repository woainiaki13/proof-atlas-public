import SeparatedGMM.MachineAffineLowStart
import SeparatedGMM.MachineAnnulusLibrary

/-! From a physical projected observation panel to the ambient fitted low-branch
centers, through the actual finite annulus search and its padded numerical readout. -/
namespace SeparatedGMM.MachineAnnulusPhysical
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAffineSchedule MachineAffineSpatial MachineAffineFresh MachineAffineThin MachineAffinePanel
open MachineAffineLowLayout MachineAffineTranspose
open MachineAffinePower (inVec)

def code := Stmt.seq MachineAffineLowStart.code (.seq MachineAnnulusLibrary.command MachineAffineReadout.code)
def cost (x : Fin 5 → ℕ) (d N m p : ℕ) := MachineAffineLowStart.cost x m p (metric d (x 1) N m p)+
  MachineAnnulusLibrary.budget (x 1) m+MachineAffineReadout.cap (x 1) d p m

theorem runFrame {d n m p} (xs : List Bool) (tape : Tape d n) (s : State) (x : Fin 5 → ℕ) (N : ℕ)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (pk : p≤x 1) (mp : 0<m)
    (P : AffineFit.Plane d p) (X : AffineFit.Draws d m)
    (panel : Panel s (x 1) N P X) (stored : MachineAffineFresh.Stored s d (x 1) N m p) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost x d N m p ∧
      (∀ i : Fin (x 1),inVec t ((numbers d (x 1) N m p).result+i.val*d)
        (AffineFit.liftCenter P (LowReadout.centers (x 1) (x 2) (fun z=>AffineFit.project P.2 P.1 (X z)) i))) ∧
      ReferenceOut (k:=x 1) t N P ∧ (∀ j : Fin 5,t.ints j=x j) ∧ Streams s t ∧
      Book t (numbers d (x 1) N m p) ∧ MachineAffineFresh.Stored t d (x 1) N m p := by
  let k := x 1
  let Y (i : Fin m) := AffineFit.project P.2 P.1 (X i)
  let mat := metric d k N m p
  let L := scanLayout mat k p m (metricLo ..)
  let R := numericalLayout d k N m p pk mp
  let buf := numbers d k N m p
  obtain ⟨a,init_,ready,am,ai,as_⟩ := MachineAffineLowStart.run xs tape s x N rd regs pk mp stored Y panel.distances
  have output : MachineAnnulusLibrary.Output L a k buf.output := ⟨ready.select.masks,ready.select.cards,
    ready.select.flags,ready.select.count,ready.select.size,ready.select.rows,ready.select.out,le_rfl⟩
  obtain ⟨b,bc,ann_,bound,mask_,bm,bi,bs⟩ := MachineAnnulusLibrary.groupAtExec xs tape a L
    (fun i=>AffineSampling.vec (Y i)) (x 2) k buf.output ready.input output ready.masks ready.cards ready.flags
  have preserved (u : ℕ) (lo : 32≤u) (hi : u<mat) : b.reals u=s.reals u :=
    (bm _ (by omega) hi).trans (am _ lo)
  have ml : 32≤means d k N := by unfold means transposed base; omega
  have ob : means d k N+d≤basis d k N := by dsimp [basis,powered,work,source,cov]; omega
  have bp : basis d k N+p*d≤projectedBase d k N m := by
    have h := Nat.mul_le_mul_right d pk; change p*d≤k*d at h
    unfold projectedBase rawBase; omega
  have pm : projectedBase d k N m+m*p=mat := rfl
  have oldOrigin (u : Fin d) : b.reals (means d k N+u)=P.1 u :=
    (preserved _ (by omega) (by have := u.isLt; omega)).trans (panel.plane.origin u)
  have oldBasis (v : Fin p) (u : Fin d) : b.reals (basis d k N+v.val*d+u)=P.2 v u := by
    have o := Nat.mul_le_mul_right d v.isLt; rw [Nat.succ_mul] at o
    have ul := u.isLt
    exact (preserved _ (by omega) (by omega)).trans (panel.plane.basis_ v u)
  have raw (i : Fin m) (v : Fin p) : b.reals (projectedBase d k N m+i.val*p+v)=Y i v := by
    have o := Nat.mul_le_mul_right p i.isLt; rw [Nat.succ_mul] at o
    have vl := v.isLt
    exact (preserved _ (by omega) (by omega)).trans (panel.projected i v)
  obtain ⟨t,c,num,lim,_,centers,fr⟩ := MachineAffineReadout.readoutExec xs tape b R P Y (x 2)
    (ready.readout.transfer (fun u lo _=>bi u (by omega))) mask_ raw oldOrigin oldBasis
  have mt : mat≤R.transposed := by
    change mat≤(buffers mat k p m).transposed; dsimp [buffers]; omega
  have tm : R.transposed≤R.means := by
    change (buffers mat k p m).transposed≤(buffers mat k p m).means; dsimp [buffers]; omega
  have mr : R.means≤R.result := by
    change (buffers mat k p m).means≤(buffers mat k p m).result; dsimp [buffers]; omega
  have finalMem (u : ℕ) (lo : 32≤u) (hi : u<mat) : t.reals u=b.reals u :=
    fr.mem _ (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have retained (j : ℕ) (hj : j<284) : t.ints j=a.ints j :=
    (fr.regs j hj).trans (bi j (by omega))
  have tb : Book t buf := ⟨(retained _ (by decide)).trans ready.addresses.old,
    (retained _ (by decide)).trans ready.addresses.dest,(retained _ (by decide)).trans ready.addresses.masks,
    (retained _ (by decide)).trans ready.addresses.cards,(retained _ (by decide)).trans ready.addresses.flags,
    (retained _ (by decide)).trans ready.addresses.output,(retained _ (by decide)).trans ready.addresses.count,
    (retained _ (by decide)).trans ready.addresses.tr,(retained _ (by decide)).trans ready.addresses.means,
    (retained _ (by decide)).trans ready.addresses.result⟩
  have ts : MachineAffineFresh.Stored t d k N m p :=
    ⟨(retained _ (by decide)).trans ready.planePorts.origin,(retained _ (by decide)).trans ready.planePorts.basis_,
      (retained _ (by decide)).trans ready.planePorts.raw,(retained _ (by decide)).trans ready.planePorts.projected,
      (retained _ (by decide)).trans ready.planePorts.distances,(retained _ (by decide)).trans ready.planePorts.count,
      (retained _ (by decide)).trans ready.planePorts.rank⟩
  refine ⟨t,_,init_.seq (ann_.seq num),by unfold cost; rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add bound lim) _,centers,⟨?_,?_⟩,
    fun j=>(fr.regs _ (by have := j.isLt; omega)).trans ((bi _ (by have := j.isLt; omega)).trans (ai j)),
    ⟨fr.io.samples.trans (bs.samples.trans as_.samples),fr.io.coins.trans (bs.coins.trans as_.coins),
      fr.io.output.trans (bs.output.trans as_.output),fr.io.inputPos.trans (bs.inputPos.trans as_.inputPos)⟩,tb,ts⟩
  · intro u
    have := u.isLt
    exact (finalMem (means d k N+u) (by omega) (by omega)).trans (oldOrigin u)
  · intro v u
    have o := Nat.mul_le_mul_right d v.isLt; rw [Nat.succ_mul] at o
    have ul := u.isLt
    exact (finalMem (basis d k N+v.val*d+u) (by omega) (by omega)).trans (oldBasis v u)

theorem run {d n m p} (xs : List Bool) (tape : Tape d n) (s : State) (x : Fin 5 → ℕ) (N : ℕ)
    (rd : x 0=d) (regs : ∀ j : Fin 5,s.ints j=x j) (pk : p≤x 1) (mp : 0<m)
    (P : AffineFit.Plane d p) (X : AffineFit.Draws d m)
    (panel : Panel s (x 1) N P X) (stored : MachineAffineFresh.Stored s d (x 1) N m p) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cost x d N m p ∧
      (∀ i : Fin (x 1),inVec t ((numbers d (x 1) N m p).result+i.val*d)
        (AffineFit.liftCenter P (LowReadout.centers (x 1) (x 2) (fun z=>AffineFit.project P.2 P.1 (X z)) i))) ∧
      ReferenceOut (k:=x 1) t N P ∧ (∀ j : Fin 5,t.ints j=x j) ∧ Streams s t := by
  obtain ⟨t,c,ex,bound,centers,ref,public_,streams,_,_⟩ := runFrame xs tape s x N rd regs pk mp P X panel stored
  exact ⟨t,c,ex,bound,centers,ref,public_,streams⟩

end SeparatedGMM.MachineAnnulusPhysical
