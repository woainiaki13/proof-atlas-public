import SeparatedGMM.MachineTrainingRowsPorts
import SeparatedGMM.MachineTrainingBatch

namespace SeparatedGMM.MachineTrainingRowsData
open Machine MachineCompiler MachineSigns MachinePairStats MachineTensorNetwork MachineTrainingRowsPorts TensorPhysicalArray
open MachineAtScale PhysicalSplit PhysicalEdge MachineGramCursor MachineTrainingBatch

variable {p r m H N k J : ℕ}
structure Inputs (s : State) (L : Arena p r m H N) (screen : PhysicalMask.Mask m H) (Q : Rotation p)
    (base : ℝ) (a : Fin (J+1)) (rows : Fin N → PhysicalViews.Row k p r) : Prop where
  left : ∀ i : Fin N,reads s (x L i) (rotated Q (rows i).1.1.2)
  right : ∀ i : Fin N,reads s (x L i+p) (rotated Q (rows i).1.2.2)
  gaussian : ∀ i : Fin N,reads s (g L i) (rows i).2
  center : MachineMask.centersAt s L.centers screen.c
  radius : reads s L.radii (TensorPhysicalArray.radii screen)
  threshold : s.reals L.limit=pairLimit screen
  inverse : s.reals L.inv=(grid base a)⁻¹
  jitter : s.reals L.gain=Real.sqrt (PhysicalGrid.variance screen:ℝ)

theorem rowEnd {a M : ℕ} (i : Fin M) : i.val*a+a≤M*a := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right a i.isLt

theorem Inputs.carry {s t : State} {L : Arena p r m H N} {screen : PhysicalMask.Mask m H} {Q : Rotation p}
    {base : ℝ} {a : Fin (J+1)} {rows : Fin N → PhysicalViews.Row k p r} (v : Inputs s L screen Q base a rows)
    (keep : ∀ j,30≤j → j<L.tags → t.reals j=s.reals j) : Inputs t L screen Q base a rows := by
  have rx (i : Fin N) (j : Fin p) := rowEnd (a:=p+p) i
  have rg (i : Fin N) := rowEnd (a:=r+r) i
  have rc (i : Fin H) := rowEnd (a:=m) i
  obtain ⟨bX,bG,bA,bI,bC,bR,bL,bT,bP,bM,lx,lg,la,li,lc,lr,ll,xt,gt,at_,it,ct,rt,lt,tt,pt⟩ := L
  constructor
  · intro i j; exact (keep _ (by dsimp [x]; omega) (by dsimp [x]; have := rx i j; omega)).trans (v.left i j)
  · intro i j; exact (keep _ (by dsimp [x]; omega) (by dsimp [x]; have := rx i j; omega)).trans (v.right i j)
  · intro i j; exact (keep _ (by dsimp [g]; omega) (by dsimp [g]; have := rg i; omega)).trans (v.gaussian i j)
  · intro i j; exact (keep _ (by dsimp; omega) (by dsimp; have := rc i; omega)).trans (v.center i j)
  · intro i; exact (keep _ (by dsimp; omega) (by dsimp; omega)).trans (v.radius i)
  · exact (keep _ ll lt).trans v.threshold
  · exact (keep _ li it).trans v.inverse
  · exact (keep _ la at_).trans v.jitter

def tag := Stmt.branch (.zero 37) (.prim (.literal 40 0) rfl) (.prim (.literal 40 1) rfl)

theorem tagExec {D n : ℕ} (xs : List Bool) (tape : Tape D n) (s : State) (tagAddr W V : ℕ)
    (view : TrainingViews.View r) (reg : s.ints 40=tagAddr) (loW : tagAddr<W) (loV : tagAddr<V)
    (value : enc s W V view) :
    ∃ t c,Executes xs tape tag s t c ∧ c≤24 ∧ t.ints=s.ints ∧ t.reals tagAddr=flag view ∧
      payload t W V view ∧ (∀ j,j≠tagAddr → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  cases view with
  | none =>
    let t := setR s 40 0
    have ex : Executes xs tape (.prim (.literal 40 0) rfl) s t 8 := by apply Executes.prim; simp [step,place,t,setR]
    exact ⟨t,_,.yes (g:=.zero 37) value ex,by decide,rfl,by simp [t,setR,write,reg,flag],trivial,
      fun j hj => by simp [t,setR,write,reg,hj],rfl,rfl,rfl⟩
  | some pair =>
    obtain ⟨w,z⟩ := pair
    obtain ⟨yes,bw,bv⟩ := value
    let t := setR s 40 1
    have ex : Executes xs tape (.prim (.literal 40 1) rfl) s t 8 := by apply Executes.prim; simp [step,place,t,setR]
    have keep (j : ℕ) (hj : j≠tagAddr) : t.reals j=s.reals j := by simp [t,setR,write,reg,hj]
    have nv : ¬(Guard.zero 37).holds s := by change s.ints 37≠0; omega
    exact ⟨t,_,.no nv ex,by decide,rfl,by simp [t,setR,write,reg,flag],
      ⟨vectorAt (fun j hj _ => keep j (by omega)) bw,vectorAt (fun j hj _ => keep j (by omega)) bv⟩,keep,rfl,rfl,rfl⟩

end SeparatedGMM.MachineTrainingRowsData
