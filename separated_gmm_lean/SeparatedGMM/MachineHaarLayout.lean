import SeparatedGMM.MachineHaarPhysical
import SeparatedGMM.MachinePublicTape

/-! Compute the three adjacent scratch/output addresses from the projected
panel dimensions. The existing scalar seed and input rows can remain in place. -/
namespace SeparatedGMM.MachineHaarLayout
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAffinePower (inVec apart)
open MachineSchedule MachinePublicTape

def base (raw m p : ℕ) := raw+m*p
def zeroBase (raw m p : ℕ) := base raw m p+p*p
def out (raw m p : ℕ) := zeroBase raw m p+p

def cache (raw seed m p : ℕ) (lo : 9≤seed) (gap : seed+p*p≤raw) : MachineHaarCache.Layout p :=
  ⟨seed,base raw m p,zeroBase raw m p,lo,by unfold base; omega,by unfold zeroBase base; omega,
    Or.inl (by unfold base; omega),Or.inl (by unfold zeroBase base; omega),Or.inl le_rfl⟩

def panel (raw seed m p : ℕ) (lo : 9≤seed) (gap : seed+p*p≤raw) :
    MachineHaarProject.Layout (cache raw seed m p lo gap) m :=
  ⟨raw,out raw m p,by omega,by unfold out zeroBase base; omega,Or.inl (by unfold out zeroBase base; omega),
    Or.inl (by change base raw m p+p*p≤zeroBase raw m p+p; unfold zeroBase; omega),Or.inl le_rfl⟩

def addresses : List (Expr 1246) :=
  let p := Expr.var (1240 : Fin 1246)
  let m := Expr.var (1245 : Fin 1246)
  let raw := Expr.var (1244 : Fin 1246)
  let q := Expr.plus raw (.times m p)
  let z := Expr.plus q (.times p p)
  [q,z,.plus z p]
def move : List Assignment := [.copy 1242 1256,.copy 1243 1257,.copy 1246 1258]
def setup := Stmt.seq (compileList 1256 addresses) (assignments move)
def setupCost (s : State) := (costList addresses).eval (fun i=>s.ints i)+24

theorem setupCostEq (s : State) (p m : ℕ) (dim : s.ints 1240=p) (rows : s.ints 1245=m) :
    setupCost s=128*p^2+192*p*m+112*p+120*m+352 := by
  have dp : s.ints (1240 : Fin 1246)=p := dim
  have rm : s.ints (1245 : Fin 1246)=m := rows
  simp only [setupCost,addresses,costList,Expr.eval,Expr.cost,dp,rm]
  ring

theorem setupExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (p m raw seed : ℕ)
    (lo : 9≤seed) (gap : seed+p*p≤raw) (dim : s.ints 1240=p) (normal : s.ints 1241=seed)
    (input : s.ints 1244=raw) (rows : s.ints 1245=m) :
    ∃ t, Executes xs tape setup s t (setupCost s) ∧ MachineHaarProject.Ports (panel raw seed m p lo gap) t ∧
      MachineNatural.SameData s t ∧ (∀ j, j<1242 → t.ints j=s.ints j) := by
  let x (i : Fin 1246) := s.ints i
  obtain ⟨a,ex,vs,keep,data_⟩ := compileListExec xs tape addresses 1256 (by decide) x s (fun _=>rfl)
  let t := assigned a move
  have vv (i : Fin 3) := vs (show Fin addresses.length from i)
  have vars : x 1240=p ∧ x 1244=raw ∧ x 1245=m := ⟨dim,input,rows⟩
  have qb := vv 0
  have zb := vv 1
  have ob := vv 2
  change a.ints 1256=x 1244+x 1245*x 1240 at qb
  change a.ints 1257=x 1244+x 1245*x 1240+x 1240*x 1240 at zb
  change a.ints 1258=x 1244+x 1245*x 1240+x 1240*x 1240+x 1240 at ob
  rw [vars.1,vars.2.1,vars.2.2] at qb zb ob
  refine ⟨t,ex.seq (assignmentsExec xs tape move a),⟨⟨(keep _ (by decide)).trans dim,(keep _ (by decide)).trans normal,
    qb,zb⟩,(keep _ (by decide)).trans input,(keep _ (by decide)).trans rows,ob⟩,data_.trans (assignedData move a),?_⟩
  intro j hj
  simp [t,move,assigned,Assignment.act,setI,write,show j≠1242 by omega,show j≠1243 by omega,show j≠1246 by omega,
    keep j (by omega)]

def code := Stmt.seq setup MachineHaarPhysical.code

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (p m raw seed : ℕ)
    (lo : 9≤seed) (gap : seed+p*p≤raw) (dim : s.ints 1240=p) (normal : s.ints 1241=seed)
    (input : s.ints 1244=raw) (rows : s.ints 1245=m) (g : Fin (p*p) → ℝ) (X : Fin m → Point p)
    (seeds : ∀ i : Fin (p*p),s.reals (seed+i)=g i) (points : ∀ i : Fin m,inVec s (raw+i.val*p) (X i)) :
    ∃ t c, Executes xs tape code s t c ∧ c≤setupCost s+MachineHaarPhysical.cost p m ∧
      (∀ i : Fin m,inVec t (out raw m p+i.val*p) (TensorPhysicalArray.rotated (HaarGS.fromTape p g) (X i))) ∧
      MachineHaarCache.QR t (cache raw seed m p lo gap) g ∧ inVec t (zeroBase raw m p) (0 : Point p) ∧
      (∀ j, 9≤j → j<base raw m p → t.reals j=s.reals j) ∧
      (∀ j, j<240 ∨ (340≤j ∧ j<1242) → t.ints j=s.ints j) ∧ MachineAffineTranspose.Streams s t ∧
      MachineHaarProject.Ports (panel raw seed m p lo gap) t := by
  let L := cache raw seed m p lo gap
  let P := panel raw seed m p lo gap
  obtain ⟨a,ex,port,data_,keep⟩ := setupExec xs tape s p m raw seed lo gap dim normal input rows
  obtain ⟨t,c,qr_,cap,save,bank⟩ := MachineHaarPhysical.run xs tape a L P g X port
    (fun i=>(congrFun data_.1 _).trans (seeds i)) (fun i j=>(congrFun data_.1 _).trans (points i j))
    (Or.inl le_rfl) (Or.inl (Nat.le_add_right ..))
  have h (j : ℕ) (hj : 1240≤j) := save.frame.regs j (Or.inr (by omega))
  refine ⟨t,_,ex.seq qr_,Nat.add_le_add_left cap _,bank,save.rotation,save.zero,?_,
    fun j hj=>(save.frame.regs j (by omega)).trans (keep _ (by omega)),
    ⟨save.frame.samples.trans data_.2.2.1,save.frame.coins.trans data_.2.2.2.1,save.frame.output.trans data_.2.2.2.2,
      save.frame.inputPos.trans data_.2.1⟩,
    ⟨⟨(h _ (by decide)).trans port.dim,(h _ (by decide)).trans port.seed,(h _ (by decide)).trans port.rotation,
      (h _ (by decide)).trans port.origin⟩,(h _ (by decide)).trans port.input,(h _ (by decide)).trans port.count,
      (h _ (by decide)).trans port.output⟩⟩
  intro j lj hj
  exact (save.memory j lj (Or.inl hj) (Or.inl (by change j<base raw m p+p*p; omega))
    (Or.inl (by change j<base raw m p+p*p+p; omega))).trans (congrFun data_.1 j)

end SeparatedGMM.MachineHaarLayout
