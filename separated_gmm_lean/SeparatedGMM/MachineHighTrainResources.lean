import SeparatedGMM.MachineHighPhaseResources
import SeparatedGMM.MachineTrainingRowsStage
import SeparatedGMM.MachineTrainingRowsHeader
import SeparatedGMM.MachineGridTraining

/-! Resource bounds for the complete rank selection, Jacobi basis filtering,
coefficient packing, and coefficient-grid loops. All inputs to a bound are
public header values, including upper bounds for active widths and histories. -/
noncomputable section
namespace SeparatedGMM.MachineHighPhaseResources
open MachineJointResources MachineSchedule MachinePublicTape

/-- Replace a single natural subtraction for the width of the zero-padding
by its full destination width. All other costs are the literal packer costs. -/
def packCharge (r h M q : ℕ) :=
  let K := M+1
  let column := 72+((32*(2*q)+104)*h+8)+16+(32*(2*K)+16)
  let write := 48+((column+24)*r+8)+8
  let step := write+72+32*(2*(q+1))
  40*MachinePackedLayer.words r K+48+56+((32*(2*(q+1))+88)*q+8)+(step*q+32)

def stageCharge (r h j N M sweeps : ℕ) :=
  let q := r*h
  let K := M+1
  (40+32*h)*r+32*r+3000+32*q+96*(K+h+1)+
    MachineZeroPlane.cost q+MachineTrainingBatch.per K r j h*N+
    MachineJacobiTraining.cap q 0 0 sweeps+packCharge r h M q+
    100*MachinePackedLayer.words r K+(40+32*h)*r

theorem pack_le {r h M q r' h' M' q' : ℕ} (rr : r≤r') (hh : h≤h') (ww : M≤M') (qq : q≤q') :
    MachinePackedLayer.cost r h M q (2*q) (2*(q+1))≤packCharge r' h' M' q' := by
  have pad : M+1-h≤M'+1 := (Nat.sub_le _ _).trans (Nat.succ_le_succ ww)
  unfold MachinePackedLayer.cost packCharge MachinePackScan.per MachineWriteColumn.cost
    MachinePackColumn.per MachinePackedLayer.words MachinePackScan.size
  dsimp only
  gcongr

theorem stage_le {r h j N M sweeps r' h' j' : ℕ} (z : MachineTrainingStage.Layout)
    (rr : r≤r') (hh : h≤h') (jj : j≤j') :
    MachineTrainingStage.cap z r h j N M sweeps≤stageCharge r' h' j' N M sweeps := by
  have qq := Nat.mul_le_mul rr hh
  have pk := pack_le rr hh (Nat.le_refl M) qq
  have gr := gramMono (Nat.le_refl (M+1)) rr jj hh
  have sol := solverMono qq (Nat.le_refl sweeps)
  unfold MachineTrainingStage.cap stageCharge MachineZeroPlane.cost MachinePackedLayer.words MachinePackScan.size
  dsimp only
  rw [solverAddressFree (r*h) z.A z.U]
  gcongr

def headerArgs (k p r m H levels N tests phase j : ℕ) : Fin 20 → ℕ :=
  ![k,p,r,m,H,levels,N,tests,phase,j,0,0,0,0,0,0,0,0,0,0]
def headerCharge (k p r m H levels N tests phase j : ℕ) :=
  MachineTrainingRowsHeader.charge (headerArgs k p r m H levels N tests phase j)

theorem headerAddressFree {p r m H N} (L : MachineTrainingRowsPorts.Arena p r m H N)
    (k levels tests phase j rot normal : ℕ) :
    MachineTrainingRowsHeader.charge (MachineTrainingRowsHeader.vals L k levels tests phase j rot normal)=
      headerCharge k p r m H levels N tests phase j := by
  unfold headerCharge MachineTrainingRowsHeader.charge MachineTrainingRowsHeader.table
  simp only [costList, Expr.eval, Expr.cost, headerArgs,MachineTrainingRowsHeader.vals,Matrix.cons_val]

def maxHeader (x : Header) := headerCharge x.k x.p x.p x.p (recordCap x) x.plan.n x.plan.N
  x.plan.T x.plan.L x.plan.n

theorem header_le {r m H} (x : Header) (L : MachineTrainingRowsPorts.Arena x.p r m H x.plan.N)
    (phase j rot normal : ℕ) (rr : r≤x.p) (mm : m≤x.p) (hh : H≤recordCap x)
    (ll : phase≤x.plan.L) (jj : j≤x.plan.n) :
    MachineTrainingRowsHeader.charge (MachineTrainingRowsHeader.vals L x.k x.plan.n x.plan.T phase j rot normal)≤maxHeader x := by
  rw [headerAddressFree]
  apply Nat.add_le_add_left
  apply evalMono
  intro i;fin_cases i <;> simp [headerArgs, *]

def fullLevel (x : Header) := maxHeader x+rowCharge x.p x.p x.p (recordCap x) x.plan.N+
  stageCharge x.p x.K x.plan.n x.plan.N x.schedule.width x.schedule.sweeps

theorem fullLevel_le {r m H} (x : Header) (L : MachineTrainingRowsPorts.Arena x.p r m H x.plan.N)
    (z : MachineTrainingStage.Layout) (h j phase rot normal : ℕ) (rr : r≤x.p) (mm : m≤x.p)
    (hh : H≤recordCap x) (aa : h≤x.K) (jj : j≤x.plan.n) (ll : phase≤x.plan.L) :
    MachineTrainingRowsHeader.charge (MachineTrainingRowsHeader.vals L x.k x.plan.n x.plan.T phase j rot normal)+
    MachineTrainingRowsStage.cost L z h j x.schedule.width x.schedule.sweeps ≤ fullLevel x := by
  unfold MachineTrainingRowsStage.cost fullLevel
  rw [rowsAddressFree,Nat.add_assoc]
  exact Nat.add_le_add (header_le x L phase j rot normal rr mm hh ll jj)
    (Nat.add_le_add (rowsMono le_rfl rr mm hh le_rfl) (stage_le z rr aa jj))

section Algebra
attribute [local irreducible] Bounded MachineTensorCell.cost MachineTensorNorm.stepCost MachineBilinearCell.cost
set_option maxRecDepth 5000
local macro "credits" : tactic => `(tactic|
  repeat' first
  | (with_reducible assumption)
  | (with_reducible exact Bounded.numeral _)
  | (with_reducible apply Bounded.addition)
  | (with_reducible apply Bounded.multiplication))
variable {ι : Type*} {g : Gauge ι} {r h j N M sw q : ι→ℕ}

theorem packBounded (rr : Bounded g r) (hh : Bounded g h) (mm : Bounded g M) (qq : Bounded g q) :
    Bounded g (fun x=>packCharge (r x) (h x) (M x) (q x)) := by
  unfold packCharge MachinePackedLayer.words MachinePackScan.size;dsimp only
  credits

theorem stageBounded (rr : Bounded g r) (hh : Bounded g h) (jj : Bounded g j)
    (nn : Bounded g N) (mm : Bounded g M) (ss : Bounded g sw) :
    Bounded g (fun x=>stageCharge (r x) (h x) (j x) (N x) (M x) (sw x)) := by
  have qq := rr.multiplication hh
  have kk := mm.addition (Bounded.numeral 1)
  have pk := packBounded rr hh mm qq
  have gr := gramBounded kk rr jj hh
  have sol := solverBounded qq ss
  unfold stageCharge MachineZeroPlane.cost MachinePackedLayer.words MachinePackScan.size
  dsimp only
  credits

end Algebra

theorem maxHeaderBound : Credit maxHeader := by
  have args : ∀ i, Credit (fun x=>headerArgs x.k x.p x.p x.p (recordCap x) x.plan.n x.plan.N x.plan.T
      x.plan.L x.plan.n i) := by
    intro i
    fin_cases i <;> first | exact kBound | exact pBound | exact savedBound | exact nBound | exact NBound | exact TBound | exact LBound | exact Bounded.numeral 0
  exact (Bounded.numeral 160).addition (Bounded.expression (costList MachineTrainingRowsHeader.table) _ args)

theorem fullLevelBound : Credit fullLevel :=
  (maxHeaderBound.addition (rowsBounded pBound pBound pBound savedBound NBound)).addition
    (stageBounded pBound widthBound nBound NBound (widthBound.of_le (fun _=>Nat.le_succ _)) sweepBound)

def maxStride (x : Header) := MachineScoreGrid.stride x.K x.p x.plan.n
def gridCharge (x : Header) (single : ℕ) := MachineGridTraining.cost x.plan.n (x.plan.J+1) (maxStride x) single

theorem grid_le {X} (x : Header) (M : MachineGroupGraph.Model x.p X) (C D : ℕ)
    (ww : M.width≤x.K) (nn : M.n≤x.plan.n) (jj : M.J≤x.plan.J) (cd : C≤D) :
    MachineGridTraining.cost M.n (M.J+1) M.stride C≤gridCharge x D := by
  have sh := M.shape
  have rr : M.r≤x.p := by omega
  let e : Expr 4 := MachineGridTraining.costExpr (.var 0) (.var 1) (.var 2) (.var 3)
  apply evalMono e (a:=![M.n,M.J+1,M.stride,C]) (b:=![x.plan.n,x.plan.J+1,maxStride x,D])
  intro i;fin_cases i <;> simp [*]
  unfold MachineGroupGraph.Model.stride maxStride MachineScoreGrid.stride
  gcongr

theorem gridBound {f : Header→ℕ} (fb : Credit f) : Credit (fun x=>gridCharge x (f x)) := by
  have stride : Credit maxStride := (Bounded.numeral 2).multiplication
    (((nBound.multiplication widthBound).multiplication pBound).multiplication widthBound)
  let args (x : Header) : Fin 4→ℕ := ![x.plan.n,x.plan.J+1,maxStride x,f x]
  apply Bounded.expression (MachineGridTraining.costExpr (.var 0) (.var 1) (.var 2) (.var 3)) args
  intro i;fin_cases i <;> first | exact nBound | exact JBound.addition (Bounded.numeral 1) | exact stride | exact fb

/-- The extra credit accounts for a single scale's loop driver and ABI setup,
over and above its one actual row writer and full training stage per depth. -/
def fullGrid (x : Header) (extra : ℕ) := gridCharge x (extra+fullLevel x*x.plan.n)

theorem fullGridBound {extra : Header→ℕ} (b : Credit extra) : Credit (fun x=>fullGrid x (extra x)) :=
  gridBound (b.addition (fullLevelBound.multiplication nBound))

end SeparatedGMM.MachineHighPhaseResources
