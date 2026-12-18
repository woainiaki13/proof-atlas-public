import SeparatedGMM.MachineDimensionDispatch
import SeparatedGMM.MachinePublicPower
import SeparatedGMM.MachineAffineSchedule
import SeparatedGMM.MachinePhysicalOffsets

/-! Public size calculations from the parsed parameters and the computed
header. Every integer polynomial is compiled into the given unary machine
instructions. The high batch's dyadic exponent uses bounded doubling. -/
namespace SeparatedGMM.MachineOuterSizes
open Machine MachineCompiler MachineInput MachineNatural MachineSchedule MachinePublicTape

def input : Fin 6 → Fin 1029 := ![0,1,2,3,1024,1026]
def vars (d k s R p z : ℕ) : Fin 6 → ℕ := ![d,k,s,R,p,z]
def sVar : Fin 5 → Fin 6 := ![0,1,2,3,4]
def lowCount : Expr 6 :=
  let k : Expr 6 := .var 1
  let s : Expr 6 := .var 2
  let p : Expr 6 := .var 4
  let mesh : Expr 6 := .times (.times (.nat 3200) (s.power 2)) (.plus p (.nat 1))
  let mass : Expr 6 := .times (.times (.nat 64) (s.power 2)) (.plus mesh (.nat 1))
  let H : Expr 6 := .plus (.plus (.plus (.nat 2) (.times (.nat 48) s)) (.times (.times (.nat 10000) k) (mass.power 6)))
    (.times (.times (.nat 1000000) k) (.plus p (.nat 1)))
  .times (.times (.nat 3) s) H

def pilotCount : Expr 6 :=
  let h : Expr 6 := .times (.times (.nat 1000000) (.var 1)) (.plus (.plus (.var 4) (.var 2)) (.nat 1))
  .times (.times (.nat 2) (.var 2)) h

def expressions : List (Expr 6) :=
  let n : Expr 6 := .times (.nat 1024) (.var 5)
  [n,.times (.nat PhaseBudget.aspect) n,
   .times (.times (.nat 8) (.var 2)) (.plus (.var 4) n),
   .times (.nat (TrainingSchedule.sweepExponent PhaseBudget.aspect 1+4+1)) n,
   reindex sVar MachineAffineSchedule.batchCount,pilotCount,lowCount,
   .times (.var 0) (.var 4),.times (.var 4) (.var 4),.times (.nat 6800) (.var 1),.nat 4]

def rawCode := compileList 1030 (expressions.map (reindex input))
def batchCode := MachinePublicPower.cmd 1033 1041 830 831
def quarterCode := Stmt.seq (MachinePublicNat.copyI 823 1040) (.seq (MachinePublicNat.divide 1024 823) (MachinePublicNat.copyI 1042 827))

/-- Polynomial expression cost does not depend on unrelated register contents. -/
private theorem reCost {v w : ℕ} (f : Fin v → Fin w) (e : Expr v) :
    (reindex f e).cost = reindex f e.cost := by
  induction e <;> simp_all [reindex,Expr.cost]

private theorem listCost {v w : ℕ} (f : Fin v → Fin w) (es : List (Expr v)) :
    costList (es.map (reindex f)) = reindex f (costList es) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [costList,reindex,reCost,ih]

structure Public (u : State) (d k s R p z : ℕ) : Prop where
  n : u.ints 1030=PhaseBudget.depth z
  an : u.ints 1031=PhaseBudget.aspect*PhaseBudget.depth z
  T : u.ints 1032=PhaseBudget.panel s p z
  exponent : u.ints 1033=(TrainingSchedule.sweepExponent PhaseBudget.aspect 1+4+1)*PhaseBudget.depth z
  affine : u.ints 1034=AffineSampling.sampleSize k d s R
  pilot : u.ints 1035=BasinInitialization.pilotSize k s p
  low : u.ints 1036=LowInitializer.sampleCount k p s
  sketch : u.ints 1037=d*p
  qr : u.ints 1038=p*p
  pilotPairs : u.ints 1039=6800*k
  four : u.ints 1040=4

theorem rawExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k S R p z : ℕ)
    (regs : ∀ i : Fin 6, s.ints (input i) = vars d k S R p z i) :
    ∃ t, Executes xs tape rawCode s t ((costList expressions).eval (vars d k S R p z)) ∧ Public t d k S R p z ∧
      (∀ j<1030,t.ints j=s.ints j) ∧ SameData s t := by
  let x := vars d k S R p z
  obtain ⟨t,et,values,keep,data_⟩ := compileListExec xs tape (expressions.map (reindex input)) 1030
    (by decide) (fun i => s.ints i) s (fun _=>rfl)
  have eq : (fun i : Fin 6 => s.ints (input i))=x := funext regs
  rw [listCost,evalReindex,eq] at et
  have val (i : Fin 11) : t.ints (1030+i.val)=(expressions.get i).eval x := by
    have h := values (show Fin (expressions.map (reindex input)).length from ⟨i.val,by simpa only [List.length_map] using i.isLt⟩)
    simpa only [List.get_eq_getElem,List.getElem_map,evalReindex,eq] using h
  refine ⟨t,et,?_,keep,data_⟩
  constructor
  · exact val 0
  · exact val 1
  · exact val 2
  · exact val 3
  · have v := val 4
    change t.ints 1034=(reindex sVar MachineAffineSchedule.batchCount).eval x at v
    rw [evalReindex,MachineAffineSchedule.countEq] at v; exact v
  · simpa only [x,vars,expressions,pilotCount,Expr.eval,BasinInitialization.pilotSize,BasinInitialization.groupSize] using val 5
  · simpa [x,vars,expressions,lowCount,Expr.eval,LowInitializer.sampleCount,LowInitializer.threshold,
      LowEmpirical.massDen,LowGaussianAnnulus.meshCount] using val 6
  · exact val 7
  · exact val 8
  · exact val 9
  · exact val 10

theorem batchExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (z : ℕ)
    (ex : s.ints 1033=(TrainingSchedule.sweepExponent PhaseBudget.aspect 1+4+1)*PhaseBudget.depth z) :
    ∃ t c, Executes xs tape batchCode s t c ∧ c≤(40+32*PhaseBudget.batch z)*s.ints 1033+24 ∧
      t.ints 1041=PhaseBudget.batch z ∧ (∀ j,j≠1041→j≠830→j≠831→t.ints j=s.ints j) ∧ SameData s t := by
  have eq : 2^(s.ints 1033)=PhaseBudget.batch z := by rw [ex]; rfl
  simpa only [eq] using MachinePublicPower.exec xs tape 1033 1041 830 831 (by decide) (by decide) (by decide) s

theorem quarterExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (p : ℕ)
    (rp : s.ints 1024=p) (four : s.ints 1040=4) :
    ∃ t c, Executes xs tape quarterCode s t c ∧ c≤(32*(4+p)+120)*(p+1)+80 ∧ t.ints 1042=p/4 ∧
      (∀ j,828<j→j≠1042→t.ints j=s.ints j) ∧ SameData s t := by
  let u := MachineInput.setI s 823 (s.ints 1040)
  have eu : Executes xs tape (MachinePublicNat.copyI 823 1040) s u 8 := .prim rfl
  have up : u.ints 1024=p := by simpa [u,MachineInput.setI,Machine.write] using rp
  have uf : u.ints 823=4 := by simp [u,MachineInput.setI,Machine.write,four]
  obtain ⟨v,c,ev,bnd,vq,_,vi,dat⟩ := MachinePublicNat.divExec xs tape 1024 823 (by decide) u
  let t := MachineInput.setI v 1042 (v.ints 827)
  have et : Executes xs tape (MachinePublicNat.copyI 1042 827) v t 8 := .prim rfl
  rw [up,uf] at bnd vq
  refine ⟨t,_,eu.seq (ev.seq et),by omega,by simpa [t,MachineInput.setI,Machine.write] using vq,?_,dat⟩
  intro j hj h2
  simp [t,MachineInput.setI,Machine.write,h2,vi j (by omega) (by omega) (by omega) (by omega),u,show j≠823 by omega]

end SeparatedGMM.MachineOuterSizes
