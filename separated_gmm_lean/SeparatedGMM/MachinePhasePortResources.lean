import SeparatedGMM.MachinePhaseLayoutHeader
import SeparatedGMM.MachineHighPhaseResources

/-! A polynomial charge for all of the register bindings that set up one
adaptively chosen phase, independently of the absolute locations of its banks. -/
noncomputable section
namespace SeparatedGMM.MachinePhasePortResources
open MachinePhaseLayout MachineHighPhaseResources MachineJointResources
open MachineSchedule

def capped (x : Header) : Sizes ℕ :=
  ⟨x.k,x.p,x.p,x.p,x.plan.n,x.plan.N,x.plan.T,x.plan.J,x.plan.L,x.K,
    x.schedule.sweeps,x.plan.L,recordCap x,0,0,0,0⟩

def charge (x : Header) := Ports.headerCost.eval (Ports.values (capped x))

private def numeric : Expr 17→Bool
  | .nat _ => true
  | .var i => decide (i.val<13)
  | .plus a b | .times a b => numeric a && numeric b

private theorem samePrice (e : Expr 17) (n : numeric e=true) (u v : Fin 17→ℕ)
    (same : ∀ i,i.val<13 → u i=v i) : e.eval u=e.eval v := by
  induction e with
  | nat _ => rfl
  | var i => exact same i (of_decide_eq_true n)
  | plus a b ha hb =>
    obtain ⟨sa,sb⟩:=Bool.and_eq_true_iff.mp n
    exact congrArg₂ Nat.add (ha sa) (hb sb)
  | times a b ha hb =>
    obtain ⟨sa,sb⟩:=Bool.and_eq_true_iff.mp n
    exact congrArg₂ Nat.mul (ha sa) (hb sb)

set_option maxRecDepth 16000 in
private theorem numerical : numeric Ports.headerCost=true := by decide +kernel

private theorem consAgree {n j : ℕ} {x : ℕ} {a b : Fin n → ℕ}
    (h : ∀ i : Fin n,i.val<j → a i=b i) :
    ∀ i : Fin (n+1),i.val<j+1 → Matrix.vecCons x a i=Matrix.vecCons x b i :=
  Fin.cases (fun _=>rfl) (fun i hi=>h i (Nat.lt_of_succ_lt_succ hi))

private theorem numericOperands (a : Sizes ℕ) : ∀ i : Fin 17, i.val<13 →
    Ports.values a i=Ports.values {a with past:=0,rot:=0,raw:=0,normal:=0} i := by
  unfold Ports.values
  iterate 13 apply consAgree
  intro i hi
  exact (Nat.not_lt_zero _ hi).elim

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16000 in
theorem addressFree (a : Sizes ℕ) : Ports.headerCost.eval (Ports.values a)=
    Ports.headerCost.eval (Ports.values {a with past:=0,rot:=0,raw:=0,normal:=0}) :=
  samePrice Ports.headerCost numerical (Ports.values a)
    (Ports.values {a with past:=0,rot:=0,raw:=0,normal:=0}) (numericOperands a)

theorem portBound : Credit charge := by
  apply Bounded.expression Ports.headerCost (fun x=>Ports.values (capped x))
  intro i
  fin_cases i
  exacts [kBound,pBound,pBound,pBound,nBound,NBound,TBound,JBound,LBound,widthBound,
    sweepBound,LBound,savedBound,Bounded.numeral 0,Bounded.numeral 0,Bounded.numeral 0,Bounded.numeral 0]

private theorem consLe {n : ℕ} {x y : ℕ} {a b : Fin n → ℕ}
    (head : x≤y) (tail : ∀ i,a i≤b i) :
    ∀ i : Fin (n+1), Matrix.vecCons x a i≤Matrix.vecCons y b i :=
  Fin.cases head tail

/-- The actual layout may use any phase and history count admitted by the
outer schedule. No hypothesis bounds the value of a memory address. -/
theorem charge_le (x : Header) (a : Sizes ℕ) (hk : a.k=x.k) (hp : a.p=x.p)
    (hr : a.r≤x.p) (hm : a.m≤x.p) (hn : a.levels=x.plan.n) (hN : a.N=x.plan.N)
    (hT : a.T=x.plan.T) (hJ : a.J=x.plan.J) (hL : a.last≤x.plan.L)
    (hM : a.M≤x.K) (hw : a.sweeps=x.schedule.sweeps) (hj : a.phase≤x.plan.L)
    (hs : a.H≤recordCap x) : Ports.headerCost.eval (Ports.values a)≤charge x := by
  refine (addressFree a).le.trans ?_
  apply evalMono Ports.headerCost (a:=Ports.values {a with past:=0,rot:=0,raw:=0,normal:=0}) (b:=Ports.values (capped x))
  exact (consLe hk.le (consLe hp.le (consLe hr (consLe hm (consLe hn.le (consLe hN.le (consLe hT.le (consLe hJ.le (consLe hL (consLe hM (consLe hw.le (consLe hj (consLe hs (consLe le_rfl (consLe le_rfl (consLe le_rfl (consLe le_rfl (fun i=>Fin.elim0 i))))))))))))))))))

end SeparatedGMM.MachinePhasePortResources
