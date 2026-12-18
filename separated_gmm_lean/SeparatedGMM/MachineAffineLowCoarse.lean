import SeparatedGMM.MachineAffineLowRAMCost
import SeparatedGMM.MachineOuterInitializer

/-! The cached low learner discharges the full numerical middle stage of the
outer initialization machine whenever the public dimension test chooses low. -/
noncomputable section
namespace SeparatedGMM.MachineAffineLowCoarse
open Machine MachineCompiler MachineAffineGlobalFit MachineAffineLowCached MachineAffineLowRAMCost
open ProjectedCoarse MachineOuterInitializer MachineOuterResources

def cap (k d sc R : ℕ) (hk : 3≤k) (ks : k≤sc) (hr : 1≤R) :=
  let A := stage k (min d k) sc R hk ks hr
  let B := FullInitialization.prefixLayout k d sc R A
  MachineAffineLowRAMCost.total.eval (MachineAffineGlobalFit.args d k sc R 0 B.raw B.scalars)

private def ignores {v} (j : Fin v) : MachineSchedule.Expr v → Bool
  | .nat _ => true
  | .var i => decide (i≠j)
  | .plus a b | .times a b => ignores j a && ignores j b

private theorem agree {v} (e : MachineSchedule.Expr v) (x y : Fin v → ℕ) (j : Fin v)
    (away : ignores j e) (h : ∀ i,i≠j → x i=y i) : e.eval x=e.eval y := by
  induction e with
  | nat => rfl
  | var i => exact h i (of_decide_eq_true away)
  | plus a b ha hb => exact congrArg₂ Nat.add (ha (Bool.and_eq_true_iff.mp away).1) (hb (Bool.and_eq_true_iff.mp away).2)
  | times a b ha hb => exact congrArg₂ Nat.mul (ha (Bool.and_eq_true_iff.mp away).1) (hb (Bool.and_eq_true_iff.mp away).2)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem noAux : ignores 4 MachineAffineLowRAMCost.total := by decide

/-- The common fitted-plane cost ignores the auxiliary accuracy word on both branches. -/
theorem fitIndependent (d k sc R aux raw normals : ℕ) :
    publicCost.eval (MachineAffineGlobalFit.args d k sc R aux raw normals)=
      publicCost.eval (MachineAffineGlobalFit.args d k sc R 0 raw normals) := by
  have skip : ignores 4 publicCost := (Bool.and_eq_true_iff.mp noAux).1
  apply agree _ _ _ 4 skip
  intro i hi; fin_cases i <;> first | rfl | exact (hi rfl).elim

private theorem independent (d k sc R aux raw normals : ℕ) :
    MachineAffineLowRAMCost.total.eval (MachineAffineGlobalFit.args d k sc R aux raw normals)=
      MachineAffineLowRAMCost.total.eval (MachineAffineGlobalFit.args d k sc R 0 raw normals) := by
  apply agree _ _ _ 4 noAux
  intro i hi; fin_cases i <;> first | rfl | exact (hi rfl).elim

theorem coarseLow {k d sc R n} (xs : List Bool) (tape : Tape d n) (hk : 3≤k) (hd : 0<d) (ks : k≤sc) (hr : 1≤R)
    (low : ¬high (min d k) sc R) :
    Coarse hk ks hr xs tape MachineAffineLowCached.code (cap k d sc R hk ks hr) := by
  intro s ready
  let f := stage k (min d k) sc R hk ks hr
  let B := FullInitialization.prefixLayout k d sc R f
  have branch : f=lowStage k (min d k) sc := dif_neg low
  have reg (i : Fin 7) : s.ints i=MachineAffineGlobalFit.args d k sc R (s.ints 4) B.raw B.scalars i := by
    fin_cases i
    exacts [ready.d_,ready.k_,ready.s_,ready.R_,rfl,ready.raw,ready.normal]
  obtain ⟨t,c,ex,lim,buf,_,regs,st⟩ := MachineAffineLowCached.execute xs tape s k sc R (s.ints 4) f branch
    (by omega) hd (by omega) hr reg ready.public_.dims
  have bound := Nat.add_le_add_left (enough d k sc R (s.ints 4) B.raw B.scalars)
    (publicCost.eval (MachineAffineGlobalFit.args d k sc R (s.ints 4) B.raw B.scalars))
  exact ⟨t,c,ex,(lim.trans bound).trans_eq (independent ..),buf,fun i hi=>regs i (Or.inl (by omega)),
    regs _ (Or.inr (by decide)),regs _ (Or.inr (by decide)),⟨st.samples,st.coins,st.output,st.inputPos⟩⟩

theorem bound : Poly (fun x=>cap x.k x.d x.s x.R x.hk x.ks x.hr) :=
  totalBound.of_le (fun x=>(independent x.d x.k x.s x.R x.t (prefixRaw x) (prefixScalars x)).symm.le)
end SeparatedGMM.MachineAffineLowCoarse
