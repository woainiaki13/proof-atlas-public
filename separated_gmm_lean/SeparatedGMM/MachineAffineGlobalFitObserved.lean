import SeparatedGMM.MachineAffineGlobalFitLayout
import SeparatedGMM.MachineBasinRegisters

/-! Transpose only the cached empirical fit rows and form their physical
mean and covariance. The cached Gaussian panel and other observations remain
available for subsequent stages. -/
namespace SeparatedGMM.MachineAffineGlobalFit
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineAffineTranspose

def reciprocal := Stmt.seq (MachineCast.cast 194 10) (.seq (assignments [.const 307 10,.const 308 9])
  (.prim (.div 307 308 307) rfl))

private theorem reciprocalExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (N : ℕ)
    (count : s.ints 194=N) (pos : 0<N) :
    ∃ t, Executes xs tape reciprocal s t (32*N+72) ∧ t.reals 10=(N:ℝ)⁻¹ ∧
      (∀ j,10<j → t.reals j=s.reals j) ∧
      (∀ j,j<49 ∨ (51<j ∧ j<307) ∨ 308<j → t.ints j=s.ints j) ∧ Streams s t := by
  obtain ⟨a,ha,den,one,_,mem,sc,bc,out⟩ := MachineCast.castExec xs tape s 194 10 (by decide)
  rw [count] at ha den
  let b := assigned a [.const 307 10,.const 308 9]
  let t := setR b 307 (realReg b 308/realReg b 307)
  have ne : b.reals (b.ints 307)≠0 := by change a.reals 10≠0; rw [den]; exact_mod_cast pos.ne'
  have ht : Executes xs tape (.prim (.div 307 308 307) rfl) b t 8 := by
    apply Executes.prim; simp [step,place,t,setR,realReg,ne]
  have run : Executes xs tape reciprocal s t (32*N+72) := by
    convert ha.seq ((assignmentsExec xs tape [.const 307 10,.const 308 9] a).seq ht) using 1
  refine ⟨t,run,?_,?_,?_,⟨sc,bc,out,MachineAffineFrame.inputPos run (by decide)⟩⟩
  · change write a.reals 10 (a.reals 9/a.reals 10) 10=_
    simp [write,one,den]
  · intro j hj
    change write a.reals 10 _ j=_
    simp [write,show j≠10 by omega,mem j (by omega) (by omega)]
  · intro j hj
    exact MachineBasinRegisters.intsKeep run (keep:=fun z=>decide (z<49 ∨ (51<z ∧ z<307) ∨ 308<z))
      (by decide) (by simpa using hj)

def empiricalPorts : List Assignment :=
  [.copy 291 185,.copy 286 187,.copy 289 0,.copy 290 194,.copy 287 0]
def momentPorts : List Assignment :=
  [.copy 200 194,.copy 201 185,.copy 202 187,.copy 203 188,.copy 204 189]
def observed := Stmt.seq reciprocal (.seq (assignments empiricalPorts) (.seq transpose
  (.seq (assignments momentPorts) MachineAffineEmpirical.moments)))
def observedCost (d N : ℕ) := 32*N+72+(40+(((56+32*d)*N+56)*d+8+(40+MachineAffineEmpirical.momentsCost d N)))

theorem observedExec {d n p N m} (xs : List Bool) (tape : Tape d n) (s : State) (L : Layout d p N)
    (P : Ports L s m) (X : AffineFit.Draws d N) (hd : 0<d) (pos : 0<N) (dim : s.ints 0=d)
    (raw : ∀ z : Fin N,∀ j : Fin d,s.reals (L.raw+z.val*d+j)=X z j) :
    ∃ t, Executes xs tape observed s t (observedCost d N) ∧
      (∀ j : Fin d,t.reals (L.origin+j)=AffineFit.origin X j) ∧
      MachineAffinePower.inMatrix t L.cov (AffineFit.covariance X) ∧
      (∀ j,10<j → j<L.heap → t.reals j=s.reals j) ∧ Ports L t m ∧
      (∀ j : Fin 7,t.ints j=s.ints j) ∧ Streams s t := by
  obtain ⟨a,ha,wt,am,ai,as_⟩ := reciprocalExec xs tape s N P.count pos
  have ap := P.transfer (fun j hj=>ai j (by omega))
  let b := assigned a empiricalPorts
  have br : b.ints 291=L.raw := ap.raw
  have bt : b.ints 286=L.tran := ap.tran
  have bd : b.ints 289=d := (ai 0 (by decide)).trans dim
  have bn : b.ints 290=N := ap.count
  have bw : b.ints 287=d := (ai 0 (by decide)).trans dim
  have rawEnd := L.rawEnd
  have heap := L.heapEnd
  have tran := L.tranEnd
  have orig := L.originEnd
  have low := L.rawLo
  have edge : (N-1)*d+d=N*d := by rw [←Nat.succ_mul,show (N-1).succ=N by omega]
  obtain ⟨c,hc,vals,cm,_,ci,cs⟩ := transposeExec xs tape N d d b bd bn bw (by rw [br,bt,Nat.add_assoc,edge]; omega)
  let e := assigned c momentPorts
  have fixed (z : ℕ) (hz : z<7 ∨ (185≤z ∧ z<198)) : e.ints z=s.ints z := by
    have ne (r : ℕ) (lo : 200≤r) (hi : r≤291) : z≠r := by omega
    have ci' := ci z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [e,b,momentPorts,empiricalPorts,assigned,Assignment.act,setI,write,ne,ci',ai z (by omega)]
  have port (z : ℕ) (hz : 185≤z ∧ z≤194) : c.ints z=s.ints z := by
    rw [ci z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have ne (r : ℕ) (lo : 286≤r) (hi : r≤291) : z≠r := by omega
    simp [b,empiricalPorts,assigned,Assignment.act,setI,write,ne,ai z (by omega)]
  have trData (j : Fin d) (z : Fin N) : e.reals (L.tran+j.val*N+z)=X z j := by
    change c.reals _=_
    rw [←bt,vals,br]; exact (am _ (by omega)).trans (raw z j)
  have w : e.reals 10=(N:ℝ)⁻¹ := (cm _ (Or.inl (by rw [bt]; omega))).trans wt
  have rawd : d≤N*d := by simpa using Nat.mul_le_mul_right d pos
  obtain ⟨t,ht,oo,mm,tm,ti,ts⟩ := MachineAffineGlobalFitMoments.execute xs tape e X L.raw L.tran L.origin L.cov
    ((fixed 0 (Or.inl (by decide))).trans dim) hd ((port _ (by decide)).trans P.count)
    ((port _ (by decide)).trans P.raw) ((port _ (by decide)).trans P.tran)
    ((port _ (by decide)).trans P.origin) ((port _ (by decide)).trans P.cov)
    (by omega) (by omega) (by omega) tran orig trData w
  have run : Executes xs tape observed s t (observedCost d N) := ha.seq ((assignmentsExec xs tape empiricalPorts a).seq
    (hc.seq ((assignmentsExec xs tape momentPorts c).seq ht)))
  refine ⟨t,run,oo,mm,?_,P.transfer ?_,fun j=>(ti j (by omega)).trans (fixed j (Or.inl (by omega))),
    ⟨ts.samples.trans (cs.samples.trans as_.samples),ts.coins.trans (cs.coins.trans as_.coins),
      ts.output.trans (cs.output.trans as_.output),ts.inputPos.trans (cs.inputPos.trans as_.inputPos)⟩⟩
  · intro j lo hi
    exact (tm j (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans
      ((cm j (Or.inl (by rw [bt]; omega))).trans (am j lo))
  · intro j hj
    rcases hj with hj|rfl
    · exact (ti j (by omega)).trans (fixed j (Or.inr (by omega)))
    · exact MachineUpperFrame.keep run (bound:=1024) (by decide) (by decide)

end SeparatedGMM.MachineAffineGlobalFit
