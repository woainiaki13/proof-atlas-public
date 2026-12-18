import SeparatedGMM.MachineAffineSchedule

/-! The complete empirical affine computation from unmarked observations. This
fixed program computes all of the empirical mean and covariance buffer entries
without consuming a label or random bit. The seed buffer at 30 is preserved. -/
namespace SeparatedGMM.MachineAffineEmpirical
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineSchedule MachineAffineSchedule
open MachineAffineBatch MachineAffineTranspose MachineAffineColumns MachineAffineCovariance

private def rowsSetup : List Assignment := [.copy 280 200,.copy 281 201]
private def transposeSetup : List Assignment :=
  [.copy 286 202,.copy 291 201,.copy 289 0,.copy 287 0,.copy 290 200]
def read := Stmt.seq (assignments rowsSetup) (.seq readRows (.seq (assignments transposeSetup) transpose))
def readCost (D N : ℕ) := (48+36*D)*N + (((56+32*D)*N+56)*D)+72

theorem readExec {d n k N} (xs : List Bool) (tape : Tape d n) (s : State)
    (saved : Stored s d k N) (dim : s.ints 0=d) (nonempty : 0<N) (cap : s.samples+N≤n) :
    ∃ t, Executes xs tape read s t (readCost d N) ∧
      (∀ j : Fin d, ∀ z : Fin N, t.reals (transposed d k N+j.val*N+z.val)=rows tape s.samples N cap z j) ∧
      (∀ j, j < base d k → t.reals j=s.reals j) ∧ (∀ j, j<268 → t.ints j=s.ints j) ∧
      t.samples=s.samples+N ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  let a := assigned s rowsSetup
  have ai (j : ℕ) (hj : j<268) : a.ints j=s.ints j := by
    simp [a,rowsSetup,assigned,Assignment.act,setI,write,show j≠280 by omega,show j≠281 by omega]
  have a281 : a.ints 281=base d k := by simpa [a,rowsSetup,assigned,Assignment.act,setI,write] using saved.raw
  obtain ⟨b,hb,rowData,below,_,_,bi,bs,bc,bo,bp⟩ := readRowsExec xs tape N a
    ((ai 0 (by decide)).trans dim) (by simpa [a,rowsSetup,assigned,Assignment.act,setI,write] using saved.count) cap
  have keep (j : ℕ) (hj : j<268) := (bi j (by omega) (by omega) (by omega)).trans (ai j hj)
  let c := assigned b transposeSetup
  have c286 : c.ints 286=transposed d k N := by
    simpa [c,transposeSetup,assigned,Assignment.act,setI,write,keep] using saved.transposed_
  have c291 : c.ints 291=base d k := by
    simpa [c,transposeSetup,assigned,Assignment.act,setI,write,keep] using saved.raw
  have width : c.ints 287=d := by simpa [c,transposeSetup,assigned,Assignment.act,setI,write,keep] using dim
  have cq : c.ints 289=d := by simpa [c,transposeSetup,assigned,Assignment.act,setI,write,keep] using dim
  have cN : c.ints 290=N := by simpa [c,transposeSetup,assigned,Assignment.act,setI,write,keep] using saved.count
  have bound : c.ints 291+(N-1)*d+d≤c.ints 286 := by
    rw [c291,c286,transposed,Nat.mul_comm d N]
    have eq : (N-1).succ=N := by omega
    rw [Nat.add_assoc,←Nat.succ_mul,eq]
  obtain ⟨t,ht,colData,mem,_,ti,ts⟩ := transposeExec xs tape N d d c cq cN width bound
  refine ⟨t,?_,?_,?_,?_,ts.samples.trans bs,ts.coins.trans bc,ts.output.trans bo,ts.inputPos.trans bp⟩
  · convert (assignmentsExec xs tape rowsSetup s).seq (hb.seq ((assignmentsExec xs tape transposeSetup b).seq ht)) using 1
    change _=8*2+(_+(8*5+_)); unfold readCost; ring
  · intro j z
    rw [←c286,colData j z,c291,←a281]
    exact rowData z j
  · intro j hj
    rw [mem j (Or.inl (by rw [c286,transposed]; omega))]
    exact below j (Or.inl (by rwa [a281]))
  · intro j hj
    rw [ti j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [c,transposeSetup,assigned,Assignment.act,setI,write,show j≠286 by omega,show j≠291 by omega,
      show j≠289 by omega,show j≠287 by omega,show j≠290 by omega,keep j hj]

private def originSetup : List Assignment := [.copy 300 202,.copy 273 202,.copy 303 201,.const 304 10,
  .const 276 10,.copy 275 203,.copy 274 200,.const 306 0,.copy 277 0]
private def covarianceSetup : List Assignment := [.copy 268 202,.copy 269 203,.copy 270 0,.copy 273 202,.copy 274 200,
  .copy 275 204,.const 276 10,.copy 304 203,.const 306 0,.copy 272 0]
def moments := Stmt.seq (assignments originSetup) (.seq (columns .sum)
  (.seq (assignments covarianceSetup) covariance))
def momentsCost (d N : ℕ) := columnsCost .sum N d + MachineAffineCovariance.cost N d + 152

theorem momentsExec {d n k N} (xs : List Bool) (tape : Tape d n) (s : State)
    (saved : Stored s d k N) (dim : s.ints 0=d) (hd : 0<d) (pos : 0<N) (X : AffineFit.Draws d N)
    (data_ : ∀ j : Fin d, ∀ z : Fin N, s.reals (transposed d k N+j.val*N+z.val)=X z j)
    (invN : s.reals 10=(N:ℝ)⁻¹) :
    ∃ t, Executes xs tape moments s t (momentsCost d N) ∧
      (∀ j : Fin d, t.reals (means d k N+j)=AffineFit.origin X j) ∧
      (∀ i j : Fin d, t.reals (cov d k N+i.val*d+j)=AffineFit.covariance X i j) ∧
      (∀ j, 9≤j → j < base d k → t.reals j=s.reals j) ∧
      (∀ j, j<268 → t.ints j=s.ints j) ∧ Streams s t := by
  have baselo : 32≤base d k := by unfold base; omega
  have oD : d≤d*N := by simpa using Nat.mul_le_mul_left d pos
  have oN : N≤d*N := by simpa using Nat.mul_le_mul_right N hd
  let L : Layout N d := ⟨transposed d k N,transposed d k N,base d k,10,10,means d k N,
    by unfold transposed; omega,by unfold transposed; omega,by omega,by decide,by decide,
    by simp [means],by unfold means; omega,by unfold means transposed; omega,
    by unfold means transposed; omega,by unfold means transposed; omega⟩
  let a := assigned s originSetup
  have ac : a.ints 277=d := by simpa [a,originSetup,assigned,Assignment.act,setI,write] using dim
  have layout : At L a 0 := by
    constructor
    all_goals simp [L,a,originSetup,assigned,Assignment.act,setI,write,saved.transposed_,saved.raw,saved.origin,saved.count]
  obtain ⟨b,hb,origin,br,bi,bs⟩ := originExec xs tape a X L layout ac data_ invN
  have keep (j : ℕ) (hj : j<268) : b.ints j=s.ints j := by
    rw [bi j (by omega) (by omega) (by omega)]
    have exc (k : ℕ) (ge : 268≤k) : j≠k := by omega
    simp [a,originSetup,assigned,Assignment.act,setI,write,exc]
  let c := assigned b covarianceSetup
  let M : Arrays N d := ⟨transposed d k N,means d k N,10,cov d k N,
    by unfold transposed; omega,by unfold means transposed; omega,by decide,by unfold cov means; omega,
    by simp [cov],by unfold cov means transposed; omega⟩
  have mc : c.ints 272=d := by simpa [c,covarianceSetup,assigned,Assignment.act,setI,write,keep] using dim
  have ml : RowAt M c 0 := by
    constructor
    all_goals simp [c,covarianceSetup,assigned,Assignment.act,setI,write,keep,M,saved.transposed_,saved.origin,saved.covariance,saved.count,dim]
  have col (j : Fin d) (z : Fin N) : c.reals (M.dataBase+j.val*N+z.val)=X z j := by
    change b.reals _=_
    rw [br _ (by change 9≤transposed d k N+j.val*N+z.val; unfold transposed; omega) (Or.inl ?_)]
    · exact data_ j z
    · change transposed d k N+j.val*N+z.val < means d k N
      have bound := Nat.mul_le_mul_right N j.isLt
      rw [Nat.succ_mul] at bound; unfold means; have := z.isLt; omega
  have wt : c.reals M.weight=(N:ℝ)⁻¹ := by
    change b.reals 10=_
    rw [br _ (by decide) (Or.inl (by change 10 < means d k N; unfold means transposed; omega))]; exact invN
  obtain ⟨t,ht,mat,tr,ti,ts⟩ := covarianceExec xs tape c X M ml mc col origin wt
  refine ⟨t,?_,?_,mat,?_,?_,⟨ts.samples.trans bs.samples,ts.coins.trans bs.coins,ts.output.trans bs.output,
    ts.inputPos.trans bs.inputPos⟩⟩
  · convert (assignmentsExec xs tape originSetup s).seq (hb.seq ((assignmentsExec xs tape covarianceSetup b).seq ht)) using 1
    change _=8*9+(_+(8*10+_)); unfold momentsCost; omega
  · intro j
    rw [tr _ (by unfold means transposed; omega) (Or.inl (by change means d k N+j.val < cov d k N; unfold cov; have := j.isLt; omega))]
    exact origin j
  · intro j lo hi
    rw [tr _ lo (Or.inl (by change j < cov d k N; unfold cov means transposed; omega))]
    change b.reals j=_
    rw [br _ lo (Or.inl (by change j < means d k N; unfold means transposed; omega))]; rfl
  · intro j hj
    rw [ti j hj]
    have exc (k : ℕ) (ge : 268≤k) : j≠k := by omega
    simp [c,covarianceSetup,assigned,Assignment.act,setI,write,exc,keep j hj]
end SeparatedGMM.MachineAffineEmpirical
