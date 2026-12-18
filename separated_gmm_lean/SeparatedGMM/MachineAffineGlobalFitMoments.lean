import SeparatedGMM.MachineAffineEmpirical

/-! The fixed empirical-moment program acts on the public addresses supplied by
the global cache. Each output may be separated from its input by an arbitrary
gap. The two output ranges are its only writes above scalar scratch. -/
namespace SeparatedGMM.MachineAffineGlobalFitMoments
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineAffineEmpirical MachineAffineTranspose
open MachineAffineColumns MachineAffineCovariance
open scoped BigOperators

private def originPorts : List Assignment := [.copy 300 202,.copy 273 202,.copy 303 201,.const 304 10,
  .const 276 10,.copy 275 203,.copy 274 200,.const 306 0,.copy 277 0]
private def matrixPorts : List Assignment := [.copy 268 202,.copy 269 203,.copy 270 0,.copy 273 202,.copy 274 200,
  .copy 275 204,.const 276 10,.copy 304 203,.const 306 0,.copy 272 0]

theorem execute {d n N} (xs : List Bool) (tape : Tape d n) (s : State) (X : AffineFit.Draws d N)
    (raw tr o M : ℕ) (dim : s.ints 0=d) (hd : 0<d)
    (count : s.ints 200=N) (first : s.ints 201=raw) (dataPtr : s.ints 202=tr)
    (meanPtr : s.ints 203=o) (matPtr : s.ints 204=M)
    (rawLo : 11≤raw) (trLo : 11≤tr) (rawEnd : raw+d≤o) (trEnd : tr+d*N≤o) (meanEnd : o+d≤M)
    (data_ : ∀ j : Fin d,∀ z : Fin N,s.reals (tr+j.val*N+z)=X z j) (weight : s.reals 10=(N:ℝ)⁻¹) :
    ∃ t, Executes xs tape moments s t (momentsCost d N) ∧
      (∀ j : Fin d,t.reals (o+j)=AffineFit.origin X j) ∧
      (∀ i j : Fin d,t.reals (M+i.val*d+j)=AffineFit.covariance X i j) ∧
      (∀ j,9≤j → (j<o ∨ o+d≤j) → (j<M ∨ M+d*d≤j) → t.reals j=s.reals j) ∧
      (∀ j,j<268 → t.ints j=s.ints j) ∧ Streams s t := by
  have Ncap : N≤d*N := by simpa using Nat.mul_le_mul_right N hd
  let O : MachineAffineColumns.Layout N d := ⟨tr,tr,raw,10,10,o,by omega,by omega,by omega,by decide,
    by decide,trEnd,by omega,rawEnd,by omega,by omega⟩
  let a := assigned s originPorts
  have ac : a.ints 277=d := by simpa [a,originPorts,assigned,Assignment.act,setI,write] using dim
  have layout : At O a 0 := by
    constructor
    all_goals simp [O,a,originPorts,assigned,Assignment.act,setI,write,dataPtr,first,meanPtr,count]
  obtain ⟨b,hb,orig,br,bi,bs⟩ := originExec xs tape a X O layout ac data_ weight
  have keep (j : ℕ) (hj : j<268) : b.ints j=s.ints j := by
    rw [bi j (by omega) (by omega) (by omega)]
    have ne (k : ℕ) (lo : 268≤k) : j≠k := by omega
    simp [a,originPorts,assigned,Assignment.act,setI,write,ne]
  let c := assigned b matrixPorts
  let G : Arrays N d := ⟨tr,o,10,M,by omega,by omega,by decide,by omega,by omega,by omega⟩
  have mc : c.ints 272=d := by simpa [c,matrixPorts,assigned,Assignment.act,setI,write,keep] using dim
  have ml : RowAt G c 0 := by
    constructor
    all_goals simp [c,matrixPorts,assigned,Assignment.act,setI,write,keep,G,dataPtr,meanPtr,matPtr,count,dim]
  have col (j : Fin d) (z : Fin N) : c.reals (G.dataBase+j.val*N+z.val)=X z j := by
    have end_ := Nat.mul_le_mul_right N j.isLt
    rw [Nat.succ_mul] at end_
    exact (br _ (by dsimp [G]; omega) (Or.inl (by dsimp [O,G]; have := z.isLt; omega))).trans (data_ j z)
  have wt : c.reals G.weight=(N:ℝ)⁻¹ := (br 10 (by decide) (Or.inl (by dsimp [O]; omega))).trans weight
  obtain ⟨t,ht,mat,tr_,ti,ts⟩ := covarianceExec xs tape c X G ml mc col orig wt
  refine ⟨t,?_,?_,mat,?_,?_,⟨ts.samples.trans bs.samples,ts.coins.trans bs.coins,
    ts.output.trans bs.output,ts.inputPos.trans bs.inputPos⟩⟩
  · convert (assignmentsExec xs tape originPorts s).seq (hb.seq ((assignmentsExec xs tape matrixPorts b).seq ht)) using 1
    change _=8*9+(_+(8*10+_)); unfold momentsCost; omega
  · intro j
    exact (tr_ _ (by omega) (Or.inl (by dsimp [G]; have := j.isLt; omega))).trans (orig j)
  · intro j lo om mm
    exact (tr_ j lo mm).trans (br j lo om)
  · intro j hj
    rw [ti j hj]
    have ne (k : ℕ) (lo : 268≤k) : j≠k := by omega
    simp [c,matrixPorts,assigned,Assignment.act,setI,write,ne,keep j hj]

end SeparatedGMM.MachineAffineGlobalFitMoments
