import SeparatedGMM.MachineAffineColumns

/-! Compute the full centered empirical covariance of the observed batch, as a
row-major matrix consumed by the power sketch. The two loops reuse one sample
column at a time. -/
namespace SeparatedGMM.MachineAffineCovariance
open Machine MachineCompiler MachineInput MachineOutput MachineNatural MachineGaussianBatch
open MachineAffineScan MachineAffineMoments MachineAffineColumns MachineAffineTranspose
open scoped BigOperators

private def setup : List Assignment := [.copy 300 268,.copy 303 269,.copy 277 270]
def row := Stmt.seq (assignments setup) (.seq (columns .centeredProduct)
  (.seq (add 273 274 271) (inc 304)))
def covariance := countdown 272 row
def cost (N d : ℕ) := (columnsCost .centeredProduct N d+32*N+72)*d+8

structure Arrays (N d : ℕ) where
  dataBase : ℕ
  means : ℕ
  weight : ℕ
  dst : ℕ
  dataLo : 9≤dataBase
  meansLo : 9≤means
  weightLo : 9≤weight
  dataEnd : dataBase+d*N≤dst
  meansEnd : means+d≤dst
  weightEnd : weight<dst

structure RowAt {N d} (L : Arrays N d) (s : State) (i : ℕ) : Prop where
  source : s.ints 268=L.dataBase
  means : s.ints 269=L.means
  dim : s.ints 270=d
  fixedData : s.ints 273=L.dataBase+i*N
  size : s.ints 274=N
  dst : s.ints 275=L.dst+i*d
  weight : s.ints 276=L.weight
  fixedCenter : s.ints 304=L.means+i
  acc : s.ints 306=0

theorem originExec {d n N} (xs : List Bool) (tape : Tape d n) (s : State)
    (X : AffineFit.Draws d N) (L : Layout N d) (layout : At L s 0) (count : s.ints 277=d)
    (data_ : ∀ j : Fin d, ∀ z : Fin N, s.reals (L.dataBase+j.val*N+z.val)=X z j)
    (weight : s.reals L.weight=(N:ℝ)⁻¹) :
    ∃ t, Executes xs tape (columns .sum) s t (columnsCost .sum N d) ∧
      (∀ j : Fin d, t.reals (L.dst+j)=AffineFit.origin X j) ∧
      (∀ j, 9≤j → (j<L.dst ∨ L.dst+d≤j) → t.reals j=s.reals j) ∧
      (∀ j, j<300 → j≠275 → j≠277 → t.ints j=s.ints j) ∧ Streams s t := by
  obtain ⟨t,ex,_,res,mem,regs,st⟩ := columnsExec xs tape .sum L s layout count
  refine ⟨t,ex,fun j=>?_,mem,regs,st⟩
  rw [res j]
  simp [result,Kernel.term,data_,weight,AffineFit.origin]
  ring

theorem covarianceExec {d n N} (xs : List Bool) (tape : Tape d n) (s : State)
    (X : AffineFit.Draws d N) (L : Arrays N d) (layout : RowAt L s 0) (count : s.ints 272=d)
    (data_ : ∀ j : Fin d, ∀ z : Fin N, s.reals (L.dataBase+j.val*N+z.val)=X z j)
    (means : ∀ j : Fin d, s.reals (L.means+j)=AffineFit.origin X j)
    (weight : s.reals L.weight=(N:ℝ)⁻¹) :
    ∃ t, Executes xs tape covariance s t (cost N d) ∧
      (∀ i j : Fin d, t.reals (L.dst+i.val*d+j)=AffineFit.covariance X i j) ∧
      (∀ j, 9≤j → (j<L.dst ∨ L.dst+d*d≤j) → t.reals j=s.reals j) ∧
      (∀ j, j<268 → t.ints j=s.ints j) ∧ Streams s t := by
  let inv (i : ℕ) (u : State) := RowAt L u i ∧
    (∀ z : Fin d, z.val < i → ∀ j : Fin d, u.reals (L.dst+z.val*d+j)=AffineFit.covariance X z j) ∧
    (∀ j, 9≤j → (j<L.dst ∨ L.dst+i*d≤j) → u.reals j=s.reals j) ∧
    (∀ j, j<268 → u.ints j=s.ints j) ∧ Streams s u
  have init : inv 0 s := ⟨layout,by simp,fun _ _ _=>rfl,fun _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  have each (i : ℕ) (hi : i<d) (u : State) (ok : inv i u) (_ : u.ints 272=d-i) :
      ∃ t, Executes xs tape row (setI u 272 (d-(i+1))) t (columnsCost .centeredProduct N d+32*N+48) ∧
        inv (i+1) t ∧ t.ints 272=d-(i+1) := by
    obtain ⟨up,previous,bank,int_,us⟩ := ok
    have mult : i*N+N≤d*N := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right N hi
    let l : Layout N d := ⟨L.dataBase,L.dataBase+i*N,L.means,L.means+i,L.weight,L.dst+i*d,
      L.dataLo,by have := L.dataLo; omega,L.meansLo,by have := L.meansLo; omega,L.weightLo,
      by have := L.dataEnd; omega,by have := L.dataEnd; omega,by have := L.meansEnd; omega,
      by have := L.meansEnd; omega,by have := L.weightEnd; omega⟩
    let a := setI u 272 (d-(i+1))
    let b := assigned a setup
    have bi (j : ℕ) (h₁ : j≠300) (h₂ : j≠303) (h₃ : j≠277) (h₄ : j≠272) :
        b.ints j=u.ints j := by simp [b,a,setup,assigned,Assignment.act,setI,write,h₁,h₂,h₃,h₄]
    have bcnt : b.ints 277=d := by simpa [b,a,setup,assigned,Assignment.act,setI,write] using up.dim
    have bp : At l b 0 := by
      constructor
      · simpa [b,a,setup,assigned,Assignment.act,setI,write,l] using up.source
      · exact (bi 273 (by decide) (by decide) (by decide) (by decide)).trans up.fixedData
      · simpa [b,a,setup,assigned,Assignment.act,setI,write,l] using up.means
      · exact (bi 304 (by decide) (by decide) (by decide) (by decide)).trans up.fixedCenter
      · exact (bi 276 (by decide) (by decide) (by decide) (by decide)).trans up.weight
      · simpa [l,bi] using up.dst
      · exact (bi 274 (by decide) (by decide) (by decide) (by decide)).trans up.size
      · exact (bi 306 (by decide) (by decide) (by decide) (by decide)).trans up.acc
    obtain ⟨c,hc,cp,result_,range,ci,cs⟩ := columnsExec xs tape .centeredProduct l b bp bcnt
    obtain ⟨e,he,ef,ei,ed⟩ := addExec xs tape 273 274 271 c (by decide)
    rw [cp.size] at he ef
    let t := setI e 304 (e.ints 304+1)
    have ht : Executes xs tape (inc 304) e t 8 := .prim rfl
    have keep (j : ℕ) (lim : j<300) (h₁ : j≠271) (h₂ : j≠272) (h₃ : j≠273)
        (h₄ : j≠275) (h₅ : j≠277) : t.ints j=u.ints j := by
      simp [t,setI,write,show j≠304 by omega,ei j h₁ h₃,ci j lim h₄ h₅,bi j (by omega) (by omega) h₅ h₂]
    have resultRow (j : Fin d) : t.reals (L.dst+i*d+j)=AffineFit.covariance X ⟨i,hi⟩ j := by
      change e.reals (l.dst+j)=_
      rw [ed.1,result_ j]
      unfold result Kernel.term
      have originC (k : Fin d) : u.reals (L.means+k)=AffineFit.origin X k :=
        (bank _ (by have := L.meansLo; omega) (Or.inl (by have := L.meansEnd; have := k.isLt; omega))).trans (means k)
      have datum (k : Fin d) (z : Fin N) : u.reals (L.dataBase+k.val*N+z.val)=X z k := by
        apply (bank _ (by have := L.dataLo; omega) (Or.inl ?_)).trans (data_ k z)
        have cap := Nat.mul_le_mul_right N k.isLt
        rw [Nat.succ_mul] at cap
        have := L.dataEnd; have := z.isLt; omega
      have wt : u.reals L.weight=(N:ℝ)⁻¹ := (bank _ L.weightLo (Or.inl L.weightEnd)).trans weight
      have byIndex (z : Fin N) : u.reals (L.dataBase+i*N+z.val)=X z ⟨i,hi⟩ := datum ⟨i,hi⟩ z
      have centerI : u.reals (L.means+i)=AffineFit.origin X ⟨i,hi⟩ := originC ⟨i,hi⟩
      simp [l,b,a,setup,assigned,Assignment.act,setI,datum,byIndex,originC,centerI,wt,
        AffineFit.covariance,Matrix.sum_apply,Matrix.vecMulVec_apply]
      rw [mul_comm]
      congr 1
      apply Finset.sum_congr rfl; intro z _; ring
    have newAt : RowAt L t (i+1) := by
      refine ⟨(keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans up.source,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans up.means,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans up.dim,?_,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans up.size,?_,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans up.weight,?_,?_⟩
      · simp +arith [t,setI,write,ef,cp.fixed_,l,Nat.add_mul]
      · simp +arith [t,setI,write,ei 275 (by decide) (by decide),cp.dst,l,Nat.add_mul]
      · simp +arith [t,setI,write,ei 304 (by decide) (by decide),cp.fixedCenter,l]
      · simp [t,setI,write,ei 306 (by decide) (by decide),cp.accum]
    refine ⟨t,?_,⟨newAt,?_,?_,fun j hj=>(keep j (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (int_ j hj),⟨ed.2.2.1.trans (cs.samples.trans us.samples),ed.2.2.2.1.trans
      (cs.coins.trans us.coins),ed.2.2.2.2.trans (cs.output.trans us.output),ed.2.1.trans (cs.inputPos.trans us.inputPos)⟩⟩,?_⟩
    · convert (assignmentsExec xs tape setup a).seq (hc.seq (he.seq ht)) using 1
      change _=8*3+(_+(_+8)); omega
    · intro z hz j
      by_cases eq : z.val=i
      · simpa [show z=(⟨i,hi⟩ : Fin d) from Fin.ext eq] using resultRow j
      have prior := previous z (by omega) j
      change e.reals _=_
      rw [ed.1,range _ (by have := L.weightLo; have := L.weightEnd; omega) (Or.inl ?_)]
      · exact prior
      · change L.dst+z.val*d+j.val < L.dst+i*d
        have sz := Nat.mul_le_mul_right d (show z.val+1 ≤ i by omega)
        rw [Nat.succ_mul] at sz
        have := j.isLt; omega
    · intro j lo bound
      change e.reals _=_
      rw [ed.1,range _ lo (by change j<L.dst+i*d ∨ L.dst+i*d+d≤j; simp only [Nat.succ_mul] at bound; omega)]
      exact bank j lo (by simp only [Nat.succ_mul] at bound; omega)
    · simp [t,setI,write,ei 272 (by decide) (by decide),ci 272 (by decide) (by decide) (by decide),
        b,a,setup,assigned,Assignment.act]
  obtain ⟨t,ht,finish,_⟩ := MachineLoop.invariant xs tape row 272 d (columnsCost .centeredProduct N d+32*N+48)
    inv each 0 (Nat.zero_le _) s init (by simpa using count)
  obtain ⟨_,res,mem,iregs,data⟩ := finish
  exact ⟨t,by simpa +arith [covariance,cost] using ht,fun i=>res i i.isLt,mem,iregs,data⟩
end SeparatedGMM.MachineAffineCovariance
