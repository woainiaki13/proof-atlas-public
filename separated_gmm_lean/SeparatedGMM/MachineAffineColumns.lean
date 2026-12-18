import SeparatedGMM.MachineAffineFrame
import SeparatedGMM.MachineLoop
import SeparatedGMM.MachineAffineMoments
import SeparatedGMM.MachineAffineTranspose

/-! A runtime loop writes a weighted reduction for each column of a contiguous
batch. It computes the entire origin vector or a complete empirical covariance
row, sharing the fixed second column over all iterations. -/
namespace SeparatedGMM.MachineAffineColumns
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffineScan
open MachineAffineMoments MachineGaussianBatch MachineAffineTranspose
open scoped BigOperators

private def start : List Assignment := [.copy 301 273,.copy 302 273,.copy 305 274]
private def advance : List Assignment := [.inc 275,.inc 303]
def columnStep (f : Kernel) := Stmt.seq (assignments start) (.seq (reduce f)
  (.seq (.prim (.mul 275 306 276) rfl) (assignments advance)))
def columns (f : Kernel) := countdown 277 (columnStep f)
def columnsCost (f : Kernel) (m q : ℕ) := (reduceCost f m + 72)*q+8

/-- Fixed addresses and source data. All source arrays precede the output and
remain valid throughout the entire traversal. -/
structure Layout (m q : ℕ) where
  dataBase : ℕ
  fixedBase : ℕ
  centers : ℕ
  fixedCenter : ℕ
  weight : ℕ
  dst : ℕ
  dataLo : 9≤dataBase
  fixedLo : 9≤fixedBase
  centersLo : 9≤centers
  fixedCenterLo : 9≤fixedCenter
  weightLo : 9≤weight
  dataEnd : dataBase+q*m≤dst
  fixedEnd : fixedBase+m≤dst
  centersEnd : centers+q≤dst
  fixedCenterEnd : fixedCenter<dst
  weightEnd : weight<dst

structure At {m q} (L : Layout m q) (s : State) (i : ℕ) : Prop where
  data_ : s.ints 300=L.dataBase+i*m
  fixed_ : s.ints 273=L.fixedBase
  centers : s.ints 303=L.centers+i
  fixedCenter : s.ints 304=L.fixedCenter
  weight : s.ints 276=L.weight
  dst : s.ints 275=L.dst+i
  size : s.ints 274=m
  accum : s.ints 306=0

def result {m q} (f : Kernel) (L : Layout m q) (bank : ℕ → ℝ) (j : ℕ) :=
  (∑ i : Fin m, f.term (bank (L.dataBase+j*m+i)) (bank (L.fixedBase+i)) (bank (L.fixedBase+i))
    (bank (L.centers+j)) (bank L.fixedCenter))*bank L.weight

/-- Sources and previously written outputs are preserved, including after a
zero-length reduction. -/
theorem columnsExec {d n m q} (xs : List Bool) (tape : Tape d n) (f : Kernel)
    (L : Layout m q) (s : State) (layout : At L s 0) (cnt : s.ints 277=q) :
    ∃ t, Executes xs tape (columns f) s t (columnsCost f m q) ∧ At L t q ∧
      (∀ j : Fin q, t.reals (L.dst+j) = result f L s.reals j) ∧
      (∀ j, 9≤j → (j<L.dst ∨ L.dst+q≤j) → t.reals j=s.reals j) ∧
      (∀ j, j<300 → j≠275 → j≠277 → t.ints j=s.ints j) ∧ Streams s t := by
  let inv (i : ℕ) (t : State) := At L t i ∧
    (∀ z < i, t.reals (L.dst+z)=result f L s.reals z) ∧
    (∀ j, 9≤j → (j<L.dst ∨ L.dst+i≤j) → t.reals j=s.reals j) ∧
    (∀ j, j<300 → j≠275 → j≠277 → t.ints j=s.ints j) ∧ Streams s t
  have init : inv 0 s := ⟨layout,by simp,fun _ _ _=>rfl,fun _ _ _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  have each (i : ℕ) (hi : i<q) (u : State) (cur : inv i u) (_ : u.ints 277=q-i) :
      ∃ t, Executes xs tape (columnStep f) (setI u 277 (q-(i+1))) t (reduceCost f m+48) ∧
        inv (i+1) t ∧ t.ints 277=q-(i+1) := by
    obtain ⟨au,done,mem,iregs,us⟩ := cur
    let a := setI u 277 (q-(i+1))
    let b := assigned a start
    have bptr (j : ℕ) (h₁ : j≠301) (h₂ : j≠302) (h₃ : j≠305) (h₄ : j≠277) :
        b.ints j=u.ints j := by simp [b,a,start,assigned,Assignment.act,setI,write,h₁,h₂,h₃,h₄]
    have b300 : b.ints 300=L.dataBase+i*m := (bptr 300 (by decide) (by decide) (by decide) (by decide)).trans au.data_
    have b301 : b.ints 301=L.fixedBase := by simpa [b,a,start,assigned,Assignment.act,setI,write] using au.fixed_
    have b302 : b.ints 302=L.fixedBase := by simpa [b,a,start,assigned,Assignment.act,setI,write] using au.fixed_
    have b303 : b.ints 303=L.centers+i := (bptr 303 (by decide) (by decide) (by decide) (by decide)).trans au.centers
    have b304 : b.ints 304=L.fixedCenter := (bptr 304 (by decide) (by decide) (by decide) (by decide)).trans au.fixedCenter
    have b305 : b.ints 305=m := by simpa [b,a,start,assigned,Assignment.act,setI,write] using au.size
    have b306 : b.ints 306=0 := (bptr 306 (by decide) (by decide) (by decide) (by decide)).trans au.accum
    have ready : Ready b := by
      refine ⟨?_,b306⟩
      intro z
      fin_cases z
      · change 9≤b.ints 300; rw [b300]; have := L.dataLo; omega
      · change 9≤b.ints 301; rw [b301]; exact L.fixedLo
      · change 9≤b.ints 302; rw [b302]; exact L.fixedLo
      · change 9≤b.ints 303; rw [b303]; have := L.centersLo; omega
      · change 9≤b.ints 304; rw [b304]; exact L.fixedCenterLo
    obtain ⟨c,hc,cb,_,sum_⟩ := reduceExec xs tape f m b ready b305
    let e := setR c 275 (realReg c 306*realReg c 276)
    have he : Executes xs tape (.prim (.mul 275 306 276) rfl) c e 8 := .prim rfl
    let t := assigned e advance
    have cc (j : ℕ) (hj : j<300) : c.ints j=b.ints j := cb.ints j (by omega) (Or.inl hj) (by omega)
    have kept (j : ℕ) (hj : j<300) (hp : j≠275) (hv : j≠277) : t.ints j=u.ints j := by
      simp [t,e,advance,assigned,Assignment.act,setI,setR,write,hp,show j≠303 by omega,
        cc j hj,bptr j (by omega) (by omega) (by omega) hv]
    have cd : c.ints 275=L.dst+i := (cc 275 (by decide)).trans ((bptr _ (by decide) (by decide) (by decide) (by decide)).trans au.dst)
    have cw : c.ints 276=L.weight := (cc 276 (by decide)).trans ((bptr _ (by decide) (by decide) (by decide) (by decide)).trans au.weight)
    have ca : c.ints 306=0 := (cb.ints _ (by decide) (Or.inr (by decide)) (by decide)).trans b306
    have memwrite (j : ℕ) : t.reals j=write c.reals (L.dst+i) (c.reals 0*c.reals L.weight) j := by
      change write c.reals (c.ints 275) _ j=_
      simp [cd,cw,ca,realReg]
    have retained (j : ℕ) (lo : 9≤j) : c.reals j=u.reals j := cb.data_ j lo
    have cweight : c.reals L.weight=s.reals L.weight :=
      (retained _ L.weightLo).trans (mem _ L.weightLo (Or.inl L.weightEnd))
    have fixedR (z : Fin m) : u.reals (L.fixedBase+z)=s.reals (L.fixedBase+z) :=
      mem _ (by have := L.fixedLo; omega) (Or.inl (by have := L.fixedEnd; have := z.isLt; omega))
    have srcR (z : Fin m) : u.reals (L.dataBase+i*m+z)=s.reals (L.dataBase+i*m+z) := by
      apply mem _ (by have := L.dataLo; omega) (Or.inl ?_)
      have le_ := Nat.mul_le_mul_right m hi
      rw [Nat.succ_mul] at le_
      have := L.dataEnd; have := z.isLt; omega
    have centerR : u.reals (L.centers+i)=s.reals (L.centers+i) :=
      mem _ (by have := L.centersLo; omega) (Or.inl (by have := L.centersEnd; omega))
    have fixedCR := mem _ L.fixedCenterLo (Or.inl L.fixedCenterEnd)
    have val : t.reals (L.dst+i)=result f L s.reals i := by
      rw [memwrite,write,if_pos rfl,cweight,sum_]
      unfold result
      congr 1
      apply Finset.sum_congr rfl; intro z _
      unfold termAt realReg
      rw [b300,b301,b302,b303,b304]
      change f.term (u.reals _) (u.reals _) (u.reals _) (u.reals _) (u.reals _) = _
      rw [srcR,fixedR,centerR,fixedCR]
    have cp300 := (cb.advance 300 (by decide) (by decide)).trans (congrArg (·+m) b300)
    have cp303 := (cb.ints 303 (by decide) (Or.inr (by decide)) (by decide)).trans b303
    have cp304 := (cb.ints 304 (by decide) (Or.inr (by decide)) (by decide)).trans b304
    have pos : At L t (i+1) := by
      refine ⟨?_,(kept _ (by decide) (by decide) (by decide)).trans au.fixed_,?_,?_,
        (kept _ (by decide) (by decide) (by decide)).trans au.weight,?_,
        (kept _ (by decide) (by decide) (by decide)).trans au.size,?_⟩
      all_goals simp +arith [t,e,advance,assigned,Assignment.act,setI,setR,write,cp300,cp303,cp304,ca,cd,Nat.add_mul]
    refine ⟨t,?_,⟨pos,?_,?_,fun j hj hp hv=>(kept j hj hp hv).trans (iregs j hj hp hv),
      ⟨cb.samples.trans us.samples,cb.coins.trans us.coins,cb.output.trans us.output,?_⟩⟩,?_⟩
    · convert (assignmentsExec xs tape start a).seq (hc.seq (he.seq (assignmentsExec xs tape advance e))) using 1
      change _=8*3+(_+(8+8*2)); omega
    · intro z hz
      by_cases eq : z=i
      · simpa [eq] using val
      · rw [memwrite,write,if_neg (by omega),retained _ (by have := L.fixedCenterLo; have := L.fixedCenterEnd; omega)]
        exact done z (by omega)
    · intro j lo bound
      rw [memwrite,write,if_neg (by omega),retained j lo]
      exact mem j lo (by omega)
    · exact (MachineAffineFrame.reduceInputPos hc).trans us.inputPos
    · change t.ints 277=_
      simp [t,e,advance,assigned,Assignment.act,setI,setR,write,cc 277 (by decide),b,a,start]
  obtain ⟨t,ht,finish,_⟩ := MachineLoop.invariant xs tape (columnStep f) 277 q (reduceCost f m+48)
    inv each 0 (Nat.zero_le _) s init (by simpa using cnt)
  obtain ⟨at_,result_,outside,iregs,st⟩ := finish
  exact ⟨t,by simpa +arith [columnsCost,columns] using ht,at_,fun j=>result_ j j.isLt,outside,iregs,st⟩
end SeparatedGMM.MachineAffineColumns
