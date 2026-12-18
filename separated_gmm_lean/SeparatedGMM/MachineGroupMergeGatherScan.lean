import SeparatedGMM.MachineGroupMergeGatherRow
import SeparatedGMM.MachineGroupMergeOrder

/-! Streaming invariant relating a bounded-capacity output to the increasing
order on selected record indices. -/
noncomputable section
namespace SeparatedGMM.MachineGroupMergeGather
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest MachineBasin MachineGroupMerge

def filled {m} (U : Finset (Fin m)) (k i : ℕ) := min k (beforeCount U i)
def emitted {m} (U : Finset (Fin m)) (k : ℕ) (x : Fin m) :=
  take (decide (x∈U)) (k-filled U k x.val)

private theorem nextCount {m} (U : Finset (Fin m)) (k : ℕ) (x : Fin m) :
    filled U k (x.val+1)=filled U k x.val+(if emitted U k x then 1 else 0) := by
  unfold filled emitted take
  rw [prefixNext]
  unfold filled
  by_cases h : x∈U <;> by_cases lt : beforeCount U x.val<k <;> simp [h,lt] <;> omega

private theorem reached {m d} (U : Finset (Fin m)) (k : ℕ) (X : Fin m → Point d) (x : Fin m)
    (h : emitted U k x=true) : pick U X (filled U k x.val)=X x := by
  simp only [emitted,take,Bool.and_eq_true,decide_eq_true_eq] at h
  have q : beforeCount U x.val≤k := by unfold filled at h;omega
  simpa [filled,min_eq_right q] using pickRank U X x h.2

abbrev kept (z : ℕ) := z<1150 ∨ 1157<z

structure Frame (s t : State) (dst len : ℕ) : Prop extends IO s t where
  ints : ∀ z, kept z → t.ints z=s.ints z
  cells : ∀ z, 1≤z → z<dst ∨ dst+len≤z → t.reals z=s.reals z

def stage := countdown 1154 record
def stageBound (d m : ℕ) := (recordBound d+24)*m+8

structure ScanResult {m d} (s t : State) (dst k : ℕ) (U : Finset (Fin m)) (X : Fin m → Point d) : Prop
    extends Frame s t dst (min k U.card*d) where
  full : t.ints 1151=dst+min k U.card*d
  remaining : t.ints 1153=k-min k U.card
  values : ∀ z<min k U.card,∀ j : Fin d,t.reals (dst+z*d+j.val)=pick U X z j

theorem scanExec {D n d m k} (xs : List Bool) (tape : Tape D n) (s : State) (U : Finset (Fin m))
    (X : Fin m → Point d) (src dst flags : ℕ) (dim : s.ints 1101=d)
    (sp : s.ints 1150=src) (dp : s.ints 1151=dst) (fp : s.ints 1152=flags)
    (room : s.ints 1153=k) (cnt : s.ints 1154=m) (zp : s.ints 1157=0) (zero : s.reals 0=0)
    (sl : 1≤src) (sep : src+m*(d+1)≤dst) (end_ : dst+k*d≤flags)
    (data_ : ∀ i : Fin m,∀ j : Fin d,s.reals (src+i.val*(d+1)+j.val)=X i j)
    (flag : ∀ i : Fin m,s.reals (flags+i.val)=(if i∈U then 1 else 0)) :
    ∃ t c, Executes xs tape stage s t c ∧ c≤stageBound d m ∧ ScanResult s t dst k U X := by
  let inv (i : ℕ) (u : State) := Frame s u dst ((filled U k i)*d) ∧ u.ints 1150=src+i*(d+1) ∧
    u.ints 1151=dst+filled U k i*d ∧ u.ints 1152=flags+i ∧ u.ints 1153=k-filled U k i ∧
    u.ints 1157=0 ∧ u.reals 0=0 ∧ ∀ z<filled U k i,∀ j : Fin d,u.reals (dst+z*d+j.val)=pick U X z j
  have start : inv 0 s := by
    simp only [inv,filled,prefixZero,Nat.min_zero,Nat.zero_mul,Nat.add_zero,Nat.sub_zero]
    exact ⟨⟨IO.refl _,fun _ _=>rfl,fun _ _ _=>rfl⟩,sp,dp,fp,room,zp,zero,by simp⟩
  have one (i : ℕ) (hi : i<m) (u : State) (ok : inv i u) (_ : u.ints 1154=m-i) :
      ∃ t c,Executes xs tape record (setI u 1154 (m-(i+1))) t c ∧ c≤recordBound d ∧
        inv (i+1) t ∧ t.ints 1154=m-(i+1) := by
    let v := setI u 1154 (m-(i+1))
    let ix : Fin m := ⟨i,hi⟩
    let f := filled U k i
    let accepted := emitted U k ix
    obtain ⟨fr,rx,ro,rf,remaining,zptr,zval,past⟩ := ok
    have vi (z : ℕ) (ne : z≠1154) : v.ints z=u.ints z := by simp [v,setI,write,ne]
    have full : f≤k := min_le_left ..
    have md := Nat.mul_le_mul_right d full
    have top := Nat.mul_le_mul_right (d+1) hi
    rw [Nat.succ_mul] at top
    have xl := (vi 1150 (by decide)).trans rx
    have ol := (vi 1151 (by decide)).trans ro
    have cap := (vi 1153 (by decide)).trans remaining
    have fl : realReg v 1152=(if decide (ix∈U) then 1 else 0) := by
      change u.reals (v.ints 1152)=_
      rw [vi _ (by decide),rf,fr.cells _ (by omega) (Or.inr (by change dst+f*d≤_;omega))]
      simpa using flag ix
    have zv : realReg v 1157=0 := by change u.reals (v.ints 1157)=_;rw [vi _ (by decide),zptr,zval]
    have raw (j : Fin d) : v.reals (v.ints 1150+j.val)=X ix j := by
      rw [xl]; exact (fr.cells _ (by omega) (Or.inl (by have := j.isLt;omega))).trans (data_ ix j)
    have same : take (decide (ix∈U)) (v.ints 1153)=accepted := by rw [cap];rfl
    obtain ⟨t,c,ex,bc,F⟩:=recordExec xs tape v (decide (ix∈U)) ((vi _ (by decide)).trans ((fr.ints _ (by decide)).trans dim))
      fl zv (by rw [xl,ol];omega)
    rw [same] at F
    have nf : filled U k (i+1)=f+(if accepted then 1 else 0) := nextCount U k ix
    have amt : filled U k (i+1)*d=f*d+(if accepted then d else 0) := by rw [nf]; cases accepted <;> simp [Nat.add_mul]
    have mem (z : ℕ) (out : z<dst+f*d ∨ dst+filled U k (i+1)*d≤z) : t.reals z=u.reals z :=
      F.mem z (by
        rw [ol]
        change z<dst+f*d ∨ dst+f*d+(if accepted then d else 0)≤z
        rw [amt] at out
        omega)
    refine ⟨t,c,ex,bc,⟨⟨fr.toIO.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans F.toIO),?_,?_⟩,
      by rw [F.src,xl,Nat.succ_mul];omega,?_,?_,?_,(F.ints _ (by decide)).trans ((vi _ (by decide)).trans zptr),
      (mem 0 (Or.inl (by omega))).trans zval,?_⟩,?_⟩
    · intro z hz; exact (F.ints _ (by unfold keepRecord;omega)).trans ((vi _ (by omega)).trans (fr.ints _ hz))
    · intro z lo out_
      apply (mem _ (by omega)).trans
      apply fr.cells _ lo
      change z<dst ∨ dst+f*d≤z
      rw [amt] at out_;omega
    · rw [F.dst,ol,amt];exact Nat.add_assoc ..
    · rw [F.flags,vi _ (by decide),rf];omega
    · rw [F.room,cap,nf];omega
    · intro z hz j
      by_cases old : z<f
      · have prev := Nat.mul_le_mul_right d old
        rw [Nat.succ_mul] at prev
        exact (mem _ (Or.inl (by have := j.isLt;omega))).trans (past z old j)
      · cases he : accepted with
        | false => simp [he] at nf;omega
        | true =>
          have tq : z=f := by simp [he] at nf;omega
          rw [tq,←ol,F.copied he _ j.isLt,raw]
          exact congrFun (reached U k X ix he).symm j
    · exact (F.ints _ (by decide)).trans (by simp [v,setI,write])
  obtain ⟨t,c,ex,bc,⟨fr,_,out,_,rm,_,_,vals⟩,_⟩:=finiteLoop xs tape record 1154 m (recordBound d) inv one 0 (by omega) s start (by simpa using cnt)
  have count : filled U k m=min k U.card := by simp [filled,prefixAll]
  rw [count] at fr out rm vals
  exact ⟨t,c,ex,by simpa [stageBound] using bc,fr,out,rm,vals⟩

end SeparatedGMM.MachineGroupMergeGather
