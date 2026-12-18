import SeparatedGMM.MachineGaussian
import SeparatedGMM.MachineNatural

/-! Restore public register addresses between scalar calls and fill a contiguous
array from disjoint sections of the actual observation and fair-bit tapes. -/
namespace SeparatedGMM.MachineGaussianBatch
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineNatural MachineGaussian

inductive Assignment where
  | const (dst val : ℕ)
  | copy (dst src : ℕ)
  | inc (dst : ℕ)

abbrev Assignment.cmd : Assignment → Stmt
  | .const dst v => .prim (.iconst dst v) rfl
  | .copy dst src => .prim (.icopy dst src) rfl
  | .inc dst => .prim (.inc dst) rfl

def Assignment.act (s : State) : Assignment → State
  | .const dst v => setI s dst v
  | .copy dst src => setI s dst (s.ints src)
  | .inc dst => setI s dst (s.ints dst+1)

def assignments : List Assignment → Stmt
  | [] => .skip
  | op::ops => .seq op.cmd (assignments ops)

def assigned (s : State) (ops : List Assignment) := ops.foldl Assignment.act s

theorem assignmentsExec {d n : ℕ} (xs : List Bool) (tape : Tape d n) (ops : List Assignment) (s : State) :
    Executes xs tape (assignments ops) s (assigned s ops) (8*ops.length) := by
  induction ops generalizing s with
  | nil => exact .skip s
  | cons a as ih =>
    have first : Executes xs tape a.cmd s (a.act s) 8 := by cases a <;> exact .prim rfl
    convert first.seq (ih (a.act s)) using 1
    simp +arith

theorem assignedData (ops : List Assignment) (s : State) : SameData s (assigned s ops) := by
  induction ops generalizing s with
  | nil => exact .refl _
  | cons op ops ih =>
    have one : SameData s (op.act s) := by cases op <;> exact .refl _
    exact one.trans (ih (op.act s))

def pointers : List Assignment := [
  .copy 11 31,.copy 16 32,.copy 17 33,.copy 20 34,.copy 21 35,.copy 24 36,
  .const 13 8,.const 14 9,.const 15 10,.const 22 2,.const 23 3,.const 25 5,
  .const 26 6,.const 27 7,.const 28 0,.const 29 1]

/-- The immutable integer bank holds the precomputed public counts and addresses.
Real scalar parameters are kept below the array of observed first coordinates. -/
structure Storage (s : State) (base root L k R : ℕ) (η ell : ℝ) : Prop where
  reserved : 10<base
  count : s.ints 31=root^2
  samples : s.ints 32=L+L
  basePtr : s.ints 33=base
  left : s.ints 34=base+(L-1)
  right : s.ints 35=base+L+(L-1)
  Lreg : s.ints 36=L
  zero : s.reals 0=0
  pilot : s.reals 1=ell
  factor : 0<ell → s.reals 6=η/(800000000*k*R*ell)
  cutoff : s.reals 7=η^2
  norm : s.reals 10=root

set_option maxRecDepth 3000 in
theorem pointersLayout {base root L k R : ℕ} {η ell : ℝ} {s : State} (st : Storage s base root L k R η ell) :
    Layout (assigned s pointers) base root L ∧
    (assigned s pointers).ints 28=0 ∧ (assigned s pointers).ints 29=1 := by
  constructor
  · constructor
    · exact st.reserved
    all_goals simp [assigned,pointers,Assignment.act,setI,write,st.count,st.samples,st.basePtr,st.left,st.right,st.Lreg]
  · exact ⟨rfl,rfl⟩

theorem pointersInt (s : State) (j : ℕ) (hj : 30≤j) :
    (assigned s pointers).ints j=s.ints j := by
  have h : ∀ i≤29, j≠i := by omega
  simp [assigned,pointers,Assignment.act,setI,write,h]

def scalar := Stmt.seq (assignments pointers) MachineGaussian.code

structure Saved (s t : State) (base : ℕ) : Prop where
  ints : ∀ j, 30≤j → t.ints j=s.ints j
  reals : ∀ j, j<base → keptReal j → t.reals j=s.reals j

theorem scalarExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (base root L k R : ℕ)
    (η ell : ℝ) (hd : 0<d) (hr : 0<root) (he : 0≤η) (st : Storage s base root L k R η ell)
    (ho : s.samples+(L+L)≤n) (hb : s.coins+root^2≤n) :
    ∃ u c, Executes xs tape scalar s u c ∧ c≤cost d root L+144 ∧
      realReg u 13=GaussianTape.reader ⟨0,hd⟩ k R root L η ell (block tape s root L ho hb) ∧
      u.samples=s.samples+(L+L) ∧ u.coins=s.coins+root^2 ∧
      u.outputRev=s.outputRev ∧ Saved s u base := by
  let a := assigned s pointers
  obtain ⟨layout,p0,p1⟩ := pointersLayout st
  obtain ⟨u,c,run,bnd,val,sc,bc,out,frame⟩ := readerExec xs tape a base root L k R η ell hd hr he
    ho hb layout st.norm st.factor st.cutoff (by change a.reals (a.ints 29)=ell; rw [show a.ints 29=1 from p1]; exact st.pilot)
    (by change a.reals (a.ints 28)=0; rw [show a.ints 28=0 from p0]; exact st.zero)
  refine ⟨u,_,(assignmentsExec xs tape pointers s).seq run,?_,val,sc,bc,out,?_,frame.reals⟩
  · change 8*16+c≤_; omega
  · intro j hj
    exact (frame.ints j (by unfold keptInt; omega)).trans (pointersInt s j hj)

theorem Storage.carry {s t : State} {base root L k R : ℕ} {η ell : ℝ}
    (h : Storage s base root L k R η ell) (f : Saved s t base) : Storage t base root L k R η ell := by
  have low (j : ℕ) (hj : j≤10) (keep : keptReal j) := f.reals j (lt_of_le_of_lt hj h.reserved) keep
  exact ⟨h.reserved,(f.ints 31 (by decide)).trans h.count,(f.ints 32 (by decide)).trans h.samples,
    (f.ints 33 (by decide)).trans h.basePtr,(f.ints 34 (by decide)).trans h.left,
    (f.ints 35 (by decide)).trans h.right,(f.ints 36 (by decide)).trans h.Lreg,
    (low 0 (by decide) (by unfold keptReal; decide)).trans h.zero,(low 1 (by decide) (by unfold keptReal; decide)).trans h.pilot,
    fun pos => (low 6 (by decide) (by unfold keptReal; decide)).trans (h.factor pos),
    (low 7 (by decide) (by unfold keptReal; decide)).trans h.cutoff,(low 10 (by decide) (by unfold keptReal; decide)).trans h.norm⟩

theorem Storage.setCounter {s : State} {base root L k R : ℕ} {η ell : ℝ}
    (h : Storage s base root L k R η ell) (j v : ℕ) (hj : 36<j) :
    Storage (setI s j v) base root L k R η ell := by
  have eq (i : ℕ) (hi : i≤36) : (setI s j v).ints i=s.ints i := by simp [setI,write,show i≠j by omega]
  exact ⟨h.reserved,(eq 31 (by decide)).trans h.count,(eq 32 (by decide)).trans h.samples,
    (eq 33 (by decide)).trans h.basePtr,(eq 34 (by decide)).trans h.left,(eq 35 (by decide)).trans h.right,
    (eq 36 (by decide)).trans h.Lreg,h.zero,h.pilot,h.factor,h.cutoff,h.norm⟩

theorem Storage.writeResult {s : State} {base root L k R : ℕ} {η ell : ℝ}
    (h : Storage s base root L k R η ell) (v : ℝ) (hj : 10<s.ints 37) :
    Storage (setR s 37 v) base root L k R η ell := by
  have low (i : ℕ) (hi : i≤10) : (setR s 37 v).reals i=s.reals i := by simp [setR,write,show i≠s.ints 37 by omega]
  exact ⟨h.reserved,h.count,h.samples,h.basePtr,h.left,h.right,h.Lreg,(low 0 (by decide)).trans h.zero,
    (low 1 (by decide)).trans h.pilot,fun pos => (low 6 (by decide)).trans (h.factor pos),
    (low 7 (by decide)).trans h.cutoff,(low 10 (by decide)).trans h.norm⟩

def batch := countdown 38 (.seq scalar (.seq (.prim (.copy 37 13) rfl) (inc 37)))

/-- Total extension only simplifies index shifts in the loop invariant.
The actual execution theorem supplies sufficient tape capacities. -/
def slice {d n} (tape : Tape d n) (so sb root L : ℕ) : GaussianTape.Block d root L :=
  (fun i => if h : sb+i<n then tape.bits ⟨sb+i,h⟩ else false,
   fun i => if h : so+i<n then tape.observations ⟨so+i,h⟩ else 0)

theorem blockAsSlice {d n} (tape : Tape d n) (s : State) (root L : ℕ)
    (ho : s.samples+(L+L)≤n) (hb : s.coins+root^2≤n) :
    block tape s root L ho hb = slice tape s.samples s.coins root L := by
  apply Prod.ext
  · funext i
    simp [block,slice,bits,show s.coins+i<n by omega]
  · funext i
    simp [block,slice,MachinePilot.observations,show s.samples+i<n by omega]

theorem batchExec {d n} (xs : List Bool) (tape : Tape d n) (base root L k R : ℕ) (η ell : ℝ)
    (hd : 0<d) (hr : 0<root) (he : 0≤η) (m : ℕ) (s : State)
    (st : Storage s base root L k R η ell) (cnt : s.ints 38=m)
    (ptr : 10<s.ints 37) (endPtr : s.ints 37+m≤base)
    (ho : s.samples+m*(L+L)≤n) (hb : s.coins+m*root^2≤n) :
    ∃ t c, Executes xs tape batch s t c ∧ c≤(cost d root L+184)*m+8 ∧
      (∀ i : Fin m, t.reals (s.ints 37+i)=GaussianTape.reader ⟨0,hd⟩ k R root L η ell
        (slice tape (s.samples+i*(L+L)) (s.coins+i*root^2) root L)) ∧
      (∀ j, 10<j → j<base → j<s.ints 37 ∨ s.ints 37+m≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples+m*(L+L) ∧ t.coins=s.coins+m*root^2 ∧
      t.ints 37=s.ints 37+m ∧ t.ints 38=0 ∧ t.outputRev=s.outputRev ∧
      Storage t base root L k R η ell := by
  induction m generalizing s with
  | zero =>
    exact ⟨s,8,.untilDone (g:=.zero 38) (s:=s) cnt,by simp,fun i => Fin.elim0 i,
      fun _ _ _ _ => rfl,by simp,by simp,by simp,cnt,rfl,st⟩
  | succ m ih =>
    let a := setI s 38 m
    have dec_ : Executes xs tape (.prim (.dec 38) rfl) s a 8 := by
      apply Executes.prim; simp [a,step,place,setI,cnt]
    have ho' : a.samples+(L+L)≤n := by change s.samples+_≤_; rw [Nat.succ_mul] at ho; omega
    have hb' : a.coins+root^2≤n := by change s.coins+_≤_; rw [Nat.succ_mul] at hb; omega
    obtain ⟨b,c,hc,cb,val,bsc,bbc,bout,f⟩ := scalarExec xs tape a base root L k R η ell hd hr he
      (st.setCounter 38 m (by decide)) ho' hb'
    rw [blockAsSlice] at val
    have b37 : b.ints 37=s.ints 37 := by simpa [a,setI,write] using f.ints 37 (by decide)
    have b38 : b.ints 38=m := by simpa [a,setI,write] using f.ints 38 (by decide)
    let u := setR b 37 (realReg b 13)
    let v := setI u 37 (u.ints 37+1)
    have wr : Executes xs tape (.prim (.copy 37 13) rfl) b u 8 := .prim rfl
    have inc_ : Executes xs tape (inc 37) u v 8 := .prim rfl
    have vs : v.samples=s.samples+(L+L) := bsc
    have vb : v.coins=s.coins+root^2 := bbc
    have vm : v.ints 38=m := by simp [v,u,setI,setR,write,b38]
    have vp : v.ints 37=s.ints 37+1 := by simp [v,u,setI,setR,write,b37]
    have vst : Storage v base root L k R η ell :=
      ((((st.setCounter 38 m (by decide)).carry f).writeResult _ (by omega)).setCounter 37 _ (by decide))
    have hvo : v.samples+m*(L+L)≤n := by rw [Nat.succ_mul] at ho; rw [vs]; omega
    have hvb : v.coins+m*root^2≤n := by rw [Nat.succ_mul] at hb; rw [vb]; omega
    obtain ⟨t,q,tail,qb,vals,frame,ts,tc,tp,tm,tout,tst⟩ := ih v vst vm (by omega) (by omega) hvo hvb
    have test : ¬(Guard.zero 38).holds s := by change s.ints 38≠0; omega
    refine ⟨t,_,Executes.untilIter test (dec_.seq (hc.seq (wr.seq inc_))) tail,?_,?_,?_,?_,?_,by omega,tm,tout.trans bout,tst⟩
    · rw [Nat.mul_succ]; omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero,Nat.add_zero,Nat.zero_mul]
        rw [frame _ ptr (by omega) (Or.inl (by omega))]
        change write b.reals (b.ints 37) _ (s.ints 37)=_
        simpa [b37,write,a,setI] using val
      · have vj := vals j
        rw [vp,vs,vb] at vj
        simpa +arith [Nat.succ_mul] using vj
    · intro j hj below outside
      have diff : j≠s.ints 37 := by omega
      rw [frame j hj below (by omega)]
      change write b.reals (b.ints 37) _ j=_
      rw [b37,write,if_neg diff]
      exact f.reals j below (by unfold keptReal; omega)
    · rw [ts,vs,Nat.succ_mul]; omega
    · rw [tc,vb,Nat.succ_mul]; omega

end SeparatedGMM.MachineGaussianBatch
