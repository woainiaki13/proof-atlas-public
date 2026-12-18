import SeparatedGMM.MachineAffineGramNorm

/-! The complete fixed command for one sketch column. It visits exactly the
earlier rows of the computed frame and writes the normalized new row. -/
namespace SeparatedGMM.MachineAffineGramRow
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffinePower
open MachineGaussianBatch MachineAffineGramMap MachineAffineGramStep MachineAffineGramFormula
open MachineAffineGramNorm
open scoped BigOperators Matrix

def prior (D p base : ℕ) (f : Fin p → Point D) (s : State) (j : ℕ) :=
  ∀ i : Fin p, i.val < j → inVec s (base+i.val*D) (f i)

private structure Prefix {p D} (start : State) (f : Fin p → Point D) (z : Point D)
    (dst src base i : ℕ) (s : State) : Prop where
  dim : s.ints 240=D
  dest : s.ints 260=dst
  source : s.ints 261=src
  cursor : s.ints 262=base+i*D
  res : inVec s dst (residual f z i)
  data_ : ∀ j, 9≤j → (j<dst ∨ dst+D≤j) → s.reals j=start.reals j
  regs : ∀ j, j<268 → (j<250 ∨ 254<j) → j≠262 → j≠264 → s.ints j=start.ints j
  samples : s.samples=start.samples
  coins : s.coins=start.coins
  output : s.outputRev=start.outputRev

def removeAll := countdown 264 remove
def allCost (D m : ℕ) := (removeCost D+24)*m+8

structure Frame (s t : State) (dst D : ℕ) : Prop where
  data_ : ∀ j, 9≤j → (j<dst ∨ dst+D≤j) → t.reals j=s.reals j
  regs : ∀ j, j<268 → (j<250 ∨ 254<j) → j≠262 → j≠264 → t.ints j=s.ints j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem removeAllExec {d n D p} (xs : List Bool) (tape : Tape d n) (start : State)
    (f : Fin p → Point D) (z : Point D) (which : Fin p) (src base : ℕ)
    (dim : start.ints 240=D) (dp : start.ints 260=base+which.val*D) (sp : start.ints 261=src)
    (bp : start.ints 262=base) (ct : start.ints 264=which.val)
    (ss : 9≤src) (bs : 9≤base) (sep : apart src D (base+which.val*D) D)
    (hz : inVec start src z) (copy : inVec start (base+which.val*D) z)
    (rows : prior D p base f start which.val) :
    ∃ t, Executes xs tape removeAll start t (allCost D which.val) ∧
      inVec t (base+which.val*D) (residual f z which.val) ∧ Frame start t (base+which.val*D) D := by
  let dst := base+which.val*D
  have init : Prefix start f z dst src base 0 start := ⟨dim,dp,sp,by simpa using bp,
    by simpa using copy,fun _ _ _=>rfl,fun _ _ _ _ _=>rfl,rfl,rfl,rfl⟩
  have step (i : ℕ) (hi : i<which.val) (s : State) (inv : Prefix start f z dst src base i s)
      (_ : s.ints 264=which.val-i) : ∃ t, Executes xs tape remove (setI s 264 (which.val-(i+1))) t
        (removeCost D) ∧ Prefix start f z dst src base (i+1) t ∧ t.ints 264=which.val-(i+1) := by
    let q := setI s 264 (which.val-(i+1))
    let idx : Fin p := ⟨i,hi.trans which.isLt⟩
    have qi (j : ℕ) (h : j≠264) : q.ints j=s.ints j := by simp [q,setI,write,h]
    have wd := (qi 260 (by decide)).trans inv.dest
    have sr := (qi 261 (by decide)).trans inv.source
    have cur := (qi 262 (by decide)).trans inv.cursor
    have dd := (qi 240 (by decide)).trans inv.dim
    have priorEnd : base+i*D+D≤dst := by
      have b := Nat.mul_le_mul_right D hi
      change (i+1)*D≤which.val*D at b
      rw [Nat.add_mul,one_mul] at b
      unfold dst; omega
    have prev : inVec q (q.ints 262) (f idx) := by
      intro k
      rw [cur]
      change s.reals _=_
      rw [inv.data_ _ (by omega) (Or.inl (by have := k.isLt; omega))]
      exact rows idx hi k
    have orig : inVec q (q.ints 261) z := by
      intro k; rw [sr]
      change s.reals _=_
      have sk := k.isLt
      change apart src D dst D at sep
      unfold apart at sep
      rw [inv.data_ _ (by omega) (by omega)]
      exact hz k
    have w : inVec q (q.ints 260) (residual f z i) := by rw [wd]; exact inv.res
    obtain ⟨t,ex,val,tu,fr⟩ := removeExec xs tape q _ _ _ dd
      (by rw [wd]; unfold dst; omega) (by rwa [sr]) (by rw [cur]; omega) w orig prev
      (by rw [cur,wd]; exact Or.inl priorEnd)
    have next : inVec t dst (residual f z (i+1)) := by
      have rr := residualStep f z idx
      change residual f z (i+1)=_ at rr
      rw [rr]; rwa [wd] at val
    have reg (j : ℕ) (hj : j<268) (lim : j<250 ∨ 254<j) (n1 : j≠262) (n2 : j≠264) :=
      (fr.regs j (by omega) lim n1).trans (qi j n2)
    refine ⟨t,ex,⟨(reg _ (by decide) (Or.inl (by decide)) (by decide) (by decide)).trans inv.dim,
      (reg _ (by decide) (Or.inr (by decide)) (by decide) (by decide)).trans inv.dest,
      (reg _ (by decide) (Or.inr (by decide)) (by decide) (by decide)).trans inv.source,?_,next,?_,
      fun j hj lim n1 n2=>(reg j hj lim n1 n2).trans (inv.regs j hj lim n1 n2),
      fr.samples.trans inv.samples,fr.coins.trans inv.coins,fr.output.trans inv.output⟩,?_⟩
    · rw [tu,cur,Nat.add_mul]; ring
    · intro j hj om
      exact (fr.data_ j hj (by rwa [wd])).trans (inv.data_ j hj om)
    · rw [fr.regs 264 (by decide) (Or.inr (by decide)) (by decide)]; simp [q,setI,write]
  obtain ⟨t,ht,r,_⟩ := MachineLoop.invariant xs tape remove 264 which.val (removeCost D)
    (Prefix start f z dst src base) step 0 (Nat.zero_le _) start init (by simpa using ct)
  exact ⟨t,by simpa [allCost] using ht,r.res,⟨r.data_,r.regs,r.samples,r.coins,r.output⟩⟩

def setup : List Assignment := [.copy 262 263,.copy 264 265]
def row := Stmt.seq (vector .copy 260 261) (.seq (assignments setup) (.seq removeAll normalizeRow))
def rowCost (D m : ℕ) := vecCost .copy D + (16+(allCost D m+normalizeCost D))

/-- On every column, including a linearly dependent one, write the matching
row of the exact analytic fit and preserve the earlier computed rows. -/
theorem rowExec {d n D p} (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Matrix (Fin D) (Fin p) ℝ) (which : Fin p) (src base : ℕ)
    (dim : s.ints 240=D) (dp : s.ints 260=base+which.val*D) (sp : s.ints 261=src)
    (bp : s.ints 263=base) (ct : s.ints 265=which.val)
    (ss : 9≤src) (bs : 9≤base) (sep : apart src D (base+which.val*D) D)
    (hz : inVec s src (A.col which)) (rows : prior D p base (AffineFit.fittedRows A) s which.val) :
    ∃ t, Executes xs tape row s t (rowCost D which.val) ∧
      inVec t (base+which.val*D) (AffineFit.fittedRows A which) ∧ Frame s t (base+which.val*D) D := by
  let dst := base+which.val*D
  let old : Point D := fun i=>s.reals (s.ints 260+i.val)
  have baseD : 9≤s.ints 260 := by rw [dp]; omega
  obtain ⟨a,ha,val,_,fa⟩ := vectorExec xs tape s .copy 260 261 (Or.inr (by decide)) (Or.inr (by decide))
    old (A.col which) dim baseD (by rwa [sp]) (fun _=>rfl) (by rwa [sp]) (Or.inr (by rwa [sp,dp]))
  let b := assigned a setup
  have ai (j : ℕ) (hj : j<250 ∨ 254<j) := fa.regs j hj
  have br (j : ℕ) (hj : j<250 ∨ 254<j) (h₁ : j≠262) (h₂ : j≠264) : b.ints j=s.ints j := by
    simp [b,setup,assigned,Assignment.act,setI,write,h₁,h₂,ai j hj]
  have bdim := (br 240 (Or.inl (by decide)) (by decide) (by decide)).trans dim
  have bd := (br 260 (Or.inr (by decide)) (by decide) (by decide)).trans dp
  have bsrc := (br 261 (Or.inr (by decide)) (by decide) (by decide)).trans sp
  have be (j : ℕ) (hj : 9≤j) (om : j<dst ∨ dst+D≤j) : b.reals j=s.reals j :=
    fa.data_ j (by omega) (by simpa only [dp] using om)
  have bz : inVec b src (A.col which) := by
    intro i
    change apart src D dst D at sep
    unfold apart at sep
    rw [be _ (by omega) (by have := i.isLt; omega)]
    exact hz i
  have bcopy : inVec b dst (A.col which) := by simpa only [Op.eval,dp] using val
  have bprev : prior D p base (AffineFit.fittedRows A) b which.val := by
    intro i hi j
    have bound := Nat.mul_le_mul_right D hi
    change (i.val+1)*D≤which.val*D at bound; rw [Nat.add_mul,one_mul] at bound
    rw [be _ (by omega) (Or.inl (by unfold dst; have := j.isLt; omega))]
    exact rows i hi j
  have b262 : b.ints 262=base := (show b.ints 262=a.ints 263 by rfl).trans ((ai _ (Or.inr (by decide))).trans bp)
  have b264 : b.ints 264=which.val := (show b.ints 264=a.ints 265 by rfl).trans ((ai _ (Or.inr (by decide))).trans ct)
  obtain ⟨u,hu,uv,fu⟩ := removeAllExec xs tape b _ _ which src base bdim bd bsrc b262 b264 ss bs sep bz bcopy bprev
  have ud := (fu.regs 260 (by decide) (Or.inr (by decide)) (by decide) (by decide)).trans bd
  obtain ⟨t,ht,tv,tr,tm,ts,tc,to_⟩ := normalizeExec xs tape u _
    ((fu.regs 240 (by decide) (Or.inl (by decide)) (by decide) (by decide)).trans bdim) (by rw [ud]; omega)
    (by rwa [ud])
  refine ⟨t,ha.seq ((assignmentsExec xs tape setup a).seq (hu.seq ht)),?_,
    ⟨?_,?_,ts.trans (fu.samples.trans fa.samples),tc.trans (fu.coins.trans fa.coins),
      to_.trans (fu.output.trans fa.output)⟩⟩
  · simpa only [ud,normalizedResidual] using tv
  · intro j hj om
    exact (tm j hj (by rwa [ud])).trans ((fu.data_ j hj om).trans (be j hj om))
  · intro j hj lim h1 h2
    exact (tr j hj lim).trans ((fu.regs j hj lim h1 h2).trans (br j lim h1 h2))

end SeparatedGMM.MachineAffineGramRow
