import SeparatedGMM.MachineNearestScalar
import SeparatedGMM.BasinStats
/-! Kernels of the streaming affine projection on a rectangular matrix.
Only cells 25, 26, 27 of the real bank are scratch. -/
namespace SeparatedGMM.MachineBasinProject
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest
open scoped BigOperators

structure Pointers (s : State) : Prop where
  diff : s.ints 623=25
  temp : s.ints 624=26
  scale : s.ints 625=27

def dotSetup : List Atom := [.mov 618 616,.mov 619 612,.mov 620 613,.mov 622 610,.lit 625 0]
def dotOps : List Atom := [.sub 623 619 620,.mul 624 618 623,.add 625 625 624,.inc 618,.inc 619,.inc 620]
def dot := Stmt.seq (block dotSetup) (countdown 622 (block dotOps))
def dotCost (m : ℕ) := 40+(48+24)*m+8

structure DotFrame (s t : State) : Prop extends IO s t where
  ints : ∀ j,j≠618 → j≠619 → j≠620 → j≠622 → t.ints j=s.ints j
  cells : ∀ j,j<25 ∨ 27<j → t.reals j=s.reals j

private structure DotAt (s t : State) (i : ℕ) (f : ℕ → ℝ) : Prop extends DotFrame s t where
  matrix : t.ints 618=s.ints 616+i
  xx : t.ints 619=s.ints 612+i
  origin : t.ints 620=s.ints 613+i
  total : t.reals 27=∑ j ∈ Finset.range i,f j

theorem dotExec {D n} (xs : List Bool) (tape : Tape D n) (s : State) (m : ℕ)
    (hm : s.ints 610=m) (ptr : Pointers s)
    (sx : 28≤s.ints 612) (so_ : 28≤s.ints 613) (su : 28≤s.ints 616) :
    ∃ t, Executes xs tape dot s t (dotCost m) ∧ DotFrame s t ∧
      t.reals 27=∑ j : Fin m,s.reals (s.ints 616+j.val)*(s.reals (s.ints 612+j.val)-s.reals (s.ints 613+j.val)) := by
  let f (j : ℕ) := s.reals (s.ints 616+j)*(s.reals (s.ints 612+j)-s.reals (s.ints 613+j))
  let a := runBlock dotSetup s
  have ai (j : ℕ) (p₁ : j≠618) (p₂ : j≠619) (p₃ : j≠620) (p₄ : j≠622) : a.ints j=s.ints j := by
    simp [a,dotSetup,runBlock,Atom.act,setI,setR,write,p₁,p₂,p₃,p₄]
  have initial : DotAt s a 0 f := by
    refine ⟨⟨runIO _ _,ai,fun j h => ?_⟩,?_,?_,?_,?_⟩
    · simp [a,dotSetup,runBlock,Atom.act,setI,setR,write,ptr.scale,show j≠27 by omega]
    all_goals simp [a,dotSetup,runBlock,Atom.act,setI,setR,write,ptr.scale]
  have ca : a.ints 622=m-0 := by simp [a,dotSetup,runBlock,Atom.act,setI,setR,write,hm]
  have one (i : ℕ) (_ : i<m) (u : State) (h : DotAt s u i f) (_ : u.ints 622=m-i) :
      ∃ t, Executes xs tape (block dotOps) (setI u 622 (m-(i+1))) t 48 ∧ DotAt s t (i+1) f ∧
      t.ints 622=m-(i+1) := by
    let v := setI u 622 (m-(i+1))
    let t := runBlock dotOps v
    have p₁ := (h.ints 623 (by decide) (by decide) (by decide) (by decide)).trans ptr.diff
    have p₂ := (h.ints 624 (by decide) (by decide) (by decide) (by decide)).trans ptr.temp
    have p₃ := (h.ints 625 (by decide) (by decide) (by decide) (by decide)).trans ptr.scale
    have xx : u.reals (u.ints 619)=s.reals (s.ints 612+i) := by rw [h.xx,h.cells _ (Or.inr (by omega))]
    have oo : u.reals (u.ints 620)=s.reals (s.ints 613+i) := by rw [h.origin,h.cells _ (Or.inr (by omega))]
    have uu : u.reals (u.ints 618)=s.reals (s.ints 616+i) := by rw [h.matrix,h.cells _ (Or.inr (by omega))]
    have safe : u.ints 618≠25 := by rw [h.matrix]; omega
    refine ⟨t,blockExec xs tape _ _,⟨⟨h.toDotFrame.toIO.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans (runIO _ _)),?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
    · intro j n₁ n₂ n₃ n₄; simp [t,v,dotOps,runBlock,Atom.act,setI,setR,write,n₁,n₂,n₃,n₄,h.ints j n₁ n₂ n₃ n₄]
    · intro j hj
      simp [t,v,dotOps,runBlock,Atom.act,setI,setR,write,p₁,p₂,p₃,show j≠25 by omega,
        show j≠26 by omega,show j≠27 by omega,h.cells j hj]
    · simp +arith [t,v,dotOps,runBlock,Atom.act,setI,setR,write,h.matrix]
    · simp +arith [t,v,dotOps,runBlock,Atom.act,setI,setR,write,h.xx]
    · simp +arith [t,v,dotOps,runBlock,Atom.act,setI,setR,write,h.origin]
    · simp [t,v,dotOps,runBlock,Atom.act,setI,setR,realReg,write,p₁,p₂,p₃,safe,xx,oo,uu,h.total,f,Finset.sum_range_succ]
    · simp [t,v,dotOps,runBlock,Atom.act,setI,setR,write]
  obtain ⟨t,ex,done_,_⟩ := MachineLoop.invariant xs tape _ 622 m 48 (fun i u => DotAt s u i f)
    one 0 (by omega) a initial ca
  refine ⟨t,?_,done_.toDotFrame,?_⟩
  · exact (blockExec xs tape dotSetup s).seq ex
  · rw [done_.total,←Fin.sum_univ_eq_sum_range]

inductive Mode where | copy | update
def Mode.start : Mode → ℕ | .copy => 613 | .update => 616
def Mode.eval : Mode → ℝ → ℝ → ℝ → ℝ | .copy,_,a,_=>a | .update,b,a,c=>b+c*a
def Mode.ops : Mode → List Atom
  | .copy => [.copy 621 618,.inc 618,.inc 621]
  | .update => [.mul 624 625 618,.add 621 621 624,.inc 618,.inc 621]
def passSetup (op : Mode) : List Atom := [.mov 618 op.start,.mov 621 615,.mov 622 610]
def pass (op : Mode) := Stmt.seq (block (passSetup op)) (countdown 622 (block op.ops))
def passCost (op : Mode) (m : ℕ) := 24+(8*op.ops.length+24)*m+8
def Outside (q b m : ℕ) := q<b ∨ b+m≤q
def Apart (a m b n : ℕ) := a+m≤b ∨ b+n≤a

theorem apartAt {a m b n : ℕ} (h : Apart a m b n) {z : ℕ} (hz : z<m) : Outside (a+z) b n := by
  unfold Apart at h; unfold Outside; omega

structure PassFrame (s t : State) (op : Mode) (m : ℕ) : Prop extends IO s t where
  cursor : t.ints 618=s.ints op.start+m
  ints : ∀ j,j≠618 → j≠621 → j≠622 → t.ints j=s.ints j
  cells : ∀ j,j≠26 → Outside j (s.ints 615) m → t.reals j=s.reals j

private structure PassAt (s t : State) (op : Mode) (i : ℕ) : Prop extends PassFrame s t op i where
  dst : t.ints 621=s.ints 615+i
  saved : ∀ j : Fin i,t.reals (s.ints 615+j.val)=
    op.eval (s.reals (s.ints 615+j.val)) (s.reals (s.ints op.start+j.val)) (s.reals 27)

theorem passExec {D n} (xs : List Bool) (tape : Tape D n) (op : Mode) (s : State) (m : ℕ)
    (hm : s.ints 610=m) (ptr : Pointers s) (src : 28≤s.ints op.start) (dst : 28≤s.ints 615)
    (apart : Apart (s.ints op.start) m (s.ints 615) m) :
    ∃ t, Executes xs tape (pass op) s t (passCost op m) ∧ PassFrame s t op m ∧
      ∀ j : Fin m,t.reals (s.ints 615+j.val)=op.eval
        (s.reals (s.ints 615+j.val)) (s.reals (s.ints op.start+j.val)) (s.reals 27) := by
  let a := runBlock (passSetup op) s
  have distinct : op.start≠618 := by cases op <;> decide
  have initial : PassAt s a op 0 := by
    refine ⟨⟨runIO _ _,?_,?_,fun _ _ _ => rfl⟩,?_,fun j=>Fin.elim0 j⟩
    · simp [a,passSetup,runBlock,Atom.act,setI,write]
    · intro j h₁ h₂ h₃; simp [a,passSetup,runBlock,Atom.act,setI,write,h₁,h₂,h₃]
    · simp [a,passSetup,runBlock,Atom.act,setI,write]
  have ac : a.ints 622=m-0 := by simp [a,passSetup,runBlock,Atom.act,setI,write,hm]
  have one (i : ℕ) (hi : i<m) (u : State) (h : PassAt s u op i) (_ : u.ints 622=m-i) :
      ∃ t, Executes xs tape (block op.ops) (setI u 622 (m-(i+1))) t (8*op.ops.length) ∧
        PassAt s t op (i+1) ∧ t.ints 622=m-(i+1) := by
    let v := setI u 622 (m-(i+1))
    let t := runBlock op.ops v
    have pp := (h.ints 624 (by decide) (by decide) (by decide)).trans ptr.temp
    have pc := (h.ints 625 (by decide) (by decide) (by decide)).trans ptr.scale
    have last : u.reals 27=s.reals 27 := h.cells _ (by decide) (Or.inl (by omega))
    have ub := h.dst
    have ua := h.cursor
    have srcOut : Outside (s.ints op.start+i) (s.ints 615) i := by
      have z := apartAt apart hi; unfold Outside at *; omega
    have arr : u.reals (u.ints 618)=s.reals (s.ints op.start+i) := by rw [ua,h.cells _ (by omega) srcOut]
    have old : u.reals (u.ints 621)=s.reals (s.ints 615+i) := by rw [ub,h.cells _ (by omega) (Or.inr le_rfl)]
    have old' : u.reals (s.ints 615+i) = s.reals (s.ints 615+i) := ub ▸ old
    have same (q : ℕ) (ne₁ : q≠s.ints 615+i) (ne₂ : q≠26) : t.reals q=u.reals q := by
      have ne : q≠u.ints 621 := by omega
      cases op <;> simp [t,v,Mode.ops,runBlock,Atom.act,setI,setR,write,pp,ne,ne₂]
    have val : t.reals (s.ints 615+i)=op.eval (s.reals (s.ints 615+i)) (s.reals (s.ints op.start+i)) (s.reals 27) := by
      rw [←ub]
      cases op <;> simp [t,v,Mode.ops,Mode.eval,runBlock,Atom.act,setI,setR,write,pp,pc,realReg,last,arr,ub,show s.ints 615+i≠26 by omega,old']
    refine ⟨t,blockExec xs tape _ _,⟨⟨h.toPassFrame.toIO.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans (runIO _ _)),?_,?_,?_⟩,?_,?_⟩,?_⟩
    · cases op <;> simp +arith [t,v,Mode.ops,runBlock,Atom.act,setI,setR,write,ua]
    · intro j n₁ n₂ n₃
      cases op <;> simp [t,v,Mode.ops,runBlock,Atom.act,setI,setR,write,n₁,n₂,n₃,h.ints j n₁ n₂ n₃]
    · intro j n₁ out
      unfold Outside at out
      exact (same _ (by omega) n₁).trans (h.cells _ n₁ (by unfold Outside; omega))
    · cases op <;> simp +arith [t,v,Mode.ops,runBlock,Atom.act,setI,setR,write,ub]
    · intro j
      by_cases e : j.val=i
      · simpa [e] using val
      · have ji : j.val < i := by have := j.isLt; omega
        exact (same _ (by omega) (by omega)).trans (h.saved ⟨j.val,ji⟩)
    · cases op <;> simp [t,v,Mode.ops,runBlock,Atom.act,setI,setR,write]
  obtain ⟨t,ex,done_,_⟩ := MachineLoop.invariant xs tape _ 622 m (8*op.ops.length) (fun i u=>PassAt s u op i)
    one 0 (by omega) a initial ac
  refine ⟨t,?_,done_.toPassFrame,done_.saved⟩
  exact (blockExec xs tape (passSetup op) s).seq ex

end SeparatedGMM.MachineBasinProject
