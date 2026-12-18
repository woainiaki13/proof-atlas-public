import SeparatedGMM.MachineJacobiPlane

/-! Recover a winning row and column from the linear pivot register. -/
namespace SeparatedGMM.MachineJacobiUnpack
open Machine MachineCompiler MachineInput MachineOutput MachineSigns
open MachineBasinNearest (Atom block runBlock blockExec)
open MachineJacobiPlane (index)
open MachineJacobiPivot (width)
abbrev Data := MachineNatural.SameData

def initOps : List Atom := [.mov 725 711,.num 726 0,.num 727 0,.mov 728 700]
def rollOps : List Atom := [.inc 726,.num 727 0,.mov 728 700]
def next := Stmt.seq (.prim (.dec 728) rfl) (.branch (.zero 728) (block rollOps) (block [.inc 727]))
def code := Stmt.seq (block initOps) (countdown 725 next)

structure At (s t : State) (n q : ℕ) : Prop where
  stable : ∀ j, j<725 ∨ 728<j → t.ints j=s.ints j
  data : Data s t
  offset : t.ints 726*n+t.ints 727=q
  col : t.ints 727<n
  gap : t.ints 728=n-t.ints 727

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) {n i j : ℕ}
    (h : s.ints 700=n) (pos : j<n) (q : s.ints 711=i*n+j) :
    ∃ t c, Executes xs tape code s t c ∧ c≤64*(i*n+j)+40 ∧
      (∀ k, k<725 ∨ 728<k → t.ints k=s.ints k) ∧ Data s t ∧ t.ints 726=i ∧ t.ints 727=j := by
  let m := i*n+j
  let a := runBlock initOps s
  have ht : 0<n := by omega
  have init : At s a n 0 := by
    refine ⟨?_,MachineNatural.SameData.refl s,by simp [a,initOps,runBlock,Atom.act,setI,write],
      by simpa [a,initOps,runBlock,Atom.act,setI,write] using ht,by simp [a,initOps,runBlock,Atom.act,setI,write,h]⟩
    intro k hk
    simp [a,initOps,runBlock,Atom.act,setI,write,show k≠725 by omega,show k≠726 by omega,
      show k≠727 by omega,show k≠728 by omega]
  have iterate (q : ℕ) (_ : q<m) (u : State) (z : At s u n q) (_ : u.ints 725=m-q) :
      ∃ t c, Executes xs tape next (setI u 725 (m-(q+1))) t c ∧ c≤40 ∧ At s t n (q+1) ∧ t.ints 725=m-(q+1) := by
    let v := setI u 725 (m-(q+1))
    let w := setI v 728 (v.ints 728-1)
    have dec_ : Executes xs tape (.prim (.dec 728) rfl) v w 8 := .prim rfl
    have dim : u.ints 700=n := (z.stable 700 (by omega)).trans h
    have g := z.gap
    have b := z.col
    have off := z.offset
    have st (k : ℕ) (hk : k<725 ∨ 728<k) : w.ints k=s.ints k := by
      simpa [w,v,setI,write,show k≠725 by omega,show k≠728 by omega] using z.stable k hk
    by_cases last : u.ints 727+1=n
    · have zero : w.ints 728=0 := by simp [w,v,setI,write,g];omega
      let t := runBlock rollOps w
      refine ⟨t,_,dec_.seq (.yes (g:=.zero 728) zero (blockExec xs tape rollOps w)),by decide,⟨?_,z.data,?_,?_,?_⟩,rfl⟩
      · intro k hk
        simpa [t,rollOps,runBlock,Atom.act,setI,write,show k≠726 by omega,show k≠727 by omega,show k≠728 by omega] using st k hk
      · simp [t,w,v,rollOps,runBlock,Atom.act,setI,write,Nat.add_mul];omega
      · exact ht
      · simpa [t,w,v,rollOps,runBlock,Atom.act,setI,write] using dim
    · have more : w.ints 728≠0 := by simp [w,v,setI,write,g];omega
      let t := runBlock [.inc 727] w
      refine ⟨t,_,dec_.seq (.no (g:=.zero 728) more (blockExec xs tape [.inc 727] w)),by decide,⟨?_,z.data,?_,?_,?_⟩,rfl⟩
      · intro k hk;simpa [t,runBlock,Atom.act,setI,write,show k≠727 by omega] using st k hk
      · simp [t,w,v,runBlock,Atom.act,setI,write];omega
      · simp [t,w,v,runBlock,Atom.act,setI,write];omega
      · simp [t,w,v,runBlock,Atom.act,setI,write,g];omega
  obtain ⟨t,c,ex,cap,b,_⟩ := MachineAnnulusFloodSweep.boundedLoop xs tape next 725 m 40 (fun q t => At s t n q)
    iterate 0 (by omega) a init (by simpa [a,initOps,runBlock,Atom.act,setI,write,m] using q)
  have off : t.ints 726*n+t.ints 727=i*n+j := b.offset
  have cols := congrArg (· % n) off
  simp [Nat.add_mod,Nat.mod_eq_of_lt b.col,Nat.mod_eq_of_lt pos] at cols
  refine ⟨t,_,(blockExec xs tape initOps s).seq ex,?_,b.stable,b.data,Nat.eq_of_mul_eq_mul_right ht (by omega),cols⟩
  change 32+c≤64*(i*n+j)+40
  simp [m] at cap;omega

theorem pivotLinear {m : ℕ} (A : JacobiLoop.Mat m) (q : ℕ)
    (h : MachineJacobiPivot.entry m q=JacobiLoop.pivot A) :
    q=index (JacobiLoop.pivot A).1 * width m + index (JacobiLoop.pivot A).2 := by
  have neq := (JacobiLoop.pivotSpec A).1
  by_cases b : q<width m*width m
  · rw [MachineJacobiPivot.entry,dif_pos b] at h
    have he := congrArg (MachineJacobiPivot.pairIndex m) h
    rw [Equiv.apply_symm_apply] at he
    exact (congrArg Fin.val he).trans (MachineJacobiPivot.pairIndex_val _)
  · change (if h' : q<width m*width m then _ else _) = _ at h
    rw [dif_neg b] at h
    simp [←h] at neq

end SeparatedGMM.MachineJacobiUnpack
