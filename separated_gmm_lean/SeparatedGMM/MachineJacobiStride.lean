import SeparatedGMM.MachineJacobiMix
import SeparatedGMM.MachineJacobiPivot

/-! Counted traversal of the two interleaved complex vectors in a Jacobi update. -/
noncomputable section
namespace SeparatedGMM.MachineJacobiStride
open Machine MachineCompiler MachineInput MachineOutput MachineSigns
open MachineEMArith MachineEMLoops MachineJacobiMix
open MachineBasinNearest (Atom block runBlock blockExec)
abbrev IO := MachineBasinNearest.IO

abbrev active (j : ℕ) := j=240 ∨ j=242 ∨ j=244 ∨ j=246
def incOps : List Atom := [.inc 240,.inc 242,.inc 244,.inc 246]
def advance := Stmt.seq (.prim (.icopy 723 721) rfl) (countdown 723 (block incOps))
def body := Stmt.seq MachineJacobiMix.code advance
def code := countdown 722 body

theorem advanceExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape advance s t (56*s.ints 721+16) ∧
      (∀ j,active j → t.ints j=s.ints j+s.ints 721) ∧
      (∀ j,¬active j → j≠723 → t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  let a := setI s 723 (s.ints 721)
  let I (i : ℕ) (t : State) := (∀ j,active j → t.ints j=s.ints j+i) ∧
    (∀ j,¬active j → j≠723 → t.ints j=s.ints j) ∧ MachineNatural.SameData s t
  have one (i : ℕ) (hi : i<s.ints 721) (v : State) (h : I i v) (_ : v.ints 723=s.ints 721-i) :
      ∃ t, Executes xs tape (block incOps) (setI v 723 (s.ints 721-(i+1))) t 32 ∧
        I (i+1) t ∧ t.ints 723=s.ints 721-(i+1) := by
    let w := setI v 723 (s.ints 721-(i+1))
    let t := runBlock incOps w
    refine ⟨t,blockExec xs tape incOps w,⟨?_,?_,h.2.2⟩,rfl⟩
    · intro j hj
      have h₀ := h.1 j hj
      rcases hj with h|h|h|h <;> subst j <;>
        simp [t,w,incOps,runBlock,Atom.act,setI,write,h₀,Nat.add_assoc]
    · intro j hj htmp
      have keep := h.2.1 j hj htmp
      simp only [active,not_or] at hj
      simpa [t,w,incOps,runBlock,Atom.act,setI,write,hj,htmp] using keep
  have initial : I 0 a := by
    refine ⟨?_,?_,MachineNatural.SameData.refl s⟩
    · intro j hj; have ne : j≠723 := by rcases hj with h|h|h|h <;> omega
      simp [a,setI,write,ne]
    · intro j _ hj; simp [a,setI,write,hj]
  obtain ⟨t,e,h,_⟩ := MachineLoop.invariant xs tape (block incOps) 723 (s.ints 721) 32 I one 0
    (by omega) a initial (by simp [a,setI,write])
  refine ⟨t,?_,h⟩
  have begin_ : Executes xs tape (.prim (.icopy 723 721) rfl) s a 8 := .prim rfl
  convert begin_.seq e using 1 <;> omega

def addr (X Y stride : ℕ) (b : Bool) (i : ℕ) := (if b then Y else X)+i*stride

def apart (a b : ℕ) := a+1<b ∨ b+1<a

def separated (X Y stride m : ℕ) := ∀ i<m,∀ j<m,∀ a b : Bool, i≠j ∨ a≠b →
  apart (addr X Y stride a i) (addr X Y stride b j)

def word (s : State) (j : ℕ) : ℂ := ⟨s.reals j,s.reals (j+1)⟩

/-- Select the output belonging to the designated vector. -/
def result (s : State) (X Y stride i : ℕ) (b : Bool) : ℂ :=
  (if b then MachineJacobiMix.right else MachineJacobiMix.left)
    (s.reals 7) (s.reals 8) (word s 9)
    (word s (addr X Y stride false i)) (word s (addr X Y stride true i))

def safeCell (j : ℕ) := j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ 22<j

def outside (X Y stride m j : ℕ) := ∀ i<m,∀ b : Bool,
  j≠addr X Y stride b i ∧ j≠addr X Y stride b i+1

structure At (s t : State) (X Y stride m i : ℕ) : Prop extends IO s t where
  pointers : Pointers t (addr X Y stride false i) (addr X Y stride true i)
  stable : ∀ j, ¬active j → j≠722 → j≠723 → t.ints j=s.ints j
  values : ∀ q<m, ∀ b, word t (addr X Y stride b q)=
    if q < i then result s X Y stride q b else word s (addr X Y stride b q)
  cells : ∀ j, safeCell j → outside X Y stride m j → t.reals j=s.reals j

private theorem absWord (s : State) {X Y} (p : Pointers s X Y) :
    asComplex s 30 31=word s X ∧ asComplex s 32 33=word s Y := by
  simp [asComplex,word,readR,realReg,p.xr,p.xi,p.yr,p.yi]

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) {X Y stride m : ℕ}
    (p : Pointers s X Y) (cn : s.ints 722=m) (st : s.ints 721=stride) (sep : separated X Y stride m) :
    ∃ t c, Executes xs tape code s t c ∧ c≤(56*stride+872)*m+8 ∧ At s t X Y stride m m := by
  have addrF (i : ℕ) : addr X Y stride false i=X+i*stride := rfl
  have addrT (i : ℕ) : addr X Y stride true i=Y+i*stride := rfl
  have above (i : ℕ) (b : Bool) : 22<addr X Y stride b i := by
    cases b <;> simp only [addrF,addrT] <;> have := p.xlow <;> have := p.ylow <;> omega
  have small (j : ℕ) (lo : j≤22) : outside X Y stride m j := by
    intro i _ b; have := above i b; omega
  have init : At s s X Y stride m 0 := by
    refine ⟨.refl s,?_,fun _ _ _ _ => rfl,?_,fun _ _ _ => rfl⟩
    · simpa [addr] using p
    · simp
  let I := fun i t => At s t X Y stride m i
  have iterate (i : ℕ) (hi : i<m) (u : State) (h : I i u) (_ : u.ints 722=m-i) :
      ∃ t c, Executes xs tape body (setI u 722 (m-(i+1))) t c ∧ c≤56*stride+848 ∧
        I (i+1) t ∧ t.ints 722=m-(i+1) := by
    let v := setI u 722 (m-(i+1))
    let x := addr X Y stride false i
    let y := addr X Y stride true i
    have vi (j : ℕ) (ne : j≠722) : v.ints j=u.ints j := by simp [v,setI,write,ne]
    have vf : Fixed v := fun j hj => (vi _ (by unfold ptr;omega)).trans (h.pointers.base j hj)
    have vp : Pointers v x y := ⟨vf,(vi _ (by decide)).trans h.pointers.xr,(vi _ (by decide)).trans h.pointers.xi,
      (vi _ (by decide)).trans h.pointers.yr,(vi _ (by decide)).trans h.pointers.yi,h.pointers.xlow,h.pointers.ylow,h.pointers.disjoint⟩
    obtain ⟨w,c,e,bnd,f,eqx,eqy⟩ := MachineJacobiMix.execute xs tape v vp
    obtain ⟨t,stepT,tinc,tsame,td⟩ := advanceExec xs tape w
    have wi (j : ℕ) := congrFun f.ints j
    have wp : Pointers w x y := ⟨fun j hj => (wi _).trans (vf j hj),(wi _).trans vp.xr,(wi _).trans vp.xi,
      (wi _).trans vp.yr,(wi _).trans vp.yi,vp.xlow,vp.ylow,vp.disjoint⟩
    have strideW : w.ints 721=stride := (wi _).trans ((vi _ (by decide)).trans
      ((h.stable 721 (by decide +revert) (by decide) (by decide)).trans st))
    have tf : Fixed t := by
      intro j hj
      have bound : ptr j≤224 := by unfold ptr;omega
      exact (tsame _ (by unfold active;omega) (by omega)).trans (wp.base j hj)
    have nxt (b : Bool) : addr X Y stride b (i+1)=addr X Y stride b i+stride := by simp [addr,Nat.add_mul,Nat.add_assoc]
    have tp : Pointers t (addr X Y stride false (i+1)) (addr X Y stride true (i+1)) := by
      refine ⟨tf,?_,?_,?_,?_,above _ _,above _ _,?_⟩
      · rw [nxt,tinc _ (by decide +revert),strideW,wp.xr]
      · rw [nxt,tinc _ (by decide +revert),strideW,wp.xi];omega
      · rw [nxt,tinc _ (by decide +revert),strideW,wp.yr]
      · rw [nxt,tinc _ (by decide +revert),strideW,wp.yi];omega
      · rw [nxt,nxt]; have := vp.disjoint; change x+stride+1<y+stride ∨ y+stride+1<x+stride;omega
    have reg (j : ℕ) (lo : 7≤j) (hi' : j≤10) : readR v j=s.reals j := by
      rw [readR,realReg,vf _ (by omega)]
      exact h.cells j (by unfold safeCell;omega) (small _ (by omega))
    have ph : asComplex v 9 10=word s 9 := by
      rw [asComplex,reg 9 (by decide) (by decide),reg 10 (by decide) (by decide)];rfl
    have vx : word v x=word s x := by simpa [x] using h.values i hi false
    have vy : word v y=word s y := by simpa [y] using h.values i hi true
    rw [(absWord w wp).1,(absWord v vp).1,(absWord v vp).2,reg 7 (by decide) (by decide),
      reg 8 (by decide) (by decide),ph,vx,vy] at eqx
    rw [(absWord w wp).2,(absWord v vp).1,(absWord v vp).2,reg 7 (by decide) (by decide),
      reg 8 (by decide) (by decide),ph,vx,vy] at eqy
    have tc (j : ℕ) : t.reals j=w.reals j := congrFun td.1 j
    have tw (j : ℕ) : word t j=word w j := by simp [word,tc]
    refine ⟨t,_,e.seq stepT,by rw [strideW];omega,⟨h.toIO.trans ⟨td.2.2.1.trans f.samples,
      td.2.2.2.1.trans f.coins,td.2.2.2.2.trans f.output,td.2.1.trans f.inputPos⟩,tp,?_,?_,?_⟩,?_⟩
    · intro j a b c'; exact (tsame j a c').trans ((wi j).trans ((vi j b).trans (h.stable j a b c')))
    · intro q hq b
      rw [tw]
      by_cases qi : q=i
      · subst q; rw [if_pos (Nat.lt_succ_self i)];cases b
        · exact eqx
        · exact eqy
      · let z := addr X Y stride b q
        have ax : apart z x := sep q hq i hi b false (.inl qi)
        have ay : apart z y := sep q hq i hi b true (.inl qi)
        have high := above q b
        change 22<z at high
        unfold apart at ax ay
        have noz (j : ℕ) (hj : j=z ∨ j=z+1) : w.reals j=u.reals j :=
          f.cells j (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))) (by omega) (by omega) (by omega) (by omega)
        have same : word w z=word u z := by simp [word,noz _ (Or.inl rfl),noz _ (Or.inr rfl)]
        change word w z=_
        rw [same,h.values q hq b]
        by_cases hqi : q < i
        · rw [if_pos hqi,if_pos (show q < i+1 by omega)]
        · rw [if_neg hqi,if_neg (show ¬q < i+1 by omega)]
    · intro j good out
      obtain ⟨xx,xx'⟩ := out i hi false
      obtain ⟨yy,yy'⟩ := out i hi true
      exact (tc j).trans ((f.cells j good xx xx' yy yy').trans (h.cells j good out))
    · rw [tsame 722 (by decide +revert) (by decide),wi];rfl
  obtain ⟨t,c,e,cap,h,_⟩ := MachineAnnulusFloodSweep.boundedLoop xs tape body 722 m (56*stride+848)
    I iterate 0 (by omega) s init (by simpa using cn)
  exact ⟨t,c,e,by simpa [Nat.add_assoc] using cap,h⟩

end SeparatedGMM.MachineJacobiStride
