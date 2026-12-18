import SeparatedGMM.MachineBasinNearest
import SeparatedGMM.MachineNatural
/-! Public register and scalar initialization for the original-space pilot. -/
namespace SeparatedGMM.MachineBasinDispatch
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest

structure Layout where
  coarse : ℕ
  rows : ℕ
  transposed : ℕ
  labels : ℕ
  mean : ℕ
  origin : ℕ
  matrix : ℕ
  result : ℕ

structure Inputs (s : State) (L : Layout) (k d p N : ℕ) : Prop where
  k_ : s.ints 670=k
  d_ : s.ints 671=d
  p_ : s.ints 672=p
  N_ : s.ints 673=N
  coarse : s.ints 674=L.coarse
  rows : s.ints 675=L.rows
  transposed : s.ints 676=L.transposed
  labels : s.ints 677=L.labels
  mean : s.ints 678=L.mean
  origin : s.ints 679=L.origin
  matrix : s.ints 680=L.matrix
  result : s.ints 681=L.result

structure Permanent (s : State) (L : Layout) (k d p N : ℕ) : Prop where
  count : s.ints 533=N
  labels : s.ints 534=L.labels
  dimension : s.ints 535=d
  transposed : s.ints 537=L.transposed
  mean : s.ints 538=L.mean
  groups : s.ints 539=k
  rank : s.ints 540=p
  origin : s.ints 541=L.origin
  matrix : s.ints 542=L.matrix
  result : s.ints 543=L.result
  output : s.ints 9=L.result
  words : s.ints 8=k*(d+2)

theorem Permanent.transfer {s t : State} {L k d p N} (h : Permanent s L k d p N)
    (eq : ∀ j,j=8 ∨ j=9 ∨ (533≤j ∧ j≤543) → t.ints j=s.ints j) : Permanent t L k d p N := by
  constructor <;> first
    | exact (eq _ (by decide)).trans h.count | exact (eq _ (by decide)).trans h.labels
    | exact (eq _ (by decide)).trans h.dimension | exact (eq _ (by decide)).trans h.transposed
    | exact (eq _ (by decide)).trans h.mean | exact (eq _ (by decide)).trans h.groups
    | exact (eq _ (by decide)).trans h.rank | exact (eq _ (by decide)).trans h.origin
    | exact (eq _ (by decide)).trans h.matrix | exact (eq _ (by decide)).trans h.result
    | exact (eq _ (by decide)).trans h.output | exact (eq _ (by decide)).trans h.words

theorem Inputs.transfer {s t : State} {L k d p N} (h : Inputs s L k d p N)
    (eq : ∀ j,670≤j → j≤681 → t.ints j=s.ints j) : Inputs t L k d p N := by
  constructor <;> first
    | exact (eq _ (by decide) (by decide)).trans h.k_ | exact (eq _ (by decide) (by decide)).trans h.d_
    | exact (eq _ (by decide) (by decide)).trans h.p_ | exact (eq _ (by decide) (by decide)).trans h.N_
    | exact (eq _ (by decide) (by decide)).trans h.coarse | exact (eq _ (by decide) (by decide)).trans h.rows
    | exact (eq _ (by decide) (by decide)).trans h.transposed | exact (eq _ (by decide) (by decide)).trans h.labels
    | exact (eq _ (by decide) (by decide)).trans h.mean | exact (eq _ (by decide) (by decide)).trans h.origin
    | exact (eq _ (by decide) (by decide)).trans h.matrix | exact (eq _ (by decide) (by decide)).trans h.result

def scalarInit (src dst : ℕ) : List Atom := [.mov 687 src,.num 685 dst,.num 686 15,.lit 685 0,.lit 686 1]
def cast (src dst : ℕ) := Stmt.seq (block (scalarInit src dst)) (countdown 687 (block [.add 685 685 686]))
def castCost (m : ℕ) := 40+(8+24)*m+8

theorem castExec {D n} (xs : List Bool) (tape : Tape D n) (s : State) (src dst : ℕ) (sep : dst≠15) :
    ∃ t, Executes xs tape (cast src dst) s t (castCost (s.ints src)) ∧ IO s t ∧
      (∀ j,j<685 ∨ 687<j → t.ints j=s.ints j) ∧ (∀ j,j≠15 → j≠dst → t.reals j=s.reals j) ∧
      t.reals dst = (s.ints src:ℝ) ∧ t.reals 15=1 := by
  let m := s.ints src
  let a := runBlock (scalarInit src dst) s
  let inv (i : ℕ) (t : State) := IO s t ∧ (∀ j,j<685 ∨ 687<j → t.ints j=s.ints j) ∧
    (∀ j,j≠15 → j≠dst → t.reals j=s.reals j) ∧ t.ints 685=dst ∧ t.ints 686=15 ∧ t.reals dst=(i:ℝ) ∧ t.reals 15=1
  have initial : inv 0 a := by
    refine ⟨runIO _ _,?_,?_,?_,?_,?_,?_⟩
    · intro j h; simp [a,scalarInit,runBlock,Atom.act,setI,setR,write,show j≠685 by omega,show j≠686 by omega,show j≠687 by omega]
    · intro j h h'; simp [a,scalarInit,runBlock,Atom.act,setI,setR,write,h,h']
    all_goals simp [a,scalarInit,runBlock,Atom.act,setI,setR,write,sep]
  have ca : a.ints 687=m-0 := by simp [m,a,scalarInit,runBlock,Atom.act,setI,setR,write]
  have one (i : ℕ) (_ : i<m) (u : State) (h : inv i u) (_ : u.ints 687=m-i) :
      ∃ t, Executes xs tape (block [.add 685 685 686]) (setI u 687 (m-(i+1))) t 8 ∧ inv (i+1) t ∧ t.ints 687=m-(i+1) := by
    let v := setI u 687 (m-(i+1))
    let t := runBlock [.add 685 685 686] v
    obtain ⟨io_,ints,cells,ptr,unit,sc,one⟩ := h
    refine ⟨t,blockExec xs tape _ _,⟨io_.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans (runIO _ _)),?_,?_,?_,?_,?_,?_⟩,?_⟩
    · intro j hj; simp [t,v,runBlock,Atom.act,setI,setR,write,show j≠687 by omega,ints j hj]
    · intro j h₁ h₂; simp [t,v,runBlock,Atom.act,setI,setR,write,ptr,h₂,cells j h₁ h₂]
    all_goals simp [t,v,runBlock,Atom.act,setI,setR,write,realReg,ptr,unit,sc,one,Ne.symm sep]
  obtain ⟨t,ex,ok,_⟩ := MachineLoop.invariant xs tape _ 687 m 8 inv one 0 (by omega) a initial ca
  exact ⟨t,(blockExec xs tape (scalarInit src dst) s).seq ex,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2⟩

def setupOps : List Atom := [.mov 0 671,.mov 533 673,.mov 534 677,.mov 535 671,.mov 537 676,.mov 538 678,
  .mov 539 670,.mov 540 672,.mov 541 679,.mov 542 680,.mov 543 681,.mov 9 681,.mov 682 671,.inc 682,.inc 682]
def setup := Stmt.seq (block setupOps) (.seq (MachineNatural.mul 8 670 682 683 684)
  (.seq (cast 671 18) (cast 673 20)))
def setupCost (k d N : ℕ) := 8*setupOps.length+((40+32*(d+2))*k+24+(castCost d+castCost N))

structure SetupFrame (s t : State) : Prop extends IO s t where
  cells : ∀ j,j≠15 → j≠18 → j≠20 → t.reals j=s.reals j

theorem setupExec {d n k N p} (xs : List Bool) (tape : Tape d n) (s : State) (L : Layout)
    (cfg : Inputs s L k d p N) :
    ∃ t, Executes xs tape setup s t (setupCost k d N) ∧ SetupFrame s t ∧ Inputs t L k d p N ∧
      Permanent t L k d p N ∧ t.ints 0=d ∧ t.reals 18=(d:ℝ) ∧ t.reals 20=(N:ℝ) := by
  let a := runBlock setupOps s
  obtain ⟨b,eb,bw,bi,bd⟩ := MachineNatural.mulExec xs tape 8 670 682 683 684 a
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ak : a.ints 670=k := cfg.k_
  have ad : a.ints 682=d+2 := by change s.ints 671+1+1=d+2; rw [cfg.d_]
  rw [ak,ad] at eb bw
  have ai (j) (hj : 670≤j) (hp : j≤681) : a.ints j=s.ints j := by
    simp [a,runBlock,setupOps,Atom.act,setI,write,
      show j≠682 by omega,
      show j≠9 by omega,
      show j≠543 by omega,
      show j≠542 by omega,
      show j≠541 by omega,
      show j≠540 by omega,
      show j≠539 by omega,
      show j≠538 by omega,
      show j≠537 by omega,
      show j≠535 by omega,
      show j≠534 by omega,
      show j≠533 by omega,
      show j≠0 by omega]
  have bcfg := cfg.transfer (fun j hj hp => (bi j (by omega) (by omega) (by omega)).trans (ai j hj hp))
  obtain ⟨c,ec,ioC,ci,cr,cv,_⟩ := castExec xs tape b 671 18 (by decide)
  have ccfg := bcfg.transfer (fun j _ h => ci j (Or.inl (by omega)))
  obtain ⟨t,et,ioT,ti,tr,tv,_⟩ := castExec xs tape c 673 20 (by decide)
  have tcfg := ccfg.transfer (fun j _ h => ti j (Or.inl (by omega)))
  have orig (j : ℕ) (hj : j<682) (hn : j≠8) : t.ints j=a.ints j :=
    (ti _ (Or.inl (by omega))).trans ((ci _ (Or.inl (by omega))).trans (bi _ hn (by omega) (by omega)))
  have ioB : IO a b := ⟨bd.2.2.1,bd.2.2.2.1,bd.2.2.2.2,bd.2.1⟩
  refine ⟨t,?_,⟨(runIO setupOps s).trans (ioB.trans (ioC.trans ioT)),fun j h₁ h₂ h₃ =>
    (tr j h₁ h₃).trans ((cr j h₁ h₂).trans (congrFun bd.1 j))⟩,tcfg,?_,?_,?_,?_⟩
  · rw [bcfg.d_] at ec
    rw [ccfg.N_] at et
    exact (blockExec xs tape setupOps s).seq (eb.seq (ec.seq et))
  · exact ⟨(orig 533 (by decide) (by decide)).trans cfg.N_,
      (orig 534 (by decide) (by decide)).trans cfg.labels,
      (orig 535 (by decide) (by decide)).trans cfg.d_,
      (orig 537 (by decide) (by decide)).trans cfg.transposed,
      (orig 538 (by decide) (by decide)).trans cfg.mean,
      (orig 539 (by decide) (by decide)).trans cfg.k_,
      (orig 540 (by decide) (by decide)).trans cfg.p_,
      (orig 541 (by decide) (by decide)).trans cfg.origin,
      (orig 542 (by decide) (by decide)).trans cfg.matrix,
      (orig 543 (by decide) (by decide)).trans cfg.result,
      (orig 9 (by decide) (by decide)).trans cfg.result,
      (ti 8 (by decide)).trans ((ci 8 (by decide)).trans bw)⟩
  · exact (orig _ (by decide) (by decide)).trans cfg.d_
  · exact (tr 18 (by decide) (by decide)).trans (cv.trans (congrArg Nat.cast bcfg.d_))
  · exact tv.trans (congrArg Nat.cast ccfg.N_)

end SeparatedGMM.MachineBasinDispatch
