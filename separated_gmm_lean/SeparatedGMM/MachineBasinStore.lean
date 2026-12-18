import SeparatedGMM.MachineBasinOutput
import SeparatedGMM.MachineBasinDispatchSetup

/-! Write one complete proper component in the format consumed by EM. -/
noncomputable section
open scoped BigOperators
namespace SeparatedGMM.MachineBasin
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch AffineSampling MachineBasinDispatch

def projectPorts : List Assignment :=
  [.copy 610 535,.copy 611 540,.copy 612 538,.copy 613 541,.copy 614 542,.copy 615 543,.inc 615]
def store := Stmt.seq putWeight.compile (.seq (assignments projectPorts) (.seq MachineBasinProject.program
  (.seq (MachineNatural.add 543 535 548) (.seq (assignments [.inc 543])
    (.seq putScale.compile (assignments [.inc 543]))))))
def storeBound (p d : ℕ) := 220+MachineBasinProject.cost p d+32*d

structure Stored (s t : State) (d : ℕ) (w : ℝ) (x : Point d) (σ : ℝ) : Prop where
  weight : t.reals (s.ints 543)=w
  coord : ∀ j : Fin d,t.reals (s.ints 543+1+j.val)=x j
  scale : t.reals (s.ints 543+1+d)=σ
  next : t.ints 543=s.ints 543+(d+2)
  ints : ∀ j : ℕ,j≠543 → j≠548 → (j<610 ∨ 625<j) → t.ints j=s.ints j
  other : ∀ j : ℕ,j≠17 → (j<25 ∨ 27<j) → (j<s.ints 543 ∨ s.ints 543+(d+2)≤j) → t.reals j=s.reals j
  stable : Stable s t

theorem storeExec {D n p d k N} (xs : List Bool) (tape : Tape D n) (s : State)
    (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d) (l : Fin N → Fin k) (i : Fin k) (X : Fin N → Point d)
    (hn : 0<N) (hd : 0<d) (h : ColPointers s)
    (denP : s.ints 545=20) (dimP : s.ints 544=18) (dim : s.ints 535=d) (rank : s.ints 540=p)
    (unit : s.reals 15=1) (zero : s.reals 16=0) (size : s.reals 20=(N:ℝ)) (dimension : s.reals 18=(d:ℝ))
    (count : s.reals 11=((fiber l i).card:ℝ)) (ss : s.reals 19=BasinScatter.centerEnergy (fiber l i) X)
    (wm : 32≤s.ints 538) (wo : 32≤s.ints 541) (wu : 32≤s.ints 542)
    (am : s.ints 538+d≤s.ints 543) (ao : s.ints 541+d≤s.ints 543) (au : s.ints 542+p*d≤s.ints 543)
    (m : ∀ j : Fin d,s.reals (s.ints 538+j.val)=center l X i j)
    (orig : ∀ j : Fin d,s.reals (s.ints 541+j.val)=o j)
    (mat : ∀ a : Fin p,∀ j : Fin d,s.reals (s.ints 542+a.val*d+j.val)=U a j) :
    ∃ t c, Executes xs tape store s t c ∧ c≤storeBound p d ∧
      Stored s t d (weight l i) (BasinStats.projected U o (center l X i))
        (BasinInitialization.safeScale (BasinScatter.variance (fiber l i) X):ℝ) := by
  have wp := weightSpec s h denP (size.trans_ne (by exact_mod_cast hn.ne'))
  obtain ⟨cw,ew,bw⟩ := putWeight.exec xs tape s wp.1
  let a := putWeight.run s
  let b := assigned a projectPorts
  have wa := putWeight.frame s
  have ai (j) : a.ints j=s.ints j := congrFun wa.1 j
  have bi (j : ℕ) (hj : j<610 ∨ 615<j) : b.ints j=s.ints j := by
    simp [b,projectPorts,assigned,Assignment.act,setI,write,ai,
      show j≠610 by omega,show j≠611 by omega,show j≠612 by omega,show j≠613 by omega,
      show j≠614 by omega,show j≠615 by omega]
  have b610 : b.ints 610=d := (ai 535).trans dim
  have b611 : b.ints 611=p := (ai 540).trans rank
  have b612 : b.ints 612=s.ints 538 := ai 538
  have b613 : b.ints 613=s.ints 541 := ai 541
  have b614 : b.ints 614=s.ints 542 := ai 542
  have b615 : b.ints 615=s.ints 543+1 := congrArg (·+1) (ai 543)
  have br (j) (hj : j≠s.ints 543) : b.reals j=s.reals j := wp.2.2 j hj
  obtain ⟨v,ev,f,vals⟩ := MachineBasinProject.execute xs tape b U o (center l X i) b610 b611
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (fun j => by have lt:=j.isLt; rw [b612,br _ (by omega),m])
    (fun j => by have lt:=j.isLt; rw [b613,br _ (by omega),orig])
    (fun a j => by have lt:=j.isLt;have bound:=Nat.mul_le_mul_right d a.isLt;rw [Nat.succ_mul] at bound
                   rw [b614,br _ (by omega),mat])
  have vi (j : ℕ) (hj : j<610 ∨ 625<j) : v.ints j=s.ints j :=
    (f.ints j (by omega)).trans (bi j (by omega))
  have vr (j : ℕ) (safe : j<25 ∨ 27<j) (outside : j<s.ints 543 ∨ s.ints 543+1+d≤j) :
      v.reals j=s.reals j := (f.cells j safe (by unfold MachineBasinProject.Outside;omega)).trans (br j (by omega))
  obtain ⟨z,ez,q543,qi,qd⟩ := MachineNatural.addExec xs tape 543 535 548 v (by decide)
  let y := assigned z [.inc 543]
  have yi (j : ℕ) (h1 : j≠543) (h2 : j≠548) (h3 : j<610 ∨ 625<j) : y.ints j=s.ints j := by
    simp [y,assigned,Assignment.act,setI,write,h1,qi j h2 h1,vi j h3]
  have y543 : y.ints 543=s.ints 543+1+d := by
    simp [y,assigned,Assignment.act,setI,write,q543,vi 543 (by decide),vi 535 (by decide),dim];omega
  have yr (j) : y.reals j=v.reals j := congrFun qd.1 j
  have fix := colPointersOf h (fun j hj hk => yi _ (by omega) (by omega) (by omega))
  have scalar := scaleSpec y fix hd (fiber l i) X ((yi _ (by decide) (by decide) (by decide)).trans dimP)
    (by rw [yr,vr _ (by decide) (Or.inl (by omega)),dimension])
    (by rw [yr,vr _ (by decide) (Or.inl (by omega)),unit])
    (by rw [yr,vr _ (by decide) (Or.inl (by omega)),zero])
    (by rw [yr,vr _ (by decide) (Or.inl (by omega)),count])
    (by rw [yr,vr _ (by decide) (Or.inl (by omega)),ss]) (by omega)
  obtain ⟨cf,ef,bd⟩ := putScale.exec xs tape y scalar.1
  let g := putScale.run y
  let t := assigned g [.inc 543]
  have gf := putScale.frame y
  have gi (j) : g.ints j=y.ints j := congrFun gf.1 j
  have tr (j) (ne : j≠s.ints 543+1+d) (ne' : j≠17) : t.reals j=v.reals j :=
    (scalar.2.2 j (by rwa [y543]) ne').trans (yr j)
  have st : Stable s v := ⟨f.samples.trans wa.2.1.samples,f.coins.trans wa.2.1.coins,
    f.output.trans wa.2.1.output,f.inputPos.trans wa.2.1.input⟩
  have st2 : Stable v y := ⟨qd.2.2.1,qd.2.2.2.1,qd.2.2.2.2,qd.2.1⟩
  refine ⟨t,_,ew.seq ((assignmentsExec xs tape projectPorts a).seq
    (ev.seq (ez.seq ((assignmentsExec xs tape [.inc 543] z).seq (ef.seq (assignmentsExec xs tape [.inc 543] g)))))),?_,?_,?_,?_,?_,?_,?_,
    (st.trans st2).trans ⟨gf.2.1.samples,gf.2.1.coins,gf.2.1.output,gf.2.1.input⟩⟩
  · change cw+(8*7+(MachineBasinProject.cost p d+(32*v.ints 535+16+(8+(cf+8)))))≤_
    have w : putWeight.cap=8 := by decide
    have cap : putScale.cap=64 := by decide
    rw [vi 535 (by decide),dim];unfold storeBound;omega
  · rw [tr _ (by omega) (by omega),f.cells _ (Or.inr (by omega)) (Or.inl (by omega))]
    exact wp.2.1.trans (by rw [count,size];rfl)
  · intro j;have lt:=j.isLt
    rw [tr _ (by omega) (by omega)];simpa only [b615] using vals j
  · simpa only [y543] using scalar.2.1
  · simp [t,assigned,Assignment.act,setI,write,gi,y543];omega
  · intro j h1 h2 h3
    simp [t,assigned,Assignment.act,setI,write,h1,gi,yi j h1 h2 h3]
  · intro j h17 safe outside
    exact (tr _ (by omega) h17).trans (vr _ safe (by omega))

end SeparatedGMM.MachineBasin
