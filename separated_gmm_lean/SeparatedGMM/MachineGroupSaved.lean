import SeparatedGMM.MachineGroupCentroid

/-! Write one complete center and standard-deviation proxy from a connected
component of the observed panel. Consumers use the same packed row on every phase. -/
noncomputable section
namespace SeparatedGMM.MachineGroupSaved
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachinePairStats
open MachineGroupKey PhaseRecovery
open scoped BigOperators

def setup : List Assignment := [.copy 25 24, .copy 23 16]
def tailCmd := Stmt.seq (radius 17 25 16) (.seq (.prim (.div 24 60 19) rfl) (inc 24))
def command := Stmt.seq (assignments setup) (.seq MachineGroupCentroid.allColumns tailCmd)
def price (m q : ℕ) := 16+((MachineGroupCentroid.price m+24)*q+8)+(MachinePairStats.cost MachineRealFold.sqDist q+8+16)

theorem distValue {q : ℕ} (x y : Vec q) :
    TensorPhysicalArray.dist (fun j=>y j) (fun j=>x j)=dist x y := by
  rw [EuclideanSpace.dist_eq]
  simp [TensorPhysicalArray.dist,Real.dist_eq]

theorem execute {d n m q} (xs : List Bool) (tape : Tape d n) (s : State)
    (P : Panel (Vec q) m) (x : Fin m) (rad : ℝ) (rnz : rad≠0)
    (dim : s.ints 16=q) (len : s.ints 18=m)
    (rlo : 30≤s.ints 19) (radEnd : s.ints 19<s.ints 24) (radV : realReg s 19=rad)
    (point : 30≤s.ints 17) (pointEnd : s.ints 17+q≤s.ints 24)
    (lo : 30≤s.ints 21) (obs : 30≤s.ints 22) (divisor : 30≤s.ints 27)
    (maskEnd : s.ints 21+m≤s.ints 24) (obsEnd : s.ints 22+q*m≤s.ints 24)
    (countEnd : s.ints 27<s.ints 24) (count : realReg s 27=(component P.graph x).card)
    (mask : reads s (s.ints 21) (bit (component P.graph x)))
    (values : ∀ j : Fin q, reads s (s.ints 22+j.val*m) (fun i=>P.sample i j))
    (row : reads s (s.ints 17) (fun j=>P.sample x j)) :
    ∃ t, Executes xs tape command s t (price m q) ∧
      reads t (s.ints 24) (fun j=>(saved P rad x).center j) ∧
      t.reals (s.ints 24+q)=(saved P rad x).scale ∧
      t.ints 24=s.ints 24+(q+1) ∧
      (∀ j,j<49 → j≠22 → j≠23 → j≠24 → j≠25 → t.ints j=s.ints j) ∧
      (∀ j,30≤j → (j<s.ints 24 ∨ s.ints 24+(q+1)≤j) → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s setup
  have ai (j : ℕ) (n1 : j≠25) (n2 : j≠23) : a.ints j=s.ints j := by
    simp [a,setup,assigned,Assignment.act,setI,write,n1,n2]
  have cp : a.ints 25=s.ints 24 := rfl
  have cn : a.ints 23=q := dim
  have dest : a.ints 24=s.ints 24 := rfl
  let U := component P.graph x
  let C := groupMean P.sample U
  obtain ⟨b,ec,cent,bd,bi,br,bs,bc,bo⟩ := MachineGroupCentroid.columns xs tape a P.sample U
    ⟨x,component_self ..⟩ len cn lo obs divisor maskEnd obsEnd countEnd count mask values
  rw [dest] at cent bd br
  have bi' (j : ℕ) (hj : j<49) (n1 : j≠22) (n2 : j≠23) (n3 : j≠24) (n4 : j≠25) :
      b.ints j=s.ints j := (bi j hj n1 n2 n3).trans (ai j n4 n2)
  have b25 : b.ints 25=s.ints 24 := (bi 25 (by decide) (by decide) (by decide) (by decide)).trans cp
  have b17 := bi' 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b16 := bi' 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b19 := bi' 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  have rb : reads b (b.ints 17) (fun j=>P.sample x j) := by
    intro j;rw [b17,br _ (by omega) (Or.inl (by have := j.isLt;omega))]; exact row j
  obtain ⟨u,er,dist_,ptr,ui,ur,us,uc,uo⟩ := radiusExec xs tape 17 25 16 b (fun j=>P.sample x j) (fun j=>C j)
    (by decide) (by decide) (by decide) (b16.trans dim) (by rwa [b17]) (by rw [b25];omega) rb (b25 ▸ cent)
  rw [distValue] at dist_
  have urad : realReg u 19=rad := by
    unfold realReg;rw [ui 19 (by decide),b19,ur _ rlo,br _ rlo (Or.inl radEnd)];exact radV
  have nz : realReg u 19≠0 := urad ▸ rnz
  let v := setR u 24 (realReg u 60/realReg u 19)
  have ed : Executes xs tape (.prim (.div 24 60 19) rfl) u v 8 := by
    apply Executes.prim;simpa [Machine.step,place,v,setR,realReg] using (show u.reals (u.ints 19)≠0 from nz)
  let t := setI v 24 (v.ints 24+1)
  have ei : Executes xs tape (inc 24) v t 8 := .prim rfl
  have ud := (ui 24 (by decide)).trans bd
  have tr (j : ℕ) (hj : 30≤j) (ne : j≠s.ints 24+q) : t.reals j=b.reals j := by
    simp [t,v,setI,setR,write,ud,ne,ur j hj]
  refine ⟨t,?_,?_,?_,?_,?_,?_,us.trans bs,uc.trans bc,uo.trans bo⟩
  · convert (assignmentsExec xs tape setup s).seq (ec.seq (er.seq (ed.seq ei))) using 1
    unfold price;rw [show setup.length=2 by rfl];omega
  · intro j
    rw [tr _ (by omega) (by have := j.isLt;omega)];exact cent j
  · change write u.reals (u.ints 24) _ (s.ints 24+q)=_
    rw [ud];simp only [write,if_true,realReg,ptr,dist_]; rw [show u.reals (u.ints 19)=rad from urad];rfl
  · simp [t,v,setI,setR,write,ud,Nat.add_assoc]
  · intro j hj n1 n2 n3 n4
    simp [t,v,setI,setR,write,n3,ui j (by omega),bi' j hj n1 n2 n3 n4]
  · intro j hj other
    rw [tr _ hj (by omega),br j hj (by omega)];rfl

end SeparatedGMM.MachineGroupSaved
