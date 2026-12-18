import SeparatedGMM.MachineRealFold
import SeparatedGMM.TensorPhysicalArray

/-! Dot products and Euclidean distances on the two scalar arrays addressed by
public pointer registers, with scalar initialization and the final square root. -/
noncomputable section
namespace SeparatedGMM.MachinePairStats
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineRealFold

def reads {m : ℕ} (s : State) (base : ℕ) (x : Fin m → ℝ) := ∀ i : Fin m, s.reals (base+i)=x i
def setup (a b len : ℕ) : List Assignment := [.copy 50 a,.copy 51 b,.copy 56 len,.const 60 0]
def reduce (a b len : ℕ) (f : F) := Stmt.seq (assignments (setup a b len))
  (.seq (.prim (.literal 60 0) rfl) (loop f))
def cost (f : F) (m : ℕ) := (MachineRealFold.cost f+24)*m+48

theorem reduceExec {d n m} (xs : List Bool) (tape : Tape d n) (f : F) (fwidth : (expr f).width≤28)
    (a b len : ℕ) (s : State) (x y : Fin m → ℝ) (_ha : a<50) (hb : b<50) (hl : len<50)
    (cnt : s.ints len=m) (la : 30≤s.ints a) (lb : 30≤s.ints b) (rx : reads s (s.ints a) x) (ry : reads s (s.ints b) y) :
    ∃ t, Executes xs tape (reduce a b len f) s t (cost f m) ∧ t.reals 0=∑ i, f.eval (data (x i) (y i)) ∧
      t.ints 60=0 ∧ (∀ j, j<50 → t.ints j=s.ints j) ∧ (∀ j, 30≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let u := assigned s (setup a b len)
  let v := setR u 60 0
  have lo (j : ℕ) (h : j<50) (i : ℕ) (h' : 50 ≤ i) : j≠i := by omega
  have p0 : v.ints 60=0 := rfl
  have va : v.ints 50=s.ints a := by simp [v,u,setR,setup,assigned,Assignment.act,setI,write]
  have vb : v.ints 51=s.ints b := by simp [v,u,setR,setup,assigned,Assignment.act,setI,write,lo b hb]
  have vc : v.ints 56=m := by simp [v,u,setR,setup,assigned,Assignment.act,setI,write,lo len hl,cnt]
  have vi (j : ℕ) (hj : j<50) : v.ints j=s.ints j := by simp [v,u,setR,setup,assigned,Assignment.act,setI,write,lo j hj]
  have vr (j : ℕ) (hj : 30≤j) : v.reals j=s.reals j := by change write s.reals 0 0 j=s.reals j; simp [write,show j≠0 by omega]
  have zero : Executes xs tape (.prim (.literal 60 0) rfl) u v 8 := by apply Executes.prim; simp [v,Machine.step,place,setR]
  obtain ⟨t,run,res,ti,tr,ts,tc,to_⟩ := sumExec xs tape f fwidth m (s.ints a) (s.ints b) v vc la lb va vb p0
  refine ⟨t,?_,?_,(ti 60 (by decide) (by decide) (by decide) (by decide)).trans p0,
    fun j hj=>(ti j (by omega) (by omega) (by omega) (by omega)).trans (vi j hj),
    fun j hj=>(tr j hj).trans (vr j hj),ts,tc,to_⟩
  · convert (assignmentsExec xs tape (setup a b len) s).seq (zero.seq run) using 1
    unfold cost; change _=8*4+(8+_); omega
  · have z : v.reals 0=0 := rfl
    rw [res,z,zero_add]
    apply Finset.sum_congr rfl; intro i _
    unfold value
    rw [vr _ (by omega),vr _ (by omega),rx i,ry i]

def radius (a b len : ℕ) := Stmt.seq (reduce a b len sqDist) (.prim (.sqrt 60 60) rfl)

theorem radiusExec {d n m} (xs : List Bool) (tape : Tape d n) (a b len : ℕ) (s : State)
    (x y : Fin m → ℝ) (ha : a<50) (hb : b<50) (hl : len<50) (cnt : s.ints len=m)
    (la : 30≤s.ints a) (lb : 30≤s.ints b) (rx : reads s (s.ints a) x) (ry : reads s (s.ints b) y) :
    ∃ t, Executes xs tape (radius a b len) s t (cost sqDist m+8) ∧ t.reals 0=TensorPhysicalArray.dist y x ∧
      t.ints 60=0 ∧ (∀ j, j<50 → t.ints j=s.ints j) ∧ (∀ j, 30≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  obtain ⟨u,run,val,pt,ui,ur,us,uc,uo⟩ := reduceExec xs tape sqDist (by decide) a b len s x y ha hb hl cnt la lb rx ry
  simp only [distanceVal] at val
  have nn : 0≤u.reals 0 := by rw [val]; exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let t := setR u 60 (Real.sqrt (u.reals 0))
  have root : Executes xs tape (.prim (.sqrt 60 60) rfl) u t 8 := by
    apply Executes.prim; simp [Machine.step,place,t,setR,pt,nn.not_gt]
  refine ⟨t,run.seq root,?_,pt,ui,?_,us,uc,uo⟩
  · simp [t,setR,pt,write,val,TensorPhysicalArray.dist]
  · intro j hj
    simp [t,setR,pt,write,show j≠0 by omega,ur j hj]

end SeparatedGMM.MachinePairStats
