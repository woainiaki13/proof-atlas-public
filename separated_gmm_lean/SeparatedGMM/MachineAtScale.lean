import SeparatedGMM.MachineMask
import SeparatedGMM.MachinePhysicalViews

/-! Execute the physical view reader on the rotated endpoints of an unlabeled
pair. Register 37 is the option discriminant. Rejected rows need no payload. -/
noncomputable section
namespace SeparatedGMM.MachineAtScale
open Machine MachineSigns MachineCompiler MachineViewPart MachinePhysicalViews MachinePairStats MachineTensorNetwork
open PhysicalSplit PhysicalEdge TensorPhysicalArray

def enc {r} (s : State) (P M : ℕ) (v : TrainingViews.View r) : Prop :=
  match v with
  | none => s.ints 37=0
  | some (p,m) => s.ints 37=1 ∧ Vector s P (fun i=>p i) ∧ Vector s M (fun i=>m i)

structure MaskBank {m H} (s : State) (screen : PhysicalMask.Mask m H) (X Y r : ℕ) : Prop where
  size : s.ints 36=H
  dim : s.ints 30=m
  x : s.ints 31=X+(r+r)
  y : s.ints 32=Y+(r+r)
  center : 30≤s.ints 33
  radii : 30≤s.ints 34
  limit : 30≤s.ints 35
  centersAt : MachineMask.centersAt s (s.ints 33) screen.c
  radiiAt : reads s (s.ints 34) (TensorPhysicalArray.radii screen)
  limitAt : realReg s 35=pairLimit screen

theorem panelAt {d r m} (s : State) (X : ℕ) (x : Point d) (h : (r+r)+m≤d) (rd : reads s X x) :
    reads s (X+(r+r)) (panelRows h x) := by
  intro i
  simpa [panelRows, Nat.add_assoc] using rd ((Fin.natAdd (r+r) i).castLE h)

theorem viewVal {d r m} (s : State) (X Y G gain inv : ℕ) (x y : Point d) (g : Point (r+r))
    (h : (r+r)+m≤d) (rdX : reads s X x) (rdY : reads s Y y) (rdG : reads s G g)
    (scale jitter : ℝ) (rs : s.reals inv=scale⁻¹) (rg : s.reals gain=jitter) (p : Bool) (i : Fin r) :
    expected p s r X Y G gain inv i =
      (if p then (views scale jitter (signalDiff h x y) g).1 else (views scale jitter (signalDiff h x y) g).2) i := by
  let lo := (Fin.castAdd m (Fin.castAdd r i)).castLE h
  let hi := (Fin.castAdd m (Fin.natAdd r i)).castLE h
  have low (D : ℕ) (w : Point d) (rd : reads s D w) : front s D i=w lo := rd lo
  have high (D : ℕ) (w : Point d) (rd : reads s D w) : back s D r i=w hi := by
    unfold back
    rw [show D+r+i=D+(hi:ℕ) by change D+r+i=D+(r+i); omega]
    exact rd hi
  have gl : front s G i=g (Fin.castAdd r i) := rdG (Fin.castAdd r i)
  have gh : back s G r i=g (Fin.natAdd r i) := by
    unfold back
    rw [Nat.add_assoc]; exact rdG (Fin.natAdd r i)
  cases p <;> apply Complex.ext <;>
    simp [expected,result,low X x rdX,low Y y rdY,high X x rdX,high Y y rdY,gl,gh,
      rg,rs,views,signalDiff,signalRows,hi,lo,sub_eq_add_neg] <;> ring

def code := Stmt.seq MachineMask.code (.branch (.zero 37) .skip MachinePhysicalViews.code)

theorem execute {k d r m H J n ambient} (xs : List Bool) (tape : Tape ambient n) (s : State)
    (screen : PhysicalMask.Mask m H) (Q : Rotation d) (h : (r+r)+m≤d) (base : ℝ) (a : Fin (J+1))
    (row : PhysicalViews.Row k d r) (X Y G gain inv P M : ℕ)
    (b : Bank s r X Y G gain inv P M) (mem : Mem r X Y G gain inv P M)
    (mb : MaskBank s screen X Y r) (rdX : reads s X (rotated Q row.1.1.2))
    (rdY : reads s Y (rotated Q row.1.2.2)) (rdG : reads s G row.2)
    (rs : s.reals inv=(grid base a)⁻¹) (rg : s.reals gain=Real.sqrt (PhysicalGrid.variance screen:ℝ)) :
    ∃ t c, Executes xs tape code s t c ∧
      c≤MachinePairStats.cost MachineRealFold.sqDist m+MachineMask.scanCost m*H+
        viewCost true r+viewCost false r+56 ∧ enc t P M (PhysicalGrid.atScale screen Q h base a row) ∧
      (∀ j,j<50 → j<33 ∨ 38<j → t.ints j=s.ints j) ∧ (∀ j, 30≤j → j<P → t.reals j=s.reals j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let x := rotated Q row.1.1.2
  let y := rotated Q row.1.2.2
  let pass := mask screen (panelRows h x) (panelRows h y)
  obtain ⟨u,c,hc,cb,flag,f⟩ := MachineMask.maskExec xs tape screen (panelRows h x) (panelRows h y) s mb.size mb.dim
    (by rw [mb.x]; exact mem.lx.trans (Nat.le_add_right ..)) (by rw [mb.y]; exact mem.ly.trans (Nat.le_add_right ..))
    mb.center mb.radii mb.limit (mb.x ▸ panelAt s X x h rdX) (mb.y ▸ panelAt s Y y h rdY) mb.centersAt mb.radiiAt mb.limitAt
  change u.ints 37=pass.toNat at flag
  rw [atScaleEq]
  change ∃ t c, _ ∧ _ ∧ enc t P M (if pass then _ else none) ∧ _
  cases dec : pass with
  | false =>
    have test : (Guard.zero 37).holds u := by simpa [Guard.holds,dec] using flag
    refine ⟨u,_,hc.seq (.yes test (.skip _)),by omega,?_,fun j hi away=>f.regs j hi (by omega) (by omega) (by omega) (by omega) (by omega),fun j lo _=>f.reals j lo,f.samples,f.coins,f.output⟩
    simpa [enc,dec] using test
  | true =>
    have pos : u.ints 37=1 := by simpa [dec] using flag
    have test : ¬(Guard.zero 37).holds u := by change u.ints 37≠0; omega
    have keep (j : ℕ) (hj : j<50) (away : j<30 ∨ 38<j) : u.ints j=s.ints j := f.regs j hj (by omega) (by omega) (by omega) (by omega) (by omega)
    have bu : Bank u r X Y G gain inv P M := by
      obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := b
      constructor <;> rw [keep _ (by decide) (by decide)] <;> assumption
    obtain ⟨t,run,ft,plus,minus⟩ := both xs tape u X Y G gain inv P M bu mem
    have get (D q : ℕ) (w : Point q) (l : 30≤D) (rd : reads s D w) : reads u D w :=
      fun i=>(f.reals _ (by omega)).trans (rd i)
    have ev := viewVal u X Y G gain inv x y row.2 h (get _ _ x mem.lx rdX) (get _ _ y mem.ly rdY)
      (get _ _ row.2 mem.lg rdG) (grid base a) (Real.sqrt (PhysicalGrid.variance screen:ℝ))
      ((f.reals _ mem.linv).trans rs) ((f.reals _ mem.lgain).trans rg)
    refine ⟨t,_,hc.seq (.no test run),by omega,?_,fun j hi away=>(ft.regs j hi).trans (f.regs j hi (by omega) (by omega) (by omega) (by omega) (by omega)),fun j lo lt=>(ft.reals j lo (Or.inl lt)).trans (f.reals j lo),
      ft.samples.trans f.samples,ft.coins.trans f.coins,ft.output.trans f.output⟩
    simp only [if_true,enc]
    exact ⟨(ft.regs 37 (by decide)).trans pos,fun i=>(plus i).trans (ev true i),fun i=>(minus i).trans (ev false i)⟩

end SeparatedGMM.MachineAtScale
