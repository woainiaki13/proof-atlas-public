import SeparatedGMM.MachineViewPart
import SeparatedGMM.MachineTensorNetwork

/-! Generate both complex jittered views on ordinary real arrays. The two
passes for each view write respectively its real and imaginary components. -/
noncomputable section
namespace SeparatedGMM.MachinePhysicalViews
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineViewPart MachineTensorRow
  MachineTensorNetwork MachinePairStats

structure Mem (r X Y G gain inv P M : ℕ) : Prop where
  lx : 30≤X
  ly : 30≤Y
  lg : 30≤G
  lgain : 30≤gain
  linv : 30 ≤ inv
  bx : X+2*r≤P
  by_ : Y+2*r≤P
  bg : G+2*r≤P
  bgain : gain<P
  binv : inv<P
  order : P+2*r≤M

def front (s : State) (D i : ℕ) := s.reals (D+i)
def back (s : State) (D r i : ℕ) := s.reals (D+r+i)
def expected (p : Bool) (s : State) (r X Y G gain inv i : ℕ) : ℂ :=
  ⟨result p (s.reals inv) (s.reals gain) (front s X i) (front s Y i) (front s G i),
   result p (s.reals inv) (s.reals gain) (back s X r i) (back s Y r i) (back s G r i)⟩

def view (plus : Bool) := Stmt.seq (MachineViewPart.code false plus) (MachineViewPart.code true plus)
def viewCost (plus : Bool) (r : ℕ) := MachineViewPart.cost false plus r+MachineViewPart.cost true plus r

structure Frame (s t : State) (D r : ℕ) : Prop where
  regs : ∀ j, j<50 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → j<D ∨ D+2*r≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem Half {d n r} (xs : List Bool) (tape : Tape d n) (plus : Bool) (s : State) (X Y G gain inv P M : ℕ)
    (b : Bank s r X Y G gain inv P M) (m : Mem r X Y G gain inv P M) :
    let D := if plus then P else M
    ∃ t, Executes xs tape (view plus) s t (viewCost plus r) ∧ Frame s t D r ∧
      Vector t D (fun i : Fin r=>expected plus s r X Y G gain inv i) := by
  intro D
  obtain ⟨a,ha,fa,va⟩ := partExec xs tape false plus s X Y G gain inv P M b m.lx m.ly m.lg m.lgain m.linv m.bx m.by_ m.bg m.bgain m.binv m.order
  obtain ⟨t,ht,ft,vt⟩ := partExec xs tape true plus a X Y G gain inv P M (b.carry fa.regs)
    m.lx m.ly m.lg m.lgain m.linv m.bx m.by_ m.bg m.bgain m.binv m.order
  have df : dest false plus P M=D := by simp [dest,D]
  have dt : dest true plus P M=D+1 := rfl
  have pd : P≤D := by have := m.order; cases plus <;> simp [D]; omega
  have pLo : 30≤P := m.lx.trans ((Nat.le_add_right ..).trans m.bx)
  have before (j : ℕ) (lo : 30≤j) (low : j<P) : a.reals j=s.reals j :=
    fa.reals j lo (fun i=>by rw [df]; omega)
  refine ⟨t,ha.seq ht,⟨fun j hi=>(ft.regs j hi).trans (fa.regs j hi),?_,ft.samples.trans fa.samples,ft.coins.trans fa.coins,ft.output.trans fa.output⟩,?_⟩
  · intro j lo out
    exact (ft.reals j lo (fun i=>by rw [dt]; omega)).trans (fa.reals j lo (fun i=>by rw [df]; omega))
  · intro i
    apply Complex.ext
    · change t.reals (D+2*i)=_
      rw [ft.reals _ (by omega) (fun j=>by rw [dt]; omega),←df,va]
      simp [offset,expected,front]
    · change t.reals (D+2*i+1)=_
      rw [show D+2*i+1=dest true plus P M+2*i by rw [dt]; omega,vt]
      change result plus (a.reals inv) (a.reals gain) (a.reals (X+r+i)) (a.reals (Y+r+i)) (a.reals (G+r+i))=_
      obtain ⟨lx,ly,lg,lgain,linv,bx,by_,bg,bgain,binv,_⟩ := m
      rw [before _ linv binv,before _ lgain bgain,before _ (by omega) (by omega),before _ (by omega) (by omega),before _ (by omega) (by omega)]
      rfl

def code := Stmt.seq (view true) (view false)

theorem both {d n r} (xs : List Bool) (tape : Tape d n) (s : State) (X Y G gain inv P M : ℕ)
    (b : Bank s r X Y G gain inv P M) (m : Mem r X Y G gain inv P M) :
    ∃ t, Executes xs tape code s t (viewCost true r+viewCost false r) ∧ Frame s t P (M+r-P+r) ∧
      Vector t P (fun i : Fin r=>expected true s r X Y G gain inv i) ∧
      Vector t M (fun i : Fin r=>expected false s r X Y G gain inv i) := by
  obtain ⟨a,ha,fa,va⟩ := Half xs tape true s X Y G gain inv P M b m
  obtain ⟨t,ht,ft,vt⟩ := Half xs tape false a X Y G gain inv P M (b.carry fa.regs) m
  have ord := m.order
  have pLo : 30≤P := m.lx.trans ((Nat.le_add_right ..).trans m.bx)
  have past (j : ℕ) (lo : 30≤j) (low : j<P) : a.reals j=s.reals j := fa.reals j lo (Or.inl low)
  refine ⟨t,ha.seq ht,⟨fun j hi=>(ft.regs j hi).trans (fa.regs j hi),fun j lo out=>
    (ft.reals j lo (by change j<M ∨ M+2*r≤j; omega)).trans (fa.reals j lo (by change j<P ∨ P+2*r≤j; omega)),
    ft.samples.trans fa.samples,ft.coins.trans fa.coins,ft.output.trans fa.output⟩,?_,?_⟩
  · intro i
    have val := va i
    change cell a P i=_ at val
    unfold cell atCell at val ⊢
    rw [ft.reals _ (by omega) (Or.inl (by change _<M; omega)),ft.reals _ (by omega) (Or.inl (by change _<M; omega))]
    exact val
  · intro i
    have val := vt i
    change cell t M i=expected false a r X Y G gain inv i at val
    rw [val]
    obtain ⟨lx,ly,lg,lgain,linv,bx,by_,bg,bgain,binv,_⟩ := m
    simp only [expected,front,back,past _ linv binv,past _ lgain bgain]
    congr 2 <;> apply past <;> omega

end SeparatedGMM.MachinePhysicalViews
