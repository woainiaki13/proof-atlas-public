import SeparatedGMM.MachineDimensionDispatch
import SeparatedGMM.MachineBasinCore

/-! Public real formulas and exact, bounded scans for both high-branch grids.
The only real constants are rational literals; the public multiplier is a
single fixed integer of the program. -/
noncomputable section
namespace SeparatedGMM.MachineOuterBands
open Machine MachineCompiler MachineInput MachineSigns MachineBasin MachineGaussianBatch
open MachineGeometricScan

def shared : List RealOp :=
  [.root 856 852,.root 857 853,
   .lit 858 PhaseBudget.aspect,.mul 858 858 853,.div 858 858 852,.root 858 858,
   .lit 860 1,.add 860 860 858,.cp 861 860,
   .lit 862 8000000,.mul 862 862 854,.mul 862 862 855,.mul 862 862 855,.mul 862 862 856,
   .lit 863 ScheduledBands.multiplier,.mul 863 863 857,
   .add 864 856 857,.lit 865 32,.mul 864 865 864,.lit 866 2]

def aligned (s : State) := ∀ j, 850≤j→j<867→s.ints j=j-850
structure Values (s : State) (p n k R : ℕ) where
  f : realReg s 860=1+Real.sqrt ((PhaseBudget.aspect:ℝ)*n/p)
  next : realReg s 861=1+Real.sqrt ((PhaseBudget.aspect:ℝ)*n/p)
  ratio : realReg s 862=GlobalBands.ratio k p R
  sigma : realReg s 863=ScheduledBands.multiplier*Real.sqrt n
  target : realReg s 864=32*(Real.sqrt p+Real.sqrt n)
  two : realReg s 866=2

theorem formulas (s : State) (p n k R : ℕ) (ptrs : aligned s) (hp : 0<p)
    (p2 : s.reals 2=(p:ℝ)) (n3 : s.reals 3=(n:ℝ)) (k4 : s.reals 4=(k:ℝ)) (r5 : s.reals 5=(R:ℝ)) :
    validOps s shared ∧ Values (evalOps s shared) p n k R := by
  have ppos : (0:ℝ)<p := by exact_mod_cast hp
  have one : (0:ℝ)≤(PhaseBudget.aspect:ℝ)*n/p := by positivity
  unfold aligned at ptrs
  constructor
  · simp (disch := decide) [shared,validOps,RealOp.ok,RealOp.eval,setR,realReg,write,ptrs,p2,n3,ppos.ne',one]
  · constructor <;> simp (disch := decide) [shared,evalOps,RealOp.eval,setR,realReg,write,ptrs,p2,n3,k4,r5,GlobalBands.ratio,pow_two,mul_assoc]

def scan (initial : ℕ) (bound curr factor : ℕ) := Stmt.seq (clear initial) (MachineGeometricScan.code bound curr factor initial)
def grids := Stmt.seq (MachineBasin.ops shared) (.seq (scan 1043 862 861 860) (scan 1044 864 863 866))

attribute [local irreducible] shared evalOps GlobalBands.lastPhase PhysicalEdge.gridLast MachineGeometricScan.code

theorem gridsExec {d m} (xs : List Bool) (tape : Tape d m) (s : State) (p n k R : ℕ) (ptrs : aligned s)
    (hp : 0<p) (hn : 0<n) (p2 : s.reals 2=(p:ℝ)) (n3 : s.reals 3=(n:ℝ))
    (k4 : s.reals 4=(k:ℝ)) (r5 : s.reals 5=(R:ℝ)) :
    let e := Real.sqrt ((PhaseBudget.aspect:ℝ)*n/p)
    let L := GlobalBands.lastPhase k p R e (Real.sqrt_nonneg _) (GlobalBands.manuscriptWidth p PhaseBudget.aspect n hp (by decide) hn)
    let J := PhysicalEdge.gridLast p n ScheduledBands.multiplier (by exact_mod_cast ScheduledBands.multiplierSpec.1) hn
    ∃ t, Executes xs tape grids s t (8*shared.length+((8+(32*L+8))+(8+(32*J+8)))) ∧
      t.ints 1043=L ∧ t.ints 1044=J ∧
      (∀ j,j≠1043→j≠1044→t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro e L J
  let u := evalOps s shared
  obtain ⟨safe,uv⟩ := formulas s p n k R ptrs hp p2 n3 k4 r5
  have eu := opsExec xs tape shared s safe
  let v := setI u 1043 0
  have ev : Executes xs tape (clear 1043) u v 8 := .prim rfl
  obtain ⟨ui,fu,_⟩ := (RBlock.ops shared).frame s
  change u.ints=s.ints at ui
  have regv (j) (ne : j≠1043) : v.ints j=s.ints j := by simp [v,setI,write,ne,ui]
  have valv (j) (ne : j≠1043) : realReg v j=realReg u j := by simp [realReg,v,setI,write,ne]
  have pv (j : ℕ) (ja : 850≤j) (jb : j<867) : v.ints j=j-850 := (regv j (by omega)).trans (ptrs j ja jb)
  have ns (i j : ℕ) (ia : 850 ≤ i) (ib : i<867) (ja : 850≤j) (jb : j<867) (ne : i≠j) : s.ints i≠s.ints j := by
    rw [ptrs i ia ib,ptrs j ja jb]; omega
  have c := MachineGeometricScan.bandSpec k p R e (Real.sqrt_nonneg _) (GlobalBands.manuscriptWidth p PhaseBudget.aspect n hp (by decide) hn)
  obtain ⟨w,ew,wl,_,fw⟩ := MachineGeometricScan.exec xs tape 862 861 860 1043 (by decide) (by decide) (by decide)
    (1+e) (1+e) _ L c.1 c.2 0 (Nat.zero_le _) v
    (by rw [pv _ (by decide) (by decide),pv _ (by decide) (by decide)]; decide)
    (by rw [pv _ (by decide) (by decide),pv _ (by decide) (by decide)]; decide)
    ((valv 862 (by decide)).trans uv.ratio) (by rw [valv _ (by decide),uv.next]; simp [e])
    ((valv _ (by decide)).trans uv.f) (by simp [v,setI,write])
  let y := setI w 1044 0
  have ey : Executes xs tape (clear 1044) w y 8 := .prim rfl
  have iy (j) (a : j≠1043) (b : j≠1044) : y.ints j=s.ints j := by simp [y,setI,write,b,fw.ints j a,regv j a]
  have ry (j) (a : j≠1043) (b : j≠1044) (ne : s.ints j≠s.ints 861) : realReg y j=realReg u j := by
    change y.reals (y.ints j)=_
    rw [iy j a b]
    change w.reals (s.ints j)=u.reals (u.ints j)
    rw [fw.reals _ (by rwa [regv _ (by decide)]),ui]; rfl
  have py (j : ℕ) (ja : 850≤j) (jb : j<867) : y.ints j=j-850 := (iy j (by omega) (by omega)).trans (ptrs j ja jb)
  have spec := MachineGeometricScan.scaleSpec p n ScheduledBands.multiplier (by exact_mod_cast ScheduledBands.multiplierSpec.1) hn
  obtain ⟨t,et,tj,_,ft⟩ := MachineGeometricScan.exec xs tape 864 863 866 1044 (by decide) (by decide) (by decide)
    (ScheduledBands.multiplier*Real.sqrt n) 2 _ J spec.1 spec.2 0 (Nat.zero_le _) y
    (by rw [py _ (by decide) (by decide),py _ (by decide) (by decide)]; decide)
    (by rw [py _ (by decide) (by decide),py _ (by decide) (by decide)]; decide)
    ((ry 864 (by decide) (by decide) (ns _ _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans uv.target)
    (by rw [ry 863 (by decide) (by decide) (ns _ _ (by decide) (by decide) (by decide) (by decide) (by decide)),uv.sigma]; simp)
    ((ry 866 (by decide) (by decide) (ns _ _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans uv.two) (by simp [y,setI,write])
  refine ⟨t,by simpa only [Nat.sub_zero] using eu.seq ((ev.seq ew).seq (ey.seq et)),?_,tj,
    fun j a b => (ft.ints j b).trans (iy j a b),ft.samples.trans (fw.samples.trans fu.samples),
    ft.coins.trans (fw.coins.trans fu.coins),ft.out.trans (fw.out.trans fu.output)⟩
  rw [ft.ints 1043 (by decide)]; simpa [y,setI,write] using wl

end SeparatedGMM.MachineOuterBands
