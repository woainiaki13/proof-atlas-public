import SeparatedGMM.MachineInitialScale
import SeparatedGMM.MachineOuterSource
import SeparatedGMM.MachineAffineFrame

/-! Launch the observed scale pilot on the initial part of the unrotated
projected bank. Both half-block pointer offsets are computed on the machine. -/
noncomputable section
namespace SeparatedGMM.MachineBandSeed
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineNatural MachinePairStats MachineBasin
open MachineSchedule MachinePublicTape

def precopy : List Assignment := [.copy 870 1073,.copy 871 1,.copy 872 1024]
def table : List (Expr 873) :=
  let m : Expr 873 := .times (.nat 3400) (.var 871)
  [.plus (.var 870) (.times m (.var 872)),m]
def ports : List Assignment := [.copy 33 1073,.copy 34 880,.copy 35 1024,.copy 36 1070,.copy 37 881]
def prepare := Stmt.seq (assignments precopy) (.seq (compileList 880 table) (assignments ports))
def code := Stmt.seq prepare MachineInitialScale.code

def cost (k p R : ℕ) :=
  let x : Fin 873 → ℕ := fun i => if i.val=871 then k else if i.val=872 then p else 0
  24+((costList table).eval x+40) +
    (((MachinePairStats.cost MachineRealFold.sqDist p+8)+(8+(MachineInitialBand.per p*(3400*k)+8)))+
      ((32*p+48+(32*R+48))+64))

theorem execute {d n p k R} (xs : List Bool) (tape : Tape d n) (s : State) (X : GlobalBands.Raw k p)
    (hk : 0<k) (hp : 0<p) (hr : 0<R) (dim : s.ints 1024=p) (size : s.ints 1=k) (ratio : s.ints 3=R)
    (lo : 30≤s.ints 1073) (room : s.ints 1073+(3400*k+3400*k)*p≤s.ints 1070)
    (obs : MachineAffineBatch.rowMajor s (s.ints 1073) X) :
    ∃ t, Executes xs tape code s t (cost k p R) ∧ t.reals (s.ints 1070)=GlobalBands.first k p R hk X ∧
      (∀ j,30≤j → j≠s.ints 1070 → t.reals j=s.reals j) ∧
      (∀ i, i<33 ∨ 900 ≤ i → t.ints i=s.ints i) ∧ Stable s t := by
  let a := assigned s precopy
  have ea := assignmentsExec xs tape precopy s
  have ax : a.ints 870=s.ints 1073 := rfl
  have ak : a.ints 871=k := size
  have ap : a.ints 872=p := dim
  obtain ⟨b,eb,values,bi,bd⟩ := compileListExec xs tape table 880 (by decide) (fun i => a.ints i) a (fun _=>rfl)
  have b880 : b.ints 880=s.ints 1073+(3400*k)*p := by
    have h := values (show Fin table.length from (0 : Fin 2))
    change b.ints 880=a.ints 870+(3400*a.ints 871)*a.ints 872 at h
    rwa [ax,ak,ap] at h
  have b881 : b.ints 881=3400*k := by
    have h := values (show Fin table.length from (1 : Fin 2))
    change b.ints 881=3400*a.ints 871 at h; rwa [ak] at h
  have large (j : ℕ) (h : 900≤j) : b.ints j=s.ints j := by
    have er := MachineUpperFrame.keep eb (bound:=900) (by decide) h
    rw [er];simp [a,precopy,assigned,Assignment.act,setI,write,show j≠870 by omega,show j≠871 by omega,show j≠872 by omega]
  let c := assigned b ports
  have ec := assignmentsExec xs tape ports b
  have c33 : c.ints 33=s.ints 1073 := large _ (by decide)
  have c34 : c.ints 34=s.ints 1073+(3400*k)*p := b880
  have c35 : c.ints 35=p := (large _ (by decide)).trans dim
  have c36 : c.ints 36=s.ints 1070 := large _ (by decide)
  have c37 : c.ints 37=3400*k := b881
  have c3 : c.ints 3=R := (bi 3 (by decide)).trans ratio
  have cell (i) : c.reals i=s.reals i := congrFun bd.1 _
  have front (i : Fin (3400*k)) : reads c (c.ints 33+i.val*p) ((ScalePilot.makePairs X i).1) := by
    intro j; rw [c33,cell]; exact obs (Fin.castAdd (3400*k) i) j
  have back (i : Fin (3400*k)) : reads c (c.ints 34+i.val*p) ((ScalePilot.makePairs X i).2) := by
    intro j; rw [c34,cell]
    have v := obs (Fin.natAdd (3400*k) i) j
    simpa only [ScalePilot.makePairs,show (Fin.natAdd (3400*k) i).val=3400*k+i.val by rfl,Nat.add_mul,Nat.add_assoc] using v
  rw [Nat.add_mul] at room
  obtain ⟨t,et,correct,pre,stable⟩ := MachineInitialScale.execute xs tape c hk hp hr X c35 c3 c37
    (by rwa [c33]) (by rw [c34];omega) (by rw [c36];omega)
    (by rw [c33,c36];omega) (by rw [c34,c36];omega) front back
  have charge : (costList table).eval (fun i => a.ints i) =
      (costList table).eval (fun i => if i.val=871 then k else if i.val=872 then p else 0) := by
    simp [costList,table,Expr.cost,Expr.eval,ak,ap]
  rw [charge] at eb
  have total := (ea.seq (eb.seq ec)).seq et
  refine ⟨t,total,c36 ▸ correct,fun i h ne => (pre i h (c36 ▸ ne)).trans (cell i),?_,?_,?_,?_,?_⟩
  · intro i hi
    exact hi.elim (MachineFrame.intsKeep total (lo:=33) (by decide)) (MachineUpperFrame.keep total (bound:=900) (by decide))
  · exact stable.samples.trans bd.2.2.1
  · exact stable.coins.trans bd.2.2.2.1
  · exact stable.output.trans bd.2.2.2.2
  · exact stable.input.trans bd.2.1

end SeparatedGMM.MachineBandSeed
