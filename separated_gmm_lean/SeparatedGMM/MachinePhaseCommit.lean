import SeparatedGMM.MachineLayerCommit
import SeparatedGMM.MachineObservedPhases
import SeparatedGMM.MachinePublicNat

/-! Copy the newly emitted phase list down from the group-scan workspace
to the persistent packed history before it is used by the next mask. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseCommit
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineNatural MachineBasin
open MachineSchedule MachinePublicTape MachineGroupRecords MachineObservedPhases PhaseRecovery

def ports : List Assignment := [.copy 930 1024,.copy 931 904,.copy 932 1068,.copy 933 1069,.copy 934 903]
def table : List (Expr 935) :=
  let stride : Expr 935 := .plus (.var 930) (.nat 1)
  [.times (.var 931) stride,.plus (.var 933) (.times (.var 932) stride)]
def links : List Assignment := [.copy 418 940,.copy 423 941]
def code := Stmt.seq (assignments ports) (.seq (compileList 940 table) (.seq (MachinePublicNat.sub 416 934 940 943)
  (.seq (assignments links) (.seq MachineAnnulusCopy.command (add 1068 904 944)))))

def cost (prev new p : ℕ) :=
  let x : Fin 935 → ℕ := fun i=>if i.val=930 then p else if i.val=931 then new else if i.val=932 then prev else 0
  let len := new*(p+1)
  40+((costList table).eval x+((32*len+24)+(16+((48*len+8)+(32*new+16)))))

theorem execute {d n p} (xs : List Bool) (tape : Tape d n) (s : State) (A : Addresses)
    (F G : List (Estimate (Vec p))) (j src : ℕ) (f e : ℝ) (old : At A f e j F s)
    (dim : s.ints 1024=p) (new : s.ints 904=G.length) (end_ : s.ints 903=src+G.length*(p+1))
    (temp : stores s.reals src (words G)) (down : A.data_+F.length*(p+1)≤src)
    (band : A.band<A.data_) (ratio : A.ratio<A.data_) :
    ∃ t, Executes xs tape code s t (cost F.length G.length p) ∧ At A f e j (F++G) t ∧
      (∀ i,i<416 ∨ (950 < i ∧ i≠1068) → t.ints i=s.ints i) ∧
      (∀ i, i<A.data_+F.length*(p+1) ∨ A.data_+F.length*(p+1)+G.length*(p+1) ≤ i → t.reals i=s.reals i) ∧
      Stable s t := by
  let a := assigned s ports
  have ea := assignmentsExec xs tape ports s
  obtain ⟨b,eb,ov,bi,bd⟩ := compileListExec xs tape table 940 (by decide) (fun i=>a.ints i) a (fun _=>rfl)
  have reg0 : a.ints 930=p := dim
  have reg1 : a.ints 931=G.length := new
  have reg2 : a.ints 932=F.length := old.count
  have reg3 : a.ints 933=A.data_ := old.ports.1
  let len := G.length*(p+1)
  let off := A.data_+F.length*(p+1)
  have b940 : b.ints 940=len := by
    have h := ov (show Fin table.length from (0 : Fin 2))
    change b.ints 940=a.ints 931*(a.ints 930+1) at h; rwa [reg1,reg0] at h
  have b941 : b.ints 941=off := by
    have h := ov (show Fin table.length from (1 : Fin 2))
    change b.ints 941=a.ints 933+a.ints 932*(a.ints 930+1) at h;rwa [reg3,reg2,reg0] at h
  have b934 : b.ints 934=src+len := (bi 934 (by decide)).trans end_
  obtain ⟨c,ec,v,ci,cd⟩ := MachinePublicNat.subExec xs tape 416 934 940 943 (by decide) (by decide) b
  rw [b934,b940,Nat.add_sub_cancel] at v;rw [b940] at ec
  let w := assigned c links
  have ew := assignmentsExec xs tape links c
  have w418 : w.ints 418=len := (ci 940 (by decide) (by decide)).trans b940
  have w423 : w.ints 423=off := (ci 941 (by decide) (by decide)).trans b941
  have w416 : w.ints 416=src := v
  have w904 : w.ints 904=G.length := (ci 904 (by decide) (by decide)).trans ((bi 904 (by decide)).trans new)
  have wcells : w.reals=s.reals := cd.1.trans bd.1
  obtain ⟨u,eu,copy,mem,_,ui,uio⟩ := MachineLayerCommit.copyDown xs tape w w418 (by rw [w423,w416];exact down)
  obtain ⟨t,et,ct,ti,td⟩ := addExec xs tape 1068 904 944 u (by decide)
  have u904 := (ui 904 (by decide) (by decide) (by decide)).trans w904
  rw [u904] at et ct
  have before := ea.seq (eb.seq (ec.seq (ew.seq eu)))
  have address (i : ℕ) (h : i<416 ∨ 950 < i) : u.ints i=s.ints i :=
    h.elim (MachineFrame.intsKeep before (lo:=416) (by decide)) (MachineUpperFrame.keep before (bound:=951) (by decide))
  have reg (i : ℕ) (h : i<416 ∨ (950 < i ∧ i≠1068)) : t.ints i=s.ints i :=
    (ti i (by omega) (by omega)).trans (address i (by omega))
  have kept (i : ℕ) (h : i<off ∨ off+len ≤ i) : t.reals i=s.reals i := by
    rw [td.1,mem i (by rwa [w423]),wcells]
  have old' : stores t.reals A.data_ (words F) := by
    intro i hi;rw [wordsLength] at hi;exact (kept _ (Or.inl (by dsimp [off];omega))).trans (old.saved i (by simpa only [wordsLength] using hi))
  have added : stores t.reals (A.data_+(words F).length) (words G) := by
    intro i hi
    have bound : i<len := by simpa only [wordsLength] using hi
    have val := copy i bound;rw [w416,w423,wcells] at val
    rw [wordsLength,td.1];exact val.trans (temp i hi)
  have charge : (costList table).eval (fun i=>a.ints i) =
      (costList table).eval (fun i=>if i.val=930 then p else if i.val=931 then G.length else if i.val=932 then F.length else 0) := by
    simp [costList,table,Expr.eval,Expr.cost,reg0,reg1,reg2]
  rw [charge] at eb
  refine ⟨t,ea.seq (eb.seq (ec.seq (ew.seq (eu.seq et)))),⟨⟨(reg 1069 (by decide)).trans old.ports.1,(reg 1070 (by decide)).trans old.ports.2.1,
    (reg 1071 (by decide)).trans old.ports.2.2⟩,(reg 1066 (by decide)).trans old.phase,?_,
    (kept _ (Or.inl (by dsimp [off];omega))).trans old.current,(kept _ (Or.inl (by dsimp [off];omega))).trans old.multiplier,?_⟩,reg,kept,?_,?_,?_,?_⟩
  · rw [ct,address 1068 (by decide),old.count,List.length_append]
  · rw [words_append];exact storeAppend old' added
  · exact td.2.2.1.trans (uio.samples.trans (cd.2.2.1.trans bd.2.2.1))
  · exact td.2.2.2.1.trans (uio.coins.trans (cd.2.2.2.1.trans bd.2.2.2.1))
  · exact td.2.2.2.2.trans (uio.output.trans (cd.2.2.2.2.trans bd.2.2.2.2))
  · exact td.2.1.trans (uio.inputPos.trans (cd.2.1.trans bd.2.1))
end SeparatedGMM.MachinePhaseCommit
