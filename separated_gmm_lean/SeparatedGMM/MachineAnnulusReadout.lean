import SeparatedGMM.MachineAnnulusReadoutStep
import SeparatedGMM.MachineAnnulusEnumeration

/-! Padded k-by-m output of the sorted maximal annulus-passing nodes. -/
namespace SeparatedGMM.MachineAnnulusReadout
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusWitness MachineAnnulusTable MachineAnnulusPrefix MachineAnnulusRows MachineAnnulusPick
open MachineAnnulusFloodSweep MachineAnnulusReadoutStep

def loop := countdown 436 MachineAnnulusReadoutStep.body
def setup : List Assignment := [.const 422 0,.copy 423 438,.copy 424 437,.copy 435 430,.copy 436 434]
def init := Stmt.seq (MachineNatural.mul 374 437 434 413 414) (.seq (.prim (.icopy 375 438) rfl)
  (.seq MachineAnnulusComponent.clearMask (assignments setup)))
def command := Stmt.seq init loop
def initBudget (k m : ℕ) := (40+32*m)*k+40*(k*m)+80
def budget (k m : ℕ) := initBudget k m+(MachineAnnulusReadoutStep.budget m+24)*m+8

theorem initExec {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (s : State) (X : Fin m → E)
    (w k base : ℕ) (h : Tables s X w) (bounds : Bounds (m:=m) s base) (hk : s.ints 437=k) (hb : s.ints 438=base) :
    ∃ t c, Executes xs tape init s t c ∧ c≤ initBudget k m ∧ Status X w k base s t 0 ∧ t.ints 436=m := by
  obtain ⟨a,ex,sz,keep,same⟩ := MachineNatural.mulExec xs tape 374 437 434 413 414 s (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [hk,h.width] at ex sz
  let b := setI a 375 (a.ints 438)
  have bind_ : Executes xs tape (.prim (.icopy 375 438) rfl) a b 8 := .prim rfl
  have bp : b.ints 375=base := (keep 438 (by decide) (by decide) (by decide)).trans hb
  obtain ⟨e,clear_,zero,mem,regs,io⟩ := MachineAnnulusComponent.clearExec xs tape (k*m) b sz
  let t := assigned e setup
  have er (j : ℕ) (hj : j<340 ∨ 415<j) : e.ints j=s.ints j := by
    rw [regs j (by omega) (by omega)]
    simp [b,setI,write,show j≠375 by omega,keep j (by omega) (by omega) (by omega)]
  have tr (j : ℕ) (hj : j<340 ∨ (415<j ∧ j≠422 ∧ j≠423 ∧ j≠424 ∧ j≠435 ∧ j≠436)) : t.ints j=s.ints j := by
    simp [t,setup,assigned,Assignment.act,setI,write,show j≠422 by omega,show j≠423 by omega,show j≠424 by omega,
      show j≠435 by omega,show j≠436 by omega,er j (by omega)]
  have frame (p : ℕ) (hp : p<base ∨ base+k*m≤p) : t.reals p=s.reals p :=
    (mem _ (by rwa [bp])).trans (congrFun same.1 p)
  have start : MachineAnnulusEmit.Out t (earlier X w 0) k base := by
    refine ⟨?_,?_,?_⟩
    · change e.ints 438=base+_; simp [earlier,er 438 (by omega),hb]
    · change e.ints 437=k-_; simp [earlier,er 437 (by omega),hk]
    · intro r j
      have bound := Nat.mul_le_mul_right m r.isLt
      rw [Nat.succ_mul] at bound
      have jl := j.isLt
      have val := zero (r.val*m+j.val) (by omega)
      rw [bp] at val
      simpa [earlier,rowAt,mask,Nat.add_assoc] using val
  have tab (j : ℕ) (p : 430≤j) (q : j≤434) := tr j (by omega)
  refine ⟨t,((40+32*m)*k+24)+(8+(40*(k*m)+8+40)),
    ex.seq (bind_.seq (clear_.seq (assignmentsExec xs tape setup e))),by unfold initBudget; omega,
    ⟨⟨io.samples.trans same.2.2.1,io.coins.trans same.2.2.2.1,io.inputPos.trans same.2.1,io.output.trans same.2.2.2.2⟩,
      Tables.move h bounds tab (fun p _ hp=>frame _ (Or.inl hp)),bounds.move tab,start,rfl,
      by change e.ints 430=t.ints 430+0; rw [Nat.add_zero]; rfl,fun j hj=>tr _ (by omega),fun p _ hp=>frame _ hp⟩,
    (er 434 (by omega)).trans h.width⟩

private theorem withCounter {m E} [PseudoMetricSpace E] {X : Fin m → E} {w k base i v : ℕ} {s z : State}
    (st : Status X w k base s z i) : Status X w k base s (setI z 436 v) i := by
  let a := setI z 436 v
  have keep (j : ℕ) (hj : j≠436) : a.ints j=z.ints j := by simp [a,setI,write,hj]
  have tab (j : ℕ) (p : 430≤j) (q : j≤434) := keep j (by omega)
  exact ⟨⟨st.samples,st.coins,st.inputPos,st.output⟩,Tables.move (t:=a) st.tables st.room tab (fun _ _ _=>rfl),
    st.room.move tab,⟨st.outputRows.ptr,st.outputRows.remaining,st.outputRows.rows⟩,st.index,st.ptr,
    fun j hj=>(keep _ (by omega)).trans (st.regs _ hj),st.memory⟩

/-- The physical output is indexed by the same sorted candidates as LowReadout.
The readout handles all requested numbers of groups, including truncation and empty padding. -/
theorem execute {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (s : State) (X : Fin m → E)
    (w k base : ℕ) (h : Tables s X w) (bounds : Bounds (m:=m) s base) (hk : s.ints 437=k) (hb : s.ints 438=base) :
    ∃ t c, Executes xs tape command s t c ∧ c≤budget k m ∧
      (∀ (r : Fin k) (i : Fin m),t.reals (base+r.val*m+i)=mask (rowAt (LowReadout.sorted (LowInitializer.selected X w)) r) i) ∧
      (∀ z, 8≤z → (z<base ∨ base+k*m≤z) → t.reals z=s.reals z) ∧ (∀ j, j<340 ∨ 436<j → t.ints j=s.ints j) ∧
      MachineAnnulusScan.IO s t := by
  obtain ⟨a,ac,init_,lim,sa,cnt⟩ := initExec xs tape s X w k base h bounds hk hb
  let I (i : ℕ) (z : State) := Status X w k base s z i
  have iter (i : ℕ) (hi : i<m) (z : State) (inv : I i z) (_ : z.ints 436=m-i) :
      ∃ t c, Executes xs tape MachineAnnulusReadoutStep.body (setI z 436 (m-(i+1))) t c ∧
        c≤MachineAnnulusReadoutStep.budget m ∧ I (i+1) t ∧ t.ints 436=m-(i+1) := by
    obtain ⟨t,c,ex,cap,st,ct⟩ := increment xs tape X w k base s (setI z 436 (m-(i+1))) ⟨i,hi⟩ (withCounter inv)
    exact ⟨t,c,ex,cap,st,by simpa [setI,write] using ct⟩
  obtain ⟨t,c,run,cap,st,_⟩ := boundedLoop xs tape MachineAnnulusReadoutStep.body 436 m
    (MachineAnnulusReadoutStep.budget m) I iter 0 (by omega) a sa (by simpa using cnt)
  simp only [Nat.sub_zero] at cap
  refine ⟨t,ac+c,init_.seq run,by unfold budget; omega,?_,st.memory,st.regs,st.toIO⟩
  simpa [earlier_full] using st.outputRows.rows

end SeparatedGMM.MachineAnnulusReadout
