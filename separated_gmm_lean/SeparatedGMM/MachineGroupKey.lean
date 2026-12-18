import SeparatedGMM.MachinePairStats
import SeparatedGMM.MachineAnnulusAdjacency

/-! Decide whether a component mask is to be saved in the observed index
scan. The total is retained for use as the divisor of the sample centroid. -/
noncomputable section
namespace SeparatedGMM.MachineGroupKey
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachinePairStats MachineRealFold
open PhaseRecovery
open scoped BigOperators

def bit {m : ℕ} (U : Finset (Fin m)) (j : Fin m) : ℝ := if j∈U then 1 else 0

theorem total {m : ℕ} (U : Finset (Fin m)) : ∑ i, bit U i = (U.card:ℝ) := by
  classical simp [bit]

def before {m : ℕ} (U : Finset (Fin m)) (x : Fin m) := ∑ j : Fin x.val, bit U ⟨j,Nat.lt_trans j.isLt x.isLt⟩

theorem least {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (x : Fin m) :
    before (component G x) x ≤ 0 ↔ pivot G x=x := by
  classical
  let U := component G x
  have self : x∈U := component_self G x
  have pos (i : Fin m) : 0≤bit U i := by by_cases h : i∈U <;> simp [bit,h]
  have eq : before U x ≤ 0 ↔ ∀ j∈U,x≤j := by
    constructor
    · intro hs j hj
      by_contra! below
      let u : Fin x.val := ⟨j.val,below⟩
      have one : bit U ⟨u,lt_trans u.isLt x.isLt⟩=1 := by change (if j ∈ U then (1:ℝ) else 0)=1; exact if_pos hj
      have le := Finset.single_le_sum (f:=fun j : Fin x.val => bit U ⟨j,lt_trans j.isLt x.isLt⟩)
        (fun a _ => pos _) (Finset.mem_univ u)
      unfold before at hs
      linarith only [one,le,hs]
    · intro all
      change (∑ _ : Fin x.val, _) ≤ _
      have zero (i : Fin x.val) : bit U ⟨i,lt_trans i.isLt x.isLt⟩=0 := by
        have h : (⟨i,lt_trans i.isLt x.isLt⟩ : Fin m) ∉ U := fun e =>
          (not_le_of_gt i.isLt) (all _ e)
        simp [bit,h]
      simp [zero]
  rw [eq]
  constructor
  · intro h
    exact le_antisymm (Finset.min'_le _ _ self) (h _ (pivot_mem G x))
  · intro h j hj
    exact h ▸ (show pivot G x ≤ j from Finset.min'_le _ _ hj)

def addBit : F := .var 0
def full := MachinePairStats.reduce 21 21 18 addBit
def prefixCount := MachinePairStats.reduce 21 21 20 addBit
def choose := Stmt.branch (.le 60 29) (.branch (.le 26 27)
  (.prim (.iconst 28 1) rfl) (.prim (.iconst 28 0) rfl)) (.prim (.iconst 28 0) rfl)
def command := Stmt.seq full (.seq (.prim (.copy 27 60) rfl) (.seq prefixCount choose))

def charge (m j : ℕ) := MachinePairStats.cost addBit m+MachinePairStats.cost addBit j+48

/-- Regs 18,20 are the panel size and current index, 21 addresses the
component mask, 26 the minimum group size, 27 the count destination,
29 immutable real zero, and 28 receives the result bit. -/
theorem execute {d n m : ℕ} (xs : List Bool) (tape : Tape d n) (s : State)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (x : Fin m) (h : ℕ)
    (len : s.ints 18=m) (idx : s.ints 20=x.val)
    (lo : 30≤s.ints 21) (lh : 30≤s.ints 26) (lz : 30≤s.ints 29)
    (lc : 30≤s.ints 27) (endMask : s.ints 21+m≤s.ints 27)
    (diff : s.ints 26≠s.ints 27) (zDiff : s.ints 29≠s.ints 27)
    (ht : realReg s 26=h) (zt : realReg s 29=0)
    (data_ : reads s (s.ints 21) (bit (component G x))) :
    ∃ t q, Executes xs tape command s t q ∧ q≤charge m x.val ∧
      t.ints 28=(if x∈keys G h then 1 else 0) ∧ t.reals (s.ints 27)=(component G x).card ∧
      (∀ j,j<50 → j≠28 → t.ints j=s.ints j) ∧
      (∀ j,30≤j → j≠s.ints 27 → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  classical
  let U := component G x
  have width : (expr addBit).width≤28 := by decide
  obtain ⟨a,ex,cnt,az,ai,ar,as_,ac,ao⟩ := reduceExec xs tape addBit width 21 21 18 s
    (bit U) (bit U) (by decide) (by decide) (by decide) len lo lo data_ data_
  change a.reals 0=∑ i,bit U i at cnt
  rw [total] at cnt
  let b := setR a 27 (realReg a 60)
  have cp : Executes xs tape (.prim (.copy 27 60) rfl) a b 8 := .prim rfl
  have bi (j : ℕ) (hj : j<50) : b.ints j=s.ints j := ai j hj
  have val : b.reals (s.ints 27)=(U.card:ℝ) := by
    simp [b,setR,realReg,ai 27 (by decide),write,az,cnt]
  have br (j : ℕ) (hj : 30≤j) (ne : j≠s.ints 27) : b.reals j=s.reals j := by
    simp [b,setR,ai 27 (by decide),write,ne,ar j hj]
  let f := fun j : Fin x.val => bit U ⟨j,lt_trans j.isLt x.isLt⟩
  have prefixData : reads b (b.ints 21) f := by
    intro i
    rw [bi 21 (by decide),br _ (by omega) (by have := i.isLt; have := x.isLt; omega)]
    exact data_ ⟨i,lt_trans i.isLt x.isLt⟩
  obtain ⟨c,ep,sv,cz,ci,cr,cs,cc,co⟩ := reduceExec xs tape addBit width 21 21 20 b f f
    (by decide) (by decide) (by decide) ((bi 20 (by decide)).trans idx)
    (by rw [bi 21 (by decide)];exact lo) (by rw [bi 21 (by decide)];exact lo) prefixData prefixData
  have ci' (j : ℕ) (hj : j<50) := (ci j hj).trans (bi j hj)
  change c.reals 0=before U x at sv
  have gl : (Guard.le 60 29).holds c ↔ pivot G x=x := by
    change realReg c 60≤realReg c 29 ↔ _
    have z0 : realReg c 29=0 := by unfold realReg; rw [ci' 29 (by decide),cr _ lz,br _ lz zDiff]; exact zt
    rw [z0,realReg,cz,sv]; exact least G x
  have gc : (Guard.le 26 27).holds c ↔ h≤U.card := by
    change realReg c 26≤realReg c 27 ↔ _
    have ht' : realReg c 26=(h:ℝ) := by unfold realReg;rw [ci' 26 (by decide),cr _ lh,br _ lh diff];exact ht
    rw [ht',realReg,ci' 27 (by decide),cr _ lc,val,Nat.cast_le]
  let flag := if x∈keys G h then 1 else 0
  have test : ∃ cost, Executes xs tape choose c (setI c 28 flag) cost ∧ cost≤40 := by
    by_cases first : pivot G x=x
    · by_cases enough : h≤U.card
      · have yes : x∈keys G h := (mem_keys ..).mpr ⟨first,enough⟩
        refine ⟨24,?_,by decide⟩
        rw [show flag=1 from if_pos yes]
        exact .yes (gl.mpr first) (.yes (gc.mpr enough) (.prim rfl))
      · have no : x∉keys G h := fun e => enough ((mem_keys ..).mp e).2
        refine ⟨32,?_,by decide⟩
        rw [show flag=0 from if_neg no]
        exact .yes (gl.mpr first) (.no (gc.not.mpr enough) (.prim rfl))
    · have no : x∉keys G h := fun e => first ((mem_keys ..).mp e).1
      refine ⟨24,?_,by decide⟩
      rw [show flag=0 from if_neg no]
      exact .no (gl.not.mpr first) (.prim rfl)
  obtain ⟨ct,ee,bc⟩ := test
  refine ⟨setI c 28 flag,_,ex.seq (cp.seq (ep.seq ee)),by unfold charge; omega,?_,?_,?_,?_,cs.trans as_,cc.trans ac,co.trans ao⟩
  · simp [setI,write,flag]
  · exact (cr _ lc).trans val
  · intro j hj ne; simp [setI,write,ne,ci' j hj]
  · intro j hj ne; exact (cr j hj).trans (br j hj ne)

end SeparatedGMM.MachineGroupKey
