import SeparatedGMM.MachineRankBinomial

/-! Integer-only floor binary logarithm with a data-dependent halving loop. -/
namespace SeparatedGMM.MachineFloorLog
open Machine MachineCompiler MachineInput MachineOutput MachineNatural
open MachineBasinNearest (Atom block runBlock blockExec)

def setup : List Atom := [.mov 823 827,.dec 823,.num 810 2,.num 1219 0]
def bump : List Atom := [.mov 823 827,.dec 823,.inc 1219]
def loop := Stmt.until_ (.zero 823) (.seq (MachinePublicNat.divide 827 810) (block bump))
def code := Stmt.seq (block setup) loop
def stepCap (p : ℕ) := (32*(2+p)+120)*(p+1)+104
def cap (p : ℕ) := (stepCap p)*p+40

private theorem iter {d l} (xs : List Bool) (tape : Tape d l) (P x : ℕ) (le : x≤P) (v : State)
    (h : v.ints 827=x) (pre : v.ints 823=x-1) (two : v.ints 810=2) :
    ∃ t c, Executes xs tape loop v t c ∧ c≤stepCap P*Nat.log 2 x+8 ∧
      t.ints 1219=v.ints 1219+Nat.log 2 x ∧ (∀ j, (j<823 ∨ 828<j) → j≠1219 → t.ints j=v.ints j) ∧ SameData v t := by
  induction x using Nat.strong_induction_on generalizing v with
  | h x ih =>
    by_cases small : x<2
    · have stop : v.ints 823=0 := by omega
      exact ⟨v,8,.untilDone (g:=.zero 823) stop,by simp [Nat.log_of_lt small],by simp [Nat.log_of_lt small],fun _ _ _ => rfl,.refl _⟩
    · have go : v.ints 823≠0 := by omega
      obtain ⟨b,c,e,bc,bq,_,bi,bd⟩ := MachinePublicNat.divExec xs tape 827 810 (by decide) v
      rw [two,h] at bc bq
      let w := runBlock bump b
      have less : x/2<x := Nat.div_lt_self (by omega) (by decide)
      have wX : w.ints 827=x/2 := bq
      have wP : w.ints 823=x/2-1 := by simp [w,bump,runBlock,Atom.act,setI,write,bq]
      have wi (j : ℕ) (hj : j<823 ∨ 828<j) (ne : j≠1219) : w.ints j=v.ints j := by
        simpa [w,bump,runBlock,Atom.act,setI,write,show j≠823 by omega,ne] using bi j (by omega) (by omega) (by omega) (by omega)
      have bumpCount : w.ints 1219=v.ints 1219+1 := by
        simp [w,bump,runBlock,Atom.act,setI,write,bi 1219 (by decide) (by decide) (by decide) (by decide)]
      obtain ⟨t,ct,et,tc,r,fr,dt⟩ := ih _ less (by omega) w wX wP ((wi _ (by omega) (by omega)).trans two)
      have lg := Nat.log_of_one_lt_of_le (by decide : 1<2) (by omega : 2≤x)
      have bb := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 32 (Nat.add_le_add_left le 2)) 120)
        (Nat.add_le_add_right le 1)
      refine ⟨t,_,.untilIter (g:=.zero 823) go (e.seq (blockExec xs tape bump b)) et,?_,?_,?_,bd.trans dt⟩
      · change 8+(c+24)+8+ct≤_
        rw [lg,Nat.mul_add,Nat.mul_one]; dsimp only [stepCap] at *;omega
      · rw [r,bumpCount,lg];omega
      · intro j hj hn;exact (fr j hj hn).trans (wi j hj hn)

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (x : ℕ) (value : s.ints 827=x) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap x ∧ t.ints 1219=Nat.log 2 x ∧
      (∀ j,(j<810 ∨ 828<j) → j≠1219 → t.ints j=s.ints j) ∧ SameData s t := by
  let a := runBlock setup s
  obtain ⟨t,c,e,bc,res,fr,da⟩ := iter xs tape x x le_rfl a value (by simp [a,setup,runBlock,Atom.act,setI,write,value]) rfl
  refine ⟨t,_,(blockExec xs tape setup s).seq e,?_,by simpa [a,setup,runBlock,Atom.act,setI,write] using res,?_,da⟩
  · change 32+c≤_;have := Nat.mul_le_mul_left (stepCap x) (Nat.log_le_self 2 x);unfold cap;omega
  · intro j hj hn;simpa [a,setup,runBlock,Atom.act,setI,write,show j≠810 by omega,show j≠823 by omega,hn] using fr j (by omega) hn

end SeparatedGMM.MachineFloorLog
