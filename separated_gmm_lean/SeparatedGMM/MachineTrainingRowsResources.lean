import SeparatedGMM.MachineTrainingRows

/-! A fixed polynomial simultaneously bounds the public address calculations,
the complete per-row mask search, and both complex feature passes. -/
namespace SeparatedGMM.MachineTrainingRowsResources
open MachineTrainingRowsPorts MachineSchedule MachinePublicTape

theorem leaf (r m H Z : ℕ) (rU : r≤Z) (mU : m≤Z) (hU : H≤Z) (pos : 1≤Z) :
    MachineTrainingRowsCell.limit r m H ≤ 1000000*Z^2 := by
  let a := MachineRealFold.cost MachineRealFold.sqDist
  have aeq : a≤1000 := by decide
  have eq (b : Bool) : (MachineViewPart.formula b).cost≤1000 := by cases b <;> decide
  have lens (x y : Bool) : (MachineViewPart.inputs x y).length≤8 := by cases x <;> cases y <;> decide
  have vm (b : Bool) : MachinePhysicalViews.viewCost b r≤(2*(1000+72))*Z+144 := by
    have h := Nat.mul_le_mul (Nat.add_le_add_right (eq b) 72) rU
    have l := Nat.mul_le_mul_left 8 (lens false b)
    have li := Nat.mul_le_mul_left 8 (lens true b)
    unfold MachinePhysicalViews.viewCost MachineViewPart.cost; omega
  have scan : MachinePairStats.cost MachineRealFold.sqDist m≤1024*Z+48 := by
    have h := Nat.mul_le_mul (Nat.add_le_add_right aeq 24) mU
    unfold MachinePairStats.cost; dsimp [a] at h; omega
  have row : MachineMask.scanCost m≤2080*Z+192 := by unfold MachineMask.scanCost; omega
  have mult := Nat.mul_le_mul row hU
  have big : Z≤Z*Z := by simpa using Nat.mul_le_mul_left Z pos
  rw [Nat.add_mul,Nat.mul_assoc] at mult
  unfold MachineTrainingRowsCell.limit
  have v := vm true
  have w := vm false
  rw [sq]
  omega

theorem polynomial : ∃ K a : ℕ, ∀ {p r m H N Z : ℕ} (L : Arena p r m H N),
    1≤Z → (∀ j : Fin 15,geometry L j≤Z) → MachineTrainingRows.cap L≤K*Z^a := by
  obtain ⟨C,e,cm⟩ := polynomialBound (costList plans)
  refine ⟨C+1001000,max e 2+1,?_⟩
  intro p r m H N Z L pos reg
  have rU : r≤Z := reg 1
  have mU : m≤Z := reg 2
  have hU : H≤Z := reg 3
  have nU : N≤Z := reg 4
  have pre := cm Z (vals L N) pos (fun j => by unfold vals; split <;> first | apply reg | exact nU)
  have eU := Nat.pow_le_pow_right pos (le_max_left e 2)
  have sqU := Nat.pow_le_pow_right pos (le_max_right e 2)
  have one : 1≤Z^(max e 2) := Nat.one_le_pow _ _ pos
  have mass := (leaf r m H Z rU mU hU pos).trans (Nat.mul_le_mul_left _ sqU)
  have pref := pre.trans (Nat.mul_le_mul_left _ eU)
  let S := Z^(max e 2)
  have len : links.length=19 := rfl
  have pp : MachineTrainingRows.per L≤(C+1000200)*S := by
    unfold MachineTrainingRows.per MachineTrainingRowsPorts.cost
    rw [len,Nat.add_mul]; change 1≤S at one; change _≤C*S at pref; change _≤1000000*S at mass; omega
  have maxP := Nat.mul_le_mul pp nU
  have big : 1≤S*Z := by simpa using Nat.mul_le_mul one pos
  unfold MachineTrainingRows.cap
  rw [pow_succ,Nat.add_mul]; change _≤C*(S*Z)+1001000*(S*Z)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at maxP
  omega

end SeparatedGMM.MachineTrainingRowsResources
