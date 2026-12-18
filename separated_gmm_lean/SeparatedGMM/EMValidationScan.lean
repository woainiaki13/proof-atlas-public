import SeparatedGMM.EMValidationRow

namespace SeparatedGMM.EMValidationScan
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
open MachineEMLayout (row)
variable {d n : ℕ}
def Good (r : ℕ→ℝ) (p d i : ℕ) := 0≤r (row p d i) ∧ 0<r (row p d i+1+d)
def Safe (dep j : ℕ) := j≠10 ∧ j≠ptr 45 ∧ j≠ptr 49 ∧ ∀ l,dep≤l → j≠counter l
structure Prefix (dep p e d i : ℕ) (s t : State) : Prop where
  ints : ∀ j,Safe dep j → t.ints j=s.ints j
  pc : t.ints (ptr 45)=row p d i
  mem : ∀ j,j≠e+2 → t.reals j=s.reals j
  sum : readR t 21=∑ j∈Finset.range i,s.reals (row p d j)
  flag : t.ints 10=0 ↔ s.ints 10=0 ∧ ∀ j < i,Good s.reals p d j

theorem run (xs : List Bool) (tape : Tape d n) (s : State) (dep k p : ℕ) (e : ℕ)
    (endp : e=p+k*(d+2)) (di : s.ints 0=d) (ki : s.ints 1=k) (pc : s.ints (ptr 45)=p)
    (zp : s.ints (ptr 0)=e) (mp : s.ints (ptr 21)=e+2) (hz : readR s 0=0) (sm : readR s 21=0) :
    ∃ t,Runs xs tape (.bounded .comps EMValidationRow.code) dep s t ∧ Prefix dep p e d k s t := by
  let P := fun j u => Prefix dep p e d j s u
  apply count (bound:=.comps) ki P
  · exact ⟨fun _ _ => rfl,by simpa using pc,fun _ _ => rfl,by simpa using sm,by simp⟩
  · intro i a r h
    refine ⟨?_,?_,h.mem,?_,?_⟩
    · intro l hl; simpa [setI,write,hl.2.2.2 dep le_rfl] using h.ints l hl
    · simpa [setI,write,ptr_ne_counter] using h.pc
    · simpa [readR,realReg,setI,write,ptr_ne_counter] using h.sum
    · simpa [setI,write,show 10≠counter dep by unfold counter; omega] using h.flag
  intro i hi a h
  have safe (j : ℕ) (h45 : j≠45) (h49 : j≠49) : Safe dep (ptr j) :=
    ⟨by unfold ptr; omega,by unfold ptr; omega,by unfold ptr; omega,fun v _ => ptr_ne_counter j v⟩
  have off : row p d i+1+d<e := by
    have sz := Nat.mul_le_mul_right (d+2) hi
    rw [Nat.succ_mul] at sz; unfold row; omega
  have a0 := (h.ints _ (safe 0 (by decide) (by decide))).trans zp
  have am := (h.ints _ (safe 21 (by decide) (by decide))).trans mp
  have zero : readR a 0=0 := by
    change a.reals (a.ints (ptr 0))=0; rw [a0,h.mem _ (by omega)]
    simpa [readR,realReg,zp] using hz
  have s0 : Safe dep 0 := ⟨by decide,by decide,by decide,fun l _ => by unfold counter; omega⟩
  obtain ⟨t,et,ht⟩ := EMValidationRow.execute xs tape (dep+1) (row p d i) e a ((h.ints 0 s0).trans di)
    h.pc off a0 am zero
  refine ⟨t,et,ht.ints _ (by unfold counter; omega) (Ne.symm (ptr_ne_counter 45 dep))
    (Ne.symm (ptr_ne_counter 49 dep)) (by unfold counter; omega),?_,?_,?_,?_,?_⟩
  · intro l hl; exact (ht.ints l hl.1 hl.2.1 hl.2.2.1 (hl.2.2.2 _ (by omega))).trans (h.ints l hl)
  · rw [ht.pc,MachineEMLayout.row_succ]
  · intro l hl; exact (ht.mem l hl).trans (h.mem l hl)
  · rw [ht.sum,h.sum,h.mem _ (by omega),Finset.sum_range_succ]
  · rw [ht.flag,h.flag,h.mem _ (by omega),h.mem _ (by omega)]
    constructor
    · rintro ⟨⟨old,past⟩,w,sc⟩; refine ⟨old,fun j hj => ?_⟩
      by_cases eq : j=i
      · subst j; exact ⟨w,sc⟩
      · exact past j (by omega)
    · rintro ⟨old,all⟩; exact ⟨⟨old,fun j hj => all j (by omega)⟩,all i (by omega)⟩
end SeparatedGMM.EMValidationScan
