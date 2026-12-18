import SeparatedGMM.MachineAnnulusCopy
import SeparatedGMM.MachineAnnulusPick
import SeparatedGMM.MachineAnnulusRows

/-! Append a selected physical mask if it is the least-member occurrence and
the requested output still has room. -/
namespace SeparatedGMM.MachineAnnulusEmit
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusWitness MachineAnnulusPrefix MachineAnnulusPick MachineAnnulusRows

def restore : List Assignment := [.copy 416 417,.copy 418 434]
def store := Stmt.seq (assignments restore) (.seq MachineAnnulusCopy.command (.prim (.dec 424) rfl))
def withRoom := Stmt.branch (.zero 424) .skip store
def command := Stmt.branch (.zero 425) .skip withRoom

structure Out {m} (s : State) (l : List (Finset (Fin m))) (k base : ℕ) : Prop where
  ptr : s.ints 423=base+min l.length k*m
  remaining : s.ints 424=k-l.length
  rows : ∀ (r : Fin k) (i : Fin m), s.reals (base+r.val*m+i)=mask (rowAt l r) i

structure Frame (s t : State) (base len : ℕ) : Prop extends MachineAnnulusScan.IO s t where
  regs : ∀ j, j≠416 → j≠418 → j≠423 → j≠424 → t.ints j=s.ints j
  memory : ∀ z, z<base ∨ base+len≤z → t.reals z=s.reals z

theorem emitExec {d n m k} (xs : List Bool) (tape : Tape d n) (s : State) (l : List (Finset (Fin m)))
    (choice : Option (Finset (Fin m))) (base : ℕ) (old : Out s l k base) (width : s.ints 434=m)
    (flag : (choice=none ∧ s.ints 425=0) ∨ ∃ U, choice=some U ∧ s.ints 425=1 ∧ s.ints 417+m≤base ∧
      ∀ i : Fin m, s.reals (s.ints 417+i)=mask U i) :
    ∃ t c, Executes xs tape command s t c ∧ c≤48*m+64 ∧ Out t (l++choice.toList) k base ∧ Frame s t base (k*m) := by
  have refl_ : Frame s s base (k*m) := ⟨⟨rfl,rfl,rfl,rfl⟩,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  rcases flag with ⟨rfl,z⟩|⟨U,rfl,z,disjoint,vals⟩
  · exact ⟨s,8,.yes (p:=0) (g:=.zero 425) z (.skip s),by omega,by simpa using old,refl_⟩
  · have nz : ¬(Guard.zero 425).holds s := by change s.ints 425≠0; omega
    by_cases full : k≤l.length
    · have done_ : (Guard.zero 424).holds s := by change s.ints 424=0; rw [old.remaining]; omega
      refine ⟨s,24,.no (p:=8) nz (.yes (p:=0) done_ (.skip s)),by omega,⟨?_,?_,?_⟩,refl_⟩
      · simpa [Nat.min_eq_right full,Nat.min_eq_right (by omega : k≤l.length+1)] using old.ptr
      · simp [old.remaining,Nat.sub_eq_zero_of_le full,Nat.sub_eq_zero_of_le (by omega : k≤l.length+1)]
      · intro r i
        rw [old.rows]; simp [rowAppend,show r.val≠l.length by have := r.isLt; omega]
    · have avail : ¬(Guard.zero 424).holds s := by change s.ints 424≠0; rw [old.remaining]; omega
      have cur : s.ints 423=base+l.length*m := by simpa [Nat.min_eq_left (by omega : l.length≤k)] using old.ptr
      let a := assigned s restore
      obtain ⟨b,run,copy_,mem,ptr,keep,io⟩ := MachineAnnulusCopy.copyExec xs tape a width (show s.ints 417+m≤s.ints 423 by omega)
      let t := setI b 424 (b.ints 424-1)
      have dec_ : Executes xs tape (.prim (.dec 424) rfl) b t 8 := by apply Executes.prim; simp [t,Machine.step,place,setI]
      have end_ := Nat.mul_le_mul_right m (Nat.lt_of_not_ge full)
      rw [Nat.succ_mul] at end_
      have nr : b.ints 424=s.ints 424 := keep 424 (by decide) (by decide) (by decide)
      have idx : t.ints 423=base+l.length*m+m := ptr.trans (by change s.ints 423+m=_; rw [cur])
      have safe (j : ℕ) (h : j<s.ints 423 ∨ s.ints 423+m≤j) : t.reals j=s.reals j := mem _ h
      refine ⟨t,8+(8+(16+(48*m+8+8))+8)+8,
        .no nz (.no avail ((assignmentsExec xs tape restore s).seq (run.seq dec_))),by omega,⟨?_,?_,?_⟩,
        ⟨⟨io.samples,io.coins,io.inputPos,io.output⟩,?_,fun j hj=>safe _ (by omega)⟩⟩
      · simp only [Option.toList_some,List.length_append,List.length_singleton]
        rw [Nat.min_eq_left (by omega),Nat.succ_mul,idx]; omega
      · change b.ints 424-1=_; rw [nr,old.remaining]; simp; omega
      · intro r i
        simp only [Option.toList_some,rowAppend]
        by_cases eq : r.val=l.length
        · rw [if_pos eq,eq]
          have c := copy_ i i.isLt
          change b.reals (s.ints 423+i)=s.reals (s.ints 417+i) at c
          rw [cur,vals] at c; exact c
        · rw [if_neg eq]
          apply Eq.trans (safe _ _); exact old.rows r i
          have il := i.isLt
          rcases lt_or_gt_of_ne eq with lt|gt
          · have v := Nat.mul_le_mul_right m lt; rw [Nat.succ_mul] at v; omega
          · have v := Nat.mul_le_mul_right m gt; rw [Nat.succ_mul] at v; omega
      · intro j ne p q v
        change write b.ints 424 _ j=_; rw [write,if_neg v,keep j ne p q]
        simp [a,restore,assigned,Assignment.act,setI,write,ne,p]

end SeparatedGMM.MachineAnnulusEmit
