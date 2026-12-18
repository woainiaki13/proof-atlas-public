import SeparatedGMM.MachinePhaseLayoutPorts

/-! The header computes the screen dimension from the public projected and
signal dimensions and installs every phase-specific pointer. -/
namespace SeparatedGMM.MachinePhaseLayout.Ports
open Machine MachineCompiler MachineNatural MachineInput MachinePublicNat MachineSchedule

def dimension := Stmt.seq (copyI 2100 1042) (.seq (add 2100 1042 2101) (sub 1204 1024 2100 2101))
def program := Stmt.seq dimension code

def headerCost : E := .plus (.nat 8) (.plus (.plus (.times (.nat 32) (.var 2)) (.nat 16))
  (.plus (.plus (.times (.nat 32) (.plus (.var 2) (.var 2))) (.nat 24)) cost))

theorem setupExec {d n} (xs : List Bool) (tape : Tape d n) (a : Sizes ℕ) (s : State)
    (m : a.m=a.p-(a.r+a.r)) (inputs : ∀ i : Fin 17,i.val≠3 → s.ints (input i)=values a i) :
    ∃ t,Executes xs tape program s t (headerCost.eval (values a)) ∧ Bound a t ∧
      (∀ j<2100,j∉names → t.ints j=s.ints j) ∧ SameData s t := by
  let u := setI s 2100 (s.ints 1042)
  have eu : Executes xs tape (copyI 2100 1042) s u 8 := .prim rfl
  have r : s.ints 1042=a.r := inputs 2 (by decide)
  have p : s.ints 1024=a.p := inputs 1 (by decide)
  obtain ⟨v,ev,vr,vi,vd⟩ := addExec xs tape 2100 1042 2101 u (by decide)
  have x : u.ints 1042=a.r := r
  rw [x,show u.ints 2100=a.r from by simpa [u,setI,write] using r] at vr
  rw [x] at ev
  obtain ⟨w,ew,wm,wi,wd⟩ := subExec xs tape 1204 1024 2100 2101 (by decide) (by decide) v
  rw [vr] at ew wm
  have vp : v.ints 1024=a.p := (vi _ (by decide) (by decide)).trans p
  rw [vp,←m] at wm
  have keep (i : ℕ) (h : i<2100) (dif : i≠1204) : w.ints i=s.ints i := by
    rw [wi i dif (by omega),vi i (by omega) (by omega)]
    simp only [u,setI,write,if_neg (show i≠2100 by omega)]
  have fixed_ : Inputs a w := by
    intro i; by_cases eq : i.val=3
    · have e : i=(3:Fin 17) := Fin.ext eq
      subst i; exact wm
    · have away : (input i).val≠1204 := by fin_cases i <;> first | decide | exact (eq rfl).elim
      exact (keep _ (by have := (input i).isLt; omega) away).trans (inputs i eq)
  obtain ⟨t,ee,ports,lo,data_⟩ := execute xs tape a w fixed_
  refine ⟨t,?_,ports,fun j h ne => (lo j (by omega) ne).trans (keep j h (fun eq => ne (eq ▸ by decide))),?_⟩
  · have charge : headerCost.eval (values a)=(8+((32*a.r+16)+(32*(a.r+a.r)+24)))+cost.eval (values a) := by
      change 8+((32*a.r+16)+((32*(a.r+a.r)+24)+cost.eval (values a)))=_
      omega
    rw [charge]; exact (eu.seq (ev.seq ew)).seq ee
  · exact (show SameData s u from ⟨rfl,rfl,rfl,rfl,rfl⟩).trans (vd.trans (wd.trans data_))

end SeparatedGMM.MachinePhaseLayout.Ports
