import SeparatedGMM.MachineOutput

/-! An index-and-buffer invariant rule for runtime-bounded nested array loops. -/
namespace SeparatedGMM.MachineLoop
open Machine MachineCompiler MachineInput MachineOutput

theorem invariant {d n} (xs : List Bool) (tape : Tape d n) (body : Stmt) (ctr m C : ℕ)
    (inv : ℕ → State → Prop)
    (step : ∀ i<m, ∀ s, inv i s → s.ints ctr=m-i →
      ∃ t, Executes xs tape body (setI s ctr (m-(i+1))) t C ∧ inv (i+1) t ∧ t.ints ctr=m-(i+1)) :
    ∀ i≤m, ∀ s, inv i s → s.ints ctr=m-i → ∃ t,
      Executes xs tape (countdown ctr body) s t ((C+24)*(m-i)+8) ∧ inv m t ∧ t.ints ctr=0 := by
  suffices h : ∀ rem i, i+rem=m → ∀ s, inv i s → s.ints ctr=rem → ∃ t,
      Executes xs tape (countdown ctr body) s t ((C+24)*rem+8) ∧ inv m t ∧ t.ints ctr=0 by
    intro i hi s hs cs
    exact h (m-i) i (by omega) s hs cs
  intro rem
  induction rem with
  | zero =>
    intro i eq s hs cs
    have e : i=m := by omega
    exact ⟨s,.untilDone (g:=.zero ctr) (s:=s) cs,e ▸ hs,cs⟩
  | succ rem ih =>
    intro i eq s hs cs
    obtain ⟨u,run,hu,cu⟩ := step i (by omega) s hs (by omega)
    obtain ⟨t,tail,ht,ct⟩ := ih (i+1) (by omega) u hu (by omega)
    have dec_ : Executes xs tape (.prim (.dec ctr) rfl) s (setI s ctr (m-(i+1))) 8 := by
      apply Executes.prim
      simp [Machine.step,place,setI,cs,show m-(i+1)=rem by omega]
    have nz : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    refine ⟨t,?_,ht,ct⟩
    convert Executes.untilIter nz (dec_.seq run) tail using 1
    ring

end SeparatedGMM.MachineLoop
