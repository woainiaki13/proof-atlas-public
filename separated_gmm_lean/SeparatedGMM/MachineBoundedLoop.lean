import SeparatedGMM.MachineLoop

/-! All-execution loop bound for data-dependent branches with a uniform
maximum body charge; exact actual time is kept as an existential counter. -/
namespace SeparatedGMM.MachineBoundedLoop
open Machine MachineInput MachineCompiler MachineOutput

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (body : Stmt) (ctr count B : ℕ)
    (inv : ℕ → State → Prop)
    (step : ∀ i < count, ∀ s, inv i s → s.ints ctr=count-i →
      ∃ t c, Executes xs tape body (setI s ctr (count-(i+1))) t c ∧ c≤B ∧ inv (i+1) t ∧ t.ints ctr=count-(i+1)) :
    ∀ i≤count, ∀ s, inv i s → s.ints ctr=count-i → ∃ t c,
      Executes xs tape (countdown ctr body) s t c ∧ c≤(B+24)*(count-i)+8 ∧ inv count t ∧ t.ints ctr=0 := by
  suffices aux : ∀ remaining i,i+remaining=count → ∀ s, inv i s → s.ints ctr=remaining → ∃ t c,
      Executes xs tape (countdown ctr body) s t c ∧ c≤(B+24)*remaining+8 ∧ inv count t ∧ t.ints ctr=0 by
    intro i hi s h st
    exact aux (count-i) i (by omega) s h st
  intro rem
  induction rem with
  | zero=>
    intro i e s h st
    have eq : i=count := by omega
    exact ⟨s,8,.untilDone (g:=.zero ctr) (s:=s) st,by simp,eq ▸ h,st⟩
  | succ rem ih=>
    intro i e s h st
    obtain ⟨v,c,one,cb,hv,cv⟩ := step i (by omega) s h (by omega)
    obtain ⟨t,b,tail,bb,ht,ct⟩ := ih (i+1) (by omega) v hv (by omega)
    have dec_ : Executes xs tape (.prim (.dec ctr) rfl) s (setI s ctr (count-(i+1))) 8 := by
      apply Executes.prim; simp [Machine.step,place,setI,st,show count-(i+1)=rem by omega]
    have nz : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    exact ⟨t,_,Executes.untilIter nz (dec_.seq one) tail,by rw [Nat.mul_succ]; omega,ht,ct⟩
end SeparatedGMM.MachineBoundedLoop
