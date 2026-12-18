import SeparatedGMM.EMSchedule

/-! Observable exit from the public finite-sample EM code. -/
namespace SeparatedGMM.MachineEMSchedule
open Machine MachineCompiler

/-- Append the existing public serializer. Any raised error flag results in the
card's concrete valid default, independently of buffer contents or sample
coordinates. A successful run emits the prepared parameter rows. -/
theorem emitted {D n} (xs : List Bool) (tape : Tape D n) (x : Fin 5→ℕ)
    (u : State) (regs : ∀ i : Fin 5,u.ints i.val=x i) (dim : x 0=D) (kpos : 0<x 1)
    (buffer : u.ints 8=x 1*(D+2))
    (cap : u.samples+EMSchedule.observations.eval x≤n) :
    ∃ (v w : State) (c : ℕ), (∃ e, Executes xs tape EMSchedule.code u v e) ∧
      Executes xs tape (.seq EMSchedule.code MachineBuffer.finish) u w c ∧
      c≤EMSchedule.publicCost.eval x+40*(x 1*(D+2))+40*D+104+(x 1-1)*(72+40*D) ∧
      (v.ints 10=0 → w.outputRev=(MachineBuffer.words v.reals (u.ints 9) (x 1*(D+2))).reverse++u.outputRev) ∧
      (v.ints 10≠0 → w.outputRev=(MachineOutput.fallbackParams (x 1) D kpos).words.reverse++u.outputRev) ∧
      (u.ints 10≠0 → v.ints 10≠0) := by
  obtain ⟨v,c,ex,bc,_,keep,bad,out⟩ := EMSchedule.codeExec xs tape x u dim.symm regs cap
  by_cases b : v.ints 10=0
  · obtain ⟨w,h,ho⟩ := MachineBuffer.finishSuccess xs tape v b
    have hc := (keep 8 (by decide) (by decide)).trans buffer
    exact ⟨v,w,_,⟨c,ex⟩,ex.seq h,by rw [hc]; omega,fun _ => by rwa [hc,keep 9 (by decide) (by decide),out] at ho,
      fun hn => False.elim (hn b),bad⟩
  · obtain ⟨w,h,ho⟩ := MachineBuffer.finishFailure xs tape v (x 1) kpos
      ((keep 0 (by decide) (by decide)).trans ((regs 0).trans dim))
      ((keep 1 (by decide) (by decide)).trans (regs 1)) b
    exact ⟨v,w,_,⟨c,ex⟩,ex.seq h,by omega,fun z => False.elim (b z),fun _ => by rwa [out] at ho,bad⟩

end SeparatedGMM.MachineEMSchedule
