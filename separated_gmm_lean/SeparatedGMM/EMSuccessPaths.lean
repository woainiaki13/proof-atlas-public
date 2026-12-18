import SeparatedGMM.EMRecovery

/-! On every accurate physical trajectory all EM register guards succeed. An inactive
input component has zero responsibility on each row, and the fallback is absorbing. -/
noncomputable section
namespace SeparatedGMM.EMSuccessPaths
open ObservedEM EMSampling EMTransition EMIteration
variable {k d n : ℕ}

theorem zero_mass (q : Parameters k d) (i : Fin k) (z : q.weight i=0) (H : ℕ)
    (hmin : ℝ) (t : Fin n → Point d) : (moments (resp H q hmin) q t).mass i=0 := by
  simp [moments,avg,resp,score,prefactor,z]

theorem positive_input_of_accepted (q : Parameters k d) (H : ℕ) (hmin : ℝ) (t : Fin n → Point d)
    (good : Accepted q (moments (resp H q hmin) q t)) (i : Fin k) : 0<q.weight i := by
  by_contra! no
  exact (good.1 i).ne' (zero_mass q i (le_antisymm no (zero_le _)) H hmin t)

theorem rejects_fallback (hk : 2≤k) (hn : 0<n) (H : ℕ) (t : Fin n → Point d) :
    step (by omega) hn H (MachineOutput.fallbackParams k d (by omega)) t =
      MachineOutput.fallbackParams k d (by omega) := by
  let i : Fin k := ⟨1,by omega⟩
  let q := MachineOutput.fallbackParams k d (by omega)
  have zero : q.weight i=0 := by simp [q,MachineOutput.fallbackParams,i,Fin.ext_iff]
  apply fallback_fields
  intro good; exact (positive_input_of_accepted q H _ t good i).ne' zero

theorem run_fallback (hk : 2≤k) (hn : 0<n) (H T : ℕ) (t : Fin T → Fin n → Point d) :
    run (by omega) hn H T (MachineOutput.fallbackParams k d (by omega)) t =
      MachineOutput.fallbackParams k d (by omega) := by
  induction T with
  | zero => rfl
  | succ T ih => rw [run,rejects_fallback hk,ih]

theorem fallback_inaccurate (p : Parameters k d) (hk : 2≤k) {t : ℕ} (ht : 2≤t)
    (hw : ∀ i,0<p.weight i) : ¬p.Accurate (MachineOutput.fallbackParams k d (by omega)) t := by
  rintro ⟨τ,bound⟩
  let j : Fin k := ⟨1,by omega⟩
  let i := τ.symm j
  have z : (MachineOutput.fallbackParams k d (by omega)).weight (τ i)=0 := by
    simp [i,j,MachineOutput.fallbackParams,Fin.ext_iff]
  have w := (bound i).1
  rw [z,NNReal.coe_zero,zero_sub,abs_neg,abs_of_nonneg (p.weight i).coe_nonneg,
    le_div_iff₀ (by exact_mod_cast (show 0<t by omega))] at w
  have tp : 1<(t:ℝ) := by exact_mod_cast (show 1<t by omega)
  exact (lt_mul_of_one_lt_right (show (0:ℝ)<p.weight i from hw i) tp).not_ge w

/-- Observable tests on the successive states. -/
def AcceptedPath (hk : 0<k) (hn : 0<n) (H : ℕ) : (T : ℕ) → Parameters k d →
    (Fin T → Fin n → Point d) → Prop
  | 0,_,_ => True
  | T+1,q,x =>
      (∀ i, 0<q.weight i) ∧
      Accepted q (moments (resp H q (minimum q hk)) q (x 0)) ∧
      AcceptedPath hk hn H T (step hk hn H q (x 0)) (fun j => x j.succ)

theorem guards_of_accurate (p q : Parameters k d) (hk : 2≤k) (hn : 0<n) (H T : ℕ)
    {t : ℕ} (ht : 2≤t) (hw : ∀ i,0<p.weight i) (X : Fin T → Fin n → Point d)
    (suc : p.Accurate (run (by omega) hn H T q X) t) :
    AcceptedPath (by omega) hn H T q X := by
  induction T generalizing q with
  | zero => trivial
  | succ T ih =>
    have pass : Accepted q (moments (resp H q (minimum q (by omega))) q (X 0)) := by
      by_contra fail
      have fallback := fallback_fields (by omega : 0<k) hn H q (minimum_pos q (by omega)) (X 0) fail
      rw [run,show step (by omega) hn H q (X 0)=_ from fallback,run_fallback hk] at suc
      exact fallback_inaccurate p hk ht hw suc
    exact ⟨positive_input_of_accepted q H _ _ pass,pass,ih _ _ suc⟩

end SeparatedGMM.EMSuccessPaths
