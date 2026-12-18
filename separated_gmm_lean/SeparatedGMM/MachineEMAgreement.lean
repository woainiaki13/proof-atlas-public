import SeparatedGMM.MachineEMProgram

/-! Physical value contracts for the straight-line instructions called by the
uniform batch pass. The hypotheses identify operand cells at routine entry;
the resulting equalities are for the state of the executed machine. -/
namespace SeparatedGMM.MachineEMAgreement
open Machine MachineCompiler MachineEMLoops MachineEMArith ObservedEM
variable {k d n budget : ℕ}

theorem standardize (xs : List Bool) (tape : Tape d budget) (s : State) (dep : ℕ)
    (q : Parameters k d) (i : Fin k) (x : Point d) (j : Fin d)
    (f : Fixed s) (zero : readR s 0=0) (hs : readR s 12=q.scale i)
    (hc : readR s 48=q.center i j) (hx : readR s 47=x j) :
    ∃ t c, Executes xs tape (MachineEMProgram.coordinate.compile dep) s t c ∧
      readR t 6=z q i x j := by
  obtain ⟨v,h⟩ := coordSpec s f zero (by rw [hs]; exact q.positive i)
  obtain ⟨c,ex,_⟩ := runExec xs tape coordOps s dep v
  exact ⟨_,_,ex,by simpa [hx,hc,hs,z] using h⟩

theorem normalized (xs : List Bool) (tape : Tape d budget) (s : State) (dep : ℕ) (H : ℕ)
    (q : Parameters k d) (i : Fin k) (x : Point d) {hmin : ℝ} (hm : 0<hmin)
    (zero : readR s 0=0) (num : readR s 50=score H q hmin i x)
    (den : readR s 5=∑ j,score H q hmin j x) :
    ∃ t c, Executes xs tape ((command normalizeOps).compile dep) s t c ∧
      readR t 10=resp H q hmin i x := by
  obtain ⟨v,h⟩ := normalizeSpec s zero (by rw [den]; exact denominator_pos H q hm x)
  obtain ⟨c,ex,_⟩ := runExec xs tape normalizeOps s dep v
  exact ⟨_,_,ex,by simpa [num,den,resp] using h⟩

theorem weight (xs : List Bool) (tape : Tape d budget) (s : State) (dep : ℕ)
    (H : ℕ) (q : Parameters k d) (i : Fin k) (batch : Fin n→Point d)
    {hmin : ℝ} (hm : 0<hmin) (hk : 0<k) (hn : 0<n)
    (zero : readR s 0=0) (N : readR s 2=n)
    (sum : readR s 46=∑ b, resp H q hmin i (batch b))
    (ok : Accepted q (moments (resp H q hmin) q batch)) :
    ∃ t c, Executes xs tape ((command finalizeWeightOps).compile dep) s t c ∧
      readR t 19=(update hk hn H q hmin hm batch).weight i := by
  obtain ⟨v,h⟩ := weightSpec s zero (by rw [N]; exact_mod_cast hn)
  obtain ⟨c,ex,_⟩ := runExec xs tape finalizeWeightOps s dep v
  obtain ⟨m,_,_⟩ := accepted_fields hk hn H q hm batch ok i
  refine ⟨_,_,ex,?_⟩
  rw [h,N,sum,m]; rfl

theorem mean (xs : List Bool) (tape : Tape d budget) (s : State) (dep : ℕ)
    (H : ℕ) (q : Parameters k d) (i : Fin k) (j : Fin d) (batch : Fin n→Point d)
    {hmin : ℝ} (hm : 0<hmin) (hk : 0<k) (hn : 0<n)
    (f : Fixed s) (row : 22<s.ints (ptr 45)) (zero : readR s 0=0) (N : readR s 2=n)
    (mass : readR s 19=(moments (resp H q hmin) q batch).mass i)
    (hs : readR s 12=q.scale i) (hc : readR s 45=q.center i j)
    (sum : readR s 46=∑ b,resp H q hmin i (batch b)*z q i (batch b) j)
    (ok : Accepted q (moments (resp H q hmin) q batch)) :
    ∃ t c, Executes xs tape ((command finalizeMeanOps).compile dep) s t c ∧
      readR t 45=(update hk hn H q hmin hm batch).center i j ∧
      readR t 17=readR s 17+((moments (resp H q hmin) q batch).first i j /
        (moments (resp H q hmin) q batch).mass i)^2 := by
  obtain ⟨v,h,h'⟩ := meanSpec s f row zero (by rw [N]; exact_mod_cast hn) (by rw [mass]; exact ok.1 i)
  obtain ⟨c,ex,_⟩ := runExec xs tape finalizeMeanOps s dep v
  obtain ⟨_,mc,_⟩ := accepted_fields hk hn H q hm batch ok i
  refine ⟨_,_,ex,?_,?_⟩
  · rw [h,mc,hs,hc,N,sum,mass]; rfl
  · rw [h',N,sum,mass,sq]; rfl

theorem scale (xs : List Bool) (tape : Tape d budget) (s : State) (dep : ℕ)
    (H : ℕ) (q : Parameters k d) (i : Fin k) (batch : Fin n→Point d)
    {hmin : ℝ} (hm : 0<hmin) (hk : 0<k) (hn : 0<n) (hd : 0<d)
    (f : Fixed s) (zero : readR s 0=0) (N : readR s 2=n) (D : readR s 3=d)
    (mass : readR s 19=(moments (resp H q hmin) q batch).mass i)
    (hs : readR s 12=q.scale i)
    (sum : readR s 46=∑ b,resp H q hmin i (batch b)*radiusSq q i (batch b))
    (norm : readR s 17=∑ j,((moments (resp H q hmin) q batch).first i j /
      (moments (resp H q hmin) q batch).mass i)^2)
    (ok : Accepted q (moments (resp H q hmin) q batch)) :
    ∃ t c, Executes xs tape ((command finalizeScaleOps).compile dep) s t c ∧
      readR t 45=(update hk hn H q hmin hm batch).scale i := by
  have eq : ((readR s 12)^2/readR s 3)*((readR s 46/readR s 2)/readR s 19-readR s 17)=
        variance q (moments (resp H q hmin) q batch) i := by rw [N,D,mass,hs,sum,norm]; rfl
  obtain ⟨v,h⟩ := scaleSpec s f zero (by rw [N]; exact_mod_cast hn) (by rw [mass]; exact ok.1 i)
    (by rw [D]; exact_mod_cast hd) (by rw [eq]; exact ok.2 i)
  obtain ⟨c,ex,_⟩ := runExec xs tape finalizeScaleOps s dep v
  obtain ⟨_,_,vv⟩ := accepted_fields hk hn H q hm batch ok i
  refine ⟨_,_,ex,?_⟩
  rw [h,eq,←vv,Real.sqrt_sq (NNReal.coe_nonneg _)]

end SeparatedGMM.MachineEMAgreement
