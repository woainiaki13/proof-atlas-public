import SeparatedGMM.MachineBasinColumns

/-! Complete multi-coordinate scan of the data assigned to one center. -/
noncomputable section
open scoped BigOperators
namespace SeparatedGMM.MachineBasin
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch AffineSampling

structure GroupResult {r N k : ℕ} (s t : State) (l : Fin N → Fin k) (i : Fin k)
    (X : Fin N → Point r) : Prop where
  mean : ∀ a : Fin r, t.reals (s.ints 532+a.val)=center l X i a
  count : t.reals 11=if r=0 then s.reals 11 else ((fiber l i).card:ℝ)
  energy : t.reals 19=s.reals 19+BasinScatter.centerEnergy (fiber l i) X
  obs : t.ints 521=s.ints 521+r*N
  dst : t.ints 532=s.ints 532+r
  ints : ∀ j : ℕ, j≠520 → j≠521 → j≠522 → j≠532 → j≠536 → t.ints j=s.ints j
  other : ∀ j : ℕ, (j<11 ∨ 14<j) → j≠17 → j≠19 → (j<s.ints 532 ∨ s.ints 532+r≤j) → t.reals j=s.reals j
  stable : Stable s t

theorem allColumnsExec {d n k N} (xs : List Bool) (tape : Tape d n) (r : ℕ) (l : Fin N → Fin k) (i : Fin k)
    (s : State) (X : Fin N → Point r) (h : ColPointers s) (zero : s.reals 16=0) (unit : s.reals 15=1)
    (cnt : s.ints 533=N) (target : s.reals 10=(i.val:ℝ)) (lab : 32≤s.ints 534) (col : 32≤s.ints 521)
    (dst : 32≤s.ints 532) (rows : s.ints 536=r)
    (apartL : s.ints 534+N≤s.ints 532) (apartX : s.ints 521+r*N≤s.ints 532)
    (labels : ∀ j : Fin N,s.reals (s.ints 534+j.val)=((l j).val:ℝ))
    (data : ∀ a : Fin r, ∀ j : Fin N,s.reals (s.ints 521+a.val*N+j.val)=X j a) :
    ∃ t c, Executes xs tape allColumns s t c ∧ c≤(112*N+152)*r+8 ∧ GroupResult s t l i X := by
  induction r generalizing s with
  | zero =>
    refine ⟨s,8,.untilDone (g:=.zero 536) (s:=s) rows,by simp,fun a => Fin.elim0 a,by simp,?_,by simp,by simp,
      fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,.refl _⟩
    simp [scatterValue]
  | succ r ih =>
    let u := setI s 536 r
    have ui (j : ℕ) (ne : j≠536) : u.ints j=s.ints j := by simp [u,setI,write,ne]
    have fix := colPointersOf h (fun _ _ _ => ui _ (by omega))
    obtain ⟨v,cv,ex,bv,fr⟩ := oneColumnExec xs tape u fix l i (fun j => X j 0) zero unit
      ((ui _ (by decide)).trans cnt) target (by rwa [ui _ (by decide)]) (by rwa [ui _ (by decide)]) (by rwa [ui _ (by decide)])
      (fun j => by simpa only [ui 534 (by decide)] using labels j)
      (fun j => by simpa [ui 521 (by decide)] using data 0 j)
    have vi (j : ℕ) (h0 : j≠520) (h1 : j≠521) (h2 : j≠522) (h3 : j≠532) (h4 : j≠536) :
        v.ints j=s.ints j := (fr.ints j h0 h1 h2 h3).trans (ui _ h4)
    have vr (j : ℕ) (ha : j<11 ∨ 14<j) (hb : j≠17) (hc : j≠19) (hn : j≠s.ints 532) :
        v.reals j=s.reals j := fr.other j ha hb hc (by rwa [ui _ (by decide)])
    have q521 : v.ints 521=s.ints 521+N := by simpa only [ui 521 (by decide)] using fr.obs
    have q532 : v.ints 532=s.ints 532+1 := by simpa only [ui 532 (by decide)] using fr.dst
    have q534 := vi 534 (by decide) (by decide) (by decide) (by decide) (by decide)
    have q533 := vi 533 (by decide) (by decide) (by decide) (by decide) (by decide)
    have v536 : v.ints 536=r := by rw [fr.ints _ (by decide) (by decide) (by decide) (by decide)]; simp [u,setI,write]
    let Y (j : Fin N) (a : Fin r) := X j a.succ
    have labels' (j : Fin N) : v.reals (v.ints 534+j.val)=((l j).val:ℝ) := by
      rw [q534,vr _ (Or.inr (by omega)) (by omega) (by omega) (by omega),labels]
    have data' (a : Fin r) (j : Fin N) : v.reals (v.ints 521+a.val*N+j.val)=Y j a := by
      have bound := Nat.mul_le_mul_right N a.isLt
      rw [Nat.succ_mul] at bound
      have jlt := j.isLt
      rw [Nat.succ_mul] at apartX
      have start : s.ints 521+N+a.val*N+j.val = s.ints 521+a.succ.val*N+j.val := by simp [Fin.val_succ,Nat.add_mul];omega
      rw [q521,vr _ (Or.inr (by omega)) (by omega) (by omega) (by omega),start,data]
    obtain ⟨t,ct,et,bt,gr⟩ := ih v Y (colPointersOf h fun j hj hk => vi _ (by omega) (by omega) (by omega) (by omega) (by omega))
      ((vr _ (by decide) (by decide) (by decide) (by omega)).trans zero)
      ((vr _ (by decide) (by decide) (by decide) (by omega)).trans unit)
      (q533.trans cnt) ((vr _ (by decide) (by decide) (by decide) (by omega)).trans target)
      (by rwa [q534]) (by rw [q521];omega) (by rw [q532]; omega) v536
      (by rw [q534,q532];omega) (by rw [q521,q532];rw [Nat.succ_mul] at apartX; omega) labels' data'
    have dec_ : Executes xs tape (.prim (.dec 536) rfl) s u 8 := by
      apply Executes.prim; simp [u,setI,step,place,rows]
    have loop := Executes.untilIter (g:=.zero 536) (show ¬(Guard.zero 536).holds s by change s.ints 536≠0;omega)
      (dec_.seq ex) et
    refine ⟨t,_,loop,?_,?_,?_,?_,?_,?_,fun j a b c e f => (gr.ints _ a b c e f).trans (vi _ a b c e f),?_,
      (show Stable s v from ⟨fr.stable.samples,fr.stable.coins,fr.stable.output,fr.stable.input⟩).trans gr.stable⟩
    · rw [Nat.mul_succ]; omega
    · intro a; refine Fin.cases ?_ (fun b => ?_) a
      · simp only [Fin.val_zero,Nat.add_zero]
        rw [gr.other _ (Or.inr (by omega)) (by omega) (by omega) (Or.inl (by omega))]
        simpa only [ui 532 (by decide),center,meanValue,columnSum] using fr.mean
      · have id : s.ints 532+b.succ.val=v.ints 532+b.val := by rw [q532,Fin.val_succ];omega
        rw [id,gr.mean]; simp only [center,meanValue,columnSum,Y]
    · simp only [gr.count,fr.count,ite_self,Nat.succ_ne_zero,if_false]
    · rw [gr.energy,fr.energy,scatterValue (fiber l i) X,Fin.sum_univ_succ,scatterValue (fiber l i) Y]
      simp only [meanValue,columnSum,columnSq,Y]
      change s.reals 19+_+_ = s.reals 19+(_+_)
      rw [add_assoc]
    · rw [gr.obs,q521,Nat.succ_mul];omega
    · rw [gr.dst,q532];omega
    · intro j a b c e
      exact (gr.other _ a b c (by omega)).trans (vr _ a b c (by omega))

end SeparatedGMM.MachineBasin
