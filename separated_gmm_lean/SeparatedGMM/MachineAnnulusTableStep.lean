import SeparatedGMM.MachineAnnulusTable

/-! One pass through an observed threshold/root record extends all three
contiguous table prefixes. -/
namespace SeparatedGMM.MachineAnnulusTable
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusWitness MachineAnnulusFloodSweep MachineAnnulusFloodTurns

theorem extend {d n m E} [PseudoMetricSpace E] (xs : List Bool) (tape : Tape d n) (L : Layout m)
    (X : Fin m → E) (w : ℕ) (s z : State) (h : Fin (m*m)) (x : Fin m)
    (st : Status L X w s z (encode h x).val) (rad : z.ints 409=L.mat+h) (seed : z.ints 411=L.old+x) :
    ∃ t c, Executes xs tape MachineAnnulusRecord.command z t c ∧ c≤MachineAnnulusRecord.budget m ∧
      Status L X w s t ((encode h x).val+1) ∧
      t.ints 411=z.ints 411+1 ∧ t.ints 409=z.ints 409 ∧ t.ints 410=z.ints 410 ∧ t.ints 412=z.ints 412 := by
  let k : Fin (count m) := encode h x
  change Status L X w s z k.val at st
  let A := L.addresses h
  have kr := k.isLt
  have max_ := Nat.mul_le_mul_right m kr
  rw [Nat.succ_mul] at max_
  have lb := L.matLow
  have om := L.oldMat
  have dm := L.destMat
  have oo := L.oldOut
  have no := L.destOut
  have mo := L.masksOut
  have co := L.cardsOut
  have fl := L.factorLow
  have fo := L.factorOld
  have fd := L.factorDest
  have mp : z.ints 401=L.masks+k.val*m := st.masks
  have cp : z.ints 402=L.cards+k.val := st.cards
  have pp : z.ints 403=L.flags+k.val := st.flags
  have factor : Protected A (z.ints 383) := by rw [st.data_.factor]; exact ⟨fl,Or.inl fo,Or.inl fd⟩
  have radius_ : z.reals (L.mat+h)=radius X h := by
    obtain ⟨⟨a,b⟩,eq⟩ := finProdFinEquiv.surjective h
    subst h
    rw [show (finProdFinEquiv (a,b)).val=a.val*m+b.val from value a b]
    simpa [radius,Nat.add_assoc] using st.data_.values a b
  have inp : MachineAnnulusRecord.Input z A (fun i j=>dist (X i) (X j)) (radius X h) x w :=
    ⟨st.data_.count,st.data_.mat,st.data_.old,st.data_.dest,rad,seed,st.data_.values,radius_,factor,
      by rw [st.data_.factor,st.data_.scale],by change L.old+m≤_; omega,by change L.dest+m≤_; omega,by omega,by omega⟩
  obtain ⟨t,c,ex,cost,fr,ms,cs,fs⟩ := MachineAnnulusRecord.recordExec xs tape z A X (radius X h) x w inp
  have mem (y : ℕ) (sh : shield L y) (pc : y≠L.cards+k.val) (pf : y≠L.flags+k.val)
      (row : y<L.masks+k.val*m ∨ L.masks+k.val*m+m≤y) : t.reals y=z.reals y :=
    fr.memory y sh (by rwa [cp]) (by rwa [pp]) (by rwa [mp])
  have base (y : ℕ) (low : 8≤y) (lowOld : y<L.old) (lowNew : y<L.dest) : t.reals y=z.reals y :=
    mem _ ⟨low,Or.inl lowOld,Or.inl lowNew⟩ (by omega) (by omega) (Or.inl (by omega))
  have next : Inputs L X w t := by
    refine ⟨(fr.ints _ (by omega)).trans st.data_.count,(fr.ints _ (by omega)).trans st.data_.mat,
    (fr.ints _ (by omega)).trans st.data_.old,(fr.ints _ (by omega)).trans st.data_.dest,
    (fr.ints _ (by omega)).trans st.data_.factor,?_,(base _ fl fo fd).trans st.data_.scale⟩
    intro a b
    have off := offset_lt a b
    exact (base _ (by omega) (by omega) (by omega)).trans (st.data_.values a b)
  have high (y : ℕ) (up : L.masks≤y) : shield L y := ⟨by omega,Or.inr (by omega),Or.inr (by omega)⟩
  have prevMask (l : Fin (count m)) (lt : l.val < k.val) (i : Fin m) :
      t.reals (L.masks+l.val*m+i)=z.reals (L.masks+l.val*m+i) := by
    have lt_ := Nat.mul_le_mul_right m lt
    rw [Nat.succ_mul] at lt_
    have il := i.isLt
    apply mem _ (high _ (by omega)) <;> omega
  have result : Status L X w s t (k.val+1) := by
    refine ⟨st.toIO.trans fr.toIO,next,?_,?_,?_,?_,?_,fun j hj=>(fr.ints j (by omega)).trans (st.regs j hj)⟩
    · rw [fr.masks,mp,Nat.succ_mul]; omega
    · rw [fr.cards,cp]; omega
    · rw [fr.pass,pp]; omega
    · intro l lt
      by_cases eq : l=k
      · subst l
        rw [show table X k=LowInitializer.node X (radius X h) x from encoded X h x]
        exact ⟨fun j=>by simpa [mp] using ms j,by simpa [cp] using cs,by simpa [pp] using fs⟩
      · have before : l.val < k.val := by
          have := (show l.val≠k.val from fun v=>eq (Fin.ext v)); omega
        obtain ⟨mask_,card_,pass_⟩ := st.computed l before
        refine ⟨fun j=>(prevMask l before j).trans (mask_ j),
          (mem _ (high _ (by omega)) (by omega) (by omega) (Or.inr (by omega))).trans card_,
          (mem _ (high _ (by omega)) (by omega) (by omega) (Or.inr (by omega))).trans pass_⟩
    · intro y sh rm rc rf
      simp only [outside,Nat.succ_mul] at rm rc rf
      exact (mem _ sh (by omega) (by omega) (by omega)).trans (st.memory _ sh (by unfold outside; omega)
        (by unfold outside; omega) (by unfold outside; omega))
  exact ⟨t,c,ex,cost,result,fr.rootNext,fr.ints _ (by omega),fr.ints _ (by omega),fr.ints _ (by omega)⟩

end SeparatedGMM.MachineAnnulusTable
