import SeparatedGMM.HighReadout

/-! The least-index representatives in the observable merge have the same
rank as the number of previously accepted rows. -/
noncomputable section
namespace SeparatedGMM.MachineGroupMerge
open PhaseRecovery

def beforeCount {m : ℕ} (U : Finset (Fin m)) (i : ℕ) : ℕ := (U.filter (fun j=>j.val < i)).card

theorem prefixZero {m} (U : Finset (Fin m)) : beforeCount U 0=0 := by simp [beforeCount]

theorem prefixAll {m} (U : Finset (Fin m)) : beforeCount U m=U.card := by
  simp [beforeCount,Finset.filter_true_of_mem]

theorem prefixNext {m} (U : Finset (Fin m)) (x : Fin m) :
    beforeCount U (x.val+1)=beforeCount U x.val+(if x∈U then 1 else 0) := by
  classical
  by_cases mem : x∈U
  · have eq : U.filter (fun j => j.val<x.val+1)=insert x (U.filter (fun j=>j.val<x.val)) := by
      ext j; by_cases e : j=x
      · subst j; simp [mem]
      · have ne : j.val≠x.val := fun h=>e (Fin.ext h)
        simp [e,show (j.val<x.val+1)↔j.val<x.val by omega]
    simp [beforeCount,eq,mem]
  · have eq : U.filter (fun j => j.val<x.val+1)=U.filter (fun j=>j.val<x.val) := by
      ext j; by_cases e : j=x
      · subst j;simp [mem]
      · have ne : j.val≠x.val := fun h=>e (Fin.ext h)
        simp [show (j.val<x.val+1)↔j.val<x.val by omega]
    simp [beforeCount,eq,mem]

theorem prefixRank {m} (U : Finset (Fin m)) (x : Fin m) (mem : x∈U) :
    beforeCount U x.val=((U.orderIsoOfFin rfl).symm ⟨x,mem⟩).val := by
  classical
  let u := U.orderIsoOfFin rfl
  let xx : U := ⟨x,mem⟩
  let r := u.symm xx
  let T := U.filter (fun j=>j.val<x.val)
  let e : T ≃ Fin r.val := {
    toFun := fun j => ⟨(u.symm ⟨j.val,(Finset.mem_filter.mp j.property).1⟩).val,
      (u.symm.lt_iff_lt).mpr (show j.val<x from (Finset.mem_filter.mp j.property).2)⟩
    invFun := fun j => ⟨(u ⟨j.val,j.isLt.trans r.isLt⟩).val,Finset.mem_filter.mpr ⟨(u _).property,by
      have lt : (⟨j.val,j.isLt.trans r.isLt⟩ : Fin U.card)<r := j.isLt
      have he := u.strictMono lt
      change u _ <u (u.symm xx) at he
      simpa only [OrderIso.apply_symm_apply] using he⟩⟩
    left_inv := by intro j;apply Subtype.ext;exact congrArg (fun t : U=>t.val) (u.apply_symm_apply ⟨j.val,(Finset.mem_filter.mp j.property).1⟩)
    right_inv := by intro j;apply Fin.ext;exact congrArg (fun z : Fin U.card=>z.val) (u.symm_apply_apply ⟨j.val,j.isLt.trans r.isLt⟩) }
  change T.card=r.val
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

def pick {m d} (U : Finset (Fin m)) (X : Fin m → Point d) (i : ℕ) : Point d :=
  if hi : i<U.card then X (U.orderIsoOfFin rfl ⟨i,hi⟩).val else 0

theorem pickRank {m d} (U : Finset (Fin m)) (X : Fin m → Point d) (x : Fin m) (mem : x∈U) :
    pick U X (beforeCount U x.val)=X x := by
  rw [prefixRank U x mem]
  let r := (U.orderIsoOfFin rfl).symm ⟨x,mem⟩
  change pick U X r.val=_
  rw [pick,dif_pos r.isLt]
  exact congrArg X (congrArg Subtype.val ((U.orderIsoOfFin rfl).apply_symm_apply ⟨x,mem⟩))

theorem centersEq {d k} (l : List (Estimate (Vec d))) (D : ℝ) (i : Fin k) :
    HighReadout.centers k l D i = pick (finalKeys l D) (fun x=>WithLp.ofLp (l.get x).center) i.val := by
  classical
  let G := HighReadout.graph (fun j : Fin l.length=>SavedRecords.cell l j.val) D
  have eq : G=mergeGraph l D := by
    ext a b;change (_ ∧ near D _ _)↔(_ ∧ near D _ _);simp [SavedRecords.cell]
  change WithLp.ofLp (SavedRecords.cell l
    (if h : i.val<(@keys _ _ _ G (Classical.decRel G.Adj) 1).card then
      ((@keys _ _ _ G (Classical.decRel G.Adj) 1).orderIsoOfFin rfl ⟨i.val,h⟩).val.val else l.length)).center=_
  rw [eq]
  rw [Subsingleton.elim (Classical.decRel (mergeGraph l D).Adj) (inferInstance : DecidableRel (mergeGraph l D).Adj)]
  unfold finalKeys pick
  split
  · simp [SavedRecords.cell]
  · simp [SavedRecords.cell]

end SeparatedGMM.MachineGroupMerge
