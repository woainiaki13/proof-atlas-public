import SeparatedGMM.MachineScaleControl

namespace SeparatedGMM.MachineScaleControl
open Machine MachineCompiler MachineOutput MachineRankOps MachineTrainingRowsPorts MachineTrainingStage MachineNatural

private theorem untouched (f : ℕ → ℕ) (ops : List Op) (i : ℕ) (ok : ∀ o∈ops, i≠o.dst) :
    val f ops i=f i := by
  induction ops generalizing f with
  | nil => rfl
  | cons o ops ih =>
    rw [val,ih _ (fun q h => ok q (.tail _ h))]
    simp [Op.assign,write,ok o (.head _)]

theorem started {d obs p r m H N n M sweeps} (xs : List Bool) (tape : Tape d obs) (s : State)
    (L : Arena p r m H N) (z : Layout) (rx rg : ℕ) (rs : rowStatic L s) (ss : stageStatic z r N M sweeps s)
    (rxp : s.ints 1800=rx) (rgp : s.ints 1801=rg) (ip : s.ints 2006=L.inv) (cp : s.ints 2005=z.C) (np : s.ints 1030=n) :
    ∃ t k, Executes xs tape (MachineRankOps.code init) s t k ∧ k≤startCost p r N ∧
      Live L z M sweeps 1 0 rx rg t ∧ t.ints 1807=n ∧
      (∀ i, Persistent i → t.ints i=s.ints i) ∧ SameData s t := by
  obtain ⟨t,k,ex,cap,rep,dat⟩ := MachineRankOps.execute xs tape s init (by decide)
  have hp : s.ints 1700=p := rs 0 (by decide) (by decide) (by decide)
  have hr : s.ints 1701=r := rs 1 (by decide) (by decide) (by decide)
  have hn : s.ints 1704=N := rs 4 (by decide) (by decide) (by decide)
  have keep (i : ℕ) (hi : 1000 ≤ i)
      (ha : i≠1705 ∧ i≠1706 ∧ i≠1708 ∧ i≠1609 ∧ i≠1624 ∧ i≠1601 ∧ i≠1604 ∧ i≠1802 ∧ i≠1803 ∧ i≠1807) :
      t.ints i=s.ints i := (rep i (Or.inr (by omega))).trans <| untouched _ _ _ (by
        intro o ho; simp [init] at ho; rcases ho with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst o <;> simp_all [Op.dst])
  refine ⟨t,k,ex,cap.trans (initBound _ p r N hp hr hn),⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,
    fun i hi => keep i (by unfold Persistent at hi; omega) (by unfold Persistent at hi; omega),dat⟩
  · intro i a b c; exact (keep _ (by omega) (by omega)).trans (rs i a b c)
  · intro i lo hi a b c d; exact (keep _ (by omega) (by omega)).trans (ss i lo hi a b c d)
  all_goals rw [rep _ (by decide)]
  all_goals simp [init,val,Op.assign,Op.dst,Op.val,write,hp,hr,hn,np,ip,cp,rxp,rgp,cursor,Nat.mul_comm]

theorem moved {d obs p r m H N M sweeps h j rx rg} (xs : List Bool) (tape : Tape d obs) (s : State)
    (L : Arena p r m H N) (z : Layout) (live : Live L z M sweeps h j rx rg s) (h' : ℕ)
    (active : s.ints 30=h') :
    ∃ t k, Executes xs tape (MachineRankOps.code advance) s t k ∧ k≤nextCost p r N (MachinePackedLayer.words r (M+1)) ∧
      Live L z M sweeps h' (j+1) rx rg t ∧
      (∀ i, Persistent i ∨ i=1807 → t.ints i=s.ints i) ∧ SameData s t := by
  obtain ⟨t,k,ex,cap,rep,dat⟩ := MachineRankOps.execute xs tape s advance (by decide)
  have words : s.ints 1625=MachinePackedLayer.words r (M+1) := live.ports 1625 (by decide) (by decide)
  have keep (i : ℕ) (hi : 1000 ≤ i) (ha : i≠1705 ∧ i≠1706 ∧ i≠1601 ∧ i≠1604 ∧ i≠1624) :
      t.ints i=s.ints i := (rep i (Or.inr (by omega))).trans <| untouched _ _ _ (by
        intro o ho; simp [advance] at ho; rcases ho with h|h|h|h|h <;> subst o <;> simp_all [Op.dst])
  refine ⟨t,k,ex,cap.trans (advanceBound _ p r N _ live.xstep live.gstep words),⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    fun i hi => keep i (by unfold Persistent at hi; omega) (by unfold Persistent at hi; omega),dat⟩
  · intro i a b c; exact (keep _ (by omega) (by omega)).trans (live.row i a b c)
  · intro i lo hi a b c d; exact (keep _ (by omega) (by omega)).trans (live.stage i lo hi a b c d)
  all_goals rw [rep _ (by decide)]
  all_goals simp [advance,val,Op.assign,Op.dst,Op.val,write,live.rot,live.noise,live.inv,live.coeff,live.width,
    live.depth,live.slab,live.xstep,live.gstep,active,words,cursor,MachinePackedLayer.words,MachinePackScan.size,Nat.succ_mul]
  all_goals ring

end SeparatedGMM.MachineScaleControl
