import SeparatedGMM.MachineGroupScanSetup

/-! A complete root iteration reloads graph and panel ports, executes the
physical candidate test, and advances the row and record pointers. -/
noncomputable section
namespace SeparatedGMM.MachineGroupScan
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusFloodSweep MachineGroupMergeKey PhaseRecovery MachinePairStats MachineGroupRecords

def finishPorts : List Assignment := [.copy 903 24,.inc 912,.inc 917]
def finish := Stmt.seq (assignments finishPorts) (.seq (MachineNatural.add 901 906 918) (MachineNatural.add 904 28 918))
def body := Stmt.seq (assignments setup) (.seq MachineGroupVisit.command finish)
def price (m q : ℕ) := 8*setup.length+MachineGroupVisit.price m q m + (32*q+96)

structure ScanState {m q} (s0 s : State) (A : Arena m q) (P : Panel (Vec q) m) (rad : ℝ) (h i : ℕ) : Prop where
  fixed : Fixed s A
  data_ : Data s A P rad h
  cur : Cursors s A i (earlier P rad h i).length
  stored : stores s.reals A.dst (words (earlier P rad h i))
  kept : ∀ j, Safe A.flood j → j≠A.count → (j<A.dst ∨ A.dst+(words (earlier P rad h i)).length≤j) → s.reals j=s0.reals j
  stableInts : ∀ j : ℕ,j<16 ∨ 918<j → s.ints j=s0.ints j
  io : MachineAnnulusScan.IO s0 s

private theorem monoPrice (m q : ℕ) (x : Fin m) : MachineGroupVisit.price m q x.val≤MachineGroupVisit.price m q m := by
  unfold MachineGroupVisit.price MachineGroupMergeKey.price MachineGroupKey.charge MachinePairStats.cost
  gcongr;exact x.isLt.le

theorem step {d n m q} (xs : List Bool) (tape : Tape d n) (s0 s : State) (A : Arena m q)
    (P : Panel (Vec q) m) (x : Fin m) (rad : ℝ) (rnz : rad≠0) (h : ℕ)
    (inv : ScanState s0 s A P rad h x.val) : ∃ t c, Executes xs tape body s t c ∧ c≤price m q ∧
      ScanState s0 t A P rad h (x.val+1) ∧ t.ints 900=s.ints 900 := by
  let a := assigned s setup
  let l := earlier P rad h x.val
  let v := MachineGroupVisit.takeKey P x h
  have begun := assignmentsExec xs tape setup s
  have ak (j : ℕ) (hp : j<16 ∨ 381<j) : a.ints j=s.ints j := by
    simp [a,setup,assigned,Assignment.act,setI,write,
      show j≠356 by omega, show j≠366 by omega,show j≠367 by omega,show j≠368 by omega,
      show j≠342 by omega,show j≠379 by omega,show j≠369 by omega,show j≠18 by omega,show j≠20 by omega,
      show j≠26 by omega,show j≠27 by omega,show j≠29 by omega,show j≠16 by omega,
      show j≠17 by omega,show j≠19 by omega,show j≠22 by omega,show j≠24 by omega]
  obtain ⟨u,cu,eu,bu,res⟩ := MachineGroupVisit.execute xs tape a A.flood P x rad rnz h
    (ready s A P x rad h l.length inv.fixed inv.data_ inv.cur)
  have ui (j : ℕ) (hj : j<16 ∨ 381<j) := (MachineGroupVisit.ints eu hj).trans (ak j hj)
  let b := assigned u finishPorts
  have eb := assignmentsExec xs tape finishPorts u
  have bi (j : ℕ) (n1 : j≠903) (n2 : j≠912) (n3 : j≠917) : b.ints j=u.ints j := by
    simp [b,finishPorts,assigned,Assignment.act,setI,write,n1,n2,n3]
  obtain ⟨c,ec,cv,ci,cd⟩ := MachineNatural.addExec xs tape 901 906 918 b (by decide)
  obtain ⟨t,et,tv,ti,td⟩ := MachineNatural.addExec xs tape 904 28 918 c (by decide)
  have tkeep (j : ℕ) (h1 : j≠903) (h2 : j≠912) (h3 : j≠917) (h4 : j≠901) (h5 : j≠904) (h6 : j≠918) :
      t.ints j=u.ints j := (ti j h6 h5).trans ((ci j h6 h4).trans (bi j h1 h2 h3))
  have rr : t.reals=u.reals := td.1.trans cd.1
  have next : (earlier P rad h (x.val+1)).length=l.length+v := by
    rw [earlierNext P rad h x]
    by_cases key : x∈keys P.graph h <;> simp [l,v,MachineGroupVisit.takeKey,key]
  have ua : a.ints 24=s.ints 903 := rfl
  have ad : a.ints 24=A.dst+(words l).length := by rw [ua,inv.cur.dst,wordsLength]
  have a27 : a.ints 27=A.count := inv.fixed.countReg
  have p906 : b.ints 906=q := (bi _ (by decide) (by decide) (by decide)).trans ((ui _ (by decide)).trans inv.fixed.qReg)
  have p28 : c.ints 28=v := (ci 28 (by decide) (by decide)).trans ((bi _ (by decide) (by decide) (by decide)).trans res.keyBit)
  rw [p906] at ec cv
  rw [p28] at et tv
  have vv : v≤1 := by unfold v MachineGroupVisit.takeKey;split <;> decide
  have nLength : (words (earlier P rad h (x.val+1))).length=(words l).length+v*(q+1) := by
    rw [wordsLength,next,Nat.add_mul,wordsLength]
  have uframe (j : ℕ) (safe : Safe A.flood j) (ne : j≠A.count)
      (scope : j<A.dst+(words l).length ∨ A.dst+(words l).length+v*(q+1)≤j) : t.reals j=s.reals j := by
    rw [rr];exact res.keep j safe (by rwa [a27]) (by rwa [ad])
  have ed (j : ℕ) (low : 30≤j) (hi : j<A.flood.mat) : t.reals j=s.reals j := by
    have om:=A.flood.oldMatrix;have dm:=A.flood.destMatrix;have af:=A.matEnd
    have at_:=A.mask1End;have w:=A.space
    exact uframe j ⟨low,by omega,Or.inl hi,Or.inl (by omega),Or.inl (by omega)⟩ (by omega) (Or.inl (by omega))
  have eLo := A.adjLo
  have er := A.adjEnd
  have early (j : ℕ) (lo : 30≤j) (hi : j<A.edges) := ed j lo (by omega)
  refine ⟨t,_,begun.seq (eu.seq (eb.seq (ec.seq et))),?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have cmono := monoPrice m q x
    unfold price;change 8*setup.length+(cu+(8*3+((32*q+16)+(32*v+16)))) ≤ _
    omega
  · apply inv.fixed.of_frame;intro j low hi n1 n2 n3
    exact (tkeep j n1 n3 (by omega) (by omega) n2 (by omega)).trans (ui j (Or.inr (by omega)))
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i j
      have e := Nat.mul_le_mul_right q i.isLt
      rw [Nat.succ_mul] at e
      rw [early _ (by have:=A.rowLo;omega) (by have := A.rowEnd;have := j.isLt;omega)]
      exact inv.data_.rowData i j
    · intro j i
      have e := Nat.mul_le_mul_right m j.isLt
      rw [Nat.succ_mul] at e
      rw [early _ (by have:=A.colLo;omega) (by have := A.colEnd;have := i.isLt;omega)]
      exact inv.data_.colData j i
    · intro i j; have hpos:=offset_lt i j
      rw [ed _ (by omega) (by omega)]; exact inv.data_.edgeData i j
    · exact (early _ A.zeroLo A.zeroEnd).trans inv.data_.zero
    · exact (early _ A.thrLo A.thrEnd).trans inv.data_.threshold
    · exact (early _ A.radLo A.radEnd).trans inv.data_.radius
  · refine ⟨?_,?_,?_,?_,?_⟩
    · rw [ti 901 (by decide) (by decide),cv,bi 901 (by decide) (by decide) (by decide),ui 901 (by decide),inv.cur.row,Nat.add_mul,one_mul];omega
    · rw [ti 912 (by decide) (by decide),ci 912 (by decide) (by decide)];change u.ints 912+1=_
      rw [ui 912 (by decide),inv.cur.seed];omega
    · rw [ti 917 (by decide) (by decide),ci 917 (by decide) (by decide)];change u.ints 917+1=_
      rw [ui 917 (by decide),inv.cur.index]
    · rw [ti 903 (by decide) (by decide),ci 903 (by decide) (by decide)];change u.ints 24=_
      rw [res.dst,ua,inv.cur.dst,next,Nat.add_mul,Nat.add_assoc]
    · rw [tv,ci 904 (by decide) (by decide),bi 904 (by decide) (by decide) (by decide),ui 904 (by decide),inv.cur.used,next]
  · have old : stores t.reals A.dst (words l) := by
      intro i lt;rw [uframe _ (A.safeAfter _ (by have:=A.space;omega)) (by have:=A.space;omega) (Or.inl (by omega))]
      exact inv.stored i lt
    rw [earlierNext P rad h x]
    by_cases key : x∈keys P.graph h
    · rw [if_pos key,words_append];apply storeAppend old
      have wr := res.wrote key
      change stores t.reals (A.dst+(words l).length) (pack (saved P rad x)++[])
      rw [List.append_nil];apply storePack
      · intro j; rw [rr,←ad];exact wr.1 j
      · rw [rr,←ad];exact wr.2
    · simpa only [if_neg key,List.append_nil] using old
  · intro j sf ne scope
    rw [nLength] at scope
    apply (uframe j sf ne (by omega)).trans;apply inv.kept j sf ne;change j<A.dst ∨ A.dst+(words l).length≤j;omega
  · intro j hj
    exact (tkeep j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((ui j (by omega)).trans (inv.stableInts j hj))
  · exact ⟨td.2.2.1.trans (cd.2.2.1.trans (res.io.samples.trans inv.io.samples)),
      td.2.2.2.1.trans (cd.2.2.2.1.trans (res.io.coins.trans inv.io.coins)),
      td.2.1.trans (cd.2.1.trans (res.io.inputPos.trans inv.io.inputPos)),
      td.2.2.2.2.trans (cd.2.2.2.2.trans (res.io.output.trans inv.io.output))⟩
  · exact (tkeep 900 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ui _ (by decide))

end SeparatedGMM.MachineGroupScan
