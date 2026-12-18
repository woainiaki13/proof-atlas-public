import SeparatedGMM.MachineBasinStore
import SeparatedGMM.MachineBasinDispatch

/-! One iteration of the literal pilot parameter program, on previously
computed labels and unprojected observed coordinates. -/
noncomputable section
namespace SeparatedGMM.MachineBasin
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch AffineSampling MachineBasinDispatch

structure PilotData {d p k N : ℕ} (s : State) (L : Layout) (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d)
    (l : Fin N → Fin k) (X : Fin N → Point d) : Prop where
  labels : ∀ j : Fin N,s.reals (L.labels+j.val)=((l j).val:ℝ)
  trans : ∀ a : Fin d,∀ j : Fin N,s.reals (L.transposed+a.val*N+j.val)=X j a
  orig : ∀ j : Fin d,s.reals (L.origin+j.val)=o j
  matrix : ∀ a : Fin p,∀ j : Fin d,s.reals (L.matrix+a.val*d+j.val)=U a j
  size : s.reals 20=(N:ℝ)
  dim : s.reals 18=(d:ℝ)
  nreg : s.ints 533=N
  labreg : s.ints 534=L.labels
  dreg : s.ints 535=d
  xreg : s.ints 537=L.transposed
  mreg : s.ints 538=L.mean
  kreg : s.ints 539=k
  preg : s.ints 540=p
  oreg : s.ints 541=L.origin
  ureg : s.ints 542=L.matrix

theorem PilotData.transfer {s t : State} {d p k N : ℕ} {L : Layout} {U : Matrix (Fin p) (Fin d) ℝ} {o : Point d} {l : Fin N → Fin k} {X : Fin N → Point d}
    (D : PilotData (p:=p) s L U o l X) (ord : Ordered L k d p N)
    (regs : ∀ j : ℕ, 533 ≤ j → j ≤ 542 → j ≠ 536 → t.ints j=s.ints j)
    (reals : ∀ j : ℕ,32 ≤ j → j<L.mean → t.reals j=s.reals j)
    (size : t.reals 20=s.reals 20) (dim : t.reals 18=s.reals 18) : PilotData t L U o l X := by
  obtain ⟨_,oLo,uLo,rLo,_,oEnd,uEnd,rEnd,tEnd,lEnd,_⟩:=ord
  refine ⟨fun j => (reals _ (by omega) (by have lt:=j.isLt;omega)).trans (D.labels j),?_,
    fun j => (reals _ (by omega) (by have lt:=j.isLt;omega)).trans (D.orig j),?_,
    size.trans D.size,dim.trans D.dim,(regs _ (by decide) (by decide) (by decide)).trans D.nreg,
    (regs _ (by decide) (by decide) (by decide)).trans D.labreg,(regs _ (by decide) (by decide) (by decide)).trans D.dreg,
    (regs _ (by decide) (by decide) (by decide)).trans D.xreg,(regs _ (by decide) (by decide) (by decide)).trans D.mreg,
    (regs _ (by decide) (by decide) (by decide)).trans D.kreg,(regs _ (by decide) (by decide) (by decide)).trans D.preg,
    (regs _ (by decide) (by decide) (by decide)).trans D.oreg,(regs _ (by decide) (by decide) (by decide)).trans D.ureg⟩
  · intro a j;have bound:=Nat.mul_le_mul_right N a.isLt;rw [Nat.succ_mul] at bound;have lt:=j.isLt
    exact (reals _ (by omega) (by omega)).trans (D.trans a j)
  · intro a j;have bound:=Nat.mul_le_mul_right d a.isLt;rw [Nat.succ_mul] at bound;have lt:=j.isLt
    exact (reals _ (by omega) (by omega)).trans (D.matrix a j)

def componentPorts : List Assignment := [.const 523 10,.const 524 11,.const 525 12,.const 526 13,
  .const 527 14,.const 528 15,.const 529 16,.const 530 17,.const 531 19,.const 544 18,.const 545 20,
  .copy 521 537,.copy 532 538,.copy 536 535]
def startComponent : RBlock := .ops [.lit 528 1,.lit 529 0,.lit 531 0]
def bump : RBlock := .ops [.add 523 523 528]
def component := Stmt.seq (assignments componentPorts) (.seq startComponent.compile
  (.seq allColumns (.seq store bump.compile)))
def componentBound (d p N : ℕ) := 160+((112*N+152)*d+8)+storeBound p d

private def adest : Assignment → ℕ
  | .const i _ | .copy i _ | .inc i => i

private theorem assignedKeep (as : List Assignment) (s : State) (j : ℕ)
    (h : ∀ a∈as, j≠adest a) : (assigned s as).ints j=s.ints j := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [show assigned s (a::as)=assigned (a.act s) as from rfl,ih _ (fun b hb=>h b (List.mem_cons_of_mem _ hb))]
    have ne := h a List.mem_cons_self
    cases a <;> simp_all [Assignment.act,setI,write,adest]

structure CompResult {k d p N : ℕ} (s t : State) (L : Layout) (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d)
    (l : Fin N → Fin k) (X : Fin N → Point d) (i : Fin k) : Prop where
  data : PilotData t L U o l X
  weight : t.reals (s.ints 543)=weight l i
  center : ∀ j : Fin d,t.reals (s.ints 543+1+j.val)=BasinStats.projected U o (center l X i) j
  scale : t.reals (s.ints 543+1+d)=(BasinInitialization.safeScale (BasinScatter.variance (fiber l i) X):ℝ)
  next : t.ints 543=s.ints 543+(d+2)
  target : t.reals 10=(i.val:ℝ)+1
  ints : ∀ j : ℕ,j<520 ∨ (548<j ∧ (j<610 ∨ 625<j)) → t.ints j=s.ints j
  earlier : ∀ j : ℕ,L.result≤j → j<s.ints 543 → t.reals j=s.reals j
  stable : Stable s t

theorem componentExec {D n k d p N} (xs : List Bool) (tape : Tape D n) (s : State)
    (L : Layout) (U : Matrix (Fin p) (Fin d) ℝ) (o : Point d) (l : Fin N → Fin k) (X : Fin N → Point d) (i : Fin k)
    (hn : 0<N) (hd : 0<d) (data : PilotData s L U o l X) (ord : Ordered L k d p N)
    (target : s.reals 10=(i.val:ℝ)) (out : L.result≤s.ints 543) :
    ∃ t c, Executes xs tape component s t c ∧ c≤componentBound d p N ∧ CompResult s t L U o l X i := by
  let a := assigned s componentPorts
  let b := startComponent.run a
  have ai (j : ℕ) (ok : j<520 ∨ 545<j ∨ j=520 ∨ j=522 ∨ (533≤j ∧ j≤543 ∧ j≠536)) :
      a.ints j=s.ints j := by
    apply assignedKeep; intro op hm
    simp [componentPorts] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [adest] <;> omega
  have fixA : ColPointers a := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  have bf := startComponent.frame a
  have bi (j) : b.ints j=a.ints j := congrFun bf.1 j
  have fb := colPointersOf fixA (fun j _ _ => bi j)
  have okB : startComponent.valid a := by simp [startComponent,RBlock.valid,validOps,RealOp.ok]
  obtain ⟨cb,eb,bb⟩ := startComponent.exec xs tape a okB
  have br (j : ℕ) (h15 : j≠15) (h16 : j≠16) (h19 : j≠19) : b.reals j=s.reals j := by
    apply bf.2.2; intro p hp
    simp [startComponent,RBlock.writes,RealOp.dest] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have vb : b.reals 15=1 ∧ b.reals 16=0 ∧ b.reals 19=0 := by
    simp [b,startComponent,RBlock.run,evalOps,RealOp.eval,setR,write,fixA.one,fixA.zero,fixA.energy]
  have get (j : ℕ) (ok : 533≤j ∧ j≤543 ∧ j≠536) : b.ints j=s.ints j := (bi j).trans (ai _ (by omega))
  have b521 : b.ints 521=L.transposed := (bi 521).trans data.xreg
  have b532 : b.ints 532=L.mean := (bi 532).trans data.mreg
  have b536 : b.ints 536=d := (bi 536).trans data.dreg
  have b534 := (get 534 (by decide)).trans data.labreg
  have bs := data.transfer ord (fun j h1 h2 h3 => get _ (by omega))
    (fun j lo hi => br _ (by omega) (by omega) (by omega)) (br _ (by decide) (by decide) (by decide))
    (br _ (by decide) (by decide) (by decide))
  obtain ⟨cLo,oLo,uLo,rLo,cEnd,oEnd,uEnd,rEnd,tEnd,lEnd,mEnd⟩:=ord
  obtain ⟨g,cg,eg,bg,G⟩ := allColumnsExec xs tape d l i b X fb vb.2.1 vb.1 bs.nreg
    ((br _ (by decide) (by decide) (by decide)).trans target) (by omega) (by omega) (by omega) b536
    (by omega) (by omega) (fun j => by rw [b534,bs.labels]) (fun a j => by rw [b521,bs.trans])
  have gi (j : ℕ) (h0 : j≠520) (h1 : j≠521) (h2 : j≠522) (h3 : j≠532) (h4 : j≠536) :
      g.ints j=b.ints j := G.ints j h0 h1 h2 h3 h4
  have fixG := colPointersOf fb (fun j hj hk=>gi _ (by omega) (by omega) (by omega) (by omega) (by omega))
  have gd := bs.transfer ⟨by assumption,oLo,uLo,rLo,by assumption,oEnd,uEnd,rEnd,tEnd,lEnd,mEnd⟩
    (fun j lo hi ne => gi _ (by omega) (by omega) (by omega) (by omega) ne)
    (fun j lo hi => G.other _ (Or.inr (by omega)) (by omega) (by omega) (Or.inl (by omega)))
    (G.other _ (by decide) (by decide) (by decide) (Or.inl (by omega)))
    (G.other _ (by decide) (by decide) (by decide) (Or.inl (by omega)))
  have g543 := (gi 543 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (get _ (by decide))
  have unit := (G.other 15 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans vb.1
  obtain ⟨v,cv,ev,bv,V⟩ := storeExec xs tape g U o l i X hn hd fixG
    ((gi 545 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (bi 545))
    ((gi 544 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (bi 544))
    gd.dreg gd.preg unit ((G.other 16 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans vb.2.1)
    gd.size gd.dim (by simpa [hd.ne'] using G.count) (by simpa only [vb.2.2,zero_add] using G.energy)
    (by rw [gd.mreg];omega) (by rw [gd.oreg];omega) (by rw [gd.ureg];omega)
    (by rw [gd.mreg,g543];omega) (by rw [gd.oreg,g543];omega) (by rw [gd.ureg,g543];omega)
    (fun j => by rw [gd.mreg,←b532,G.mean]) (fun j=>by rw [gd.oreg,gd.orig]) (fun a j=>by rw [gd.ureg,gd.matrix])
  let t := bump.run v
  have vf := colPointersOf fixG (fun j lo hi=>V.ints _ (by omega) (by omega) (by omega))
  have tframe := bump.frame v
  have tr (j : ℕ) (ne : j≠10) : t.reals j=v.reals j := by
    apply tframe.2.2;intro a ha;simp [bump,RBlock.writes,RealOp.dest] at ha
    subst a;exact vf.target ▸ ne
  have ti (j) : t.ints j=v.ints j := congrFun tframe.1 j
  obtain ⟨ce,ee,be⟩ := bump.exec xs tape v (by simp [bump,RBlock.valid,validOps,RealOp.ok])
  have tg (j) (h543 : j≠543) (h548 : j≠548) (hj : j<610 ∨ 625<j) : t.ints j=g.ints j :=
    (ti j).trans (V.ints j h543 h548 hj)
  have tgR (j : ℕ) (h10 : j≠10) (h17 : j≠17) (scratch : j<25 ∨ 27<j) (left : j<s.ints 543) :
      t.reals j=g.reals j := (tr j h10).trans (V.other j h17 scratch (Or.inl (by omega)))
  have od : Ordered L k d p N := ⟨by assumption,oLo,uLo,rLo,by assumption,oEnd,uEnd,rEnd,tEnd,lEnd,mEnd⟩
  have tf := gd.transfer od (fun j lo hi ne=>tg _ (by omega) (by omega) (by omega))
    (fun j lo hi=>tgR _ (by omega) (by omega) (Or.inr (by omega)) (by omega))
    (tgR 20 (by decide) (by decide) (by decide) (by omega)) (tgR 18 (by decide) (by decide) (by decide) (by omega))
  have v10 : v.reals 10=(i.val:ℝ) := (V.other _ (by decide) (by decide) (Or.inl (by omega))).trans
    ((G.other _ (by decide) (by decide) (by decide) (Or.inl (by omega))).trans ((br _ (by decide) (by decide) (by decide)).trans target))
  have v15 : v.reals 15=1 := (V.other _ (by decide) (by decide) (Or.inl (by omega))).trans unit
  have stab : Stable s b := ⟨bf.2.1.samples,bf.2.1.coins,bf.2.1.output,bf.2.1.input⟩
  refine ⟨t,_,(assignmentsExec xs tape componentPorts s).seq (eb.seq (eg.seq (ev.seq ee))),?_,tf,?_,?_,?_,?_,?_,?_,?_,
    ((stab.trans G.stable).trans V.stable).trans tframe.2.1⟩
  · change 8*14+(cb+(cg+(cv+ce)))≤_
    have bcap : startComponent.cap=24 := by decide
    have ecap : bump.cap=8 := by decide
    unfold componentBound;omega
  · rw [tr _ (by omega),←g543,V.weight]
  · intro j;rw [tr _ (by omega),←g543,V.coord]
  · rw [tr _ (by omega),←g543,V.scale]
  · rw [ti,V.next,g543]
  · simp [t,bump,RBlock.run,evalOps,RealOp.eval,setR,realReg,write,vf.target,vf.one,v10,v15]
  · intro j hj;exact (tg _ (by omega) (by omega) (by omega)).trans
      ((gi _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans ((bi j).trans (ai _ (by omega))))
  · intro j lo hi
    exact (tgR _ (by omega) (by omega) (Or.inr (by omega)) hi).trans
      ((G.other _ (Or.inr (by omega)) (by omega) (by omega) (Or.inr (by omega))).trans (br _ (by omega) (by omega) (by omega)))

end SeparatedGMM.MachineBasin
