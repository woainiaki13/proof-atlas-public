import SeparatedGMM.MachineAffineGramRow

/-! The full Gram–Schmidt matrix is built by fixed code with an outer runtime
loop. Summing a uniform upper bound for its triangular inner loop gives a
polynomial credit bound on every realization, without a rank hypothesis. -/
namespace SeparatedGMM.MachineAffineGram
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffinePower
open MachineGaussianBatch MachineAffineGramRow

/-- Countdown with an iteration-dependent charge bounded by the public cap. -/
theorem boundedCountdown {d n} (xs : List Bool) (tape : Tape d n) (body : Stmt) (ctr m cap : ℕ)
    (inv : ℕ → State → Prop)
    (iter : ∀ i<m, ∀ s, inv i s → s.ints ctr=m-i → ∃ t c,
      Executes xs tape body (setI s ctr (m-(i+1))) t c ∧ c≤cap ∧ inv (i+1) t ∧ t.ints ctr=m-(i+1)) :
    ∀ i≤m, ∀ s, inv i s → s.ints ctr=m-i → ∃ t c,
      Executes xs tape (countdown ctr body) s t c ∧ c≤(cap+24)*(m-i)+8 ∧ inv m t ∧ t.ints ctr=0 := by
  suffices result : ∀ r i, i+r=m → ∀ s, inv i s → s.ints ctr=r → ∃ t c,
      Executes xs tape (countdown ctr body) s t c ∧ c≤(cap+24)*r+8 ∧ inv m t ∧ t.ints ctr=0 by
    intro i hi s hs ct; exact result (m-i) i (by omega) s hs ct
  intro r
  induction r with
  | zero =>
    intro i eq s hs ct
    have ei : i=m := by omega
    exact ⟨s,8,.untilDone (g:=.zero ctr) (s:=s) ct,by simp,ei ▸ hs,ct⟩
  | succ r ih =>
    intro i eq s hs ct
    obtain ⟨u,c,hc,cc,hu,cu⟩ := iter i (by omega) s hs (by omega)
    obtain ⟨t,b,hb,cb,ht,zt⟩ := ih (i+1) (by omega) u hu (by omega)
    have dec_ : Executes xs tape (.prim (.dec ctr) rfl) s (setI s ctr (m-(i+1))) 8 := by
      apply Executes.prim; simp [Machine.step,place,setI,ct,show m-(i+1)=r by omega]
    have nz : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    refine ⟨t,_,Executes.untilIter nz (dec_.seq hc) hb,?_,ht,zt⟩
    rw [Nat.mul_succ]; omega

def nextRow := Stmt.seq MachineAffineGramRow.row (.seq (MachineNatural.add 260 240 267)
  (.seq (MachineNatural.add 261 240 267) (.prim (.inc 265) rfl)))
def setup : List Assignment := [.copy 260 263,.copy 261 259,.const 265 0,.copy 266 258]
def code := Stmt.seq (assignments setup) (countdown 266 nextRow)
def bodyCap (D p : ℕ) := MachineAffineGramRow.rowCost D p+64*D+40
def cap (D p : ℕ) := (bodyCap D p+24)*p+40

def columns {D p} (s : State) (base : ℕ) (A : Matrix (Fin D) (Fin p) ℝ) :=
  ∀ j, inVec s (base+j.val*D) (A.col j)

structure Frame (s t : State) (ob D p : ℕ) : Prop where
  regs : ∀ j, j<250 ∨ j=258 ∨ j=259 ∨ j=263 → t.ints j=s.ints j
  data_ : ∀ j, 9≤j → (j<ob ∨ ob+p*D≤j) → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private structure Prefix {p D} (start : State) (A : Matrix (Fin D) (Fin p) ℝ)
    (src ob i : ℕ) (s : State) : Prop where
  frame : Frame start s ob D i
  wr : s.ints 260=ob+i*D
  rd : s.ints 261=src+i*D
  index : s.ints 265=i
  values : prior D p ob (AffineFit.fittedRows A) s i

private theorem stripEnd {D p i : ℕ} (h : i<p) : i*D+D≤p*D := by
  have b := Nat.mul_le_mul_right D h
  change (i+1)*D≤p*D at b
  simpa [Nat.add_mul] using b

/-- With the physical sketch columns laid out consecutively, the result is the
row-major array of all normalized Gram–Schmidt rows. -/
theorem gramExec {d n D p} (xs : List Bool) (tape : Tape d n) (start : State)
    (A : Matrix (Fin D) (Fin p) ℝ) (src ob : ℕ) (raw : columns start src A)
    (ss : 9≤src) (bs : 9≤ob) (sep : apart src (p*D) ob (p*D))
    (dim : start.ints 240=D) (width : start.ints 258=p) (sp : start.ints 259=src)
    (op : start.ints 263=ob) :
    ∃ t c, Executes xs tape code start t c ∧ c≤cap D p ∧
      (∀ i : Fin p, inVec t (ob+i.val*D) (AffineFit.fittedRows A i)) ∧ Frame start t ob D p := by
  let a := assigned start setup
  have initial : Prefix start A src ob 0 a := by
    refine ⟨⟨?_,fun _ _ _=>rfl,rfl,rfl,rfl⟩,by simpa [a,setup,assigned,Assignment.act,setI,write] using op,
      by simpa [a,setup,assigned,Assignment.act,setI,write] using sp,rfl,?_⟩
    · intro j hj; simp [a,setup,assigned,Assignment.act,setI,write,show j≠260 by omega,
        show j≠261 by omega,show j≠265 by omega,show j≠266 by omega]
    · intro j hj; omega
  have step (i : ℕ) (hi : i<p) (s : State) (inv : Prefix start A src ob i s) (_ : s.ints 266=p-i) :
      ∃ t c, Executes xs tape nextRow (setI s 266 (p-(i+1))) t c ∧ c≤bodyCap D p ∧
        Prefix start A src ob (i+1) t ∧ t.ints 266=p-(i+1) := by
    let q := setI s 266 (p-(i+1))
    let idx : Fin p := ⟨i,hi⟩
    have qi (j : ℕ) (hj : j≠266) : q.ints j=s.ints j := by simp [q,setI,write,hj]
    have qreg (j : ℕ) (hj : j<250 ∨ j=258 ∨ j=259 ∨ j=263) : q.ints j=start.ints j :=
      (qi j (by omega)).trans (inv.frame.regs j hj)
    have dimq := (qreg 240 (Or.inl (by decide))).trans dim
    have rowEnd := stripEnd (D:=D) hi
    have z : inVec q (src+i*D) (A.col idx) := by
      intro j; change s.reals _=_
      have := j.isLt
      have separation := sep; unfold apart at separation
      rw [inv.frame.data_ _ (by omega) (by omega)]
      exact raw idx j
    have safe : apart (src+i*D) D (ob+i*D) D := by unfold apart at *; omega
    obtain ⟨v,ex,vr,fr⟩ := MachineAffineGramRow.rowExec xs tape q A idx (src+i*D) ob dimq
      ((qi _ (by decide)).trans inv.wr) ((qi _ (by decide)).trans inv.rd)
      ((qreg 263 (Or.inr (Or.inr (Or.inr rfl)))).trans op) ((qi _ (by decide)).trans inv.index)
      (by omega) bs safe z (fun j h=>inv.values j h)
    have vi (j : ℕ) (hj : j<268) (notMap : j<250 ∨ 254<j) (h1 : j≠262) (h2 : j≠264) :=
      fr.regs j hj notMap h1 h2
    have vdim := (vi 240 (by decide) (Or.inl (by decide)) (by decide) (by decide)).trans dimq
    obtain ⟨w,ew,dw,rw_,sw⟩ := MachineNatural.addExec xs tape 260 240 267 v (by decide)
    have wdim := (rw_ 240 (by decide) (by decide)).trans vdim
    obtain ⟨b,eb,db,rb,sb⟩ := MachineNatural.addExec xs tape 261 240 267 w (by decide)
    let t := setI b 265 (b.ints 265+1)
    have et : Executes xs tape (.prim (.inc 265) rfl) b t 8 := .prim rfl
    have tr (j : ℕ) (hj : j≠265) (r1 : j≠267) (r2 : j≠260) (r3 : j≠261) : t.ints j=v.ints j :=
      (show t.ints j=b.ints j by simp [t,setI,write,hj]).trans ((rb j r1 r3).trans (rw_ j r1 r2))
    have tm : t.reals=v.reals := sb.1.trans sw.1
    have v260 := (vi 260 (by decide) (Or.inr (by decide)) (by decide) (by decide)).trans
      ((qi _ (by decide)).trans inv.wr)
    have v261 := (vi 261 (by decide) (Or.inr (by decide)) (by decide) (by decide)).trans
      ((qi _ (by decide)).trans inv.rd)
    have v265 := (vi 265 (by decide) (Or.inr (by decide)) (by decide) (by decide)).trans
      ((qi _ (by decide)).trans inv.index)
    have dt : v.ints 240=D := vdim
    have mono : MachineAffineGramRow.rowCost D i≤MachineAffineGramRow.rowCost D p := by
      have h := Nat.mul_le_mul_left (MachineAffineGramStep.removeCost D+24) hi.le
      unfold MachineAffineGramRow.rowCost MachineAffineGramRow.allCost; omega
    refine ⟨t,_,ex.seq (ew.seq (eb.seq et)),?_,⟨⟨?_,?_,sb.2.2.1.trans (sw.2.2.1.trans (fr.samples.trans inv.frame.samples)),
      sb.2.2.2.1.trans (sw.2.2.2.1.trans (fr.coins.trans inv.frame.coins)),
      sb.2.2.2.2.trans (sw.2.2.2.2.trans (fr.output.trans inv.frame.output))⟩,?_,?_,?_,?_⟩,?_⟩
    · change MachineAffineGramRow.rowCost D i+(32*v.ints 240+16+(32*w.ints 240+16+8))≤_
      rw [dt,wdim]; unfold bodyCap; omega
    · intro j hj
      exact (tr j (by omega) (by omega) (by omega) (by omega)).trans
        ((vi j (by omega) (by omega) (by omega) (by omega)).trans (qreg j hj))
    · intro j hj sep_
      rw [tm,fr.data_ j hj (by change j<ob+i*D ∨ ob+i*D+D≤j; simp only [Nat.add_mul,one_mul] at sep_; omega)]
      exact inv.frame.data_ j hj (by simp only [Nat.add_mul,one_mul] at sep_; omega)
    · change b.ints 260=_
      rw [rb _ (by decide) (by decide),dw,v260,vdim,Nat.add_mul]; ring
    · change b.ints 261=_
      rw [db,rw_ _ (by decide) (by decide),v261,wdim,Nat.add_mul]; ring
    · change write b.ints 265 (b.ints 265+1) 265=_
      simp [write,rb 265 (by decide) (by decide),rw_ 265 (by decide) (by decide),v265]
    · intro j hj h
      rw [tm]
      by_cases last : j.val=i
      · have eq : j=idx := Fin.ext last
        subst j; exact vr h
      · have prev : j.val < i := by omega
        have lim := stripEnd (D:=D) prev
        rw [fr.data_ _ (by omega) (Or.inl (by change _ < ob+i*D; have := h.isLt; omega))]
        exact inv.values j prev h
    · rw [tr 266 (by decide) (by decide) (by decide) (by decide),
        vi 266 (by decide) (Or.inr (by decide)) (by decide) (by decide)]
      simp [q,setI,write]
  obtain ⟨t,c,ht,credit,f,_⟩ := boundedCountdown xs tape nextRow 266 p (bodyCap D p)
    (Prefix start A src ob) step 0 (Nat.zero_le _) a initial (by change start.ints 258=p-0; simpa using width)
  refine ⟨t,_,(assignmentsExec xs tape setup start).seq ht,?_,fun i=>f.values i i.isLt,f.frame⟩
  change 8*4+c≤_
  simp only [Nat.sub_zero] at credit
  unfold cap; omega

end SeparatedGMM.MachineAffineGram
