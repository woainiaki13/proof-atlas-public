import SeparatedGMM.MachineAffineGram

/-! Runtime iteration over every physical seed column. The powered column can
finish in either work vector. A pointer-based copy always writes it to the
appropriate slot of the column-major matrix passed to Gram–Schmidt. -/
namespace SeparatedGMM.MachineAffinePowerBatch
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffinePower
open MachineGaussianBatch MachineAffineGramMap MachineAffineGramStep Matrix
open scoped Matrix

def outside (b m j : ℕ) := j<b ∨ b+m≤j

private theorem separate {a m b n i : ℕ} (h : apart a m b n) (hi : i<m) : outside b n (a+i) := by
  unfold apart outside at *; omega

private theorem slice {a m b n i j l r : ℕ} (h : apart a m b n) (hi : i+l≤m) (hj : j+r≤n) :
    apart (a+i) l (b+j) r := by unfold apart at *; omega

private theorem endRow {D p i : ℕ} (hi : i<p) : i*D+D≤p*D := by
  have b := Nat.mul_le_mul_right D hi; change (i+1)*D≤p*D at b; simpa [Nat.add_mul] using b

structure Geometry (D p : ℕ) where
  matrix : ℕ
  src : ℕ
  tmp : ℕ
  dst : ℕ
  matrixLo : 9≤matrix
  srcLo : 9≤src
  tmpLo : 9≤tmp
  dstLo : 9≤dst
  matrixSrc : apart matrix (D*D) src (p*D)
  matrixTmp : apart matrix (D*D) tmp D
  matrixDst : apart matrix (D*D) dst (p*D)
  srcTmp : apart src (p*D) tmp D
  srcDst : apart src (p*D) dst (p*D)
  tmpDst : apart tmp D dst (p*D)

def prep : List Assignment := [.copy 242 229,.copy 243 226,.copy 246 227]
def column := Stmt.seq (assignments prep) (.seq power (vector .copy 230 242))
def columnCost (D m : ℕ) := 24+(powerCost D m+vecCost .copy D)

private structure Frame1 (s t : State) (xb tmp ob D : ℕ) : Prop where
  regs : ∀ j, j≤240 → t.ints j=s.ints j
  data_ : ∀ j, 9≤j → outside xb D j → outside tmp D j → outside ob D j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private theorem columnExec {d n D} (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Matrix (Fin D) (Fin D) ℝ) (g : Point D) (ab xb tmp ob m : ℕ)
    (geo : MachineAffinePower.Geometry D ab xb tmp) (ms : apart ab (D*D) xb D)
    (xd : apart xb D ob D) (td : apart tmp D ob D) (olo : 9≤ob)
    (hA : inMatrix s ab A) (hg : inVec s xb g)
    (ma : s.ints 239=ab) (dim : s.ints 240=D) (vx : s.ints 229=xb) (vo : s.ints 230=ob)
    (pt : s.ints 226=tmp) (exp : s.ints 227=m) :
    ∃ t, Executes xs tape column s t (columnCost D m) ∧ inVec t ob ((A^m)*ᵥg) ∧ Frame1 s t xb tmp ob D := by
  let a := assigned s prep
  have reg (j : ℕ) (hj : j≤240) : a.ints j=s.ints j := by
    simp [a,prep,assigned,Assignment.act,setI,write,show j≠242 by omega,show j≠243 by omega,show j≠246 by omega]
  obtain ⟨u,ex,ans,fr,_⟩ := powerExec xs tape A ab m a g xb tmp geo ms hA hg ma dim vx pt exp
  have keep (j : ℕ) (hj : j≤240) : u.ints j=s.ints j :=
    (fr.regs j (by omega) (Or.inl (by omega))).trans (reg j hj)
  have u230 := (keep 230 (by decide)).trans vo
  have cell_ : u.ints 242=xb ∨ u.ints 242=tmp := fr.buffers.imp And.left And.left
  have distinct : apart (u.ints 242) D (u.ints 230) D := by rw [u230]; rcases cell_ with e|e <;> rwa [e]
  have started : 9≤u.ints 242 := by
    rcases cell_ with e|e
    · rw [e]; exact geo.input
    · rw [e]; exact geo.output
  let old : Point D := fun i=>u.reals (u.ints 230+i.val)
  obtain ⟨t,et,vals,_,ft⟩ := vectorExec xs tape u .copy 230 242 (Or.inl (by decide)) (Or.inl (by decide))
    old _ ((keep 240 (by decide)).trans dim) (by rwa [u230]) started (fun _=>rfl) ans (Or.inr distinct)
  refine ⟨t,(assignmentsExec xs tape prep s).seq (ex.seq et),by simpa only [Op.eval,u230] using vals,
    ⟨fun j hj=>(ft.regs j (Or.inl (by omega))).trans (keep j hj),?_,ft.samples.trans fr.samples,
      ft.coins.trans fr.coins,ft.output.trans fr.output⟩⟩
  intro j hj f1 f2 f3
  exact (ft.data_ j (by omega) (by rw [u230]; exact f3)).trans (fr.data_ j hj f1 f2)

def advance := Stmt.seq (MachineNatural.add 229 240 238) (MachineNatural.add 230 240 238)
def one := Stmt.seq column advance
def setup : List Assignment := [.copy 229 224,.copy 230 225,.copy 231 228]
def batch := Stmt.seq (assignments setup) (countdown 231 one)
def batchCost (D p m : ℕ) := (columnCost D m+64*D+56)*p+32

structure Frame (s t : State) {D p} (L : Geometry D p) (i : ℕ) : Prop where
  regs : ∀ j, j≤240 → j≠229 → j≠230 → j≠231 → j≠238 → t.ints j=s.ints j
  data_ : ∀ j, 9≤j → outside L.src (i*D) j → outside L.tmp D j → outside L.dst (i*D) j →
    t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private structure Prefix {D p} (s : State) (L : Geometry D p)
    (H : Matrix (Fin D) (Fin p) ℝ) (i : ℕ) (t : State) : Prop where
  frame : Frame s t L i
  src : t.ints 229=L.src+i*D
  dst : t.ints 230=L.dst+i*D
  cols : ∀ j : Fin p, j.val < i → inVec t (L.dst+j.val*D) (H.col j)

theorem batchExec {d n D p} (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Matrix (Fin D) (Fin D) ℝ) (G : Matrix (Fin D) (Fin p) ℝ) (L : Geometry D p) (m : ℕ)
    (hA : inMatrix s L.matrix A) (hG : MachineAffineGram.columns s L.src G)
    (ma : s.ints 239=L.matrix) (dim : s.ints 240=D) (ss : s.ints 224=L.src) (ds : s.ints 225=L.dst)
    (tmp : s.ints 226=L.tmp) (exp : s.ints 227=m) (width : s.ints 228=p) :
    ∃ t, Executes xs tape batch s t (batchCost D p m) ∧
      MachineAffineGram.columns t L.dst ((A^m)*G) ∧ Frame s t L p := by
  let a := assigned s setup
  have init : Prefix s L ((A^m)*G) 0 a := ⟨⟨?_,fun _ _ _ _ _=>rfl,rfl,rfl,rfl⟩,
    by simpa [a,assigned,setup,Assignment.act,setI,write] using ss,
    by simpa [a,assigned,setup,Assignment.act,setI,write] using ds,fun j hj=>by omega⟩
  case refine_1 =>
    intro j _ a1 a2 a3 _; simp [a,setup,assigned,Assignment.act,setI,write,a1,a2,a3]
  have each (i : ℕ) (hi : i<p) (u : State) (inv : Prefix s L ((A^m)*G) i u) (_ : u.ints 231=p-i) :
      ∃ t, Executes xs tape one (setI u 231 (p-(i+1))) t (columnCost D m+64*D+32) ∧
        Prefix s L ((A^m)*G) (i+1) t ∧ t.ints 231=p-(i+1) := by
    let q := setI u 231 (p-(i+1))
    let idx : Fin p := ⟨i,hi⟩
    have bound := endRow (D:=D) hi
    have weakenRange (j : ℕ) (t : ℕ) (om : outside j (p*D) t) : outside j (i*D) t := by unfold outside at *; omega
    have qi (j : ℕ) (ne : j≠231) : q.ints j=u.ints j := by simp [q,setI,write,ne]
    have get (j : ℕ) (hj : j≤240) (n1 : j≠229) (n2 : j≠230) (n3 : j≠231) (n4 : j≠238) :=
      (qi j n3).trans (inv.frame.regs j hj n1 n2 n3 n4)
    have d0 := (get 240 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim
    have uA : inMatrix q L.matrix A := by
      intro r c
      have idxb : r.val*D+c.val<D*D := by have := endRow (D:=D) r.isLt; have := c.isLt; omega
      have h0 := L.matrixLo
      have keep := inv.frame.data_ (L.matrix+(r.val*D+c.val)) (by omega)
        (weakenRange _ _ (separate L.matrixSrc idxb)) (separate L.matrixTmp idxb) (weakenRange _ _ (separate L.matrixDst idxb))
      change u.reals _=_
      rw [Nat.add_assoc,keep,←Nat.add_assoc]; exact hA _ _
    have ug : inVec q (L.src+i*D) (G.col idx) := by
      intro c
      have h0 := L.srcLo
      have idxb : i*D+c.val<p*D := by have := c.isLt; omega
      have keep := inv.frame.data_ (L.src+(i*D+c.val)) (by omega) (Or.inr (by omega))
        (separate L.srcTmp idxb) (weakenRange _ _ (separate L.srcDst idxb))
      change u.reals _=_
      rw [Nat.add_assoc,keep,←Nat.add_assoc]; exact hG idx c
    have mSrc : apart L.matrix (D*D) (L.src+i*D) D := by simpa using slice L.matrixSrc (i:=0) (by simp) bound
    have sTmp : apart (L.src+i*D) D L.tmp D := by simpa using slice L.srcTmp bound (j:=0) (by simp)
    have tDst : apart L.tmp D (L.dst+i*D) D := by simpa using slice L.tmpDst (i:=0) (by simp) bound
    have geom : MachineAffinePower.Geometry D L.matrix (L.src+i*D) L.tmp :=
      ⟨L.matrixLo,by have := L.srcLo; omega,L.tmpLo,L.matrixTmp,sTmp⟩
    obtain ⟨v,ev,ans,fr⟩ := columnExec xs tape q A (G.col idx) L.matrix (L.src+i*D) L.tmp (L.dst+i*D)
      m geom mSrc (slice L.srcDst bound bound) tDst (by have := L.dstLo; omega) uA ug
      ((get 239 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ma) d0
      ((qi _ (by decide)).trans inv.src) ((qi _ (by decide)).trans inv.dst)
      ((get 226 (by decide) (by decide) (by decide) (by decide) (by decide)).trans tmp)
      ((get 227 (by decide) (by decide) (by decide) (by decide) (by decide)).trans exp)
    have vdim := (fr.regs 240 (by decide)).trans d0
    obtain ⟨w,ew,wp,wi,sw⟩ := MachineNatural.addExec xs tape 229 240 238 v (by decide)
    have wdim := (wi 240 (by decide) (by decide)).trans vdim
    obtain ⟨t,et,tp,ti,st⟩ := MachineNatural.addExec xs tape 230 240 238 w (by decide)
    have bank := st.1.trans sw.1
    have ri (j : ℕ) (hj : j≤240) (a1 : j≠229) (a2 : j≠230) (a3 : j≠238) :=
      (ti j a3 a2).trans ((wi j a3 a1).trans (fr.regs j hj))
    refine ⟨t,?_,⟨⟨?_,?_,st.2.2.1.trans (sw.2.2.1.trans (fr.samples.trans inv.frame.samples)),
      st.2.2.2.1.trans (sw.2.2.2.1.trans (fr.coins.trans inv.frame.coins)),
      st.2.2.2.2.trans (sw.2.2.2.2.trans (fr.output.trans inv.frame.output))⟩,?_,?_,?_⟩,?_⟩
    · convert ev.seq (ew.seq et) using 1; rw [vdim,wdim]; omega
    · intro j hj a1 a2 a3 a4; exact (ri j hj a1 a2 a4).trans (get j hj a1 a2 a3 a4)
    · intro j hj om1 om2 om3
      unfold outside at om1 om3
      simp only [Nat.add_mul,one_mul] at om1 om3
      rw [bank,fr.data_ _ hj (by unfold outside; omega) om2 (by unfold outside; omega)]
      exact inv.frame.data_ j hj (by unfold outside; omega) om2 (by unfold outside; omega)
    · rw [ti _ (by decide) (by decide),wp,vdim,fr.regs _ (by decide),qi _ (by decide),inv.src,Nat.add_mul]; ring
    · rw [tp,wdim,wi _ (by decide) (by decide),fr.regs _ (by decide),qi _ (by decide),inv.dst,Nat.add_mul]; ring
    · intro j hj a
      rw [bank]
      by_cases last : j.val=i
      · have eq : j=idx := Fin.ext last
        subst j; exact ans a
      · have prev : j.val < i := by omega
        have lim := endRow (D:=D) prev
        have idxb : j.val*D+a.val<p*D := by have := a.isLt; omega
        have past := separate (Or.symm L.srcDst : apart L.dst (p*D) L.src (p*D)) idxb
        have temp := separate (Or.symm L.tmpDst : apart L.dst (p*D) L.tmp D) idxb
        unfold outside at past
        have lo := L.dstLo
        rw [fr.data_ _ (by omega) (by unfold outside; omega) (by simpa [Nat.add_assoc] using temp)
          (Or.inl (by have := a.isLt; omega))]
        exact inv.cols j prev a
    · rw [ri 231 (by decide) (by decide) (by decide) (by decide)]; simp [q,setI,write]
  obtain ⟨t,ht,f,_⟩ := MachineLoop.invariant xs tape one 231 p (columnCost D m+64*D+32)
    (Prefix s L ((A^m)*G)) each 0 (Nat.zero_le _) a init (by change s.ints 228=p-0; simpa using width)
  refine ⟨t,?_,fun j=>f.cols j j.isLt,f.frame⟩
  convert (assignmentsExec xs tape setup s).seq ht using 1
  change (_+64*D+56)*p+32=8*3+((_+64*D+32+24)*(p-0)+8); simp; ring

end SeparatedGMM.MachineAffinePowerBatch
