import SeparatedGMM.MachineAffineGramIdentity

/-! Exact Gram guard for the computed frame. Distinct Gram–Schmidt rows
are orthogonal even on a dependent sketch, so a diagonal check suffices.
The failure branch physically replaces every row by the coordinate frame. -/
namespace SeparatedGMM.MachineAffineGramCheck
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffinePower
open MachineGaussianBatch MachineAffineGramStep AffineFit Matrix InnerProductSpace
open scoped Matrix

theorem exactGuard {D p} (A : Matrix (Fin D) (Fin p) ℝ) :
    (fittedRows A)*(fittedRows A)ᵀ=1 ↔ ∀ i, fittedRows A i ⬝ᵥ fittedRows A i=1 := by
  constructor
  · intro eq i
    simpa [Matrix.mul_apply,Matrix.transpose_apply,dotProduct] using congrFun (congrFun eq i) i
  · intro diag; ext i j
    by_cases same : i=j
    · subst j; simpa [Matrix.mul_apply,dotProduct] using diag i
    · have orth : inner ℝ (gramSchmidtNormed ℝ (sketchColumns A) i)
          (gramSchmidtNormed ℝ (sketchColumns A) j)=0 := by
        simp [gramSchmidtNormed,inner_smul_left,inner_smul_right,gramSchmidt_orthogonal ℝ _ same]
      simpa [inner_dot,Matrix.mul_apply,dotProduct,fittedRows,Matrix.one_apply,same] using orth

private def mark := Stmt.prim (.iconst 256 1) rfl
private def sameFlag := Stmt.prim (.icopy 256 256) rfl
def test := Stmt.branch (.le 268 269) (.branch (.le 269 268) sameFlag mark) mark

private theorem testExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t c, Executes xs tape test s t c ∧ c≤40 ∧
      (t.ints 256=0 ↔ s.ints 256=0 ∧ realReg s 268=realReg s 269) ∧
      (∀ j, j≠256 → t.ints j=s.ints j) ∧ t.reals=s.reals ∧ t.samples=s.samples ∧
      t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let bad := setI s 256 1
  let ok := setI s 256 (s.ints 256)
  have bad_ : Executes xs tape mark s bad 8 := .prim rfl
  have good : Executes xs tape sameFlag s ok 8 := .prim rfl
  by_cases le : realReg s 268≤realReg s 269
  · by_cases ge : realReg s 269≤realReg s 268
    · refine ⟨ok,_,Executes.yes (g:=.le 268 269) le (Executes.yes (g:=.le 269 268) ge good),by decide,?_,
        fun j hj=>by simp [ok,setI,write,hj],rfl,rfl,rfl,rfl⟩
      simp [ok,setI,write,le_antisymm le ge]
    · refine ⟨bad,_,Executes.yes (g:=.le 268 269) le (Executes.no (g:=.le 269 268) ge bad_),by decide,?_,
        fun j hj=>by simp [bad,setI,write,hj],rfl,rfl,rfl,rfl⟩
      simp [bad,setI,write,ne_of_lt (lt_of_not_ge ge)]
  · refine ⟨bad,_,Executes.no (g:=.le 268 269) le bad_,by decide,?_,
      fun j hj=>by simp [bad,setI,write,hj],rfl,rfl,rfl,rfl⟩
    simp [bad,setI,write,ne_of_gt (lt_of_not_ge le)]

def setupOne : List Assignment := [.const 268 0,.const 269 7]
def checkOne := Stmt.seq (dot 260 260) (.seq (assignments setupOne)
  (.seq (.prim (.literal 269 1) rfl) (.seq test (MachineNatural.add 260 240 267))))
def oneCap (D : ℕ) := dotCost D+32*D+80

structure OneFrame (s t : State) : Prop where
  regs : ∀ j, j<267 → j≠260 → j≠256 → t.ints j=s.ints j
  data_ : ∀ j, 9≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem oneExec {d n D} (xs : List Bool) (tape : Tape d n) (s : State) (w : Point D)
    (dim : s.ints 240=D) (safe : 9≤s.ints 260) (vec : inVec s (s.ints 260) w) :
    ∃ t c, Executes xs tape checkOne s t c ∧ c≤oneCap D ∧
      (t.ints 256=0 ↔ s.ints 256=0 ∧ w ⬝ᵥ w=1) ∧ t.ints 260=s.ints 260+D ∧ OneFrame s t := by
  obtain ⟨a,ha,val,fa⟩ := dotExec xs tape s 260 260 (by decide) (by decide) w w dim safe safe vec vec
  let b := assigned a setupOne
  let u := setR b 269 1
  have eu : Executes xs tape (.prim (.literal 269 1) rfl) b u 8 := by apply Executes.prim; simp [u,step,place,setR]
  have baseReg (j : ℕ) (hj : j<268) : u.ints j=s.ints j := by
    simp [u,b,setupOne,assigned,Assignment.act,setI,setR,write,fa.regs j (by omega),show j≠268 by omega,
      show j≠269 by omega]
  have ur : realReg u 268=w ⬝ᵥ w := by
    change write a.reals 7 1 0=_
    simpa [write] using val
  have un : realReg u 269=1 := by simp [u,realReg,setR,write]
  obtain ⟨v,c,ev,bc,eq,vi,vr,vs,vc,vo⟩ := testExec xs tape u
  have vd : v.ints 240=D := (vi _ (by decide)).trans ((baseReg _ (by decide)).trans dim)
  obtain ⟨t,et,wr,ti,sd⟩ := MachineNatural.addExec xs tape 260 240 267 v (by decide)
  refine ⟨t,_,ha.seq ((assignmentsExec xs tape setupOne a).seq (eu.seq (ev.seq et))),?_,?_,?_,⟨?_,?_,
    sd.2.2.1.trans (vs.trans fa.samples),sd.2.2.2.1.trans (vc.trans fa.coins),
    sd.2.2.2.2.trans (vo.trans fa.output)⟩⟩
  · change _+(8*2+(8+(c+(32*v.ints 240+16))))≤_; unfold oneCap; rw [vd]; omega
  · rw [ti 256 (by decide) (by decide),eq,baseReg 256 (by decide),ur,un]
  · rw [wr,vd,vi 260 (by decide),baseReg 260 (by decide)]
  · intro j hj h1 h2
    exact (ti j (by omega) h1).trans ((vi j h2).trans (baseReg j (by omega)))
  · intro j hj
    rw [sd.1,vr]
    change write a.reals 7 1 j=_
    simp [write,show j≠7 by omega,fa.data_ j hj]

def setup : List Assignment := [.copy 260 263,.copy 266 258,.const 256 0]
def check := Stmt.seq (assignments setup) (countdown 266 checkOne)
def checkCap (D p : ℕ) := (oneCap D+24)*p+32

private def good {D p} (U : Matrix (Fin p) (Fin D) ℝ) (i : ℕ) :=
  ∀ j : Fin p, j.val < i → U j ⬝ᵥ U j=1

private theorem goodNext {D p} (U : Matrix (Fin p) (Fin D) ℝ) (i : Fin p) :
    good U (i.val+1) ↔ good U i.val ∧ U i ⬝ᵥ U i=1 := by
  constructor
  · exact fun h=>⟨fun j hj=>h j (by omega),h i (by omega)⟩
  · rintro ⟨h,e⟩ j hj
    by_cases eq : j=i
    · simpa [eq] using e
    · exact h j (by have neq := mt Fin.ext eq; omega)

structure CheckFrame (s t : State) : Prop where
  regs : ∀ j, j<266 → j≠260 → j≠256 → t.ints j=s.ints j
  data_ : ∀ j, 9≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem checkExec {d n D p} (xs : List Bool) (tape : Tape d n) (start : State)
    (A : Matrix (Fin D) (Fin p) ℝ) (ob : ℕ) (safe : 9≤ob) (dim : start.ints 240=D)
    (width : start.ints 258=p) (ptr : start.ints 263=ob)
    (rows : ∀ i : Fin p, inVec start (ob+i.val*D) (fittedRows A i)) :
    ∃ t c, Executes xs tape check start t c ∧ c≤checkCap D p ∧
      (t.ints 256=0 ↔ (fittedRows A)*(fittedRows A)ᵀ=1) ∧ CheckFrame start t := by
  let a := assigned start setup
  let I (i : ℕ) (s : State) := s.ints 260=ob+i*D ∧ (s.ints 256=0 ↔ good (fittedRows A) i) ∧
    CheckFrame start s
  have init : I 0 a := ⟨by simpa [a,setup,assigned,Assignment.act,setI,write] using ptr,
    by simp [a,setup,assigned,Assignment.act,setI,write,good],⟨?_,fun _ _=>rfl,rfl,rfl,rfl⟩⟩
  case refine_1 =>
    intro j hj h1 h2; simp [a,setup,assigned,Assignment.act,setI,write,h1,h2,show j≠266 by omega]
  have iteration (i : ℕ) (hi : i<p) (s : State) (inv : I i s) (_ : s.ints 266=p-i) :
      ∃ t c, Executes xs tape checkOne (setI s 266 (p-(i+1))) t c ∧ c≤oneCap D ∧
        I (i+1) t ∧ t.ints 266=p-(i+1) := by
    let q := setI s 266 (p-(i+1))
    let idx : Fin p := ⟨i,hi⟩
    obtain ⟨ps,ok,ff⟩ := inv
    have qi (j : ℕ) (hj : j≠266) : q.ints j=s.ints j := by simp [q,setI,write,hj]
    have qp := (qi 260 (by decide)).trans ps
    have child : inVec q (q.ints 260) (fittedRows A idx) := by
      intro j; rw [qp]; exact (ff.data_ _ (by omega)).trans (rows idx j)
    obtain ⟨t,c,ex,bc,flag,tt,fr⟩ := oneExec xs tape q _ ((qi 240 (by decide)).trans
      ((ff.regs _ (by decide) (by decide) (by decide)).trans dim)) (by rw [qp]; omega) child
    refine ⟨t,c,ex,bc,⟨?_,?_,⟨?_,fun j hj=>(fr.data_ j hj).trans (ff.data_ j hj),
      fr.samples.trans ff.samples,fr.coins.trans ff.coins,fr.output.trans ff.output⟩⟩,?_⟩
    · rw [tt,qp,Nat.add_mul]; ring
    · rw [flag,qi 256 (by decide),ok]
      exact (goodNext (fittedRows A) idx).symm
    · intro j hj h1 h2
      exact (fr.regs j (by omega) h1 h2).trans ((qi j (by omega)).trans (ff.regs j hj h1 h2))
    · rw [fr.regs 266 (by decide) (by decide) (by decide)]; simp [q,setI,write]
  obtain ⟨t,c,et,bc,done_,_⟩ := MachineAffineGram.boundedCountdown xs tape checkOne 266 p (oneCap D)
    I iteration 0 (Nat.zero_le _) a init (by change start.ints 258=p-0; simpa using width)
  obtain ⟨_,flag,fr⟩ := done_
  refine ⟨t,_,(assignmentsExec xs tape setup start).seq et,?_,?_,fr⟩
  · change 8*3+c≤_; simp only [Nat.sub_zero] at bc; unfold checkCap; omega
  · rw [flag,exactGuard]
    exact ⟨fun h i=>h i i.isLt,fun h i _=>h i⟩

def guarded := Stmt.seq check (.branch (.zero 256) .skip MachineAffineGramIdentity.identity)
def guardedCap (D p : ℕ) := checkCap D p+16+MachineAffineGramIdentity.identityCost D p

theorem guardedExec {d n D p} (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Matrix (Fin D) (Fin p) ℝ) (h : p≤D) (ob : ℕ) (os : 9≤ob) (dim : s.ints 240=D)
    (width : s.ints 258=p) (ptr : s.ints 263=ob)
    (rows : ∀ i : Fin p, inVec s (ob+i.val*D) (fittedRows A i)) :
    ∃ t c, Executes xs tape guarded s t c ∧ c≤guardedCap D p ∧
      (∀ i : Fin p, inVec t (ob+i.val*D) (checkedRows h (fittedRows A) i)) ∧
      (∀ j, 9≤j → (j<ob ∨ ob+p*D≤j) → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  obtain ⟨a,c,ex,bc,decision,fr⟩ := checkExec xs tape s A ob os dim width ptr rows
  by_cases ok : (fittedRows A)*(fittedRows A)ᵀ=1
  · refine ⟨a,_,ex.seq (Executes.yes (g:=.zero 256) (decision.mpr ok) (.skip a)),?_,?_,
      fun j hj _=>fr.data_ _ hj,fr.samples,fr.coins,fr.output⟩
    · unfold guardedCap; omega
    · intro i j; simp only [checkedRows,if_pos ok]; rw [fr.data_ _ (by omega)]; exact rows i j
  · obtain ⟨t,et,vals,ft⟩ := MachineAffineGramIdentity.identityExec xs tape a h ob
      ((fr.regs _ (by decide) (by decide) (by decide)).trans dim)
      ((fr.regs _ (by decide) (by decide) (by decide)).trans width)
      ((fr.regs _ (by decide) (by decide) (by decide)).trans ptr)
    refine ⟨t,_,ex.seq (Executes.no (g:=.zero 256) (mt decision.mp ok) et),?_,?_,
      fun j hj om=>(ft.data_ j om).trans (fr.data_ j hj),ft.samples.trans fr.samples,
      ft.coins.trans fr.coins,ft.output.trans fr.output⟩
    · unfold guardedCap; omega
    · simpa only [checkedRows,if_neg ok] using vals

def checkedGram := Stmt.seq MachineAffineGram.code guarded
def checkedCap (D p : ℕ) := MachineAffineGram.cap D p+guardedCap D p

theorem checkedGramExec {d n D p} (xs : List Bool) (tape : Tape d n) (start : State) (h : p≤D)
    (A : Matrix (Fin D) (Fin p) ℝ) (src ob : ℕ) (raw : MachineAffineGram.columns start src A)
    (ss : 9≤src) (bs : 9≤ob) (sep : apart src (p*D) ob (p*D)) (dim : start.ints 240=D)
    (width : start.ints 258=p) (sp : start.ints 259=src) (op : start.ints 263=ob) :
    ∃ t c, Executes xs tape checkedGram start t c ∧ c≤checkedCap D p ∧
      (∀ i : Fin p, inVec t (ob+i.val*D) (checkedRows h (fittedRows A) i)) ∧
      (∀ j, 9≤j → (j<ob ∨ ob+p*D≤j) → t.reals j=start.reals j) ∧
      t.samples=start.samples ∧ t.coins=start.coins ∧ t.outputRev=start.outputRev := by
  obtain ⟨u,c,hc,bc,rows,fr⟩ := MachineAffineGram.gramExec xs tape start A src ob raw ss bs sep dim width sp op
  obtain ⟨t,e,he,be,val,re,sa,co,ou⟩ := guardedExec xs tape u A h ob bs
    ((fr.regs 240 (Or.inl (by decide))).trans dim) ((fr.regs 258 (Or.inr (Or.inl rfl))).trans width)
    ((fr.regs 263 (Or.inr (Or.inr (Or.inr rfl)))).trans op) rows
  exact ⟨t,c+e,hc.seq he,Nat.add_le_add bc be,val,fun j hj om=>(re j hj om).trans (fr.data_ j hj om),
    sa.trans fr.samples,co.trans fr.coins,ou.trans fr.output⟩

end SeparatedGMM.MachineAffineGramCheck
