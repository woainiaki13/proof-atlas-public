import SeparatedGMM.MachineAffineMoments
import SeparatedGMM.MachineLoop

/-! Matrix-vector powers for the covariance sketch. The matrix is row-major,
and iterations use two disjoint vector buffers. The nested loops and all pointer
updates are independent of the matrix entries. -/
namespace SeparatedGMM.MachineAffinePower
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffineScan
open MachineAffineMoments MachineGaussianBatch
open scoped Matrix BigOperators

/-- One product row resets the vector stream; the matrix stream continues. -/
def rowSetup : List Assignment :=
  [.copy 301 242,.copy 302 242,.const 303 9,.const 304 9,.copy 305 240,.const 306 0]
def row := Stmt.seq (assignments rowSetup) (.seq (reduce .dot)
  (.seq (.prim (.copy 241 306) rfl) (.prim (.inc 241) rfl)))
def rowCost (D : ℕ) := 64+reduceCost .dot D

private structure RowResult (s t : State) (D : ℕ) : Prop where
  matrixPtr : t.ints 300 = s.ints 300+D
  outPtr : t.ints 241 = s.ints 241+1
  regs : ∀ j, j<300 → j≠241 → t.ints j=s.ints j
  value : t.reals (s.ints 241) = ∑ j : Fin D, s.reals (s.ints 300+j)*s.reals (s.ints 242+j)
  data_ : ∀ j, 9≤j → j≠s.ints 241 → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private theorem rowExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (D : ℕ)
    (dim : s.ints 240=D) (mat : 9≤s.ints 300) (vec : 9≤s.ints 242) :
    ∃ t, Executes xs tape row s t (rowCost D) ∧ RowResult s t D := by
  let a := assigned s rowSetup
  have regs (j : ℕ) (hj : j<301) : a.ints j=s.ints j := by
    have eq (i : ℕ) (h : 301 ≤ i) : j≠i := by omega
    simp [a,rowSetup,assigned,Assignment.act,setI,write,eq]
  have ready : Ready a := by
    refine ⟨?_,rfl⟩
    intro i
    fin_cases i
    · exact mat
    · exact vec
    · exact vec
    · exact le_rfl
    · exact le_rfl
  obtain ⟨b,hb,fr,_,value⟩ := reduceExec xs tape .dot D a ready dim
  have bi (j : ℕ) (hj : j<300) : b.ints j=s.ints j :=
    (fr.ints j (by omega) (Or.inl hj) (by omega)).trans (regs j (by omega))
  have b306 : b.ints 306=0 := (fr.ints 306 (by decide) (Or.inr (by decide)) (by decide)).trans ready.accum
  let c := setR b 241 (realReg b 306)
  let t := setI c 241 (c.ints 241+1)
  have hc : Executes xs tape (.prim (.copy 241 306) rfl) b c 8 := .prim rfl
  have ht : Executes xs tape (.prim (.inc 241) rfl) c t 8 := .prim rfl
  have base : b.ints 241=s.ints 241 := bi 241 (by decide)
  refine ⟨t,?_,⟨?_,?_,?_,?_,?_,fr.samples,fr.coins,fr.output⟩⟩
  · convert (assignmentsExec xs tape rowSetup s).seq (hb.seq (hc.seq ht)) using 1
    change 64+_=8*6+(_+(8+8)); omega
  · simpa [t,c,setI,setR,write] using fr.advance 300 (by decide) (by decide)
  · simp [t,c,setI,setR,write,base]
  · intro j hj hj'
    simp [t,c,setI,setR,write,hj',bi j hj]
  · change write b.reals (b.ints 241) _ (s.ints 241)=_
    simp [write,base,realReg,b306,value,termAt,Kernel.term,a,assigned,rowSetup,Assignment.act,setI,write]
  · intro j hj hj'
    change write b.reals (b.ints 241) _ j=_
    simp [write,base,hj',fr.data_ j hj,a,assigned,rowSetup,Assignment.act,setI]

def setup : List Assignment := [.copy 300 239,.copy 241 243,.copy 244 240]
def matvec := Stmt.seq (assignments setup) (countdown 244 row)
def matvecCost (D : ℕ) := (rowCost D+24)*D+32

def inMatrix {D} (s : State) (base : ℕ) (A : Matrix (Fin D) (Fin D) ℝ) :=
  ∀ i j, s.reals (base+i.val*D+j.val)=A i j

def inVec {D} (s : State) (base : ℕ) (x : Point D) :=
  ∀ i, s.reals (base+i.val)=x i

def apart (a m b n : ℕ) := a+m≤b ∨ b+n≤a

private theorem rowIndex {D} (i j : Fin D) : i.val*D+j.val<D*D := by
  have h := Nat.mul_le_mul_right D i.isLt
  change (i.val+1)*D ≤ D*D at h
  rw [Nat.add_mul,one_mul] at h
  omega

structure Geometry (D A x out : ℕ) : Prop where
  matrix : 9≤A
  input : 9≤x
  output : 9≤out
  mo : apart A (D*D) out D
  vo : apart x D out D

structure Saved (s t : State) : Prop where
  regs : ∀ j, j<300 → j≠241 → j≠244 → t.ints j=s.ints j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

private structure Rows {D} (initial : State) (A : Matrix (Fin D) (Fin D) ℝ)
    (x : Point D) (ab xb ob i : ℕ) (s : State) : Prop where
  matrix : s.ints 300=ab+i*D
  out : s.ints 241=ob+i
  xptr : s.ints 242=xb
  dim : s.ints 240=D
  keep : ∀ j, 9≤j → (j<ob ∨ ob+i≤j) → s.reals j=initial.reals j
  result : ∀ j : Fin D, j.val < i → s.reals (ob+j.val)=(A *ᵥ x) j
  saved : Saved initial s

theorem matvecExec {d n D} (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Matrix (Fin D) (Fin D) ℝ) (x : Point D) (ab xb ob : ℕ)
    (geo : Geometry D ab xb ob) (hA : inMatrix s ab A) (hx : inVec s xb x)
    (ma : s.ints 239=ab) (dim : s.ints 240=D) (vx : s.ints 242=xb) (vo : s.ints 243=ob) :
    ∃ t, Executes xs tape matvec s t (matvecCost D) ∧ inVec t ob (A *ᵥ x) ∧
      (∀ j, 9≤j → (j<ob ∨ ob+D≤j) → t.reals j=s.reals j) ∧ Saved s t := by
  let a := assigned s setup
  have init : Rows s A x ab xb ob 0 a := by
    refine ⟨by simpa [a,assigned,setup,Assignment.act,setI,write] using ma,
      by simpa [a,assigned,setup,Assignment.act,setI,write] using vo,vx,dim,
      fun _ _ _=>rfl,?_,⟨?_,rfl,rfl,rfl⟩⟩
    · intro j h; omega
    · intro j hj h1 h2
      simp [a,assigned,setup,Assignment.act,setI,write,h1,h2,show j≠300 by omega]
  have step (i : ℕ) (hi : i<D) (p : State) (inv : Rows s A x ab xb ob i p) (_ : p.ints 244=D-i) :
      ∃ t, Executes xs tape row (setI p 244 (D-(i+1))) t (rowCost D) ∧
        Rows s A x ab xb ob (i+1) t ∧ t.ints 244=D-(i+1) := by
    let q := setI p 244 (D-(i+1))
    have qi (j : ℕ) (dj : j≠244) : q.ints j=p.ints j := by simp [q,setI,write,dj]
    have mp : q.ints 300=ab+i*D := (qi 300 (by decide)).trans inv.matrix
    have op : q.ints 241=ob+i := (qi 241 (by decide)).trans inv.out
    have xp : q.ints 242=xb := (qi 242 (by decide)).trans inv.xptr
    have dp : q.ints 240=D := (qi 240 (by decide)).trans inv.dim
    obtain ⟨t,ex,r⟩ := rowExec xs tape q D dp (by rw [mp]; have := geo.matrix; omega)
      (by rw [xp]; exact geo.input)
    have mkeep (j : Fin D) : q.reals (ab+i*D+j.val)=A ⟨i,hi⟩ j := by
      have bound := rowIndex (⟨i,hi⟩ : Fin D) j
      have fj : i*D+j.val<D*D := bound
      have g := geo.mo
      unfold apart at g
      have hg := geo.matrix
      change p.reals _=_
      rw [inv.keep _ (by omega) (by omega)]
      exact hA ⟨i,hi⟩ j
    have vkeep (j : Fin D) : q.reals (xb+j.val)=x j := by
      have g := geo.vo
      unfold apart at g
      have hj := j.isLt
      have hg := geo.input
      change p.reals _=_
      rw [inv.keep _ (by omega) (by omega)]
      exact hx j
    have result : t.reals (ob+i)=(A *ᵥ x) ⟨i,hi⟩ := by
      simpa [op,mp,xp,mkeep,vkeep,Matrix.mulVec,dotProduct] using r.value
    refine ⟨t,ex,⟨?_,?_,?_,?_,?_,?_,⟨?_,r.samples.trans inv.saved.samples,
      r.coins.trans inv.saved.coins,r.output.trans inv.saved.output⟩⟩,?_⟩
    · rw [r.matrixPtr,mp,Nat.add_mul]; ring
    · rw [r.outPtr,op]; omega
    · exact (r.regs 242 (by decide) (by decide)).trans xp
    · exact (r.regs 240 (by decide) (by decide)).trans dp
    · intro j hj step
      rw [r.data_ _ hj (by rw [op]; omega)]
      exact inv.keep j hj (by omega)
    · intro j hj
      by_cases last : j.val=i
      · subst i; exact result
      · have hg := geo.output
        rw [r.data_ _ (by omega) (by rw [op]; omega)]
        exact inv.result _ (by omega)
    · intro j hj h1 h2
      exact (r.regs j hj h1).trans ((qi j h2).trans (inv.saved.regs j hj h1 h2))
    · rw [r.regs 244 (by decide) (by decide)]
      simp [q,setI,write]
  obtain ⟨t,ht,fin,_⟩ := MachineLoop.invariant xs tape row 244 D (rowCost D)
    (Rows s A x ab xb ob) step 0 (Nat.zero_le _) a init (by
      change s.ints 240=D-0; simpa using dim)
  refine ⟨t,?_,fun j=>fin.result j j.isLt,fin.keep,fin.saved⟩
  convert (assignmentsExec xs tape setup s).seq ht using 1
  change _+32=8*3+(_*(D-0)+8); simp; omega

def swapBuffers : List Assignment := [.copy 245 242,.copy 242 243,.copy 243 245]
def powerStep := Stmt.seq matvec (assignments swapBuffers)
def power := countdown 246 powerStep
def powerCost (D m : ℕ) := (matvecCost D+48)*m+8

structure PowerFrame (s t : State) (xb ob D : ℕ) : Prop where
  regs : ∀ j, j<300 → (j<241 ∨ 246<j) → t.ints j=s.ints j
  data_ : ∀ j, 9≤j → (j<xb ∨ xb+D≤j) → (j<ob ∨ ob+D≤j) → t.reals j=s.reals j
  buffers : (t.ints 242=xb ∧ t.ints 243=ob) ∨ (t.ints 242=ob ∧ t.ints 243=xb)
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

/-- Apply the matrix to an entire physical vector for the requested runtime
iteration count. The final source pointer identifies the answer even when the
number of iterations is zero or odd. -/
theorem powerExec {d n D} (xs : List Bool) (tape : Tape d n) (A : Matrix (Fin D) (Fin D) ℝ)
    (ab m : ℕ) (s : State) (x : Point D) (xb ob : ℕ)
    (geo : Geometry D ab xb ob) (safe : apart ab (D*D) xb D)
    (hA : inMatrix s ab A) (hx : inVec s xb x)
    (ma : s.ints 239=ab) (dim : s.ints 240=D) (vx : s.ints 242=xb) (vo : s.ints 243=ob)
    (count : s.ints 246=m) :
    ∃ t, Executes xs tape power s t (powerCost D m) ∧ inVec t (t.ints 242) ((A^m) *ᵥ x) ∧
      PowerFrame s t xb ob D ∧ t.ints 246=0 := by
  induction m generalizing x s xb ob with
  | zero =>
    refine ⟨s,.untilDone (g:=.zero 246) count,?_,⟨fun _ _ _=>rfl,fun _ _ _ _=>rfl,
      Or.inl ⟨vx,vo⟩,rfl,rfl,rfl⟩,count⟩
    simpa [vx] using hx
  | succ m ih =>
    let u := setI s 246 m
    have dec_ : Executes xs tape (.prim (.dec 246) rfl) s u 8 := by
      apply Executes.prim; simp [u,place,step,setI,count]
    have ui (j : ℕ) (ne : j≠246) : u.ints j=s.ints j := by simp [u,setI,write,ne]
    obtain ⟨v,ex,buf,keep,sv⟩ := matvecExec xs tape u A x ab xb ob geo hA hx
      ((ui _ (by decide)).trans ma) ((ui _ (by decide)).trans dim) ((ui _ (by decide)).trans vx)
      ((ui _ (by decide)).trans vo)
    let w := assigned v swapBuffers
    have wi (j : ℕ) (h1 : j≠242) (h2 : j≠243) (h3 : j≠245) :
        w.ints j=v.ints j := by simp [w,assigned,swapBuffers,Assignment.act,setI,write,h1,h2,h3]
    have vi (j : ℕ) (hj : j<300) (d1 : j≠241) (d2 : j≠244) (d3 : j≠246) :
        v.ints j=s.ints j := (sv.regs j hj d1 d2).trans (ui j d3)
    have wj (j : ℕ) (hj : j<241) : w.ints j=s.ints j :=
      (wi j (by omega) (by omega) (by omega)).trans (vi j (by omega) (by omega) (by omega) (by omega))
    have w242 : w.ints 242=ob := (show w.ints 242=v.ints 243 by rfl).trans
      ((vi 243 (by decide) (by decide) (by decide) (by decide)).trans vo)
    have w243 : w.ints 243=xb := (show w.ints 243=v.ints 242 by rfl).trans
      ((vi 242 (by decide) (by decide) (by decide) (by decide)).trans vx)
    have w246 : w.ints 246=m := by
      rw [wi 246 (by decide) (by decide) (by decide),sv.regs 246 (by decide) (by decide) (by decide)]
      simp [u,setI,write]
    have swapped : Geometry D ab ob xb := ⟨geo.matrix,geo.output,geo.input,safe,Or.symm geo.vo⟩
    have wA : inMatrix w ab A := by
      intro i j
      have idx := rowIndex i j
      have sep := geo.mo
      have num := geo.matrix
      unfold apart at sep
      change v.reals _=_
      rw [keep _ (by omega) (by omega)]
      exact hA i j
    obtain ⟨t,tail,res,fr,tc⟩ := ih w (A *ᵥ x) ob xb swapped geo.mo wA buf
      ((wj _ (by decide)).trans ma) ((wj _ (by decide)).trans dim) w242 w243 w246
    have nz : ¬(Guard.zero 246).holds s := by change s.ints 246≠0; omega
    refine ⟨t,?_,?_,⟨?_,?_,Or.symm fr.buffers,fr.samples.trans sv.samples,
      fr.coins.trans sv.coins,fr.output.trans sv.output⟩,tc⟩
    · convert Executes.untilIter nz (dec_.seq (ex.seq (assignmentsExec xs tape swapBuffers v))) tail using 1
      change _*(m+1)+8=8+(8+(_+8*3))+8+(_*m+8); ring
    · simpa [Matrix.mulVec_mulVec,pow_succ] using res
    · intro j hj hh
      exact (fr.regs j hj hh).trans ((wi j (by omega) (by omega) (by omega)).trans
        (vi j hj (by omega) (by omega) (by omega)))
    · intro j hj hx ho
      exact (fr.data_ j hj ho hx).trans (keep j hj ho)

/-- The operand is a column of the physical seed. Its powered entries coincide
with the same column of the matrix-valued input to Gram–Schmidt. -/
theorem sketchColumn {d n D p} (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Matrix (Fin D) (Fin D) ℝ) (G : Matrix (Fin D) (Fin p) ℝ) (j : Fin p)
    (ab xb ob m : ℕ) (geo : Geometry D ab xb ob) (safe : apart ab (D*D) xb D)
    (hA : inMatrix s ab A) (hx : inVec s xb (G.col j))
    (ma : s.ints 239=ab) (dim : s.ints 240=D) (vx : s.ints 242=xb) (vo : s.ints 243=ob)
    (count : s.ints 246=m) :
    ∃ t, Executes xs tape power s t (powerCost D m) ∧ inVec t (t.ints 242) (((A^m)*G).col j) ∧
      PowerFrame s t xb ob D ∧ t.ints 246=0 := by
  obtain ⟨t,ex,val,fr,ct⟩ := powerExec xs tape A ab m s (G.col j) xb ob geo safe hA hx ma dim vx vo count
  exact ⟨t,ex,val,fr,ct⟩

end SeparatedGMM.MachineAffinePower
