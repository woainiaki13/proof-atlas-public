import SeparatedGMM.MachineAffineScan
import SeparatedGMM.MachineCast
import SeparatedGMM.AffineReference

/-! Register-level kernels for the empirical mean and covariance, matrix product,
affine projection and Euclidean distance. Input hypotheses specify the contents
of the respective coordinate arrays, also for degenerate covariance matrices. -/
namespace SeparatedGMM.MachineAffineMoments
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffineScan
open MachineGaussianBatch Matrix
open scoped BigOperators

def reduce (f : Kernel) := Stmt.seq (.prim (.literal 306 0) rfl) (scan f)
def reduceCost (f : Kernel) (m : ℕ) := (unitCost f+24)*m+16

theorem reduceExec {d n} (xs : List Bool) (tape : Tape d n) (f : Kernel) (m : ℕ) (s : State)
    (h : Ready s) (hm : s.ints 305=m) :
    ∃ t, Executes xs tape (reduce f) s t (reduceCost f m) ∧ Changes s t m ∧ t.ints 305=0 ∧
      t.reals 0 = ∑ i : Fin m, termAt f s i := by
  let a := setR s 306 0
  have ha : Executes xs tape (.prim (.literal 306 0) rfl) s a 8 := by
    apply Executes.prim; simp [a,setR,place,step]
  obtain ⟨t,ht,ct,tc,val⟩ := scanExec xs tape f m a ⟨h.inputs,h.accum⟩ hm
  have keep (j : ℕ) (hj : 9≤j) : a.reals j=s.reals j := by
    simp [a,setR,write,h.accum,show j≠0 by omega]
  have inp (i : ℕ) (hi : i<5) : 9≤s.ints (300+i) := h.inputs ⟨i,hi⟩
  have same (i : ℕ) : termAt f a i = termAt f s i := by
    have h0 : 9 ≤ s.ints 300 := inp 0 (by decide)
    have h1 : 9 ≤ s.ints 301 := inp 1 (by decide)
    have h2 : 9 ≤ s.ints 302 := inp 2 (by decide)
    have h3 : 9 ≤ s.ints 303 := inp 3 (by decide)
    have h4 : 9 ≤ s.ints 304 := inp 4 (by decide)
    simp only [termAt,realReg,show a.ints=s.ints by rfl]
    rw [keep _ (by omega),keep _ (by omega),keep _ (by omega),keep _ h3,keep _ h4]
  refine ⟨t,?_,⟨ct.advance,ct.ints,fun j hj=>(ct.data_ j hj).trans (keep j hj),
    ct.samples,ct.coins,ct.output⟩,tc,?_⟩
  · convert ha.seq ht using 1; unfold reduceCost; omega
  · simpa [same,show a.reals 0=0 by simp [a,setR,write,h.accum]] using val

/-- The counter is copied before reduction and converted by an ordinary integer loop.
The guards of the fitting schedule ensure that the empirical batch is nonempty. -/
def mean (f : Kernel) := Stmt.seq (.prim (.icopy 48 305) rfl) (.seq (reduce f)
  (.seq (MachineCast.cast 48 8) (.seq (assignments [.const 306 0,.const 307 8])
    (.prim (.div 306 306 307) rfl))))
def meanCost (f : Kernel) (m : ℕ) := reduceCost f m + 32*m+80

theorem meanExec {d n} (xs : List Bool) (tape : Tape d n) (f : Kernel) (m : ℕ) (s : State)
    (h : Ready s) (hm : s.ints 305=m) (pos : 0<m) :
    ∃ t, Executes xs tape (mean f) s t (meanCost f m) ∧
      t.reals 0 = (∑ i : Fin m, termAt f s i)/(m:ℝ) ∧
      (∀ j, 10≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := setI s 48 (s.ints 305)
  have ha : Executes xs tape (.prim (.icopy 48 305) rfl) s a 8 := .prim rfl
  have ah : Ready a := ⟨fun i=>by
    change 9≤write s.ints 48 _ (300+i.val)
    simpa only [write,if_neg (show 300+i.val≠48 by omega)] using h.inputs i,
    by simpa [a,setI,write] using h.accum⟩
  obtain ⟨b,hb,cb,_,val⟩ := reduceExec xs tape f m a ah (by simpa [a,setI,write] using hm)
  have b48 : b.ints 48=m := by rw [cb.ints 48 (by decide) (Or.inl (by decide)) (by decide)]; simp [a,setI,write,hm]
  obtain ⟨c,hc,den,_,_,cm,cs,cc,co⟩ := MachineCast.castExec xs tape b 48 8 (by decide)
  rw [b48] at hc den
  let p := assigned c [.const 306 0,.const 307 8]
  let t := setR p 306 (realReg p 306/realReg p 307)
  have seq_ := assignmentsExec xs tape [.const 306 0,.const 307 8] c
  have posden : realReg p 307 ≠ 0 := by
    change c.reals 8 ≠ 0
    rw [den]
    exact_mod_cast pos.ne'
  have div_ : Executes xs tape (.prim (.div 306 306 307) rfl) p t 8 := by
    apply Executes.prim
    simpa [step,place,t,setR,realReg] using posden
  refine ⟨t,?_,?_,?_,cs.trans cb.samples,cc.trans cb.coins,co.trans cb.output⟩
  · convert ha.seq (hb.seq (hc.seq (seq_.seq div_))) using 1
    change _ = 8 + (_ + (_ + (8*2+8))); unfold meanCost; omega
  · have same (i : ℕ) : termAt f a i=termAt f s i := by simp [termAt,realReg,a,setI,write]
    change write c.reals 0 (c.reals 0 / c.reals 8) 0 = _
    simp [write,cm 0 (by decide) (by decide),den,val,same]
  · intro j hj
    change write c.reals 0 _ j = _
    simp [write,show j≠0 by omega,cm j (by omega) (by omega),cb.data_ j (by omega),a,setI]

def column {m : ℕ} (s : State) (r : ℕ) (x : Fin m → ℝ) :=
  ∀ i : Fin m, s.reals (s.ints r+i) = x i

theorem originCoord {d n N} (xs : List Bool) (tape : Tape d n) (s : State)
    (X : AffineFit.Draws d N) (j : Fin d) (ready : Ready s) (hm : s.ints 305=N) (pos : 0<N)
    (col : column s 300 (fun i=>X i j)) :
    ∃ t, Executes xs tape (mean .sum) s t (meanCost .sum N) ∧ t.reals 0=AffineFit.origin X j := by
  unfold column at col
  obtain ⟨t,ex,v,_⟩ := meanExec xs tape .sum N s ready hm pos
  refine ⟨t,ex,?_⟩
  simpa [AffineFit.origin,termAt,Kernel.term,col,div_eq_inv_mul] using v

theorem covarianceCoord {d n N} (xs : List Bool) (tape : Tape d n) (s : State)
    (X : AffineFit.Draws d N) (j l : Fin d) (ready : Ready s) (hm : s.ints 305=N) (pos : 0<N)
    (col₁ : column s 300 (fun i=>X i j)) (col₂ : column s 301 (fun i=>X i l))
    (o₁ : realReg s 303=AffineFit.origin X j) (o₂ : realReg s 304=AffineFit.origin X l) :
    ∃ t, Executes xs tape (mean .centeredProduct) s t (meanCost .centeredProduct N) ∧
      t.reals 0=AffineFit.covariance X j l := by
  unfold column at col₁ col₂
  obtain ⟨t,ex,v,_⟩ := meanExec xs tape .centeredProduct N s ready hm pos
  refine ⟨t,ex,?_⟩
  simpa [AffineFit.covariance,Matrix.sum_apply,Matrix.vecMulVec_apply,termAt,Kernel.term,col₁,col₂,o₁,o₂,
    div_eq_inv_mul] using v

theorem productCoord {d n a b c} (xs : List Bool) (tape : Tape d n) (s : State)
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) (i : Fin a) (j : Fin c)
    (ready : Ready s) (hm : s.ints 305=b) (arow : column s 300 (A i)) (bcol : column s 301 (B.col j)) :
    ∃ t, Executes xs tape (reduce .dot) s t (reduceCost .dot b) ∧ t.reals 0=(A*B) i j := by
  unfold column at arow bcol
  obtain ⟨t,ex,_,_,val⟩ := reduceExec xs tape .dot b s ready hm
  exact ⟨t,ex,by simpa [termAt,Kernel.term,arow,bcol,Matrix.mul_apply] using val⟩

theorem projectCoord {d n p} (xs : List Bool) (tape : Tape d n) (s : State)
    (U : Matrix (Fin p) (Fin d) ℝ) (o x : Point d) (i : Fin p) (ready : Ready s) (hm : s.ints 305=d)
    (row : column s 300 (U i)) (xx : column s 301 x) (oo : column s 302 o) :
    ∃ t, Executes xs tape (reduce .project) s t (reduceCost .project d) ∧ t.reals 0=AffineFit.project U o x i := by
  unfold column at row xx oo
  obtain ⟨t,ex,_,_,val⟩ := reduceExec xs tape .project d s ready hm
  exact ⟨t,ex,by simpa [termAt,Kernel.term,row,xx,oo,AffineFit.project,Matrix.mulVec,dotProduct] using val⟩

def distance := Stmt.seq (reduce .squaredDistance) (.prim (.sqrt 306 306) rfl)

theorem distanceExec {ambient d n} (xs : List Bool) (tape : Tape ambient n) (s : State)
    (x y : Point d) (ready : Ready s) (hm : s.ints 305=d) (xx : column s 300 x) (yy : column s 301 y) :
    ∃ t, Executes xs tape distance s t (reduceCost .squaredDistance d+8) ∧ t.reals 0=Parameters.dist₂ x y ∧
      Changes s t d := by
  unfold column at xx yy
  obtain ⟨a,ha,ac,_,v⟩ := reduceExec xs tape .squaredDistance d s ready hm
  have v' : a.reals 0 = ∑ i : Fin d, (x i-y i)^2 := by simpa [termAt,Kernel.term,xx,yy,pow_two] using v
  have a306 := (ac.ints 306 (by decide) (Or.inr (by decide)) (by decide)).trans ready.accum
  have pos : ¬a.reals (a.ints 306)<0 := by rw [a306,v']; exact not_lt_of_ge (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  let t := setR a 306 (Real.sqrt (realReg a 306))
  have hs : Executes xs tape (.prim (.sqrt 306 306) rfl) a t 8 := by
    apply Executes.prim; simp [t,step,place,setR,realReg,pos]
  exact ⟨t,ha.seq hs,by simp [t,setR,realReg,write,a306,v',Parameters.dist₂],
    ⟨ac.advance,ac.ints,fun j hj=>by simp [t,setR,write,a306,show j≠0 by omega,ac.data_ j hj],
      ac.samples,ac.coins,ac.output⟩⟩

end SeparatedGMM.MachineAffineMoments
