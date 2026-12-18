import SeparatedGMM.MachineAnnulusPair

/-! For a fixed center, test all candidate radii in a distance-matrix row.
The distance and membership cursors for the counted scan are reset before
each candidate. Register 360 accumulates the existence of a witness. -/
namespace SeparatedGMM.MachineAnnulusRow
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusScan MachineAnnulusWitness MachineAnnulusPair

def merge := Stmt.branch (.zero 349) .skip (.prim (.iconst 360 1) rfl)
def pre : List Assignment := [.copy 340 358,.copy 341 357,.copy 347 356]
def post : List Assignment := [.inc 342,.inc 352]
def one := Stmt.seq (assignments pre) (.seq pair (.seq merge (assignments post)))
def row := countdown 363 one

structure Data {m} (s : State) (D : Fin m → Fin m → ℝ) (w : ℕ) (U : Finset (Fin m)) (x : Fin m) : Prop where
  count : s.ints 356=m
  row : 8≤s.ints 358
  node : 8≤s.ints 357
  fix : 8≤s.ints 351
  factor : 8≤s.ints 353
  values : ∀ i : Fin m, s.reals (s.ints 358+i) = D x i
  members : ∀ i : Fin m, s.reals (s.ints 357+i) = mask U i
  mem : realReg s 351=mask U x
  scale : realReg s 353=3*(w:ℝ)

structure Frame (s t : State) (m : ℕ) : Prop extends MachineAnnulusScan.IO s t where
  radius : t.ints 342 = s.ints 342+m
  candidate : t.ints 352 = s.ints 352+m
  stable : ∀ j, (j=351 ∨ j=353 ∨ 356≤j ∨ j<340) → j≠360 → j≠363 → t.ints j=s.ints j
  memory : ∀ j, 8≤j → t.reals j=s.reals j

theorem Data.next {m} {s t : State} {D w U x} {j} (p : Data (m:=m) s D w U x) (f : Frame s t j) : Data t D w U x := by
  have si (a : ℕ) (ha : a∈([351,353,356,357,358]:List ℕ)) :
      t.ints a=s.ints a := by simp at ha; apply f.stable <;> omega
  refine ⟨(si 356 (by decide)).trans p.count,by simpa [si 358 (by decide)] using p.row,
    by simpa [si 357 (by decide)] using p.node,by simpa [si 351 (by decide)] using p.fix,
    by simpa [si 353 (by decide)] using p.factor,?_,?_,?_,?_⟩
  · intro i; rw [si 358 (by decide), f.memory _ (p.row.trans (Nat.le_add_right ..)),p.values]
  · intro i; rw [si 357 (by decide), f.memory _ (p.node.trans (Nat.le_add_right ..)),p.members]
  · simpa [realReg,si 351 (by decide),f.memory _ p.fix] using p.mem
  · simpa [realReg,si 353 (by decide),f.memory _ p.factor] using p.scale

private theorem mergeExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (bit : s.ints 349≤1) :
    ∃ t c, Executes xs tape merge s t c ∧ c≤24 ∧ (t.ints 360=1 ↔ s.ints 360=1 ∨ s.ints 349=1) ∧
      (∀ j, j≠360 → t.ints j=s.ints j) ∧ t.reals=s.reals ∧ MachineAnnulusScan.IO s t := by
  by_cases z : s.ints 349=0
  · exact ⟨s,8,.yes (g:=.zero 349) (s:=s) z (.skip s),by decide,by simp [z],fun _ _=>rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  · refine ⟨setI s 360 1,24,.no (g:=.zero 349) (s:=s) z (.prim rfl),by decide,?_,?_,rfl,⟨rfl,rfl,rfl,rfl⟩⟩
    · simp [setI,write,show s.ints 349=1 by omega]
    · intro j hj; simp [setI,write,hj]

theorem oneExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (D : Fin m → Fin m → ℝ)
    (w : ℕ) (U : Finset (Fin m)) (x y : Fin m) (h : Data s D w U x)
    (rad : 8≤s.ints 342) (member : 8≤s.ints 352) (radius : realReg s 342=D x y) (yval : realReg s 352=mask U y) :
    ∃ t c, Executes xs tape one s t c ∧ c≤80*m+296 ∧
      (t.ints 360=1 ↔ s.ints 360=1 ∨ witness D w U x y) ∧ Frame s t 1 ∧ t.ints 363=s.ints 363 := by
  let a := assigned s pre
  have la : Locations a := ⟨h.row,h.node,rad,h.fix,member,h.factor⟩
  obtain ⟨b,cb,run,bc,ok,fb⟩ := pairExec xs tape a D w U x y la h.count h.values h.members radius h.mem yval h.scale
  obtain ⟨e,ce,mrg,ec,em,ei,er,eo⟩ := mergeExec xs tape b fb.bit
  let t := assigned e post
  have aij (j : ℕ) (p : j≠340) (q : j≠341) (r : j≠347) : a.ints j=s.ints j := by
    simp [a,pre,assigned,Assignment.act,setI,write,p,q,r]
  have tij (j : ℕ) (p : j≠342) (q : j≠352) : t.ints j=e.ints j := by
    simp [t,post,assigned,Assignment.act,setI,write,p,q]
  have tk : ∀ j, (j=351 ∨ j=353 ∨ 356≤j ∨ j<340) → j≠360 → t.ints j=s.ints j := by
    intro j hj ne
    rw [tij j (by omega) (by omega),ei j ne]
    rcases hj with eq|eq|up|lo
    · subst j; exact fb.inputPtrs _ (by decide)
    · subst j; exact fb.inputPtrs _ (by decide)
    · exact (fb.upper _ (by omega)).trans (aij _ (by omega) (by omega) (by omega))
    · exact (fb.lower _ lo).trans (aij _ (by omega) (by omega) (by omega))
  have code := (assignmentsExec xs tape pre s).seq (run.seq (mrg.seq (assignmentsExec xs tape post e)))
  refine ⟨t,24+(cb+(ce+16)),code,by omega,?_,⟨⟨eo.samples.trans fb.samples,eo.coins.trans fb.coins,
    eo.inputPos.trans fb.inputPos,eo.output.trans fb.output⟩,?_,?_,fun j hj ne _=>tk j hj ne,?_⟩,tk _ (by omega) (by decide)⟩
  · rw [tij 360 (by decide) (by decide),em,ok,fb.upper 360 (by decide)]
    rfl
  · change e.ints 342+1=s.ints 342+1
    rw [ei _ (by decide),fb.inputPtrs 342 (by decide)]; rfl
  · change e.ints 352+1=s.ints 352+1
    rw [ei _ (by decide),fb.inputPtrs 352 (by decide)]; rfl
  · intro j hj; change e.reals j=s.reals j; rw [er,fb.memory j hj]; rfl

theorem rowExec {d n m l} (xs : List Bool) (tape : Tape d n) (s : State) (D : Fin m → Fin m → ℝ)
    (w : ℕ) (U : Finset (Fin m)) (x : Fin m) (ys : Fin l → Fin m) (h : Data s D w U x)
    (rad : 8≤s.ints 342) (member : 8≤s.ints 352) (ctr : s.ints 363=l)
    (radii : ∀ i : Fin l, s.reals (s.ints 342+i)=D x (ys i))
    (masks : ∀ i : Fin l, s.reals (s.ints 352+i)=mask U (ys i)) :
    ∃ t c, Executes xs tape row s t c ∧ c≤(80*m+320)*l+8 ∧
      (t.ints 360=1 ↔ s.ints 360=1 ∨ ∃ i, witness D w U x (ys i)) ∧ Frame s t l ∧ t.ints 363=0 := by
  induction l generalizing s with
  | zero =>
    exact ⟨s,8,.untilDone (g:=.zero 363) ctr,by simp,by simp,⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ _ _ _=>rfl,fun _ _=>rfl⟩,ctr⟩
  | succ l ih =>
    let a := setI s 363 l
    have ah : Data a D w U x := ⟨h.count,h.row,h.node,h.fix,h.factor,h.values,h.members,h.mem,h.scale⟩
    have dec_ : Executes xs tape (.prim (.dec 363) rfl) s a 8 := by
      apply Executes.prim; simp [a,setI,place,Machine.step,ctr]
    obtain ⟨b,cb,run,cap,ok,f,b363⟩ := oneExec xs tape a D w U x (ys 0) ah rad member
      (by simpa [a,setI,realReg,write] using radii 0) (by simpa [a,setI,realReg,write] using masks 0)
    have b342 : b.ints 342=s.ints 342+1 := f.radius
    have b352 : b.ints 352=s.ints 352+1 := f.candidate
    have br (i : Fin l) : b.reals (b.ints 342+i)=D x (ys i.succ) := by
      rw [b342,f.memory _ (by omega)]; simpa +arith [a,setI] using radii i.succ
    have bm (i : Fin l) : b.reals (b.ints 352+i)=mask U (ys i.succ) := by
      rw [b352,f.memory _ (by omega)]; simpa +arith [a,setI] using masks i.succ
    obtain ⟨t,c,tail,tc,yes,ft,zt⟩ := ih b (fun i=>ys i.succ) (ah.next f)
      (by omega) (by omega) (by simpa [a,setI,write] using b363) br bm
    have nz : ¬(Guard.zero 363).holds s := by change s.ints 363≠0; omega
    refine ⟨t,8+(8+cb)+8+c,Executes.untilIter nz (dec_.seq run) tail,?_,?_,
      ⟨⟨ft.samples.trans f.samples,ft.coins.trans f.coins,ft.inputPos.trans f.inputPos,ft.output.trans f.output⟩,?_,?_,?_,?_⟩,zt⟩
    · rw [Nat.mul_succ]; omega
    · rw [yes,ok,Fin.exists_fin_succ]
      exact or_assoc
    · rw [ft.radius,b342]; omega
    · rw [ft.candidate,b352]; omega
    · intro j hj nj nj'; rw [ft.stable j hj nj nj',f.stable j hj nj nj']; simp [a,setI,write,nj']
    · intro j hj; exact (ft.memory j hj).trans (f.memory j hj)

end SeparatedGMM.MachineAnnulusRow
