import SeparatedGMM.MachineGaussianBatch
import SeparatedGMM.Annulus

/-! An exact machine scan of the ball of radius r and the ball of radius 2r.
The node is a zero/one mask indexed in the same order as the distance row. -/
namespace SeparatedGMM.MachineAnnulusScan
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open scoped BigOperators

/-- 340,341 are the row and mask cursors. 342,343 point to the two thresholds.
344,345,346 point to cells 0,1,2 for total, inner and double-ball counts. -/
structure Layout (s : State) : Prop where
  row : 3 ≤ s.ints 340
  mask : 3 ≤ s.ints 341
  r : 3 ≤ s.ints 342
  rr : 3 ≤ s.ints 343
  a : s.ints 344 = 0
  b : s.ints 345 = 1
  c : s.ints 346 = 2

def addIf (radius acc : ℕ) := Stmt.branch (.le 340 radius)
  (.prim (.add acc acc 341) rfl) .skip

private noncomputable def filtered (s : State) (radius acc : ℕ) : State :=
  if realReg s 340 ≤ realReg s radius then setR s acc (realReg s acc + realReg s 341) else s

private theorem filteredExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (r acc : ℕ) :
    Executes xs tape (addIf r acc) s (filtered s r acc) 16 := by
  by_cases test : realReg s 340 ≤ realReg s r
  · rw [filtered,if_pos test]
    exact .yes (g:=.le 340 r) (s:=s) test (.prim rfl)
  · rw [filtered,if_neg test]
    exact .no (g:=.le 340 r) (s:=s) test (.skip s)

@[simp] private theorem filtered_ints (s : State) (r a : ℕ) : (filtered s r a).ints = s.ints := by
  unfold filtered; split <;> rfl

private theorem filtered_value (s : State) (r a : ℕ) :
    (filtered s r a).reals (s.ints a)=realReg s a+
      (if realReg s 340 ≤ realReg s r then realReg s 341 else 0) := by
  unfold filtered; split <;> simp_all [setR,write,realReg]

private theorem filtered_keep (s : State) (r a j : ℕ) (ne : j≠s.ints a) :
    (filtered s r a).reals j=s.reals j := by
  unfold filtered; split <;> simp [setR,write,ne]

structure IO (s t : State) : Prop where
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  inputPos : t.inputPos=s.inputPos
  output : t.outputRev=s.outputRev

theorem IO.trans {s t u : State} (h : IO s t) (k : IO t u) : IO s u :=
  ⟨k.samples.trans h.samples,k.coins.trans h.coins,k.inputPos.trans h.inputPos,k.output.trans h.output⟩

private theorem filtered_io (s : State) (r a : ℕ) : IO s (filtered s r a) := by
  unfold filtered; split <;> exact ⟨rfl,rfl,rfl,rfl⟩

def body := Stmt.seq (.prim (.add 344 344 341) rfl)
  (.seq (addIf 342 345) (.seq (addIf 343 346) (assignments [.inc 340,.inc 341])))
def scan := countdown 347 body

structure Frame (s t : State) (m : ℕ) : Prop extends IO s t where
  row : t.ints 340=s.ints 340+m
  mask : t.ints 341=s.ints 341+m
  ints : ∀ j, j≠340 → j≠341 → j≠347 → t.ints j=s.ints j
  memory : ∀ j, 3≤j → t.reals j=s.reals j

def term (s : State) (i : ℕ) := s.reals (s.ints 341+i)
noncomputable def ball (s : State) (r i : ℕ) := if s.reals (s.ints 340+i) ≤ realReg s r then term s i else 0

private theorem bodyExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (h : Layout s) :
    ∃ t, Executes xs tape body s t 56 ∧ Frame s t 1 ∧ t.ints 347=s.ints 347 ∧
      t.reals 0=s.reals 0+term s 0 ∧ t.reals 1=s.reals 1+ball s 342 0 ∧
      t.reals 2=s.reals 2+ball s 343 0 := by
  let a := setR s 344 (realReg s 344+realReg s 341)
  let b := filtered a 342 345
  let c := filtered b 343 346
  let t := assigned c [.inc 340,.inc 341]
  have add_ : Executes xs tape (.prim (.add 344 344 341) rfl) s a 8 := .prim rfl
  have exec := add_.seq ((filteredExec xs tape a 342 345).seq
    ((filteredExec xs tape b 343 346).seq (assignmentsExec xs tape [.inc 340,.inc 341] c)))
  have ai : a.ints=s.ints := rfl
  have bi : b.ints=s.ints := (filtered_ints a _ _).trans ai
  have ci : c.ints=s.ints := (filtered_ints b _ _).trans bi
  have ti (j : ℕ) (p : j≠340) (q : j≠341) : t.ints j=s.ints j := by
    simp [t,assigned,Assignment.act,setI,write,p,q,ci]
  have ar (j : ℕ) (hj : j≠0) : a.reals j=s.reals j := by simp [a,setR,write,h.a,hj]
  have br (j : ℕ) (hj : j≠1) : b.reals j=a.reals j :=
    filtered_keep a _ _ j (by simpa [ai,h.b] using hj)
  have cr (j : ℕ) (hj : j≠2) : c.reals j=b.reals j :=
    filtered_keep b _ _ j (by simpa [bi,h.c] using hj)
  have aio : IO s a := ⟨rfl,rfl,rfl,rfl⟩
  have cio := (aio.trans (filtered_io a 342 345)).trans (filtered_io b 343 346)
  have ma := h.mask
  have ro := h.row
  have rr := h.rr
  have r := h.r
  refine ⟨t,exec,⟨⟨cio.samples,cio.coins,cio.inputPos,cio.output⟩,?_,?_,fun j p q _=>ti j p q,?_⟩,ti _ (by decide) (by decide),?_,?_,?_⟩
  · simp [t,assigned,Assignment.act,setI,write,ci]
  · simp [t,assigned,Assignment.act,setI,write,ci]
  · intro j hj; exact (cr j (by omega)).trans ((br j (by omega)).trans (ar j (by omega)))
  · change c.reals 0=_
    rw [cr _ (by decide),br _ (by decide)]
    simp [a,setR,write,realReg,h.a,term]
  · change c.reals 1=_
    rw [cr _ (by decide),←h.b,←ai,show b=filtered a 342 345 by rfl,filtered_value]
    simp [ai,realReg,h.b,ar 1 (by decide),ar _ (by omega : s.ints 340≠0),
      ar _ (by omega : s.ints 341≠0),ar _ (by omega : s.ints 342≠0),ball,term]
  · change c.reals 2=_
    rw [←h.c,←bi,show c=filtered b 343 346 by rfl,filtered_value]
    simp [bi,realReg,h.c,br 2 (by decide),ar 2 (by decide),br _ (by omega : s.ints 340≠1),
      br _ (by omega : s.ints 341≠1),br _ (by omega : s.ints 343≠1),ar _ (by omega : s.ints 340≠0),
      ar _ (by omega : s.ints 341≠0),ar _ (by omega : s.ints 343≠0),ball,term]

theorem layoutNext {s t : State} {m : ℕ} (h : Layout s) (f : Frame s t m) : Layout t := by
  refine ⟨by rw [f.row]; exact h.row.trans (Nat.le_add_right ..),
    by rw [f.mask]; exact h.mask.trans (Nat.le_add_right ..),?_,?_,?_,?_,?_⟩
  all_goals rw [f.ints _ (by decide) (by decide) (by decide)]
  all_goals first | exact h.r | exact h.rr | exact h.a | exact h.b | exact h.c

private theorem termNext {s t : State} (h : Layout s) (f : Frame s t 1) (i : ℕ) :
    term t i=term s (i+1) := by
  simp only [term,f.mask]
  rw [f.memory _ (h.mask.trans (by omega))]
  simp +arith

private theorem ballNext {s t : State} (h : Layout s) (f : Frame s t 1) (r i : ℕ)
    (hr : r=342 ∨ r=343) : ball t r i=ball s r (i+1) := by
  have rh : 3≤s.ints r := hr.elim (fun e=>e ▸ h.r) (fun e=>e ▸ h.rr)
  simp only [ball,realReg,termNext h f,f.row,f.ints r (by omega) (by omega) (by omega)]
  rw [f.memory _ (h.row.trans (by omega)),f.memory _ rh]
  simp +arith

/-- All three counts are accumulated in one pass, with the same exact charge
for points strictly inside, at either boundary or beyond both balls. -/
theorem scanExec {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State) (h : Layout s)
    (hm : s.ints 347=m) :
    ∃ t, Executes xs tape scan s t (80*m+8) ∧ Frame s t m ∧ t.ints 347=0 ∧
      t.reals 0=s.reals 0+∑ i : Fin m, term s i ∧
      t.reals 1=s.reals 1+∑ i : Fin m, ball s 342 i ∧
      t.reals 2=s.reals 2+∑ i : Fin m, ball s 343 i := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 347) hm,⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ _ _ _=>rfl,fun _ _=>rfl⟩,hm,by simp,by simp,by simp⟩
  | succ m ih =>
    let a := setI s 347 m
    have ai (j : ℕ) (hj : j≠347) : a.ints j=s.ints j := by simp [a,setI,write,hj]
    have ah : Layout a := by
      obtain ⟨u,v,w,x,y,z,zz⟩ := h
      constructor <;> simpa [ai]
    have aa : Executes xs tape (.prim (.dec 347) rfl) s a 8 := by
      apply Executes.prim; simp [a,step,place,setI,hm]
    obtain ⟨b,ex,fb,b347,b0,b1,b2⟩ := bodyExec xs tape a ah
    obtain ⟨t,ht,ft,z,t0,t1,t2⟩ := ih b (layoutNext ah fb) (by simpa [a,setI,write] using b347)
    have nz : ¬(Guard.zero 347).holds s := by change s.ints 347≠0; omega
    have at_ (i : ℕ) : term a i = term s i := by simp [term,a,setI,write]
    have ab (r i : ℕ) (hr : r≠347) : ball a r i=ball s r i := by simp [ball,realReg,term,a,setI,write,hr]
    refine ⟨t,?_,⟨⟨ft.samples.trans fb.samples,ft.coins.trans fb.coins,ft.inputPos.trans fb.inputPos,ft.output.trans fb.output⟩,?_,?_,?_,?_⟩,z,?_,?_,?_⟩
    · convert Executes.untilIter nz (aa.seq ex) ht using 1; omega
    · rw [ft.row,fb.row,ai _ (by decide)]; omega
    · rw [ft.mask,fb.mask,ai _ (by decide)]; omega
    · intro j p q r; exact (ft.ints j p q r).trans ((fb.ints j p q r).trans (ai j r))
    · intro j hj; exact (ft.memory j hj).trans (fb.memory j hj)
    · rw [t0,b0,Fin.sum_univ_succ]
      simp only [termNext ah fb,at_, Fin.val_succ, Fin.val_zero,add_assoc]; rfl
    · rw [t1,b1,Fin.sum_univ_succ]
      simp [ballNext ah fb 342 _ (Or.inl rfl), ab 342 _ (by decide),Fin.val_succ,add_assoc]; rfl
    · rw [t2,b2,Fin.sum_univ_succ]
      simp [ballNext ah fb 343 _ (Or.inr rfl), ab 343 _ (by decide),Fin.val_succ,add_assoc]; rfl

end SeparatedGMM.MachineAnnulusScan
