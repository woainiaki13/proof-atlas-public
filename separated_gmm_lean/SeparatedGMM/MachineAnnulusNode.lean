import SeparatedGMM.MachineAnnulusRow
import SeparatedGMM.MachineAnnulusBit

/-! Full cubic-time rejection of a candidate node from its membership mask
and the ordinary row-major observation distance matrix. This program is fixed
independently of the number of observations and the node. -/
namespace SeparatedGMM.MachineAnnulusNode
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusScan MachineAnnulusWitness MachineAnnulusPair
open scoped BigOperators

def bindRow : List Assignment := [.copy 342 358,.copy 352 357,.copy 351 359,.copy 363 356]
def nextRow : List Assignment := [.copy 358 342,.inc 359]
def body := Stmt.seq (assignments bindRow) (.seq MachineAnnulusRow.row (assignments nextRow))
def rows := countdown 362 body
def setup : List Assignment := [.copy 359 357,.copy 362 356,.const 360 0]
def command := Stmt.seq (assignments setup) rows

structure Data {m : ℕ} (s : State) (w : ℕ) (U : Finset (Fin m)) : Prop where
  count : s.ints 356=m
  node : 8≤s.ints 357
  factor : 8≤s.ints 353
  members : ∀ i : Fin m, s.reals (s.ints 357+i)=mask U i
  scale : realReg s 353 = 3*(w:ℝ)

structure Frame (s t : State) (l m : ℕ) : Prop extends MachineAnnulusScan.IO s t where
  row : t.ints 358 = s.ints 358+l*m
  member : t.ints 359=s.ints 359+l
  stable : ∀ j, (j=353 ∨ 356≤j ∨ j<340) →
    j≠358 → j≠359 → j≠360 → j≠362 → j≠363 → t.ints j=s.ints j
  memory : ∀ j, 8≤j → t.reals j=s.reals j

theorem Data.next {m} {s t : State} {w U} {l} (h : Data (m:=m) s w U) (f : Frame s t l m) : Data t w U := by
  have si (j : ℕ) (hj : j∈([353,356,357]:List ℕ)) : t.ints j=s.ints j := by
    simp at hj; apply f.stable <;> omega
  refine ⟨(si 356 (by decide)).trans h.count, by simpa [si 357 (by decide)] using h.node,
    by simpa [si 353 (by decide)] using h.factor,?_,?_⟩
  · intro i; rw [si 357 (by decide),f.memory _ (h.node.trans (Nat.le_add_right ..)),h.members]
  · simpa [realReg,si 353 (by decide),f.memory _ h.factor] using h.scale

def rowBudget (m : ℕ) := (80*m+320)*m+80

private theorem bodyExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (D : Fin m → Fin m → ℝ)
    (w : ℕ) (U : Finset (Fin m)) (x : Fin m) (h : Data s w U) (rp : 8≤s.ints 358) (mp : 8≤s.ints 359)
    (row : ∀ i : Fin m, s.reals (s.ints 358+i)=D x i) (mx : realReg s 359=mask U x) :
    ∃ t c, Executes xs tape body s t c ∧ c+24≤rowBudget m ∧
      (t.ints 360=1 ↔ s.ints 360=1 ∨ ∃ y, witness D w U x y) ∧
      Frame s t 1 m ∧ t.ints 362=s.ints 362 := by
  let a := assigned s bindRow
  have ra : MachineAnnulusRow.Data a D w U x := ⟨h.count,rp,h.node,mp,h.factor,row,h.members,mx,h.scale⟩
  obtain ⟨b,c,hb,cap,ok,fr,_⟩ := MachineAnnulusRow.rowExec xs tape a D w U x id ra rp h.node h.count row h.members
  let t := assigned b nextRow
  have ai (j : ℕ) (hj : j∉([342,351,352,363]:List ℕ)) : a.ints j=s.ints j := by
    simp at hj; obtain ⟨v,z,r,u⟩:=hj
    simp [a,bindRow,assigned,Assignment.act,setI,write,v,z,r,u]
  have keep (j : ℕ) (hj : j=353 ∨ 356≤j ∨ j<340) (ne1 : j≠358) (ne2 : j≠359) (ne3 : j≠360) (ne4 : j≠363) :
      t.ints j=s.ints j := by
    change write (write b.ints 358 (b.ints 342)) 359 (b.ints 359+1) j=_
    simp only [write,if_neg ne2,if_neg ne1]
    rw [fr.stable j (by omega) ne3 ne4,ai _ (by simp; omega)]
  refine ⟨t,32+(c+16),(assignmentsExec xs tape bindRow s).seq (hb.seq (assignmentsExec xs tape nextRow b)),
    by unfold rowBudget; omega,ok,⟨⟨fr.samples,fr.coins,fr.inputPos,fr.output⟩,?_,?_,
      fun j hj p q r _ u=>keep j hj p q r u,fr.memory⟩,
      keep 362 (by omega) (by decide) (by decide) (by decide) (by decide)⟩
  · change b.ints 342=s.ints 358+1*m
    simpa only [one_mul] using fr.radius
  · change b.ints 359+1=s.ints 359+1
    rw [fr.stable 359 (by omega) (by decide) (by decide),ai 359 (by decide)]

private theorem rowsExec {d n m l} (xs : List Bool) (tape : Tape d n) (s : State) (D : Fin m → Fin m → ℝ)
    (w : ℕ) (U : Finset (Fin m)) (xx : Fin l → Fin m) (h : Data s w U) (rp : 8≤s.ints 358) (mp : 8≤s.ints 359)
    (cnt : s.ints 362=l)
    (matrix : ∀ (i : Fin l) (j : Fin m), s.reals (s.ints 358+i.val*m+j)=D (xx i) j)
    (membership : ∀ i : Fin l, s.reals (s.ints 359+i)=mask U (xx i)) :
    ∃ t c, Executes xs tape rows s t c ∧ c≤rowBudget m*l+8 ∧
      (t.ints 360=1 ↔ s.ints 360=1 ∨ ∃ i y, witness D w U (xx i) y) ∧ Frame s t l m ∧ t.ints 362=0 := by
  induction l generalizing s with
  | zero => exact ⟨s,8,.untilDone (g:=.zero 362) cnt,by simp,by simp,⟨⟨rfl,rfl,rfl,rfl⟩,by simp,rfl,
      fun _ _ _ _ _ _ _=>rfl,fun _ _=>rfl⟩,cnt⟩
  | succ l ih =>
    let a := setI s 362 l
    have ah : Data a w U := ⟨h.count,h.node,h.factor,h.members,h.scale⟩
    have dec_ : Executes xs tape (.prim (.dec 362) rfl) s a 8 := by
      apply Executes.prim; simp [a,Machine.step,place,setI,cnt]
    obtain ⟨b,cb,run,cap,ok,fb,b362⟩ := bodyExec xs tape a D w U (xx 0) ah rp mp
      (fun j=>by simpa [a,setI,write] using matrix 0 j) (by simpa [realReg,a,setI,write] using membership 0)
    have b358 : b.ints 358=s.ints 358+m := by simpa [a,setI,write] using fb.row
    have b359 : b.ints 359=s.ints 359+1 := fb.member
    have mat (i : Fin l) (j : Fin m) : b.reals (b.ints 358+i.val*m+j)=D (xx i.succ) j := by
      rw [b358,fb.memory _ (by omega)]
      simpa +arith [a,setI,Nat.add_mul] using matrix i.succ j
    have mem (i : Fin l) : b.reals (b.ints 359+i)=mask U (xx i.succ) := by
      rw [b359,fb.memory _ (by omega)]
      simpa +arith [a,setI] using membership i.succ
    obtain ⟨t,c,tail,tc,yes,ft,zt⟩ := ih b (fun i=>xx i.succ) (ah.next fb) (by omega) (by omega)
      (by simpa [a,setI,write] using b362) mat mem
    have nz : ¬(Guard.zero 362).holds s := by change s.ints 362≠0; omega
    refine ⟨t,8+(8+cb)+8+c,Executes.untilIter nz (dec_.seq run) tail,?_,?_,
      ⟨⟨ft.samples.trans fb.samples,ft.coins.trans fb.coins,ft.inputPos.trans fb.inputPos,ft.output.trans fb.output⟩,
        ?_,?_,?_,?_⟩,zt⟩
    · rw [Nat.mul_succ]; omega
    · rw [yes,ok,Fin.exists_fin_succ]; exact or_assoc
    · rw [ft.row,b358,Nat.succ_mul]; omega
    · rw [ft.member,b359]; omega
    · intro j hj p q rr z v
      rw [ft.stable j hj p q rr z v,fb.stable j hj p q rr z v]; simp [a,setI,write,z]
    · intro j hj; exact (ft.memory j hj).trans (fb.memory j hj)

/-- The returned natural flag is one exactly for a rejected node, including
the empty node and boundary ties. The only input cells are the empirical
distance matrix, the membership mask and the public weight factor. -/
theorem rejectFrameExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (D : Fin m → Fin m → ℝ)
    (w : ℕ) (U : Finset (Fin m)) (h : Data s w U) (rp : 8≤s.ints 358)
    (matrix : ∀ i j : Fin m, s.reals (s.ints 358+i.val*m+j)=D i j) :
    ∃ t c, Executes xs tape command s t c ∧ c≤rowBudget m*m+32 ∧
      (t.ints 360=1 ↔ Annulus.rejected D w U) ∧
      (∀ j, 8≤j → t.reals j=s.reals j) ∧ MachineAnnulusScan.IO s t ∧
      (∀ j, j<340 ∨ 363<j → t.ints j=s.ints j) ∧ t.ints 360≤1 := by
  let a := assigned s setup
  have ah : Data a w U := ⟨h.count,h.node,h.factor,h.members,h.scale⟩
  obtain ⟨t,c,run,cap,ok,f,_⟩ := rowsExec xs tape a D w U id ah rp h.node h.count matrix h.members
  refine ⟨t,24+c,(assignmentsExec xs tape setup s).seq run,by omega,?_,f.memory,
    ⟨f.samples,f.coins,f.inputPos,f.output⟩,?_,MachineAnnulusBit.preserves run (by decide) (show a.ints 360≤1 from Nat.zero_le 1)⟩
  · rw [ok,rejected_iff]; simp [a,setup,assigned,Assignment.act,setI,write]
  · intro j hj
    rw [f.stable j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [a,setup,assigned,Assignment.act,setI,write,show j≠359 by omega,show j≠362 by omega,show j≠360 by omega]

theorem rejectExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (D : Fin m → Fin m → ℝ)
    (w : ℕ) (U : Finset (Fin m)) (h : Data s w U) (rp : 8≤s.ints 358)
    (matrix : ∀ i j : Fin m, s.reals (s.ints 358+i.val*m+j)=D i j) :
    ∃ t c, Executes xs tape command s t c ∧ c≤rowBudget m*m+32 ∧
      (t.ints 360=1 ↔ Annulus.rejected D w U) ∧
      (∀ j, 8≤j → t.reals j=s.reals j) ∧ MachineAnnulusScan.IO s t := by
  obtain ⟨t,c,ex,cap,ok,mem,io,_⟩ := rejectFrameExec xs tape s D w U h rp matrix
  exact ⟨t,c,ex,cap,ok,mem,io⟩

end SeparatedGMM.MachineAnnulusNode
