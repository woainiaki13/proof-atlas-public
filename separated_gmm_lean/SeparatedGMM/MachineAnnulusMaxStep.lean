import SeparatedGMM.MachineAnnulusMaximal
import SeparatedGMM.MachineNatural

/-! Compare one candidate in the maximal-node scan. The mask cursor advances
by a public row width using the machine's primitive integer arithmetic. -/
namespace SeparatedGMM.MachineAnnulusMaxStep
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusScan

def selectBest := Stmt.branch (.le 393 394) .skip
  (.seq (.prim (.copy 394 393) rfl) (.prim (.icopy 396 395) rfl))
def next : List Assignment := [.inc 391,.inc 392,.inc 395]
def body := Stmt.seq (.prim (.mul 393 390 391) rfl) (.seq (.prim (.mul 393 393 392) rfl)
  (.seq selectBest (.seq (MachineNatural.add 390 399 398) (assignments next))))

structure Layout (s : State) : Prop where
  member : 8≤s.ints 390
  passed : 8≤s.ints 391
  card : 8≤s.ints 392
  scratch : s.ints 393=0
  best : s.ints 394=1

def key (s : State) := realReg s 390*realReg s 391*realReg s 392

structure Frame (s t : State) : Prop extends MachineAnnulusScan.IO s t where
  member : t.ints 390=s.ints 390+s.ints 399
  passed : t.ints 391=s.ints 391+1
  card : t.ints 392=s.ints 392+1
  index : t.ints 395=s.ints 395+1
  regs : ∀ j, j∉([390,391,392,395,396,398]:List ℕ) → t.ints j=s.ints j
  mem : ∀ j, 8≤j → t.reals j=s.reals j

private theorem selectExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t c, Executes xs tape selectBest s t c ∧ c≤32 ∧
      realReg t 394=max (realReg s 394) (realReg s 393) ∧
      t.ints 396=(if realReg s 393≤realReg s 394 then s.ints 396 else s.ints 395) ∧
      (∀ j, j≠396 → t.ints j=s.ints j) ∧ (∀ j, j≠s.ints 394 → t.reals j=s.reals j) ∧
      MachineAnnulusScan.IO s t := by
  by_cases test : realReg s 393≤realReg s 394
  · exact ⟨s,8,.yes (g:=.le 393 394) (s:=s) test (.skip s),by decide,(max_eq_left test).symm,
      by simp [test],fun _ _=>rfl,fun _ _=>rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  · let a := setR s 394 (realReg s 393)
    let t := setI a 396 (a.ints 395)
    have cp : Executes xs tape (.prim (.copy 394 393) rfl) s a 8 := .prim rfl
    have ci : Executes xs tape (.prim (.icopy 396 395) rfl) a t 8 := .prim rfl
    refine ⟨t,32,.no (g:=.le 393 394) (s:=s) test (cp.seq ci),by decide,?_,?_,?_,?_,⟨rfl,rfl,rfl,rfl⟩⟩
    · rw [max_eq_right (lt_of_not_ge test).le]; simp [t,a,setR,setI,realReg,write]
    · simp [t,a,setI,setR,write,test]
    · intro j ne; simp [t,a,setI,setR,write,ne]
    · intro j ne; simp [t,a,setI,setR,write,ne]

theorem stepExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (h : Layout s) :
    ∃ t c, Executes xs tape body s t c ∧ c≤32*s.ints 399+88 ∧ Frame s t ∧
      t.reals 1=max (s.reals 1) (key s) ∧
      t.ints 396=(if key s≤s.reals 1 then s.ints 396 else s.ints 395) := by
  let a := setR s 393 (realReg s 390*realReg s 391)
  let b := setR a 393 (realReg a 393*realReg a 392)
  have mul1 : Executes xs tape (.prim (.mul 393 390 391) rfl) s a 8 := .prim rfl
  have mul2 : Executes xs tape (.prim (.mul 393 393 392) rfl) a b 8 := .prim rfl
  have br (j : ℕ) (hj : j≠0) : b.reals j=s.reals j := by simp [b,a,setR,write,h.scratch,hj]
  have k : realReg b 393=key s := by
    have ch := h.card
    simp [b,a,key,realReg,setR,write,h.scratch,show s.ints 392≠0 by omega]
  have v : realReg b 394=s.reals 1 := by change b.reals (s.ints 394)=_; rw [h.best,br _ (by decide)]
  obtain ⟨z,cz,best,cap,bval,idx,zi,zr,io⟩ := selectExec xs tape b
  obtain ⟨e,move,ptr,ei,ed⟩ := MachineNatural.addExec xs tape 390 399 398 z (by decide)
  let t := assigned e next
  have z399 : z.ints 399=s.ints 399 := zi _ (by decide)
  have ti (j : ℕ) (hj : j∉([391,392,395]:List ℕ)) : t.ints j=e.ints j := by
    simp at hj; obtain ⟨p,q,rr⟩:=hj
    simp [t,next,assigned,Assignment.act,setI,write,p,q,rr]
  have eq (j : ℕ) (hj : j∉([390,396,398]:List ℕ)) : e.ints j=s.ints j := by
    simp at hj; exact (ei _ (by tauto) (by tauto)).trans (zi _ (by tauto))
  have ex := mul1.seq (mul2.seq (best.seq (move.seq (assignmentsExec xs tape next e))))
  rw [z399] at ex
  refine ⟨t,8+(8+(cz+((32*s.ints 399+16)+24))),ex,by omega,⟨⟨ed.2.2.1.trans io.samples,
    ed.2.2.2.1.trans io.coins,ed.2.1.trans io.inputPos,ed.2.2.2.2.trans io.output⟩,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [ti 390 (by decide),ptr,z399,zi _ (by decide)]; rfl
  · change e.ints 391+1=s.ints 391+1; rw [eq 391 (by decide)]
  · change e.ints 392+1=s.ints 392+1; rw [eq 392 (by decide)]
  · change e.ints 395+1=s.ints 395+1; rw [eq 395 (by decide)]
  · intro j hj; simp at hj; exact (ti _ (by simp; tauto)).trans (eq _ (by simp; tauto))
  · intro j hj
    change e.reals j=_; rw [ed.1,zr _ (by change j≠s.ints 394;rw [h.best];omega),br _ (by omega)]
  · change e.reals 1=_
    rw [ed.1]
    have pt := (zi 394 (by decide)).trans (show b.ints 394=1 from h.best)
    rw [k,v] at bval
    simpa only [realReg,pt] using bval
  · rw [ti 396 (by decide),ei 396 (by decide) (by decide),idx,k,v]; rfl

end SeparatedGMM.MachineAnnulusMaxStep
