import SeparatedGMM.EMInitControl

/-! Allocate the validator's three real scratch cells immediately after the
candidate array. The output base may be any address. -/
namespace SeparatedGMM.EMValidationLayout
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl EMInitControl
variable {d n : ℕ}
def ops : List Block := [.op (.fromPublic 45 9),.op (.move 0 45),advanceRows 0,.op (.move 1 0),
  .op (.bump 1),.op (.move 21 1),.op (.bump 21),.op (.literal 0 0),.op (.literal 1 1),.op (.literal 21 0)]
structure Ready (s t : State) (p e : ℕ) : Prop where
  pc : t.ints (ptr 45)=p
  zptr : t.ints (ptr 0)=e
  optr : t.ints (ptr 1)=e+1
  mptr : t.ints (ptr 21)=e+2
  zero : readR t 0=0
  one : readR t 1=1
  mass : readR t 21=0
  low : ∀ j,j<180 → t.ints j=s.ints j
  mem : ∀ j,j<e → t.reals j=s.reals j

theorem prepare (xs : List Bool) (tape : Tape d n) (dep k p : ℕ) (s : State)
    (di : s.ints 0=d) (ki : s.ints 1=k) (base : s.ints 9=p) :
    ∃ t,Runs xs tape (many ops) dep s t ∧ Ready s t p (p+k*(d+2)) := by
  let a := setI s (ptr 45) (s.ints 9)
  let b := move a 0 45
  let endp := p+k*(d+2)
  have nPtr (l v : ℕ) (hl : l<180) : l≠ptr v := by unfold ptr; omega
  have nCtr (l v : ℕ) (hl : l<180) : l≠counter v := by unfold counter; omega
  have bl (j : ℕ) (hj : j<180) : b.ints j=s.ints j := by
    simp [b,a,move,setI,write,nPtr j 0 hj,nPtr j 45 hj]
  obtain ⟨c,ec,cp,ci,cr⟩ := rows xs tape b dep 0 k ((bl 0 (by decide)).trans di) ((bl 1 (by decide)).trans ki)
  have c0 : c.ints (ptr 0)=endp := by simpa [endp,b,a,move,setI,write,base] using cp
  have c45 : c.ints (ptr 45)=p := by
    rw [ci _ (by decide) (ptr_ne_counter 45 dep) (ptr_ne_counter 45 (dep+1))]
    simp [b,a,move,setI,write,show ptr 45≠ptr 0 by decide,base]
  let u := move c 1 0
  let v := bump u 1
  let w := move v 21 1
  let x := bump w 21
  let y := storeR x 0 0
  let z := storeR y 1 1
  let t := storeR z 21 0
  have x0 : x.ints (ptr 0)=endp := by simp [x,w,v,u,bump,move,setI,write,ptr,c0,show c.ints (180+2*0)=endp from c0]
  have x1 : x.ints (ptr 1)=endp+1 := by simp [x,w,v,u,bump,move,setI,write,ptr,show c.ints (180+2*0)=endp from c0]
  have x21 : x.ints (ptr 21)=endp+2 := by simp [x,w,v,u,bump,move,setI,write,ptr,show c.ints (180+2*0)=endp from c0]
  have x45 : x.ints (ptr 45)=p := by simp [x,w,v,u,bump,move,setI,write,ptr,show c.ints (180+2*45)=p from c45]
  have lit0 : Runs xs tape (.op (.literal 0 0)) dep x y := by simpa [y] using runsLit (xs:=xs) (tape:=tape) x 0 dep 0
  have lit1 : Runs xs tape (.op (.literal 1 1)) dep y z := by simpa [z] using runsLit (xs:=xs) (tape:=tape) y 1 dep 1
  have lit21 : Runs xs tape (.op (.literal 21 0)) dep z t := by simpa [t] using runsLit (xs:=xs) (tape:=tape) z 21 dep 0
  have ea : Runs xs tape (.op (.fromPublic 45 9)) dep s a := ⟨8,.prim rfl⟩
  refine ⟨t,ea.seq ((runsMove a 0 45 dep).seq (ec.seq ((runsMove c 1 0 dep).seq ((runsBump u 1 dep).seq
    ((runsMove v 21 1 dep).seq ((runsBump w 21 dep).seq (lit0.seq (lit1.seq (lit21.seq (Runs.done t dep)))))))))),
    x45,x0,x1,x21,?_,?_,?_,?_,?_⟩
  · simp [t,z,y,x21,x1,x0]
  · simp [t,z,y,x21,x1,x0]
  · simp [t]
  · intro j hj
    change x.ints j=_
    simp [x,w,v,u,bump,move,setI,write,nPtr j 1 hj,nPtr j 21 hj,
      ci j (nPtr j 0 hj) (nCtr j _ hj) (nCtr j _ hj),bl j hj]
  · intro j hj
    change j<endp at hj
    simp [t,z,y,storeR,setR,write,x21,x1,x0,show j≠endp by omega,show j≠endp+1 by omega,show j≠endp+2 by omega]
    exact congrFun cr j

end SeparatedGMM.EMValidationLayout
