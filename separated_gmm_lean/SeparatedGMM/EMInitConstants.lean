import SeparatedGMM.EMInitPointers

namespace SeparatedGMM.EMInitConstants
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl EMInitControl
variable {d n : ℕ}
def ops : List Block := [EMInitPointers.install (List.range 23),.op (.literal 0 0),.op (.literal 1 1),
  .op (.literal 16 2),.op (.literal 2 0),addCount .batch 2,.op (.literal 3 0),addCount .dim 3,
  .op (.requirePos 2),.op (.requirePos 3)]

structure Ready (s t : State) (N d : ℕ) : Prop where
  fixedP : Fixed t
  zero : readR t 0=0
  one : readR t 1=1
  two : readR t 16=2
  samples : readR t 2=N
  dim : readR t 3=d
  low : ∀ j,j<180 → t.ints j=s.ints j
  mem : ∀ j,2<j → j≠3 → j≠16 → t.reals j=s.reals j

theorem execute (xs : List Bool) (tape : Tape d n) (dep N : ℕ) (s : State)
    (ni : s.ints Bound.batch.reg=N) (di : s.ints 0=d) (hn : 0<N) (hd : 0<d) :
    ∃ t,Runs xs tape (many ops) dep s t ∧ Ready s t N d := by
  obtain ⟨a,ea,af,ai,ar⟩ := EMInitPointers.installExec xs tape dep s (List.range 23)
  have f : Fixed a := fun i hi => af i (List.mem_range.mpr (by omega))
  have al (j : ℕ) (hj : j<180) : a.ints j=s.ints j := ai j (fun i _ => by unfold ptr; omega)
  let b := storeR a 0 0
  let c := storeR b 1 1
  let e := storeR c 16 2
  let u := storeR e 2 0
  have uf : Fixed u := f
  have u0 : readR u 0=0 := by simp [u,e,c,b,f 0 (by decide),f 1 (by decide),f 2 (by decide),f 16 (by decide)]
  have u1 : readR u 1=1 := by simp [u,e,c,b,f 0 (by decide),f 1 (by decide),f 2 (by decide),f 16 (by decide)]
  have u2 : readR u 2=0 := by simp [u,e,c,b]
  have u16 : readR u 16=2 := by simp [u,e,c,b,f 2 (by decide),f 16 (by decide)]
  have ur (j : ℕ) (h : 2<j) (h16 : j≠16) : u.reals j=s.reals j := by
    simp [u,e,c,b,storeR,setR,write,f 0 (by decide),f 1 (by decide),f 2 (by decide),f 16 (by decide),h16,
      show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,ar]
  obtain ⟨v,ev,v2,vi,vr⟩ := additions xs tape u dep 2 N .batch (by decide) (by decide) uf u1
    ((al _ (by decide)).trans ni)
  rw [u2,zero_add] at v2
  have vf : Fixed v := fun i hi => (vi _ (ptr_ne_counter i dep)).trans (uf i hi)
  have rv (i : ℕ) (hi : i≤22) (h2 : i≠2) : readR v i=readR u i := by
    change v.reals (v.ints (ptr i))=u.reals (u.ints (ptr i)); rw [vf i hi,uf i hi,vr i h2]
  let w := storeR v 3 0
  have wf : Fixed w := vf
  have w3 : readR w 3=0 := by simp [w]
  have rwv (i : ℕ) (hi : i≤22) (h3 : i≠3) : readR w i=readR v i := by simp [w,vf i hi,vf 3 (by decide),h3]
  have zeroCtr (j : ℕ) (h : j<180) : j≠counter dep := by unfold counter; omega
  have wl (j : ℕ) (h : j<180) : w.ints j=s.ints j := (vi j (zeroCtr _ h)).trans (al j h)
  obtain ⟨x,ex,x3,xi,xr⟩ := additions xs tape w dep 3 d .dim (by decide) (by decide) wf
    ((rwv 1 (by decide) (by decide)).trans ((rv 1 (by decide) (by decide)).trans u1))
    ((wl 0 (by decide)).trans di)
  rw [w3,zero_add] at x3
  have xf : Fixed x := fun i hi => (xi _ (ptr_ne_counter i dep)).trans (wf i hi)
  have xrv (i : ℕ) (hi : i≤22) (h3 : i≠3) : readR x i=readR v i := by
    change x.reals (x.ints (ptr i))=v.reals (v.ints (ptr i))
    rw [xf i hi,vf i hi,xr _ h3]
    change write v.reals (v.ints (ptr 3)) _ i=_; rw [vf 3 (by decide),write,if_neg h3]
  have x0 := (xrv 0 (by decide) (by decide)).trans ((rv 0 (by decide) (by decide)).trans u0)
  have x1 := (xrv 1 (by decide) (by decide)).trans ((rv 1 (by decide) (by decide)).trans u1)
  have x16 := (xrv 16 (by decide) (by decide)).trans ((rv 16 (by decide) (by decide)).trans u16)
  have x2 := (xrv 2 (by decide) (by decide)).trans v2
  let y := place x 1
  let t := place y 1
  have g2 := requires (xs:=xs) (tape:=tape) x dep 2 x0 (by rw [x2]; exact_mod_cast hn)
  have g3 := requires (xs:=xs) (tape:=tape) y dep 3 x0 (by change 0<readR x 3; rw [x3]; exact_mod_cast hd)
  have runB : Runs xs tape (.op (.literal 0 0)) dep a b := by simpa [b] using runsLit (xs:=xs) (tape:=tape) a 0 dep 0
  have runC : Runs xs tape (.op (.literal 1 1)) dep b c := by simpa [c] using runsLit (xs:=xs) (tape:=tape) b 1 dep 1
  have runE : Runs xs tape (.op (.literal 16 2)) dep c e := by simpa [e] using runsLit (xs:=xs) (tape:=tape) c 16 dep 2
  have runU : Runs xs tape (.op (.literal 2 0)) dep e u := by simpa [u] using runsLit (xs:=xs) (tape:=tape) e 2 dep 0
  have runW : Runs xs tape (.op (.literal 3 0)) dep v w := by simpa [w] using runsLit (xs:=xs) (tape:=tape) v 3 dep 0
  refine ⟨t,ea.seq (runB.seq (runC.seq (runE.seq (runU.seq (ev.seq (runW.seq (ex.seq
    (g2.seq (g3.seq (Runs.done t dep)))))))))),xf,x0,x1,x16,x2,x3,?_,?_⟩
  · intro j h; exact (xi j (zeroCtr _ h)).trans (wl j h)
  · intro j h h3 h16; change x.reals j=_
    rw [xr _ h3]; change write v.reals (v.ints (ptr 3)) _ j=_; rw [vf 3 (by decide),write,if_neg h3,vr _ (by omega),ur _ h h16]

end SeparatedGMM.EMInitConstants
