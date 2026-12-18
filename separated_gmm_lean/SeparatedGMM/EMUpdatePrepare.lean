import SeparatedGMM.EMUpdateControl
import SeparatedGMM.MachineEMLayout

/-! Row prefix, including the mass guard, the saved old scale and new weight. -/
namespace SeparatedGMM.EMUpdatePrepare
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl

def ops : List Block := [MachineEMLayout.scalePointer 49 45,.op (.copy 12 49),command finalizeWeightOps,
  .op (.requirePos 19),.op (.copy 45 19),.op (.bump 45),.op (.bump 46),.op (.literal 17 0)]

structure Ready (s t : State) (dep p m d : ℕ) : Prop where
  ints : IntFrame dep s t
  pc : t.ints (ptr 45)=p+1
  mc : t.ints (ptr 46)=m+1
  scale : readR t 12=s.reals (p+1+d)
  mass : readR t 19=s.reals m/readR s 2
  sum : readR t 17=0
  weight : t.reals p=s.reals m/readR s 2
  memory : ∀ j,j≠12 → j≠17 → j≠19 → j≠p → t.reals j=s.reals j

theorem prepare {d n} (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State) {p m : ℕ}
    (pc : s.ints (ptr 45)=p) (mc : s.ints (ptr 46)=m) (hp : 22<p) (hm : 22<m)
    (f : Fixed s) (hz : readR s 0=0) (N : 0<readR s 2) (A : 0<s.reals m/readR s 2) (hd : s.ints 0=d) :
    ∃ t, Runs xs tape (many ops) dep s t ∧ Ready s t dep p m d := by
  obtain ⟨u,eu,val,ui,ud⟩ := MachineEMLayout.scalePtrExec xs tape s dep 49 45 hd
  rw [pc] at val
  have ui' (v : ℕ) (h : v≠49) : u.ints (ptr v)=s.ints (ptr v) :=
    ui _ (ptr_ne_counter v dep) (by unfold ptr; omega)
  have uf : Fixed u := fun j hj => (ui' j (by omega)).trans (f j hj)
  have u45 := (ui' 45 (by decide)).trans pc
  have u46 := (ui' 46 (by decide)).trans mc
  have u49 : readR u 49=s.reals (p+1+d) := by change u.reals (u.ints (ptr 49))=_; rw [val,ud.1]
  let a := storeR u 12 (readR u 49)
  have ai : a.ints=u.ints := rfl
  have ar (j : ℕ) (hj : j≠12) : a.reals j=s.reals j := by
    change write u.reals (u.ints (ptr 12)) _ j=_; rw [uf 12 (by decide),write,if_neg hj,ud.1]
  have a12 : a.reals 12=s.reals (p+1+d) := by
    change write u.reals (u.ints (ptr 12)) _ 12=_; simp [uf 12 (by decide),write,u49]
  have regular (j : ℕ) (hj : j≤22) (hne : j≠12) : readR a j=readR s j := by
    change a.reals (a.ints (ptr j))=s.reals (s.ints (ptr j)); rw [ai,uf j hj,f j hj,ar j hne]
  obtain ⟨ok,w⟩ := weightSpec a ((regular 0 (by decide) (by decide)).trans hz)
    (by rwa [regular 2 (by decide) (by decide)])
  let b := run a finalizeWeightOps
  have bi : b.ints=u.ints := (sameInts ..).trans ai
  have rb (j : ℕ) (hj : j≠19) : b.reals j=a.reals j := by
    apply runKeeps
    simp [finalizeWeightOps,Scalar.dst,ai,uf 19 (by decide),hj]
  have wm : readR a 46=s.reals m := by change a.reals (a.ints (ptr 46))=_; rw [ai,u46,ar m (by omega)]
  rw [wm,regular 2 (by decide) (by decide)] at w
  have wb : b.reals 19=s.reals m/readR s 2 := by
    change b.reals (b.ints (ptr 19))=_ at w
    rwa [bi,uf 19 (by decide)] at w
  have bz : readR b 0=0 := by
    change b.reals (b.ints (ptr 0))=0
    rw [bi,uf 0 (by decide),rb 0 (by decide),ar 0 (by decide)]
    simpa [readR,realReg,f 0 (by decide)] using hz
  obtain ⟨ce,ee,_⟩ := runExec xs tape finalizeWeightOps a dep ok
  let v := place b 1
  let x := storeR v 45 (readR v 19)
  let y := bump x 45
  let z := bump y 46
  let t := storeR z 17 0
  have xi : x.ints=u.ints := bi
  have rc (j : ℕ) (h45 : j≠ptr 45) (h46 : j≠ptr 46) : t.ints j=u.ints j := by
    simp [t,z,y,storeR,bump,setI,setR,write,h45,h46,xi]
  have pp : t.ints (ptr 45)=p+1 := by simp [t,z,y,storeR,bump,setI,setR,write,show ptr 45≠ptr 46 by decide,xi,u45]
  have mp : t.ints (ptr 46)=m+1 := by simp [t,z,y,storeR,bump,setI,setR,write,show ptr 46≠ptr 45 by decide,xi,u46]
  have cp (j : ℕ) (hj : j≤22) : t.ints (ptr j)=j :=
    (rc _ (by unfold ptr; omega) (by unfold ptr; omega)).trans (uf j hj)
  have zp : z.ints (ptr 17)=17 := cp 17 (by decide)
  have vr : readR v 19=s.reals m/readR s 2 := w
  have xr (j : ℕ) (hn : j≠p) : x.reals j=b.reals j := by
    change write b.reals (b.ints (ptr 45)) _ j=_; rw [bi,u45,write,if_neg hn]
  have tr (j : ℕ) (hn : j≠17) : t.reals j=x.reals j := by
    change write x.reals (z.ints (ptr 17)) _ j=_; rw [zp,write,if_neg hn]
  refine ⟨t,(show Runs xs tape _ dep s u from ⟨_,eu⟩).seq ((runsCopy u 12 49 dep).seq
    ((show Runs xs tape (command finalizeWeightOps) dep a b from ⟨ce,ee⟩).seq
    ((requires b dep 19 bz (by rwa [show readR b 19=_ from w])).seq
    ((runsCopy v 45 19 dep).seq ((runsBump x 45 dep).seq ((runsBump y 46 dep).seq
    ((show Runs xs tape (.op (.literal 17 0)) dep z t from by simpa [t] using (runsLit (xs:=xs) (tape:=tape) z 17 dep 0)).seq (Runs.done t dep)))))))),?_,pp,mp,?_,?_,?_,?_,?_⟩
  · intro j hj; exact (rc j hj.1 hj.2.1).trans (ui j (hj.2.2.2 dep le_rfl) hj.2.2.1)
  · change t.reals (t.ints (ptr 12))=_; rw [cp 12 (by decide),tr _ (by decide),xr _ (by omega),rb _ (by decide),a12]
  · change t.reals (t.ints (ptr 19))=_; rw [cp 19 (by decide),tr _ (by decide),xr _ (by omega),wb]
  · change write x.reals (z.ints (ptr 17)) 0 (t.ints (ptr 17))=0; simp [zp,cp 17 (by decide),write]
  · rw [tr _ (by omega)]; change write b.reals (b.ints (ptr 45)) (readR v 19) p=_
    simp [bi,u45,write,vr]
  · intro j h1 h2 h3 h4; rw [tr j h2,xr j h4,rb j h3,ar j h1]
end SeparatedGMM.EMUpdatePrepare
