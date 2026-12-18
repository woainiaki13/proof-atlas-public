import SeparatedGMM.EMInitControl

namespace SeparatedGMM.EMInitPointers
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl EMInitControl
variable {d n : ℕ}

def install (js : List ℕ) := many (js.map (fun j => Block.op (.point j j)))
theorem installExec (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State) (js : List ℕ) :
    ∃ t, Runs xs tape (install js) dep s t ∧
      (∀ j,j∈js → t.ints (ptr j)=j) ∧ (∀ l,(∀ j∈js,l≠ptr j) → t.ints l=s.ints l) ∧ t.reals=s.reals := by
  induction js generalizing s with
  | nil => exact ⟨s,Runs.done s _,by simp,fun _ _ => rfl,rfl⟩
  | cons j js ih =>
    let a := setI s (ptr j) j
    obtain ⟨t,et,gj,ij,rt⟩ := ih a
    have ep : Runs xs tape (.op (.point j j)) dep s a := ⟨8,.prim rfl⟩
    refine ⟨t,ep.seq et,?_,?_,rt⟩
    · intro v h; rcases List.mem_cons.mp h with rfl | h
      · by_cases hv : v∈js
        · exact gj v hv
        · rw [ij _ (fun i hi => by have : v≠i := fun e => hv (e▸hi); unfold ptr; omega)]
          simp [a,setI,write]
      · exact gj v h
    · intro l h; rw [ij l (fun v hv => h v (List.mem_cons_of_mem _ hv))]
      simp [a,setI,write,h j (List.mem_cons_self ..)]

def buffers : List Block := [.op (.fromPublic 40 9),.op (.move 41 40),advanceRows 41,
  .op (.move 42 41),advanceRows 42,.op (.move 43 42),MachineEMLayout.advanceByDimension 43]

structure Geometry (s t : State) (k d b : ℕ) : Prop where
  pars : t.ints (ptr 40)=b
  moments : t.ints (ptr 41)=b+k*(d+2)
  sample : t.ints (ptr 42)=b+k*(d+2)+k*(d+2)
  scores : t.ints (ptr 43)=b+k*(d+2)+k*(d+2)+d
  safe : ∀ j,j<180 → t.ints j=s.ints j
  constants : ∀ j,j≤22 → t.ints (ptr j)=s.ints (ptr j)
  reals : t.reals=s.reals

theorem bufferExec (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State) (k b : ℕ)
    (ptrB : s.ints 9=b) (hd : s.ints 0=d) (hk : s.ints 1=k) :
    ∃ t,Runs xs tape (many buffers) dep s t ∧ Geometry s t k d b := by
  let a := setI s (ptr 40) (s.ints 9)
  let u := move a 41 40
  have eu : Runs xs tape (.op (.fromPublic 40 9)) dep s a := ⟨8,.prim rfl⟩
  have ulow (j : ℕ) (h : j<180) : u.ints j=s.ints j := by
    simp [u,a,move,setI,write,show j≠ptr 41 by unfold ptr; omega,show j≠ptr 40 by unfold ptr; omega]
  obtain ⟨v,ev,vc,vi,vr⟩ := rows xs tape u dep 41 k ((ulow 0 (by decide)).trans hd) ((ulow 1 (by decide)).trans hk)
  have v41 : v.ints (ptr 41)=b+k*(d+2) := by simpa [u,a,move,setI,write,ptrB] using vc
  let w := move v 42 41
  have lowptr (j i : ℕ) (hj : j<180) : j≠ptr i := by unfold ptr; omega
  have lowctr (j i : ℕ) (hj : j<180) : j≠counter i := by unfold counter; omega
  have wlow (j : ℕ) (h : j<180) : w.ints j=s.ints j := by
    simp [w,move,setI,write,lowptr _ _ h,vi j (lowptr _ _ h) (lowctr _ _ h) (lowctr _ _ h),ulow j h]
  obtain ⟨x,ex,xc,xi,xr⟩ := rows xs tape w dep 42 k ((wlow 0 (by decide)).trans hd) ((wlow 1 (by decide)).trans hk)
  have x42 : x.ints (ptr 42)=b+k*(d+2)+k*(d+2) := by simpa [w,move,setI,write,v41] using xc
  let y := move x 43 42
  have ylow (j : ℕ) (h : j<180) : y.ints j=s.ints j := by
    simp [y,move,setI,write,lowptr _ _ h,xi j (lowptr _ _ h) (lowctr _ _ h) (lowctr _ _ h),wlow j h]
  obtain ⟨t,et,tc,ti,tr⟩ := MachineEMLayout.dimensionExec xs tape y dep 43 ((ylow 0 (by decide)).trans hd)
  have prv (j : ℕ) (h43 : j≠43) : t.ints (ptr j)=x.ints (ptr j) := by
    have h : ptr j≠ptr 43 := by unfold ptr; omega
    simp [ti _ (ptr_ne_counter j dep) h,y,move,setI,write,h]
  have pre (j : ℕ) (h42 : j≠42) : x.ints (ptr j)=v.ints (ptr j) := by
    have h : ptr j≠ptr 42 := by unfold ptr; omega
    simp [xi _ h (ptr_ne_counter j dep) (ptr_ne_counter j (dep+1)),w,move,setI,write,h]
  have bef (j : ℕ) (h41 : j≠41) : v.ints (ptr j)=a.ints (ptr j) := by
    have h : ptr j≠ptr 41 := by unfold ptr; omega
    simp [vi _ h (ptr_ne_counter j dep) (ptr_ne_counter j (dep+1)),u,move,setI,write,h]
  refine ⟨t,eu.seq ((runsMove a 41 40 dep).seq (ev.seq ((runsMove v 42 41 dep).seq (ex.seq
    ((runsMove x 43 42 dep).seq ((show Runs xs tape _ dep y t from ⟨_,et⟩).seq (Runs.done t dep))))))),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [prv 40 (by decide),pre 40 (by decide),bef 40 (by decide)]; simp [a,setI,write,ptrB]
  · rw [prv 41 (by decide),pre 41 (by decide),v41]
  · rw [prv 42 (by decide),x42]
  · simpa [y,move,setI,write,x42] using tc
  · intro j hj; exact (ti _ (lowctr j dep hj) (lowptr j 43 hj)).trans (ylow j hj)
  · intro j hj; rw [prv j (by omega),pre j (by omega),bef j (by omega)]
    simp [a,setI,write,show ptr j≠ptr 40 by unfold ptr; omega]
  · exact tr.1.trans (xr.trans vr)
end SeparatedGMM.EMInitPointers
