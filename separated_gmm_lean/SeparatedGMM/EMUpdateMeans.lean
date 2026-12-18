import SeparatedGMM.EMUpdateControl

/-! The mean-coordinate loop of the accepted batch update. The output span is
overwritten left to right, while the raw first-moment span is preserved. -/
namespace SeparatedGMM.EMUpdateMeans
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
variable {d n : ℕ}
def body := many [command finalizeMeanOps,.op (.bump 45),.op (.bump 46)]
def code := Block.bounded .dim body

noncomputable def shift (s : State) (mom j : ℕ) := (s.reals (mom+j)/readR s 2)/readR s 19

structure Slice (s u : State) (dep p m i : ℕ) : Prop where
  ints : IntFrame dep s u
  pcur : u.ints (ptr 45)=p+i
  mcur : u.ints (ptr 46)=m+i
  mem : ∀ j, j≠15 → j≠17 → j≠20 → (j<p ∨ p+i≤j) → u.reals j=s.reals j
  updated : ∀ l < i,u.reals (p+l)=s.reals (p+l)+readR s 12*shift s m l
  accum : readR u 17=readR s 17+∑ l∈Finset.range i,(shift s m l)^2

theorem scan (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State) {p m : ℕ}
    (pc : s.ints (ptr 45)=p) (mc : s.ints (ptr 46)=m)
    (hp : 22<p) (hm : 22<m) (apart : p+d≤m ∨ m+d≤p)
    (f : Fixed s) (hz : readR s 0=0) (N : 0<readR s 2) (A : 0<readR s 19) (hd : s.ints 0=d) :
    ∃ t, Runs xs tape code dep s t ∧ Slice s t dep p m d := by
  apply count hd (fun j a => Slice s a dep p m j)
  · exact ⟨fun _ _ => rfl,by simpa using pc,by simpa using mc,by simp,by simp,by simp⟩
  · intro j a r h
    refine ⟨?_,?_,?_,h.mem,h.updated,?_⟩
    · intro l hl; simpa [setI,write,hl.2.2.2 dep le_rfl] using h.ints l hl
    · simpa [setI,write,ptr_ne_counter] using h.pcur
    · simpa [setI,write,ptr_ne_counter] using h.mcur
    · simpa [readR,realReg,setI,write,ptr_ne_counter] using h.accum
  intro j hj a h
  have af := h.ints.fixed f
  have read (v : ℕ) (hv : v≤22) (a1 : v≠15) (a2 : v≠17) (a3 : v≠20) : readR a v=readR s v := by
    change a.reals (a.ints (ptr v))=s.reals (s.ints (ptr v))
    rw [af v hv,f v hv]; exact h.mem v a1 a2 a3 (Or.inl (by omega))
  have pc' := h.pcur
  have mc' := h.mcur
  obtain ⟨ok,cell,norm⟩ := meanSpec a af (by omega)
    ((read 0 (by decide) (by decide) (by decide) (by decide)).trans hz)
    (by rwa [read 2 (by decide) (by decide) (by decide) (by decide)])
    (by rwa [read 19 (by decide) (by decide) (by decide) (by decide)])
  have raw : readR a 46=s.reals (m+j) := by
    change a.reals (a.ints (ptr 46))=_; rw [mc']; exact h.mem _ (by omega) (by omega) (by omega) (by omega)
  have old : readR a 45=s.reals (p+j) := by
    change a.reals (a.ints (ptr 45))=_; rw [pc']; exact h.mem _ (by omega) (by omega) (by omega) (by omega)
  have sh : (readR a 46/readR a 2)/readR a 19=shift s m j := by
    rw [raw,read 2 (by decide) (by decide) (by decide) (by decide),read 19 (by decide) (by decide) (by decide) (by decide)]
    rfl
  rw [sh,old,read 12 (by decide) (by decide) (by decide) (by decide)] at cell
  rw [sh,←sq] at norm
  let b := run a finalizeMeanOps
  let c := bump b 45
  let t := bump c 46
  have bi : b.ints=a.ints := sameInts ..
  have ti (l : ℕ) (h45 : l≠ptr 45) (h46 : l≠ptr 46) : t.ints l=a.ints l := by
    simp [t,c,bump,setI,write,h45,h46,bi]
  have tr (l : ℕ) (h15 : l≠15) (h17 : l≠17) (h20 : l≠20) (ha : l≠p+j) :
      t.reals l=a.reals l := by
    change b.reals l=_
    apply runKeeps
    intro op mem; simp [finalizeMeanOps] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Scalar.dst,af 15 (by decide),af 17 (by decide),af 20 (by decide),pc',h15,h17,h20,ha]
  obtain ⟨e,ex,_⟩ := runExec xs tape _ a (dep+1) ok
  refine ⟨t,(show Runs xs tape (command finalizeMeanOps) (dep+1) a b from ⟨e,ex⟩).seq
    ((runsBump b 45 _).seq ((runsBump c 46 _).seq (Runs.done t _))),
    ti _ (Ne.symm (ptr_ne_counter 45 dep)) (Ne.symm (ptr_ne_counter 46 dep)),?_⟩
  constructor
  · intro l hl; exact (ti l hl.1 hl.2.1).trans (h.ints l hl)
  · change (bump (bump b 45) 46).ints (ptr 45)=_
    simp [bump,setI,write,show ptr 45≠ptr 46 by decide,bi,pc',Nat.add_assoc]
  · change (bump (bump b 45) 46).ints (ptr 46)=_
    simp [bump,setI,write,show ptr 46≠ptr 45 by decide,bi,mc',Nat.add_assoc]
  · intro l h1 h2 h3 ho
    exact (tr l h1 h2 h3 (by omega)).trans (h.mem l h1 h2 h3 (by omega))
  · intro l hl
    by_cases eq : l=j
    · subst l; change b.reals (p+j)=_
      change b.reals (b.ints (ptr 45))=_ at cell
      rwa [bi,pc'] at cell
    · rw [tr _ (by omega) (by omega) (by omega) (by omega),h.updated l (by omega)]
  · have t17 : readR t 17=readR b 17 := by simp [t,c,bump,readR,realReg,setI,write,ptr]
    rw [t17,norm,h.accum,Finset.sum_range_succ,add_assoc]

end SeparatedGMM.EMUpdateMeans
