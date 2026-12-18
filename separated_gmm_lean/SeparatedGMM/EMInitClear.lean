import SeparatedGMM.EMUpdateControl

/-! The nested component and coordinate loops zero exactly k(d+2) moment cells. -/
namespace SeparatedGMM.EMInitClear
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl
variable {d n : ℕ}

def Safe (dep l : ℕ) := l≠ptr 46 ∧ ∀ j,dep≤j → l≠counter j
def Writes (dep : ℕ) (s u : State) (p len : ℕ) : Prop :=
  (∀ l,Safe dep l → u.ints l=s.ints l) ∧ u.ints (ptr 46)=p+len ∧
  (∀ j,p≤j → j<p+len → u.reals j=0) ∧ ∀ j,(j<p ∨ p+len≤j) → u.reals j=s.reals j

theorem Writes.seq {dep p l m : ℕ} {s u t : State} (a : Writes dep s u p l)
    (b : Writes dep u t (p+l) m) : Writes dep s t p (l+m) := by
  refine ⟨fun j h => (b.1 j h).trans (a.1 j h),by simpa [Nat.add_assoc] using b.2.1,?_,?_⟩
  · intro j hj lo; by_cases mid : j<p+l
    · rw [b.2.2.2 j (Or.inl mid),a.2.2.1 j hj mid]
    · exact b.2.2.1 j (by omega) (by omega)
  · intro j hj; exact (b.2.2.2 j (by omega)).trans (a.2.2.2 j (by omega))

theorem single (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State) :
    ∃ t, Runs xs tape (many [.op (.literal 46 0),.op (.bump 46)]) dep s t ∧ Writes dep s t (s.ints (ptr 46)) 1 := by
  let v := storeR s 46 0
  let t := bump v 46
  have lit : Runs xs tape (.op (.literal 46 0)) dep s v := by simpa [v] using runsLit (xs:=xs) (tape:=tape) s 46 dep 0
  refine ⟨t,lit.seq ((runsBump v 46 dep).seq (Runs.done t dep)),fun l h => ?_,?_,?_,?_⟩
  · simp [t,v,bump,storeR,setR,setI,write,h.1]
  · simp [t,v,bump,storeR,setR,setI,write]
  · intro j lo hi; have eq : j=s.ints (ptr 46) := by omega
    simp [t,v,bump,storeR,setR,setI,write,eq]
  · intro j hj; have eq : j≠s.ints (ptr 46) := by omega
    simp [t,v,bump,storeR,setR,setI,write,eq]

theorem repeated (xs : List Bool) (tape : Tape d n) (dep k L : ℕ) (s : State) (b : Bound) (body : Block)
    (hk : s.ints b.reg=k)
    (doBody : ∀ u, u.ints 0=s.ints 0 → ∃ v, Runs xs tape body (dep+1) u v ∧ Writes (dep+1) u v (u.ints (ptr 46)) L) :
    ∃ t, Runs xs tape (.bounded b body) dep s t ∧ Writes dep s t (s.ints (ptr 46)) (k*L) := by
  let p := s.ints (ptr 46)
  let P := fun (i : ℕ) (a : State) => Writes dep s a p (i*L)
  apply count hk P
  · refine ⟨fun _ _ => rfl,by simp [p],by simp; omega,fun _ _ => rfl⟩
  · intro j a r h
    exact ⟨fun l hl => by simpa [setI,write,hl.2 dep le_rfl] using h.1 l hl,
      by simpa [setI,write,ptr_ne_counter] using h.2.1,h.2.2⟩
  intro i hi a h
  have z : Safe dep 0 := ⟨by decide,fun j _ => by unfold counter; omega⟩
  obtain ⟨v,ex,hv⟩ := doBody a (h.1 0 z)
  have keep : Safe (dep+1) (counter dep) := ⟨(ptr_ne_counter 46 dep).symm,fun j hj => by unfold counter; omega⟩
  refine ⟨v,ex,hv.1 _ keep,?_⟩
  have inner : Writes dep a v (p+i*L) L := by
    rw [←h.2.1]
    exact ⟨fun j hj => hv.1 j ⟨hj.1,fun l hl => hj.2 l (by omega)⟩,hv.2⟩
  simpa [P,Nat.succ_mul] using h.seq inner

def cells := [Block.op (.literal 46 0),.op (.bump 46)]
def middle := Block.bounded .dim (many cells)
def row := many (cells++[middle]++cells)
def rows := Block.bounded .comps row

theorem clearRow (xs : List Bool) (tape : Tape d n) (dep : ℕ) (s : State) (hd : s.ints 0=d) :
    ∃ t,Runs xs tape row dep s t ∧ Writes dep s t (s.ints (ptr 46)) (d+2) := by
  have z : Safe dep 0 := ⟨by decide,fun j _ => by unfold counter; omega⟩
  obtain ⟨u,eu,hu⟩ := single xs tape dep s
  obtain ⟨v,ev,hv⟩ := repeated xs tape dep d 1 u .dim (many cells) ((hu.1 0 z).trans hd)
    (fun a _ => single xs tape _ a)
  obtain ⟨t,et,ht⟩ := single xs tape dep v
  have em : Runs xs tape (many [middle]) dep u v := ev.seq (Runs.done v dep)
  have ex := ((show Runs xs tape (many cells) dep s u from eu).manyAppend em).manyAppend
    (show Runs xs tape (many cells) dep v t from et)
  simp only [Nat.mul_one] at hv
  rw [hu.2.1] at hv
  rw [hv.2.1] at ht
  exact ⟨t,ex,by simpa +arith using (hu.seq hv).seq (by simpa [Nat.add_assoc] using ht)⟩

theorem clear (xs : List Bool) (tape : Tape d n) (dep k : ℕ) (s : State) (hd : s.ints 0=d) (hk : s.ints 1=k) :
    ∃ t,Runs xs tape rows dep s t ∧ Writes dep s t (s.ints (ptr 46)) (k*(d+2)) :=
  repeated xs tape dep k (d+2) s .comps row hk (fun a h => clearRow xs tape _ a (h.trans hd))

end SeparatedGMM.EMInitClear
