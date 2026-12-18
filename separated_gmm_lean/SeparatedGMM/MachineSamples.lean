import SeparatedGMM.MachineBuffer

/-! Sequential first-coordinate observations for the sample-based noise generator.
Placing each new d-dimensional draw one real address to the right leaves the
first coordinate of every previous draw in a contiguous array. -/
namespace SeparatedGMM.MachineSamples
open Machine MachineCompiler MachineInput MachineOutput

def load {d n : ℕ} (tape : Tape d n) (s : State) (dst : ℕ) (h : s.samples<n) : State :=
  {s with pc:=1, samples:=s.samples+1, reals:=fun j =>
    if s.ints dst ≤ j then
      if hd : j-s.ints dst<d then tape.observations ⟨s.samples,h⟩ ⟨j-s.ints dst,hd⟩
      else s.reals j
    else s.reals j}

theorem loadExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (dst : ℕ) (h : s.samples<n) :
    Executes xs tape (.prim (.sample dst) rfl) s (load tape s dst h) (8+4*d) := by
  apply Executes.prim
  simp [step,place,load,h]

def readFirst (count ptr : ℕ) := countdown count (.seq (.prim (.sample ptr) rfl) (.prim (.inc ptr) rfl))

theorem readFirstExec {d n} (xs : List Bool) (tape : Tape d n) (count ptr m : ℕ) (s : State)
    (apart : count≠ptr) (hd : 0<d) (hm : s.ints count=m) (cap : s.samples+m≤n) :
    ∃ t, Executes xs tape (readFirst count ptr) s t ((40+4*d)*m+8) ∧
      (∀ i : Fin m, t.reals (s.ints ptr+i) = tape.observations ⟨s.samples+i,by omega⟩ ⟨0,hd⟩) ∧
      (∀ j, j<s.ints ptr ∨ s.ints ptr+m+d≤j → t.reals j=s.reals j) ∧
      t.ints ptr=s.ints ptr+m ∧ t.ints count=0 ∧
      (∀ j, j≠ptr → j≠count → t.ints j=s.ints j) ∧
      t.samples=s.samples+m ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing s with
  | zero =>
    refine ⟨s,.untilDone (g:=.zero count) (s:=s) hm,(fun i => Fin.elim0 i),?_,by simp,hm,?_,by simp,rfl,rfl⟩
    all_goals intros; rfl
  | succ m ih =>
    let a := setI s count m
    have ha : Executes xs tape (.prim (.dec count) rfl) s a 8 := by
      apply Executes.prim
      simp [step,place,a,setI,hm]
    have ca : a.samples<n := by change s.samples<n; omega
    let b := load tape a ptr ca
    have hb := loadExec xs tape a ptr ca
    let c := setI b ptr (b.ints ptr+1)
    have hc : Executes xs tape (.prim (.inc ptr) rfl) b c 8 := Executes.prim rfl
    have cp : c.ints ptr=s.ints ptr+1 := by simp [c,b,a,load,setI,write,Ne.symm apart]
    have cm : c.ints count=m := by simp [c,b,a,load,setI,write,apart]
    have cs : c.samples=s.samples+1 := rfl
    have ccap : c.samples+m≤n := by omega
    obtain ⟨u,tail,inside,outside,up,um,untouched,us,uc,uo⟩ := ih c cm ccap
    have test : ¬(Guard.zero count).holds s := by change s.ints count ≠ 0; omega
    refine ⟨u,?_,?_,?_,by omega,um,?_,by omega,uc,uo⟩
    · convert Executes.untilIter test (ha.seq (hb.seq hc)) tail using 1; ring
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero,Nat.add_zero]
        rw [outside _ (Or.inl (by omega))]
        simp [a,b,c,setI,load,write,Ne.symm apart,hd]
      · have hp := inside j
        simpa +arith [cp,cs] using hp
    · intro j h
      have o : j<c.ints ptr ∨ c.ints ptr+m+d≤j := by omega
      rw [outside _ o]
      change b.reals j = s.reals j
      rcases h with h | h
      · simp [b,a,setI,load,write,Ne.symm apart,not_le_of_gt h]
      · have ge : s.ints ptr≤j := by omega
        have beyond : ¬ j-s.ints ptr<d := by omega
        simp [b,a,setI,load,write,Ne.symm apart,ge,beyond]
    · intro j h₁ h₂
      simpa [c,b,a,setI,load,write,h₁,h₂] using untouched j h₁ h₂

end SeparatedGMM.MachineSamples
