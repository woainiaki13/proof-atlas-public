import SeparatedGMM.MachineBuffer

/-! Public integer arithmetic with counted unary loops. The interpreter only
provides copy, increment and decrement for integer values. -/
namespace SeparatedGMM.MachineNatural
open Machine MachineCompiler MachineInput MachineOutput

def SameData (s t : State) := t.reals=s.reals ∧ t.inputPos=s.inputPos ∧
  t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev

theorem SameData.refl (s : State) : SameData s s := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem SameData.trans {s t u : State} (h : SameData s t) (k : SameData t u) : SameData s u :=
  ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.1.trans h.2.2.1,k.2.2.2.1.trans h.2.2.2.1,k.2.2.2.2.trans h.2.2.2.2⟩

/-- Add a counter to a destination and consume the counter. -/
def transfer (counter dest : ℕ) := countdown counter (inc dest)

theorem transferExec {d n} (xs : List Bool) (tape : Tape d n) (ctr dst : ℕ)
    (diff : ctr≠dst) (m : ℕ) (s : State) (cnt : s.ints ctr=m) :
    ∃ t, Executes xs tape (transfer ctr dst) s t (32*m+8) ∧ t.ints dst=s.ints dst+m ∧
      t.ints ctr=0 ∧ (∀ j, j≠ctr → j≠dst → t.ints j=s.ints j) ∧ SameData s t := by
  induction m generalizing s with
  | zero =>
    exact ⟨s,.untilDone (g:=.zero ctr) (s:=s) cnt,rfl,cnt,fun _ _ _ => rfl,.refl s⟩
  | succ m ih =>
    let a := setI s ctr m
    let b := setI a dst (a.ints dst+1)
    have ha : Executes xs tape (.prim (.dec ctr) rfl) s a 8 := by apply Executes.prim; simp [step,place,a,setI,cnt]
    have hb : Executes xs tape (inc dst) a b 8 := .prim rfl
    have bc : b.ints ctr=m := by simp [b,a,setI,write,diff]
    obtain ⟨t,tail,dest,ctrZ,keep,data_⟩ := ih b bc
    have test : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    refine ⟨t,?_,?_,ctrZ,?_,data_⟩
    · convert Executes.untilIter test (ha.seq hb) tail using 1; omega
    · simpa +arith [b,a,setI,write,Ne.symm diff] using dest
    · intro j h₁ h₂
      simpa [b,a,setI,write,h₁,h₂] using keep j h₁ h₂

def add (dst arg tmp : ℕ) := Stmt.seq (.prim (.icopy tmp arg) rfl) (transfer tmp dst)

theorem addExec {d n} (xs : List Bool) (tape : Tape d n) (dst arg tmp : ℕ) (s : State) (sep : tmp≠dst) :
    ∃ t, Executes xs tape (add dst arg tmp) s t (32*s.ints arg+16) ∧ t.ints dst=s.ints dst+s.ints arg ∧
      (∀ j, j≠tmp → j≠dst → t.ints j=s.ints j) ∧ SameData s t := by
  let a := setI s tmp (s.ints arg)
  have ha : Executes xs tape (.prim (.icopy tmp arg) rfl) s a 8 := .prim rfl
  obtain ⟨t,ht,val,_,keep,data_⟩ := transferExec xs tape tmp dst sep (s.ints arg) a (by simp [a,setI,write])
  refine ⟨t,?_,?_,?_,data_⟩
  · convert ha.seq ht using 1; omega
  · simpa [a,setI,write,Ne.symm sep] using val
  · intro j h₁ h₂; simpa [a,setI,write,h₁] using keep j h₁ h₂

/-- Add m copies of a preserved register to the destination. -/
def repeatedAdd (ctr dst arg tmp : ℕ) := countdown ctr (add dst arg tmp)

theorem repeatedAddExec {d n} (xs : List Bool) (tape : Tape d n) (ctr dst arg tmp m v : ℕ) (s : State)
    (cnt : s.ints ctr=m) (hv : s.ints arg=v)
    (cd : ctr≠dst) (ct : ctr≠tmp) (ac : arg≠ctr) (at_ : arg≠tmp) (ad : arg≠dst) (td : tmp≠dst) :
    ∃ t, Executes xs tape (repeatedAdd ctr dst arg tmp) s t ((40+32*v)*m+8) ∧
      t.ints dst=s.ints dst+m*v ∧ (∀ j, j≠ctr → j≠tmp → j≠dst → t.ints j=s.ints j) ∧
      SameData s t := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero ctr) (s:=s) cnt,by simp,fun _ _ _ _=>rfl,.refl _⟩
  | succ m ih =>
    let a := setI s ctr m
    have ha : Executes xs tape (.prim (.dec ctr) rfl) s a 8 := by apply Executes.prim; simp [step,place,a,setI,cnt]
    have av : a.ints arg=v := by simp [a,setI,write,ac,hv]
    obtain ⟨b,hb,bv,bi,data_⟩ := addExec xs tape dst arg tmp a td
    rw [av] at hb bv
    have bm : b.ints ctr=m := by simp [bi ctr ct cd,a,setI,write]
    have ba : b.ints arg=v := (bi arg at_ ad).trans av
    obtain ⟨t,tail,tv,ti,tdata⟩ := ih b bm ba
    have test : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    refine ⟨t,?_,?_,?_,data_.trans tdata⟩
    · convert Executes.untilIter test (ha.seq hb) tail using 1; ring
    · simpa +arith [bv,a,setI,write,Ne.symm cd,Nat.add_mul] using tv
    · intro j h₁ h₂ h₃
      simpa [bi j h₂ h₃,a,setI,write,h₁] using ti j h₁ h₂ h₃

def mul (dst x y ctr tmp : ℕ) :=
  Stmt.seq (.prim (.icopy ctr x) rfl) (.seq (clear dst) (repeatedAdd ctr dst y tmp))

theorem mulExec {d n} (xs : List Bool) (tape : Tape d n) (dst x y ctr tmp : ℕ) (s : State)
    (cd : ctr≠dst) (ct : ctr≠tmp) (yc : y≠ctr) (yt : y≠tmp) (yd : y≠dst) (td : tmp≠dst) :
    ∃ t, Executes xs tape (mul dst x y ctr tmp) s t ((40+32*s.ints y)*s.ints x+24) ∧
      t.ints dst=s.ints x*s.ints y ∧ (∀ j, j≠dst → j≠ctr → j≠tmp → t.ints j=s.ints j) ∧ SameData s t := by
  let a := setI s ctr (s.ints x)
  let b := setI a dst 0
  have ha : Executes xs tape (.prim (.icopy ctr x) rfl) s a 8 := .prim rfl
  have hb : Executes xs tape (clear dst) a b 8 := .prim rfl
  obtain ⟨t,ht,val,keep,data_⟩ := repeatedAddExec xs tape ctr dst y tmp (s.ints x) (s.ints y) b
    (by simp [b,a,setI,write,cd]) (by simp [b,a,setI,write,yc,yd]) cd ct yc yt yd td
  refine ⟨t,?_,?_,?_,data_⟩
  · convert ha.seq (hb.seq ht) using 1; omega
  · simpa [b,a,setI,write] using val
  · intro j h₁ h₂ h₃; simpa [b,a,setI,write,h₁,h₂] using keep j h₂ h₃ h₁

end SeparatedGMM.MachineNatural
