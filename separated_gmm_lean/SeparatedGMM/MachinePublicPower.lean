import SeparatedGMM.MachinePublicNat

/-! Bounded binary doubling for the large tensor batch size. The machine
charges the unary addition of each current value, with total bounded by a
polynomial in the public output and exponent. -/
namespace SeparatedGMM.MachinePublicPower
open Machine MachineCompiler MachineInput MachineOutput MachineNatural MachinePublicNat

def body (dst tmp : ℕ) := add dst dst tmp
def cmd (exp dst iter tmp : ℕ) := Stmt.seq (copyI iter exp)
  (.seq (.prim (.iconst dst 1) rfl) (countdown iter (body dst tmp)))

theorem loopExec {d n} (xs : List Bool) (tape : Tape d n) (dst iter tmp : ℕ)
    (dt : dst≠tmp) (di : dst≠iter) (it_ : iter≠tmp) (m : ℕ) (s : State) (rc : s.ints iter=m) :
    ∃ t c, Executes xs tape (countdown iter (body dst tmp)) s t c ∧
      c≤(40+32*(s.ints dst*2^m))*m+8 ∧ t.ints dst=s.ints dst*2^m ∧
      (∀ j,j≠dst→j≠iter→j≠tmp→t.ints j=s.ints j) ∧ SameData s t := by
  induction m generalizing s with
  | zero => exact ⟨s,_,.untilDone (g:=.zero iter) rc,by simp,by simp,fun _ _ _ _=>rfl,.refl _⟩
  | succ m ih =>
    let u := setI s iter m
    have eu : Executes xs tape (.prim (.dec iter) rfl) s u 8 := by apply Executes.prim; simp [step,place,u,setI,rc]
    obtain ⟨v,ev,vd,vi,dat⟩ := addExec xs tape dst dst tmp u dt.symm
    have ud : u.ints dst=s.ints dst := by simp [u,setI,write,di]
    rw [ud] at ev vd
    have vr : v.ints iter=m := by rw [vi _ it_ di.symm]; simp [u,setI,write]
    obtain ⟨t,c,et,bd,td,fr,data_⟩ := ih v vr
    have nn : ¬(Guard.zero iter).holds s := by change s.ints iter≠0; omega
    have eq : v.ints dst*2^m=s.ints dst*2^(m+1) := by rw [vd,pow_succ]; ring
    refine ⟨t,_,.untilIter nn (eu.seq ev) et,?_,td.trans eq,?_,dat.trans data_⟩
    · rw [eq] at bd
      have h : s.ints dst ≤ s.ints dst*2^(m+1) := Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith only [bd,h]
    · intro j jd ji jt; rw [fr j jd ji jt,vi j jt jd]; simp [u,setI,write,ji]

theorem exec {d n} (xs : List Bool) (tape : Tape d n) (exp dst iter tmp : ℕ)
    (dt : dst≠tmp) (di : dst≠iter) (it_ : iter≠tmp) (s : State) :
    ∃ t c, Executes xs tape (cmd exp dst iter tmp) s t c ∧ c≤(40+32*2^(s.ints exp))*(s.ints exp)+24 ∧
      t.ints dst=2^(s.ints exp) ∧ (∀ j,j≠dst→j≠iter→j≠tmp→t.ints j=s.ints j) ∧ SameData s t := by
  let u := setI s iter (s.ints exp)
  let v := setI u dst 1
  have eu : Executes xs tape (copyI iter exp) s u 8 := .prim rfl
  have ev : Executes xs tape (.prim (.iconst dst 1) rfl) u v 8 := .prim rfl
  have vi : v.ints iter=s.ints exp := by simp [v,u,setI,write,Ne.symm di]
  have vd : v.ints dst=1 := by simp [v,setI,write]
  obtain ⟨t,c,et,ct,val,keep,data_⟩ := loopExec xs tape dst iter tmp dt di it_ (s.ints exp) v vi
  rw [vd,one_mul] at ct val
  refine ⟨t,_,eu.seq (ev.seq et),by omega,val,?_,data_⟩
  intro j jd ji jt; rw [keep j jd ji jt]; simp [v,u,setI,write,jd,ji]

end SeparatedGMM.MachinePublicPower
