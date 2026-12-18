import SeparatedGMM.MachineConjugateSlice
import SeparatedGMM.TensorColumnSelection

/-! Count strict-above-threshold diagonal entries. The public remaining
capacity saturates at zero, and a separate overflow register detects the
rank-cap failure before any learned coefficient is written. -/
noncomputable section
namespace SeparatedGMM.MachineColumnCount
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineNatural

def record := Stmt.seq (inc 85) (.branch (.zero 84) (.prim (.iconst 86 1) rfl) (.prim (.dec 84) rfl))
def test := Stmt.branch (.le 70 71) .skip record
def body := Stmt.seq test (MachineNatural.add 70 72 90)
def code := countdown 73 body
def count : List ℝ → ℝ → ℕ | l,cut => (l.filter (fun x=>decide (cut<x))).length

theorem step {d n} (xs : List Bool) (tape : Tape d n) (s : State) (x θ : ℝ) (sx : realReg s 70=x) (st : realReg s 71=θ) :
    ∃ t c, Executes xs tape test s t c ∧ c≤48 ∧
      t.ints 85=s.ints 85+(if θ<x then 1 else 0) ∧ t.ints 84=s.ints 84-(if θ<x then 1 else 0) ∧
      t.ints 86=(if θ<x ∧ s.ints 84=0 then 1 else s.ints 86) ∧
      (∀ j,j≠84 → j≠85 → j≠86 → t.ints j=s.ints j) ∧ SameData s t := by
  have guard : (Guard.le 70 71).holds s ↔ x≤θ := by change realReg s 70≤realReg s 71 ↔ _; rw [sx,st]
  by_cases accept : θ<x
  · let a := setI s 85 (s.ints 85+1)
    have inc_ : Executes xs tape (inc 85) s a 8 := .prim rfl
    by_cases full : s.ints 84=0
    · let t := setI a 86 1
      have limit : (Guard.zero 84).holds a := by simpa [Guard.holds,a,setI,write] using full
      have write_ : Executes xs tape (.prim (.iconst 86 1) rfl) a t 8 := .prim rfl
      refine ⟨t,_,Executes.no (guard.not.mpr accept.not_ge) (inc_.seq (.yes limit write_)),by norm_num,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
      all_goals simp [t,a,setI,write,full,accept]
      intro j a b c; simp [a,b,c]
    · let t := setI a 84 (a.ints 84-1)
      have rem : ¬(Guard.zero 84).holds a := by simpa [Guard.holds,a,setI,write] using full
      have sub_ : Executes xs tape (.prim (.dec 84) rfl) a t 8 := .prim rfl
      refine ⟨t,_,Executes.no (guard.not.mpr accept.not_ge) (inc_.seq (.no rem sub_)),by norm_num,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
      all_goals simp [t,a,setI,write,full,accept]
      intro j a b c; simp [a,b,c]
  · exact ⟨s,_,.yes (guard.mpr (le_of_not_gt accept)) (.skip _),by decide,by simp [accept],by simp [accept],by simp [accept],fun _ _ _ _=>rfl,.refl _⟩

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (l : List ℝ) (s : State) (A stride : ℕ) (θ : ℝ)
    (ptr : s.ints 70=A) (st : s.ints 72=stride) (cnt : s.ints 73=l.length) (th : realReg s 71=θ)
    (rd : ∀ i : Fin l.length,s.reals (A+i*stride)=l[i]) :
    ∃ t c, Executes xs tape code s t c ∧ c≤(32*stride+88)*l.length+8 ∧
      t.ints 85=s.ints 85+count l θ ∧ t.ints 84=s.ints 84-count l θ ∧
      t.ints 86=(if s.ints 84<count l θ then 1 else s.ints 86) ∧
      (∀ j,j≠70 → j≠73 → j≠84 → j≠85 → j≠86 → j≠90 → t.ints j=s.ints j) ∧ SameData s t := by
  induction l generalizing s A with
  | nil=>exact ⟨s,8,.untilDone (g:=.zero 73) (s:=s) cnt,by simp,by simp [count],by simp [count],by simp [count],fun _ _ _ _ _ _ _=>rfl,.refl _⟩
  | cons x l ih=>
    let a := setI s 73 l.length
    have ai (j : ℕ) (ne : j≠73) : a.ints j=s.ints j := by simp [a,setI,write,ne]
    have dec_ : Executes xs tape (.prim (.dec 73) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,cnt]
    have va : realReg a 70=x := by simpa [a,setI,write,realReg,ptr] using rd ⟨0,by simp⟩
    have ta : realReg a 71=θ := by simpa [a,setI,write,realReg] using th
    obtain ⟨b,c,comp,cb,v85,v84,v86,bi,bd⟩ := step xs tape a x θ va ta
    obtain ⟨u,add_,ua,ui,ud⟩ := MachineNatural.addExec xs tape 70 72 90 b (by decide)
    have sb := (bi 72 (by decide) (by decide) (by decide)).trans ((ai _ (by decide)).trans st)
    have ba := (bi 70 (by decide) (by decide) (by decide)).trans ((ai _ (by decide)).trans ptr)
    rw [sb] at add_; rw [ba,sb] at ua
    have uk (j : ℕ) (h70 : j≠70) (h73 : j≠73) (h84 : j≠84) (h85 : j≠85) (h86 : j≠86) (h90 : j≠90) :=
      (ui j h90 h70).trans ((bi j h84 h85 h86).trans (ai j h73))
    have ur : u.reals=s.reals := ud.1.trans bd.1
    obtain ⟨t,budget,tail,bb,w85,w84,w86,ti,td⟩ := ih u (A+stride) ua ((ui 72 (by decide) (by decide)).trans sb)
      (by rw [ui 73 (by decide) (by decide),bi 73 (by decide) (by decide) (by decide)]; simp [a,setI,write])
      (by change u.reals (u.ints 71)=_; rw [ur,uk 71 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact th)
      (by intro i; rw [ur]; simpa +arith [Nat.add_mul] using rd i.succ)
    have nz : ¬(Guard.zero 73).holds s := by change s.ints 73≠0; simp [cnt]
    rw [ui 85 (by decide) (by decide),v85,ai 85 (by decide)] at w85
    rw [ui 84 (by decide) (by decide),v84,ai 84 (by decide)] at w84 w86
    rw [ui 86 (by decide) (by decide),v86,ai 86 (by decide),ai 84 (by decide)] at w86
    refine ⟨t,_,Executes.untilIter nz (dec_.seq (comp.seq add_)) tail,?_,?_,?_,?_,
      fun j a b c d e f=>(ti j a b c d e f).trans (uk j a b c d e f),bd.trans (ud.trans td)⟩
    · rw [List.length_cons,Nat.mul_succ]; omega
    · rw [w85]; by_cases yes : θ<x <;> simp [count,yes,List.filter_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · rw [w84]; by_cases yes : θ<x <;> simp [count,yes,List.filter_cons] <;> omega
    · rw [w86]; by_cases yes : θ<x
      · have len : count (x::l) θ=count l θ+1 := by simp [count,List.filter_cons,yes]
        rw [len]
        by_cases empty : s.ints 84=0
        · simp [yes,empty]
        · have equiv : s.ints 84-1<count l θ ↔ s.ints 84<count l θ+1 := by omega
          simp [yes,empty,equiv]
      · simp [count,yes,List.filter_cons]

end SeparatedGMM.MachineColumnCount
