import SeparatedGMM.MachineSigns
import SeparatedGMM.MachineSamples

/-! Compute the scalar pilot by a bounded scan of two equal-length buffers. -/
namespace SeparatedGMM.MachineMin
open Machine MachineCompiler MachineInput MachineOutput MachineSigns

private def sub := Stmt.prim (.sub 22 20 21) rfl
private def sq := Stmt.prim (.mul 22 22 22) rfl
private def root := Stmt.prim (.sqrt 22 22) rfl
def distance := Stmt.seq sub (.seq sq root)

theorem distanceExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape distance s t 24 ∧ t.ints=s.ints ∧
      t.reals=write s.reals (s.ints 22) |realReg s 20-realReg s 21| ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let diff := realReg s 20-realReg s 21
  let a := setR s 22 diff
  let b := setR a 22 (diff*diff)
  let c := setR b 22 |diff|
  have ha : Executes xs tape sub s a 8 := .prim rfl
  have hb : Executes xs tape sq a b 8 := by apply Executes.prim; simp [a,b,step,place,setR,write]
  have hc : Executes xs tape root b c 8 := by
    apply Executes.prim
    simp [a,b,c,step,place,setR,write,mul_self_nonneg,Real.sqrt_mul_self_eq_abs]
  refine ⟨c,ha.seq (hb.seq hc),rfl,?_,rfl,rfl,rfl⟩
  funext j
  by_cases eq : j=s.ints 22 <;> simp [a,b,c,diff,setR,write,eq]

private def replaceMin := Stmt.branch (.le 22 23) (.prim (.copy 23 22) rfl) .skip

theorem replaceExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape replaceMin s t 16 ∧ t.ints=s.ints ∧
      realReg t 23 = min (realReg s 23) (realReg s 22) ∧
      (∀ j, j ≠ s.ints 23 → t.reals j = s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  by_cases h : realReg s 22 ≤ realReg s 23
  · let t := setR s 23 (realReg s 22)
    have copy : Executes xs tape (.prim (.copy 23 22) rfl) s t 8 := .prim rfl
    refine ⟨t,.yes (g:=.le 22 23) h copy,rfl,?_,?_,rfl,rfl,rfl⟩
    · rw [min_eq_right h]; simp [t,setR,realReg,write]
    · intro j hj; simp [t,setR,write,hj]
  · refine ⟨s,.no (g:=.le 22 23) h (.skip s),rfl,by rw [min_eq_left (le_of_not_ge h)],?_,rfl,rfl,rfl⟩
    intros; rfl

def advance := Stmt.seq (inc 20) (inc 21)
def minStep := Stmt.seq distance (.seq replaceMin advance)
def scan := countdown 24 minStep

theorem stepExec {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (sep : s.ints 23 ≠ s.ints 22) :
    ∃ t, Executes xs tape minStep s t 56 ∧ t.ints 20=s.ints 20+1 ∧ t.ints 21=s.ints 21+1 ∧
      (∀ j, j≠20 → j≠21 → t.ints j=s.ints j) ∧
      realReg t 23=min (realReg s 23) |realReg s 20-realReg s 21| ∧
      (∀ j, j≠s.ints 22 → j≠s.ints 23 → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  obtain ⟨a,ha,ai,ar,as_,ac,ao⟩ := distanceExec xs tape s
  obtain ⟨b,hb,bi,br,bunch,bs,bc,bo⟩ := replaceExec xs tape a
  let c := setI b 20 (b.ints 20+1)
  let t := setI c 21 (c.ints 21+1)
  have hc : Executes xs tape (inc 20) b c 8 := .prim rfl
  have ht : Executes xs tape (inc 21) c t 8 := .prim rfl
  refine ⟨t,ha.seq (hb.seq (hc.seq ht)),?_,?_,?_,?_,?_,bs.trans as_,bc.trans ac,bo.trans ao⟩
  · simp [t,c,setI,write,bi,ai]
  · simp [t,c,setI,write,bi,ai]
  · intro j h₁ h₂; simp [t,c,setI,write,h₁,h₂,bi,ai]
  · simpa [realReg,t,c,setI,write,ai,ar,sep] using br
  · intro j ht ha
    change b.reals j=_
    rw [bunch j (by rwa [ai]),ar]
    simp [write,ht]

/-- The minimum against a fixed seed on a finite ordered list of discrepancies. -/
def foldMin (seed : ℝ) : List ℝ → ℝ
  | [] => seed
  | x::xs => foldMin (min seed x) xs

theorem scanExec {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State)
    (hm : s.ints 24=m) (sep : s.ints 23≠s.ints 22)
    (safe : ∀ i : Fin m, s.ints 20+i≠s.ints 22 ∧ s.ints 20+i≠s.ints 23 ∧
      s.ints 21+i≠s.ints 22 ∧ s.ints 21+i≠s.ints 23) :
    ∃ t, Executes xs tape scan s t (80*m+8) ∧
      realReg t 23 = foldMin (realReg s 23) (List.ofFn (fun i : Fin m =>
        |s.reals (s.ints 20+i)-s.reals (s.ints 21+i)|)) ∧
      (∀ j, j≠s.ints 22 → j≠s.ints 23 → t.reals j=s.reals j) ∧
      (∀ j, j≠20 → j≠21 → j≠24 → t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 24) hm,by simp [foldMin],by simp,by simp,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 24 m
    have a20 : a.ints 20=s.ints 20 := by simp [a,setI,write]
    have a21 : a.ints 21=s.ints 21 := by simp [a,setI,write]
    have a22 : a.ints 22=s.ints 22 := by simp [a,setI,write]
    have a23 : a.ints 23=s.ints 23 := by simp [a,setI,write]
    have ha : Executes xs tape (.prim (.dec 24) rfl) s a 8 := by
      apply Executes.prim; simp [a,setI,step,place,hm]
    obtain ⟨b,hb,b20,b21,bi,bv,bunch,bs,bc,bo⟩ := stepExec xs tape a (by simpa [a22,a23] using sep)
    have b22 : b.ints 22=s.ints 22 := (bi 22 (by decide) (by decide)).trans a22
    have b23 : b.ints 23=s.ints 23 := (bi 23 (by decide) (by decide)).trans a23
    have bm : b.ints 24=m := by simp [bi 24 (by decide) (by decide),a,setI,write]
    have shift (i : Fin m) :
        b.ints 20+i=s.ints 20+i.succ ∧ b.ints 21+i=s.ints 21+i.succ := by simp +arith [b20,b21,a20,a21]
    have ok (i : Fin m) := safe i.succ
    have bSafe (i : Fin m) := by
      simpa only [←(shift i).1,←(shift i).2,←b22,←b23] using ok i
    obtain ⟨t,tail,out,keep,ti,ts,tc,to_⟩ := ih b bm (by simpa [b23,b22] using sep) bSafe
    have test : ¬(Guard.zero 24).holds s := by change s.ints 24≠0; omega
    refine ⟨t,?_,?_,?_,?_,ts.trans bs,tc.trans bc,to_.trans bo⟩
    · convert Executes.untilIter test (ha.seq hb) tail using 1; omega
    · rw [List.ofFn_succ,foldMin,out,bv]
      have vec (i : Fin m) : |b.reals (b.ints 20+i)-b.reals (b.ints 21+i)| =
          |s.reals (s.ints 20+i.succ)-s.reals (s.ints 21+i.succ)| := by
        rw [(shift i).1,(shift i).2,bunch _ (by rw [a22]; exact (ok i).1) (by rw [a23]; exact (ok i).2.1),
          bunch _ (by rw [a22]; exact (ok i).2.2.1) (by rw [a23]; exact (ok i).2.2.2)]
        rfl
      simp [vec,realReg,a,setI,write]
    · intro j h₁ h₂
      exact (keep j (by rwa [b22]) (by rwa [b23])).trans (bunch j (by rwa [a22]) (by rwa [a23]))
    · intro j h20 h21 h24
      simpa [bi j h20 h21,a,setI,write,h24] using ti j h20 h21 h24

end SeparatedGMM.MachineMin
