import SeparatedGMM.MachineBuffer
import SeparatedGMM.ScalarSimulator

/-! Fair-bit summation by actual machine coin instructions in the scalar normal
simulator. The same pathwise bound applies to every possible sequence of signs. -/
namespace SeparatedGMM.MachineSigns
open Machine MachineCompiler MachineInput MachineOutput

def realReg (s : State) (i : ℕ) := s.reals (s.ints i)
def setR (s : State) (i : ℕ) (v : ℝ) : State :=
  {s with pc:=1, reals:=write s.reals (s.ints i) v}

def signBody := Stmt.seq (.prim (.coin 12) rfl)
  (.branch (.zero 12) (.seq (.prim (.sub 13 13 14) rfl) (.prim (.copy 13 13) rfl))
    (.prim (.add 13 13 14) rfl))

private theorem bodyExec {d n} (xs : List Bool) (tape : Tape d n) (u : State)
    (hc : u.coins<n) (unit : realReg u 14=1) :
    ∃ v, Executes xs tape signBody u v 32 ∧
      (∀ j, j≠12 → v.ints j=u.ints j) ∧
      v.reals=write u.reals (u.ints 13) (realReg u 13+ScalarSimulator.sign (tape.bits ⟨u.coins,hc⟩)) ∧
      v.coins=u.coins+1 ∧ v.samples=u.samples ∧ v.outputRev=u.outputRev := by
  let bit := tape.bits ⟨u.coins,hc⟩
  let a := {setI u 12 bit.toNat with coins := u.coins+1}
  have ha : Executes xs tape (.prim (.coin 12) rfl) u a 8 := by
    apply Executes.prim
    cases e : bit <;> simp_all [bit,a,setI,step,place]
  cases val : bit with
  | false =>
    let b := setR a 13 (realReg a 13-realReg a 14)
    let v := setR b 13 (realReg b 13)
    have hb : Executes xs tape (.prim (.sub 13 13 14) rfl) a b 8 := .prim rfl
    have hv : Executes xs tape (.prim (.copy 13 13) rfl) b v 8 := .prim rfl
    have gz : (Guard.zero 12).holds a := by simp [Guard.holds,a,setI,write,val]
    refine ⟨v,ha.seq (.yes gz (hb.seq hv)),?_,?_,rfl,rfl,rfl⟩
    · intro j hj; simp [v,b,setR,a,setI,write,hj]
    · change v.reals=write _ _ (_+ScalarSimulator.sign bit)
      change u.reals (u.ints 14) = 1 at unit
      funext j
      by_cases hj : j=u.ints 13 <;> simp [v,b,setR,realReg,a,setI,write,hj,val,ScalarSimulator.sign,unit,sub_eq_add_neg]
  | true =>
    let v := setR a 13 (realReg a 13+realReg a 14)
    have hv : Executes xs tape (.prim (.add 13 13 14) rfl) a v 8 := .prim rfl
    have gz : ¬(Guard.zero 12).holds a := by simp [Guard.holds,a,setI,write,val]
    refine ⟨v,ha.seq (.no gz hv),?_,?_,rfl,rfl,rfl⟩
    · intro j hj; simp [v,setR,a,setI,write,hj]
    · change v.reals=write _ _ (_+ScalarSimulator.sign bit)
      simp [v,setR,a,setI,write,realReg,val,ScalarSimulator.sign,show u.reals (u.ints 14)=1 from unit]

def sumBits := countdown 11 signBody

def bits {d n} (tape : Tape d n) (start m : ℕ) (cap : start+m≤n) (i : Fin m) : Bool :=
  tape.bits ⟨start+i,by omega⟩

theorem sumBitsExec {d n} (xs : List Bool) (tape : Tape d n) (m : ℕ) (s : State)
    (hm : s.ints 11=m) (unit : realReg s 14=1) (apart : s.ints 13 ≠ s.ints 14)
    (cap : s.coins+m ≤ n) :
    ∃ t, Executes xs tape sumBits s t (56*m+8) ∧
      (∀ j, j≠11 → j≠12 → t.ints j=s.ints j) ∧
      (∀ j, j≠s.ints 13 → t.reals j=s.reals j) ∧
      realReg t 13 = realReg s 13 + ∑ i, ScalarSimulator.sign (bits tape s.coins m cap i) ∧
      t.coins=s.coins+m ∧ t.samples=s.samples ∧ t.outputRev=s.outputRev := by
  induction m generalizing s with
  | zero =>
    refine ⟨s,.untilDone (g:=.zero 11) (s:=s) hm,by simp,by simp,by simp,by simp,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 11 m
    have ha : Executes xs tape (.prim (.dec 11) rfl) s a 8 := by
      apply Executes.prim; simp [step,place,a,setI,hm]
    have hcoin : a.coins < n := by change s.coins < n; omega
    have un : realReg a 14=1 := by simpa [a,realReg,setI,write] using unit
    obtain ⟨b,hb,bi,br,bc,bs,bo⟩ := bodyExec xs tape a hcoin un
    have ib (j : ℕ) (h₁ : j≠11) (h₂ : j≠12) : b.ints j=s.ints j := by
      simpa [a,setI,write,h₁] using bi j h₂
    have b13 : b.ints 13=s.ints 13 := ib 13 (by decide) (by decide)
    have b14 : b.ints 14=s.ints 14 := ib 14 (by decide) (by decide)
    have br' : b.reals=write s.reals (s.ints 13)
        (realReg s 13 + ScalarSimulator.sign (tape.bits ⟨s.coins,hcoin⟩)) := by
      simpa [a,setI,realReg,write] using br
    have hb13 : realReg b 13=realReg s 13+ScalarSimulator.sign (tape.bits ⟨s.coins,hcoin⟩) := by
      simp [realReg,br',b13,write]
    have bm : b.ints 11=m := by simp [bi 11 (by decide),a,setI,write]
    have bu : realReg b 14=1 := by simpa [realReg,br',b14,write,Ne.symm apart] using unit
    change b.coins=s.coins+1 at bc
    have capb : b.coins+m≤n := by omega
    obtain ⟨t,tail,ti,tr,acc,tc,ts,to_⟩ := ih b bm bu (by simpa [b13,b14] using apart) capb
    have test : ¬(Guard.zero 11).holds s := by change s.ints 11 ≠ 0; omega
    refine ⟨t,?_,fun j h₁ h₂ => (ti j h₁ h₂).trans (ib j h₁ h₂),?_,?_,by omega,ts.trans bs,to_.trans bo⟩
    · convert Executes.untilIter test (ha.seq hb) tail using 1; omega
    · intro j hj
      rw [tr j (by rwa [b13]),br',write,if_neg hj]
    · have shifted (i : Fin m) : bits tape s.coins (m+1) cap i.succ=bits tape b.coins m capb i := by
        unfold bits; congr 1; apply Fin.ext; simp +arith [bc]
      rw [Fin.sum_univ_succ,acc,hb13]
      simp only [shifted]
      have z : bits tape s.coins (m+1) cap 0=tape.bits ⟨s.coins,hcoin⟩ := by simp [bits]
      rw [z,add_assoc]

def normalized := Stmt.seq (.prim (.literal 13 0) rfl)
  (.seq (.prim (.literal 14 1) rfl) (.seq sumBits (.prim (.div 13 13 15) rfl)))

/-- The finite code computes the exact sign sum used in the scalar simulator,
including its public normalization, on every admissible machine tape. -/
theorem normalizedExec {d n} (xs : List Bool) (tape : Tape d n) (root : ℕ) (s : State)
    (hr : 0<root) (cnt : s.ints 11=root^2) (norm : realReg s 15=root)
    (apart : s.ints 13≠s.ints 14) (ar : s.ints 13≠s.ints 15) (ur : s.ints 14≠s.ints 15)
    (cap : s.coins+root^2≤n) :
    ∃ t, Executes xs tape normalized s t (56*root^2+32) ∧
      realReg t 13=ScalarSimulator.signs (root^2) (bits tape s.coins (root^2) cap) ∧
      (∀ j, j≠11 → j≠12 → t.ints j=s.ints j) ∧
      (∀ j, j≠s.ints 13 → j≠s.ints 14 → t.reals j=s.reals j) ∧
      t.coins=s.coins+root^2 ∧ t.samples=s.samples ∧ t.outputRev=s.outputRev := by
  let a := setR s 13 0
  let b := setR a 14 1
  have ha : Executes xs tape (.prim (.literal 13 0) rfl) s a 8 := by apply Executes.prim; simp [place,step,a,setR]
  have hb : Executes xs tape (.prim (.literal 14 1) rfl) a b 8 := by apply Executes.prim; simp [place,step,b,setR]
  have unit : realReg b 14=1 := by simp [b,setR,realReg,write]
  obtain ⟨c,hc,ci,cr,val,cc,cs,co⟩ := sumBitsExec xs tape (root^2) b cnt unit apart cap
  have denom : realReg c 15=root := by
    change c.reals (c.ints 15) = _
    rw [ci 15 (by decide) (by decide),cr (b.ints 15) (show b.ints 15 ≠ b.ints 13 from Ne.symm ar)]
    simpa [b,a,setR,write,Ne.symm ar,Ne.symm ur,realReg] using norm
  let t := setR c 13 (realReg c 13/realReg c 15)
  have ht : Executes xs tape (.prim (.div 13 13 15) rfl) c t 8 := by
    apply Executes.prim
    have nz : c.reals (c.ints 15) ≠ 0 := denom.trans_ne (by exact_mod_cast hr.ne')
    simp [step,place,t,setR,realReg,nz]
  refine ⟨t,?_,?_,ci,?_,cc,cs,co⟩
  · convert ha.seq (hb.seq (hc.seq ht)) using 1; omega
  · rw [ScalarSimulator.signs_eq _ (pow_pos hr 2)]
    have reset : realReg b 13=0 := by simp [b,a,setR,realReg,write,apart]
    simp only [reset,zero_add] at val
    simp [t,b,a,setR,realReg,write,show c.reals (c.ints 15)=(root:ℝ) from denom,
      show c.reals (c.ints 13)=_ from val]

  · intro j h₁ h₂
    change write c.reals (c.ints 13) _ j = _
    rw [ci 13 (by decide) (by decide)]
    simp only [write, if_neg (show j ≠ b.ints 13 from h₁)]
    rw [cr j h₁]
    simp [b,a,setR,write,h₁,h₂]

end SeparatedGMM.MachineSigns
