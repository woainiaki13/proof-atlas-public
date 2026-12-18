import SeparatedGMM.MachinePilot

/-! The bounded rejection scan tests the last pair first. Overwriting the
candidate at each passing pair returns the earliest passing pair in tape order. -/
namespace SeparatedGMM.MachineReject
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachinePilot

def scores := Stmt.seq (.prim (.sub 22 20 21) rfl)
  (.seq (.prim (.mul 22 22 26) rfl) (.prim (.mul 25 22 22) rfl))
def selectHit := Stmt.branch (.le 25 27) (.prim (.copy 23 22) rfl) .skip
def retreat := Stmt.seq (.prim (.dec 20) rfl) (.prim (.dec 21) rfl)
def body := Stmt.seq scores (.seq selectHit retreat)
def scan := countdown 24 body

def clean (s : State) (j : ℕ) := j≠s.ints 22 ∧ j≠s.ints 23 ∧ j≠s.ints 25

theorem scoreExec {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (hfac : s.ints 26 ≠ s.ints 22) :
    let v := realReg s 26*(realReg s 20-realReg s 21)
    ∃ t, Executes xs tape scores s t 24 ∧ t.ints=s.ints ∧
      t.reals=write (write s.reals (s.ints 22) v) (s.ints 25) (v*v) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro v
  let diff := realReg s 20-realReg s 21
  let a := setR s 22 diff
  let b := setR a 22 v
  let c := setR b 25 (v*v)
  have ha : Executes xs tape (.prim (.sub 22 20 21) rfl) s a 8 := .prim rfl
  have hb : Executes xs tape (.prim (.mul 22 22 26) rfl) a b 8 := by
    apply Executes.prim
    simp [b,a,v,diff,setR,realReg,step,place,write,hfac,mul_comm]
  have hc : Executes xs tape (.prim (.mul 25 22 22) rfl) b c 8 := by
    apply Executes.prim; simp [c,b,a,setR,step,place,write]
  refine ⟨c,ha.seq (hb.seq hc),rfl,?_,rfl,rfl,rfl⟩
  funext j
  by_cases e : j=s.ints 25 <;> by_cases h : j=s.ints 22 <;> simp [a,b,c,setR,write,e,h]

private theorem selected {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ t, Executes xs tape selectHit s t 16 ∧ t.ints=s.ints ∧
      realReg t 23=(if realReg s 25 ≤ realReg s 27 then realReg s 22 else realReg s 23) ∧
      (∀ j, j≠s.ints 23 → t.reals j=s.reals j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧
      t.outputRev=s.outputRev := by
  by_cases g : realReg s 25≤realReg s 27
  · let t := setR s 23 (realReg s 22)
    have copy : Executes xs tape (.prim (.copy 23 22) rfl) s t 8 := .prim rfl
    refine ⟨t,.yes (g:=.le 25 27) g copy,rfl,?_,?_,rfl,rfl,rfl⟩
    · rw [if_pos g]; simp [t,setR,realReg,write]
    · intro j hj; simp [t,setR,write,hj]
  · exact ⟨s,.no (g:=.le 25 27) g (.skip s),rfl,(if_neg g).symm,fun _ _ => rfl,rfl,rfl,rfl⟩

structure Safe (s : State) : Prop where
  fac : clean s (s.ints 26)
  cutoff : clean s (s.ints 27)
  v : s.ints 22≠s.ints 25
  dest : s.ints 23≠s.ints 22 ∧ s.ints 23≠s.ints 25

theorem bodyExec {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (η : ℝ) (he : 0≤η) (hη : realReg s 27=η^2) (hs : Safe s) :
    let v := realReg s 26*(realReg s 20-realReg s 21)
    ∃ t, Executes xs tape body s t 56 ∧ t.ints 20=s.ints 20-1 ∧ t.ints 21=s.ints 21-1 ∧
      (∀ j, j≠20 → j≠21 → t.ints j=s.ints j) ∧
      realReg t 23=(if v∈Set.Icc (-η) η then v else realReg s 23) ∧
      (∀ j, clean s j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  intro v
  obtain ⟨a,ha,ai,ar,as_,ac,ao⟩ := scoreExec xs tape s hs.fac.1
  obtain ⟨b,hb,bi,bv,bunch,bs,bc,bo⟩ := selected xs tape a
  let c := setI b 20 (b.ints 20-1)
  let t := setI c 21 (c.ints 21-1)
  have hc : Executes xs tape (.prim (.dec 20) rfl) b c 8 := .prim rfl
  have ht : Executes xs tape (.prim (.dec 21) rfl) c t 8 := .prim rfl
  refine ⟨t,ha.seq (hb.seq (hc.seq ht)),?_,?_,?_,?_,?_,bs.trans as_,bc.trans ac,bo.trans ao⟩
  · simp [t,c,setI,write,bi,ai]
  · simp [t,c,setI,write,bi,ai]
  · intro j hp hq; simp [t,c,setI,write,hp,hq,bi,ai]
  · have e : realReg t 23=realReg b 23 := by simp [realReg,t,c,setI,write]
    have e22 : realReg a 22=v := by simp [realReg,ar,ai,write,hs.v,v]
    have e23 : realReg a 23=realReg s 23 := by simp [realReg,ar,ai,write,hs.dest.1,hs.dest.2]
    have e25 : realReg a 25=v*v := by simp [realReg,ar,ai,write,v]
    have e27 : realReg a 27=η^2 := by simpa [realReg,ar,ai,write,hs.cutoff.1,hs.cutoff.2.2] using hη
    have interval : v*v ≤ η^2 ↔ v∈Set.Icc (-η) η := by rw [←sq,sq_le_sq,abs_of_nonneg he,abs_le]; rfl
    simp only [e,bv,e22,e23,e25,e27,interval]
  · intro j hj
    change b.reals j=_
    rw [bunch j (by simpa [ai] using hj.2.1),ar]
    simp [write,hj.1,hj.2.2]

private theorem firstSnoc (A : Set ℝ) [DecidablePred (·∈A)] (seed : ℝ) (m : ℕ) (f : Fin (m+1) → ℝ) :
    Sampling.firstHit A seed (m+1) f =
      Sampling.firstHit A (if f (Fin.last m)∈A then f (Fin.last m) else seed) m
        (fun i => f i.castSucc) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (if f 0∈A then f 0 else Sampling.firstHit A seed (m+1) (fun i => f i.succ)) =
      (if f 0∈A then f 0 else Sampling.firstHit A _ m (fun i => f i.succ.castSucc))
    by_cases h : f 0∈A
    · simp [h]
    · simpa only [if_neg h] using ih (fun i => f i.succ)

theorem scanExec {d n} (xs : List Bool) (tape : Tape d n) (m lo hi : ℕ) (v : Fin m → ℝ)
    (η : ℝ) (he : 0≤η) (s : State) (count : s.ints 24=m)
    (ptr : 0<m → s.ints 20=lo+(m-1) ∧ s.ints 21=hi+(m-1))
    (hs : Safe s) (bound : realReg s 27=η^2)
    (safe : ∀ i : Fin m, clean s (lo+i) ∧ clean s (hi+i))
    (value : ∀ i : Fin m, realReg s 26*(s.reals (lo+i)-s.reals (hi+i))=v i) :
    ∃ t, Executes xs tape scan s t (80*m+8) ∧
      realReg t 23=Sampling.firstHit (Set.Icc (-η) η) (realReg s 23) m v ∧
      (∀ j, clean s j → t.reals j=s.reals j) ∧
      (∀ j, j≠20 → j≠21 → j≠24 → t.ints j=s.ints j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero 24) (s:=s) count,rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 24 m
    have ha : Executes xs tape (.prim (.dec 24) rfl) s a 8 := by apply Executes.prim; simp [step,place,a,setI,count]
    have ai (j : ℕ) (h : j≠24) : a.ints j = s.ints j := by simp [a,setI,write,h]
    have aSafe : Safe a := by
      obtain ⟨h,i,j,k⟩ := hs
      exact ⟨by simpa [clean,ai] using h,by simpa [clean,ai] using i,by simpa [ai] using j,by simpa [ai] using k⟩
    have ae : realReg a 27=η^2 := by simpa [realReg,ai,a,setI,write] using bound
    obtain ⟨b,hb,b20,b21,bi,bv,br,bs,bc,bo⟩ := bodyExec xs tape a η he ae aSafe
    have equal (j : ℕ) (h : j≠20) (h' : j≠21) (h'' : j≠24) : b.ints j=s.ints j :=
      (bi j h h').trans (ai j h'')
    have ptrs := ptr (Nat.succ_pos m)
    simp only [Nat.add_one_sub_one] at ptrs
    have p20 : b.ints 20=lo+m-1 := by simpa [ai,ptrs.1] using b20
    have p21 : b.ints 21=hi+m-1 := by simpa [ai,ptrs.2] using b21
    have bp : 0<m → b.ints 20=lo+(m-1) ∧ b.ints 21=hi+(m-1) := by intro pos; omega
    have bh : Safe b := by
      obtain ⟨h,i,j,k⟩ := hs
      exact ⟨by simpa [clean,equal] using h,by simpa [clean,equal] using i,by simpa [equal] using j,by simpa [equal] using k⟩
    have frame (j) (hj : clean s j) : b.reals j=s.reals j := br j (by simpa [clean,ai] using hj)
    have beq (i : ℕ) (h : i≠20) (h' : i≠21) (h'' : i≠24) (cl : clean s (s.ints i)) :
        realReg b i=realReg s i := by simpa only [realReg,equal i h h' h''] using frame _ cl
    have e26 := beq 26 (by decide) (by decide) (by decide) hs.fac
    have e27 := (beq 27 (by decide) (by decide) (by decide) hs.cutoff).trans bound
    have protect (j : Fin m) : clean b (lo+j) ∧ clean b (hi+j) := by simpa [clean,equal] using safe j.castSucc
    have read (j : Fin m) : realReg b 26*(b.reals (lo+j)-b.reals (hi+j))=v j.castSucc := by
      rw [e26,frame (lo+j) (safe j.castSucc).1,frame (hi+j) (safe j.castSucc).2]
      exact value j.castSucc
    have bm : b.ints 24=m := by simp [bi 24 (by decide) (by decide),a,setI,write]
    obtain ⟨t,tail,out,keep,ints,ts,tc,to_⟩ := ih (fun j => v j.castSucc) b bm bp bh e27 protect read
    have last : realReg a 26*(realReg a 20-realReg a 21)=v (Fin.last m) := by
      simpa [realReg,a,setI,write,ptrs] using value (Fin.last m)
    have test : ¬(Guard.zero 24).holds s := by change s.ints 24≠0; omega
    refine ⟨t,?_,?_,?_,fun j h₁ h₂ h₃ => (ints j h₁ h₂ h₃).trans (equal j h₁ h₂ h₃),ts.trans bs,tc.trans bc,to_.trans bo⟩
    · convert Executes.untilIter test (ha.seq hb) tail using 1; omega
    · rw [out,bv,last,firstSnoc]; rfl
    · intro j hj
      exact (keep j (by simpa [clean,equal] using hj)).trans (frame j hj)

end SeparatedGMM.MachineReject
