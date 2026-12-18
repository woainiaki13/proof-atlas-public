import SeparatedGMM.MachineInput
import SeparatedGMM.Statement

/-! Counted loops and a uniform fallback that writes all k(d+2) output words. -/
namespace SeparatedGMM.MachineOutput
open Machine MachineCompiler MachineInput

def countdown (counter : ℕ) (body : Stmt) :=
  Stmt.until_ (.zero counter) (.seq (.prim (.dec counter) rfl) body)

/-- A loop emits one block per iteration while preserving its requested invariant.
The formula includes the decrement, the comparison and the backward jump. -/
theorem countdownExec {d n} (xs : List Bool) (tape : Tape d n) (counter : ℕ) (body : Stmt)
    (cost : ℕ) (word : List ℝ) (I : State → Prop)
    (iteration : ∀ s, I s → 0 < s.ints counter →
      ∃ t, Executes xs tape body (setI s counter (s.ints counter-1)) t cost ∧
        t.ints counter = s.ints counter-1 ∧ I t ∧ t.outputRev = word.reverse ++ s.outputRev)
    (m : ℕ) (s : State) (invariant : I s) (hm : s.ints counter=m) :
    ∃ t, Executes xs tape (countdown counter body) s t (m*(24+cost)+8) ∧
      t.ints counter = 0 ∧ I t ∧
      t.outputRev = (List.replicate m word).flatten.reverse ++ s.outputRev := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add]
    exact ⟨s,Executes.untilDone (g:=.zero counter) (s:=s) hm,hm,invariant,by simp⟩
  | succ m ih =>
    have pos : 0 < s.ints counter := by omega
    obtain ⟨t,exec,ht,hI,htout⟩ := iteration s invariant pos
    have dec : Executes xs tape (.prim (.dec counter) rfl) s (setI s counter (s.ints counter-1)) 8 :=
      Executes.prim rfl
    obtain ⟨u,tail,hu,huI,uout⟩ := ih t hI (by omega)
    have test : ¬(Guard.zero counter).holds s := Nat.ne_of_gt pos
    refine ⟨u,?_,hu,huI,?_⟩
    · convert Executes.untilIter test (dec.seq exec) tail using 1; simp +arith [Nat.add_mul]
    · simpa [List.replicate_succ,htout,List.append_assoc] using uout

def emitConst (q : ℚ) :=
  Stmt.seq (.prim (.literal 7 q) rfl) (.prim (.emit 7) rfl)

theorem emitConstExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (q : ℚ) :
    ∃ t, Executes xs tape (emitConst q) s t 16 ∧ t.ints=s.ints ∧ t.outputRev=(q:ℝ)::s.outputRev := by
  let a := { s with pc := 1, reals := write s.reals (s.ints 7) (q:ℝ) }
  let b := { a with pc := 1, outputRev := a.reals (a.ints 7)::a.outputRev }
  have h : Executes xs tape (.prim (.literal 7 q) rfl) s a 8 := .prim rfl
  have k : Executes xs tape (.prim (.emit 7) rfl) a b 8 := .prim rfl
  exact ⟨b,h.seq k,rfl,by simp [b,a,write]⟩

def zeros (s d : ℕ) : List ℝ := List.replicate d 0 ++ List.replicate s 1

def row (q : ℚ) := Stmt.seq (emitConst q)
  (.seq (.prim (.icopy 6 0) rfl) (.seq (countdown 6 (emitConst 0)) (emitConst 1)))

theorem rowExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (q : ℚ) (D : ℕ)
    (hd : s.ints 0=D) :
    ∃ t, Executes xs tape (row q) s t (40*D+48) ∧
      (∀ j, j≠6 → t.ints j=s.ints j) ∧
      t.outputRev = ((q:ℝ)::zeros 1 D).reverse ++ s.outputRev := by
  obtain ⟨a,ha,ai,ao⟩ := emitConstExec xs tape s q
  let b := setI a 6 (a.ints 0)
  have hb : Executes xs tape (.prim (.icopy 6 0) rfl) a b 8 := .prim rfl
  let I (u : State) := ∀ j, j≠6 → u.ints j=s.ints j
  have bi : I b := by intro j hj; simp [b,setI,write,hj,ai]
  have cnt : b.ints 6=D := by simp [b,setI,write,ai,hd]
  have iteration (u : State) (hu : I u) (_ : 0 < u.ints 6) :
      ∃ t, Executes xs tape (emitConst 0) (setI u 6 (u.ints 6-1)) t 16 ∧
        t.ints 6=u.ints 6-1 ∧ I t ∧ t.outputRev = ([0]:List ℝ).reverse ++ u.outputRev := by
    obtain ⟨t,ex,ti,out⟩ := emitConstExec xs tape (setI u 6 (u.ints 6-1)) 0
    exact ⟨t,ex,by simp [ti,setI,write], fun j hj => by simp [ti,setI,write,hj,hu j hj],by simpa [setI] using out⟩
  obtain ⟨c,hc,_,hI,cout⟩ := countdownExec xs tape 6 _ 16 [0] I iteration D b bi cnt
  obtain ⟨t,ht,ti,tout⟩ := emitConstExec xs tape c 1
  refine ⟨t,?_,fun j h => (congrFun ti j).trans (hI j h),?_⟩
  · convert ha.seq (hb.seq (hc.seq ht)) using 1; omega
  · have flat : (List.replicate D ([0]:List ℝ)).flatten=List.replicate D 0 := by
      induction D with
      | zero => rfl
      | succ D ih => simp [List.replicate_succ]
    simp [flat,b,setI,ao,cout,tout,zeros,List.append_assoc]

/-- One active standard Gaussian and k−1 zero-weight standard Gaussian copies
give a valid description with exactly the required number of entries. -/
def fallbackParams (k d : ℕ) (hk : 0 < k) : Parameters k d where
  weight i := if i=⟨0,hk⟩ then 1 else 0
  center _ _ := 0
  scale _ := 1
  total := by simp
  positive _ := by norm_num

theorem fallbackWords (k d : ℕ) (hk : 0 < k) :
    (fallbackParams k d hk).words =
      (1::zeros 1 d) ++ (List.replicate (k-1) (0::zeros 1 d)).flatten := by
  cases k with
  | zero => omega
  | succ k =>
    simp [Parameters.words,fallbackParams,List.ofFn_succ,zeros,List.ofFn_const]

def fallback := Stmt.seq (row 1) (.seq (.prim (.icopy 5 1) rfl)
  (.seq (.prim (.dec 5) rfl) (countdown 5 (row 0))))

theorem fallbackExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k : ℕ)
    (hk : 0 < k) (hd : s.ints 0=d) (hc : s.ints 1=k) :
    ∃ t, Executes xs tape fallback s t (40*d+72+(k-1)*(72+40*d)) ∧
      t.outputRev = (fallbackParams k d hk).words.reverse ++ s.outputRev := by
  obtain ⟨a,ha,ai,aw⟩ := rowExec xs tape s 1 d hd
  let b := setI a 5 (a.ints 1)
  let c := setI b 5 (b.ints 5-1)
  have hb : Executes xs tape (.prim (.icopy 5 1) rfl) a b 8 := .prim rfl
  have hdec : Executes xs tape (.prim (.dec 5) rfl) b c 8 := .prim rfl
  have cin : c.ints 5=k-1 := by simp [c,b,setI,write,ai 1 (by decide),hc]
  let I (u : State) := u.ints 0 = d
  have cd : I c := by simp [I,c,b,setI,write,ai 0 (by decide),hd]
  have iteration (u : State) (hu : I u) (_ : 0<u.ints 5) :
      ∃ t, Executes xs tape (row 0) (setI u 5 (u.ints 5-1)) t (40*d+48) ∧
        t.ints 5=u.ints 5-1 ∧ I t ∧ t.outputRev=(0::zeros 1 d).reverse++u.outputRev := by
    have hd' : (setI u 5 (u.ints 5-1)).ints 0=d := by simpa [setI,write] using hu
    obtain ⟨t,h,ti,out⟩ := rowExec xs tape _ 0 d hd'
    refine ⟨t,h,?_,(ti 0 (by decide)).trans hd',?_⟩
    · simpa [setI,write] using ti 5 (by decide)
    · simpa [setI] using out
  obtain ⟨t,h,_,_,out⟩ := countdownExec xs tape 5 _ _ _ I iteration (k-1) c cd cin
  refine ⟨t,?_,?_⟩
  · convert ha.seq (hb.seq (hdec.seq h)) using 1; ring
  · simpa [fallbackWords,c,b,setI,aw,List.append_assoc] using out

/-- Complete fallback code, independent of all five inputs and mixture parameters. -/
def defaultProgram := program (.seq (readAll 0 5 5) fallback)

theorem defaultProgramRuns (k d s R t budget : ℕ) (hk : 0<k) (tape : Tape d budget)
    (cap : 32*(d+k+s+R+t)+40*d+200+(k-1)*(72+40*d) ≤ budget) :
    Machine.run defaultProgram k d s R t budget tape = some (fallbackParams k d hk).words := by
  obtain ⟨a,ha,hd,hk',_,_,_,_,_,out,_⟩ := publicInputs k d s R t budget tape
  obtain ⟨z,hz,words⟩ := fallbackExec _ tape a k hk hd hk'
  simpa [words,out] using run_compiled (ha.seq hz) (by omega)

end SeparatedGMM.MachineOutput
