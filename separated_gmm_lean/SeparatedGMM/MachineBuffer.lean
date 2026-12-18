import SeparatedGMM.MachineOutput

/-! Serialization for parameter arrays in consecutive scalar real registers.
Both successful and failed computations use the same compiled exit code. -/
namespace SeparatedGMM.MachineBuffer
open Machine MachineCompiler MachineInput MachineOutput

def words (v : ℕ → ℝ) (base count : ℕ) := List.ofFn (fun i : Fin count => v (base+i))

@[simp] theorem zeroWords (v : ℕ → ℝ) (b : ℕ) : words v b 0 = [] := by simp [words]

theorem nextWords (v : ℕ → ℝ) (b m : ℕ) :
    words v b (m+1) = v b :: words v (b+1) m := by
  simp [words,List.ofFn_succ,Nat.add_left_comm,Nat.add_comm]

def flush (counter ptr : ℕ) :=
  countdown counter (.seq (.prim (.emit ptr) rfl) (.prim (.inc ptr) rfl))

theorem flushExec {d n} (xs : List Bool) (tape : Tape d n) (counter ptr : ℕ)
    (diff : counter≠ptr) (m : ℕ) (s : State) (hm : s.ints counter=m) :
    ∃ t, Executes xs tape (flush counter ptr) s t (40*m+8) ∧ t.reals=s.reals ∧
      t.outputRev = (words s.reals (s.ints ptr) m).reverse ++ s.outputRev := by
  induction m generalizing s with
  | zero => exact ⟨s,Executes.untilDone (g:=.zero counter) (s:=s) hm,rfl,by simp⟩
  | succ m ih =>
    let a := setI s counter m
    let b := {a with pc:=1,outputRev:=a.reals (a.ints ptr)::a.outputRev}
    let c := setI b ptr (b.ints ptr+1)
    have test : ¬(Guard.zero counter).holds s := by change s.ints counter ≠ 0; omega
    have ha : Executes xs tape (.prim (.dec counter) rfl) s a 8 := by
      apply Executes.prim
      simp [a,setI,place,step,hm]
    have hb : Executes xs tape (.prim (.emit ptr) rfl) a b 8 := .prim rfl
    have hc : Executes xs tape (.prim (.inc ptr) rfl) b c 8 := .prim rfl
    have cc : c.ints counter=m := by simp [a,b,c,setI,write,diff]
    obtain ⟨t,tail,mem,out⟩ := ih c cc
    refine ⟨t,?_,mem,?_⟩
    · convert Executes.untilIter test (ha.seq (hb.seq hc)) tail using 1; omega
    · simpa [nextWords,c,b,a,setI,write,Ne.symm diff,List.append_assoc] using out

/-- The success flag is zero. Register 8 holds the number of prepared output
words, and register 9 points to the first word. Registers 0 and 1 retain d,k. -/
def finish := Stmt.branch (.zero 10) (flush 8 9) fallback

theorem finishSuccess {d n} (xs : List Bool) (tape : Tape d n) (s : State) (ok : s.ints 10=0) :
    ∃ z, Executes xs tape finish s z (40*(s.ints 8)+16) ∧
      z.outputRev=(words s.reals (s.ints 9) (s.ints 8)).reverse++s.outputRev := by
  obtain ⟨z,ex,_,out⟩ := flushExec xs tape 8 9 (by decide) (s.ints 8) s rfl
  refine ⟨z,?_,out⟩
  convert Executes.yes (g:=.zero 10) (s:=s) (a:=flush 8 9) (b:=fallback) ok ex using 1; omega

theorem finishFailure {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k : ℕ)
    (hk : 0<k) (hd : s.ints 0=d) (hc : s.ints 1=k) (failure : s.ints 10≠0) :
    ∃ z, Executes xs tape finish s z (40*d+88+(k-1)*(72+40*d)) ∧
      z.outputRev=(fallbackParams k d hk).words.reverse++s.outputRev := by
  obtain ⟨z,ex,out⟩ := fallbackExec xs tape s k hk hd hc
  refine ⟨z,?_,out⟩
  convert Executes.no (g:=.zero 10) (s:=s) (a:=flush 8 9) (b:=fallback) failure ex using 1; omega

/-- Wrap the same finite learning command in the verified unary parser and
observable exit branch. The code is independent of the tape and the dimensions. -/
def learner (body : Stmt) := program (.seq (readAll 0 5 5) (.seq body finish))

/-- The middle computation may return an arbitrary serialized valid list on
success. On failure its buffer is ignored. No label or true parameter is used
by any of the three compiled blocks. -/
theorem learnerRuns {k d s R t n : ℕ} (hk : 0 < k) (tape : Tape d n)
    (body : Stmt) (result : Parameters k d)
    (middle : ∀ a : State, a.ints 0=d → a.ints 1=k → a.ints 2=s → a.ints 3=R →
      a.ints 4=t → a.samples=0 → a.coins=0 → a.outputRev=[] → a.reals=(fun _ => 0) →
      ∃ b c, Executes (unaryInput k d s R t) tape body a b c ∧ b.outputRev=[] ∧
        (b.ints 10=0 →
          words b.reals (b.ints 9) (b.ints 8)=result.words ∧
          32*(d+k+s+R+t)+c+40*(b.ints 8)+144≤n) ∧
        (b.ints 10≠0 → b.ints 0=d ∧ b.ints 1=k ∧ result=fallbackParams k d hk ∧
          32*(d+k+s+R+t)+c+40*d+216+(k-1)*(72+40*d)≤n)) :
    Machine.run (learner body) k d s R t n tape = some result.words := by
  obtain ⟨a,ha,hd,hk',hs,hR,ht,hsa,hco,hout,hr⟩ := publicInputs k d s R t n tape
  obtain ⟨b,c,hb,bo,ok,bad⟩ := middle a hd hk' hs hR ht hsa hco hout hr
  by_cases ready : b.ints 10=0
  · obtain ⟨eq,cap⟩ := ok ready
    obtain ⟨z,hz,w⟩ := finishSuccess _ tape b ready
    simpa [w,bo,eq] using run_compiled (ha.seq (hb.seq hz)) (by omega)
  · obtain ⟨hd,hk',eq,cap⟩ := bad ready
    obtain ⟨z,hz,w⟩ := finishFailure _ tape b k hk hd hk' ready
    simpa [w,bo,eq] using run_compiled (ha.seq (hb.seq hz)) (by omega)

end SeparatedGMM.MachineBuffer
