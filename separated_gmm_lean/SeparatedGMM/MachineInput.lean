import SeparatedGMM.MachineCompiler

/-! Decode the unary word stream used by Machine.run into the integer bank. -/
namespace SeparatedGMM.MachineInput
open Machine MachineCompiler

def setI (s : State) (i v : ℕ) : State := { s with pc := 1, ints := write s.ints i v }
def takeBit (s : State) (i : ℕ) (v : Bool) : State :=
  { setI s i v.toNat with inputPos := s.inputPos+1 }

def input (i : ℕ) := Stmt.prim (.input i) rfl
def inc (i : ℕ) := Stmt.prim (.inc i) rfl
def clear (i : ℕ) := Stmt.prim (.iconst i 0) rfl
def rest (i flag : ℕ) := Stmt.until_ (.zero flag) (.seq (inc i) (input flag))
def read (i flag : ℕ) := Stmt.seq (clear i) (.seq (input flag) (rest i flag))

theorem bitExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (i : ℕ) (b : Bool)
    (h : xs[s.inputPos]? = some b) :
    Executes xs tape (input i) s (takeBit s i b) 8 := by
  apply Executes.prim
  cases b <;> simp [step, place, takeBit, setI,h]

def post (s t : State) (i flag m : ℕ) : Prop :=
  t.ints i = m ∧ t.ints flag = 0 ∧
  (∀ j, j ≠ i → j ≠ flag → t.ints j = s.ints j) ∧
  t.reals = s.reals ∧ t.samples = s.samples ∧ t.coins = s.coins ∧ t.outputRev=s.outputRev

private theorem restExec {d n} (xs : List Bool) (tape : Tape d n) (i flag : ℕ) (diff : i≠flag)
    (m : ℕ) (s : State) (current : s.ints flag = if m=0 then 0 else 1)
    (future : ∀ j < m, xs[s.inputPos+j]? = some (decide (j+1<m))) :
    ∃ t, Executes xs tape (rest i flag) s t (32*m+8) ∧
      t.inputPos = s.inputPos+m ∧ post s t i flag (s.ints i+m) := by
  induction m generalizing s with
  | zero =>
    refine ⟨s,Executes.untilDone (by simpa [Guard.holds] using current),?_,?_⟩
    · simp
    · simp_all [post]
  | succ m ih =>
    let a := setI s i (s.ints i+1)
    let b := takeBit a flag (decide (0 < m))
    have ha : Executes xs tape (inc i) s a 8 := Executes.prim rfl
    have hb : Executes xs tape (input flag) a b 8 := bitExec xs tape a flag _ (by
      simpa [a,setI] using future 0 (Nat.succ_pos m))
    have cg : b.ints flag = (if m=0 then 0 else 1) := by
      by_cases h : m=0
      · simp [b,takeBit,setI,write,h]
      · simp [b,takeBit,setI,write,h,Nat.pos_of_ne_zero h]
    have fut (j) (hj : j<m) : xs[b.inputPos+j]? = some (decide (j+1<m)) := by
      simpa +arith [b,a,takeBit,setI] using
        future (j+1) (Nat.succ_lt_succ hj)
    obtain ⟨t,exec,pos,hi,hf,untouched,hr,hsa,hc,ho⟩ := ih b cg fut
    have g : ¬(Guard.zero flag).holds s := by simp [Guard.holds,current]
    refine ⟨t,?_,?_,?_,hf,?_,hr,hsa,hc,ho⟩
    · convert Executes.untilIter g (ha.seq hb) exec using 1; omega
    · simpa [b,a,takeBit,setI,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using pos
    · simpa [b,a,takeBit,setI,write,diff,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi
    · intro j hji hjf
      simpa [b,a,takeBit,setI,write,hji,hjf] using untouched j hji hjf

/-- A unary integer takes exactly 32m+24 credits and consumes its delimiter. -/
theorem readExec {d n} (xs : List Bool) (tape : Tape d n) (i flag : ℕ) (diff : i≠flag)
    (m : ℕ) (s : State)
    (digits : ∀ j ≤ m, xs[s.inputPos+j]? = some (decide (j<m))) :
    ∃ t, Executes xs tape (read i flag) s t (32*m+24) ∧ t.inputPos=s.inputPos+m+1 ∧ post s t i flag m := by
  let a := setI s i 0
  let b := takeBit a flag (decide (0<m))
  have ha : Executes xs tape (clear i) s a 8 := Executes.prim rfl
  have hb : Executes xs tape (input flag) a b 8 := bitExec xs tape a flag _ (by simpa [a,setI] using digits 0 (Nat.zero_le _))
  have cg : b.ints flag = (if m=0 then 0 else 1) := by
    by_cases h : m=0
    · simp [b,takeBit,setI,write,h]
    · simp [b,takeBit,setI,write,h,Nat.pos_of_ne_zero h]
  have fut (j) (hj : j<m) : xs[b.inputPos+j]? = some (decide (j+1<m)) := by
    simpa [b,a,takeBit,setI,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using digits (j+1) hj
  obtain ⟨t,exec,pos,hi,hf,untouched,hr,hsa,hc,ho⟩ := restExec xs tape i flag diff m b cg fut
  refine ⟨t,?_,?_,?_,hf,?_,hr,hsa,hc,ho⟩
  · convert ha.seq (hb.seq exec) using 1; omega
  · simpa [b,a,takeBit,setI,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using pos
  · simpa [b,a,takeBit,setI,write,diff] using hi
  · intro j hji hjf
    simpa [b,a,takeBit,setI,write,hji,hjf] using untouched j hji hjf

def unary (m : ℕ) := List.replicate m true ++ [false]

private theorem digit (pre suf : List Bool) (m j : ℕ) (hj : j≤m) :
    (pre ++ unary m ++ suf)[pre.length+j]? = some (decide (j<m)) := by
  rw [List.append_assoc,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  by_cases lt : j<m
  · rw [List.getElem?_append_left (by simp +arith [unary]; omega)]
    rw [unary,List.getElem?_append_left (by simpa using lt)]
    simp [lt]
  · have h : j=m := by omega
    subst j
    simp [unary,List.append_assoc]

def encode (values : List ℕ) := values.flatMap unary

def readAll (first flag : ℕ) : ℕ → Stmt
  | 0 => .skip
  | m+1 => .seq (read first flag) (readAll (first+1) flag m)

def store (first flag : ℕ) (v : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [] => v
  | x::xs => store (first+1) flag (write (write v first x) flag 0) xs

private theorem bankOfPost {s t : State} {i flag m} (h : post s t i flag m) :
    t.ints = write (write s.ints i m) flag 0 := by
  obtain ⟨hi,hf,eq,_⟩ := h
  funext j
  by_cases e : j=flag
  · simpa [e,write] using hf
  by_cases q : j=i
  · subst j; simp [write,e,hi]
  · simpa [write,e,q] using eq j q e

/-- Sequential decoding reads exactly the provided prefix of unary integers.
The input may include additional fields to be consumed by another command. -/
theorem readAllExec {d n} (tape : Tape d n) (values : List ℕ) (first flag : ℕ)
    (space : first+values.length ≤ flag) (xs pre suf : List Bool) (s : State)
    (inputEq : xs=pre++encode values++suf) (start : s.inputPos=pre.length) :
    ∃ t, Executes xs tape (readAll first flag values.length) s t (32*values.sum+24*values.length) ∧
      t.inputPos = pre.length+(encode values).length ∧ t.ints=store first flag s.ints values ∧
      t.reals=s.reals ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction values generalizing first pre s with
  | nil => exact ⟨s,.skip s,start,rfl,rfl,rfl,rfl,rfl⟩
  | cons x rest ih =>
    have hs : first≠flag := by simp at space; omega
    have dg (j) (hj : j≤x) : xs[s.inputPos+j]? = some (decide (j<x)) := by
      simpa [inputEq,start,encode,List.append_assoc] using digit pre (encode rest++suf) x j hj
    obtain ⟨a,ha,pos,post_⟩ := readExec xs tape first flag hs x s dg
    have in' : xs=(pre++unary x)++encode rest++suf := by simpa [encode,List.append_assoc] using inputEq
    have start' : a.inputPos=(pre++unary x).length := by simpa +arith [unary,start] using pos
    obtain ⟨b,hb,posb,ib,rb,sb,cb,ob⟩ := ih (first+1) (by simpa +arith using space) (pre++unary x) a in' start'
    have bank := bankOfPost post_
    obtain ⟨_,_,_,ra,sa,ca,oa⟩ := post_
    refine ⟨b,?_,?_,?_,rb.trans ra,sb.trans sa,cb.trans ca,ob.trans oa⟩
    · convert ha.seq hb using 1; simp +arith [Nat.mul_add]
    · simpa +arith [encode] using posb
    · simpa only [store,bank] using ib

/-- Registers zero through four hold d,k,s,R,t after parsing the public input. -/
theorem publicInputs (k d s R t n : ℕ) (tape : Tape d n) :
    ∃ z, Executes (unaryInput k d s R t) tape (readAll 0 5 5) {} z
      (32*(d+k+s+R+t)+120) ∧ z.ints 0=d ∧ z.ints 1=k ∧ z.ints 2=s ∧ z.ints 3=R ∧
      z.ints 4=t ∧ z.samples=0 ∧ z.coins=0 ∧ z.outputRev=[] ∧ z.reals=(fun _ => 0) := by
  obtain ⟨z,h,_,regs,hr,hs,hc,ho⟩ := readAllExec tape [d,k,s,R,t] 0 5 (by simp)
    (unaryInput k d s R t) [] [] {} (by simp [unaryInput,encode,unary]) rfl
  refine ⟨z,?_,?_,?_,?_,?_,?_,hs,hc,ho,hr⟩
  · simpa +arith using h
  all_goals simp [regs,store,write]

end SeparatedGMM.MachineInput
