import SeparatedGMM.Machine
import Mathlib.Tactic.Linarith

/-! Structured control flow for the card's finite register machine. Absolute jump
addresses are resolved when a block is placed. Big-step costs count every
executed instruction, including comparisons and jumps around loop bodies. -/
namespace SeparatedGMM.MachineCompiler
open Machine

/-- A primitive instruction advances to the next program address on success. -/
def IsPrimitive : Instr → Bool
  | .jump _ | .jumpZero .. | .jumpLE .. | .halt => false
  | _ => true

inductive Guard where
  | zero (i : ℕ)
  | le (x y : ℕ)

def Guard.jump : Guard → ℕ → Instr
  | .zero i => .jumpZero i
  | .le x y => .jumpLE x y

def Guard.holds (g : Guard) (s : State) : Prop := match g with
  | .zero i => s.ints i = 0
  | .le x y => s.reals (s.ints x) ≤ s.reals (s.ints y)

inductive Stmt where
  | skip
  | prim (op : Instr) (valid : IsPrimitive op)
  | seq (a b : Stmt)
  | branch (g : Guard) (yes no : Stmt)
  | loop (g : Guard) (body : Stmt)
  | until_ (g : Guard) (body : Stmt)

/-- Statically allocated program length, independent of runtime loop counts. -/
def Stmt.width : Stmt → ℕ
  | .skip => 0
  | .prim .. => 1
  | .seq a b => a.width + b.width
  | .branch _ yes no => 1 + no.width + 1 + yes.width
  | .loop _ body => 2 + body.width + 1
  | .until_ _ body => 1 + body.width + 1

def compile (base : ℕ) : Stmt → Program
  | .skip => []
  | .prim op _ => [op]
  | .seq a b => compile base a ++ compile (base + a.width) b
  | .branch g yes no =>
    [g.jump (base + 1 + no.width + 1)] ++ compile (base+1) no ++
      [.jump (base + (.branch g yes no : Stmt).width)] ++ compile (base+1+no.width+1) yes
  | .loop g body =>
    [g.jump (base+2), .jump (base + (.loop g body : Stmt).width)] ++
      compile (base+2) body ++ [.jump base]

  | .until_ g body =>
    [g.jump (base + (.until_ g body : Stmt).width)] ++ compile (base+1) body ++ [.jump base]

@[simp] theorem compile_length (base : ℕ) (c : Stmt) : (compile base c).length = c.width := by
  induction c generalizing base <;> simp_all [compile, Stmt.width] <;> omega

def place (s : State) (pc : ℕ) : State := {s with pc := pc}
@[simp] theorem place_place (s : State) (i j : ℕ) : place (place s i) j = place s j := rfl

/-- Semantics of a finite structured command on the given observation and bit
streams. The credit attached to each constructor is the actual scalar charge. -/
inductive Executes {d n : ℕ} (input : List Bool) (tape : Tape d n) :
    Stmt → State → State → ℕ → Prop where
  | skip (s) : Executes input tape .skip s s 0
  | prim {op valid s t} (h : step input tape (place s 0) op = .next t) :
      Executes input tape (.prim op valid) s t (op.charge d)
  | seq {a b s t u p q} (h : Executes input tape a s t p) (k : Executes input tape b t u q) :
      Executes input tape (.seq a b) s u (p+q)
  | yes {g a b s t p} (test : g.holds s) (h : Executes input tape a s t p) :
      Executes input tape (.branch g a b) s t (8+p)
  | no {g a b s t p} (test : ¬g.holds s) (h : Executes input tape b s t p) :
      Executes input tape (.branch g a b) s t (8+p+8)
  | stop {g a s} (test : ¬g.holds s) : Executes input tape (.loop g a) s s 16
  | iter {g a s t u p q} (test : g.holds s) (h : Executes input tape a s t p)
      (k : Executes input tape (.loop g a) t u q) :
      Executes input tape (.loop g a) s u (8+p+8+q)

  | untilDone {g a s} (test : g.holds s) : Executes input tape (.until_ g a) s s 8
  | untilIter {g a s t u p q} (test : ¬g.holds s) (h : Executes input tape a s t p)
      (k : Executes input tape (.until_ g a) t u q) :
      Executes input tape (.until_ g a) s u (8+p+8+q)

/-- The instruction address, code before it, and suffix are retained in each
placement, allowing nested loops to return to their actual instruction. -/
def Placed (P : Program) (i : ℕ) (block : Program) : Prop :=
  ∃ before after_, before.length = i ∧ P = before ++ block ++ after_

theorem Placed.left {P i a b} (h : Placed P i (a++b)) : Placed P i a := by
  obtain ⟨pre,post,hl,rfl⟩ := h
  exact ⟨pre,b++post,hl,by simp [List.append_assoc]⟩

theorem Placed.right {P i a b} (h : Placed P i (a++b)) : Placed P (i+a.length) b := by
  obtain ⟨pre,post,hl,rfl⟩ := h
  exact ⟨pre++a,post,by simp [hl],by simp [List.append_assoc]⟩

theorem Placed.fetch {P i op} (h : Placed P i [op]) : P[i]? = some op := by
  obtain ⟨pre,post,rfl,rfl⟩ := h
  rw [List.append_assoc, List.getElem?_append_right (by rfl)]
  simp

inductive Trace {d n : ℕ} (P : Program) (input : List Bool) (tape : Tape d n) :
    State → ℕ → ℕ → State → Prop where
  | refl (s) : Trace P input tape s 0 0 s
  | cons {s t u op m c} (fetch : P[s.pc]? = some op) (next : step input tape s op = .next t)
      (tail : Trace P input tape t m c u) : Trace P input tape s (1+m) (op.charge d+c) u

theorem Trace.append {d n P input} {tape : Tape d n} {s t u p q c e}
    (h : Trace P input tape s p c t) (k : Trace P input tape t q e u) :
    Trace P input tape s (p+q) (c+e) u := by
  induction h with
  | refl => simpa using k
  | cons fetch next _ ih => simpa [Nat.add_assoc] using Trace.cons fetch next (ih k)

theorem Trace.steps_le_charge {d n P input} {tape : Tape d n} {s t m c}
    (h : Trace P input tape s m c t) : m ≤ c := by
  induction h with
  | refl => exact le_rfl
  | @cons _ _ _ op _ _ _ _ _ ih =>
    have hc : 1 ≤ op.charge d := by cases op <;> simp +arith [Instr.charge]
    omega

theorem Trace.resume {d n P input} {tape : Tape d n} {s t m c}
    (h : Trace P input tape s m c t) (fuel credit : ℕ) :
    runFrom P input tape (m+fuel) (c+credit) s = runFrom P input tape fuel credit t := by
  induction h with
  | refl => simp
  | @cons s t u op m c fetch next _ ih =>
    rw [show 1+m+fuel=(m+fuel)+1 by omega, runFrom,fetch]
    have h₀ : ¬op.charge d > op.charge d+c+credit := by omega
    simpa [h₀,next,show op.charge d+c+credit - op.charge d = c+credit by omega] using ih

abbrev Travels {d n : ℕ} (P : Program) (input : List Bool) (tape : Tape d n) (s t : State) (c : ℕ) :=
  ∃ m, Trace P input tape s m c t

theorem Travels.trans {d n P input} {tape : Tape d n} {s t u c e}
    (h : Travels P input tape s t c) (k : Travels P input tape t u e) :
    Travels P input tape s u (c+e) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨m+f,hm.append hf⟩

private theorem one {d n P input} {tape : Tape d n} {s t op}
    (fetch : P[s.pc]? = some op) (next : step input tape s op = .next t) :
    Travels P input tape s t (op.charge d) := by
  exact ⟨1,by simpa using Trace.cons fetch next (.refl t)⟩

private theorem primitive_relocate {d n input} {tape : Tape d n} {s t op}
    (valid : IsPrimitive op) (h : step input tape (place s 0) op = .next t) (i : ℕ) :
    step input tape (place s i) op = .next (place t (i+1)) := by
  cases op <;> simp only [IsPrimitive, Bool.false_eq_true] at valid <;> try contradiction
  all_goals simp only [step, place] at h ⊢
  all_goals first | (cases h; rfl) | (split at h <;> rename_i hg <;> simp only [hg,if_true,if_false,dif_pos] <;> (cases h <;> rfl))

private theorem jump {d n P input} {tape : Tape d n} {i j : ℕ}
    (s : State) (h : Placed P i [.jump j]) :
    Travels P input tape (place s i) (place s j) 8 :=
  one (op:=.jump j) h.fetch rfl

private theorem branch_yes {d n P input} {tape : Tape d n} {g : Guard} {i j : ℕ}
    (s : State) (h : Placed P i [g.jump j]) (hg : g.holds s) :
    Travels P input tape (place s i) (place s j) 8 := by
  have ch : (g.jump j).charge d = 8 := by cases g <;> rfl
  rw [←ch]
  apply one (s:=place s i) h.fetch
  cases g <;> simp only [Guard.holds] at hg <;> simp [Guard.jump, step, place, hg]

private theorem branch_no {d n P input} {tape : Tape d n} {g : Guard} {i j : ℕ}
    (s : State) (h : Placed P i [g.jump j]) (hg : ¬g.holds s) :
    Travels P input tape (place s i) (place s (i+1)) 8 := by
  have ch : (g.jump j).charge d = 8 := by cases g <;> rfl
  rw [←ch]
  apply one (s:=place s i) h.fetch
  cases g <;> simp only [Guard.holds] at hg <;> simp [Guard.jump, step, place, hg]

/-- Every structured execution compiles to precisely the claimed number of
credits on the actual machine, at any base inside an enclosing program. -/
theorem compile_exec {d n input} {tape : Tape d n} {cmd s t c}
    (h : Executes input tape cmd s t c) (P : Program) (base : ℕ)
    (placed : Placed P base (compile base cmd)) :
    Travels P input tape (place s base) (place t (base+cmd.width)) c := by
  induction h generalizing base with
  | skip => exact ⟨0,.refl _⟩
  | @prim op valid s t h =>
    exact one placed.fetch (primitive_relocate valid h base)
  | @seq a b s t u p q h k ih ik =>
    exact (by simpa [Stmt.width,Nat.add_assoc] using
      (ih base placed.left).trans (ik (base+a.width) (by simpa using placed.right)))
  | @yes g a b s t p test h ih =>
    have f := branch_yes (input:=input) (tape:=tape) s placed.left.left.left test
    have path := ih (base+1+b.width+1) (by simpa +arith using placed.right)
    simpa [Stmt.width,Nat.add_assoc] using f.trans path
  | @no g a b s t p test h ih =>
    have f := branch_no (input:=input) (tape:=tape) s placed.left.left.left test
    have e := ih (base+1) (by simpa using placed.left.left.right)
    have j := jump (input:=input) (tape:=tape) t (by simpa +arith using placed.left.right :
      Placed P (base+1+b.width) [.jump (base+(.branch g a b : Stmt).width)])
    exact (f.trans e).trans (by simpa [Nat.add_assoc] using j)
  | @stop g a s test =>
    have pair := placed.left.left
    have f := branch_no (input:=input) (tape:=tape) s (pair.left (a:=[g.jump (base+2)]) (b:=[.jump _])) test
    have j := jump (input:=input) (tape:=tape) s (pair.right (a:=[g.jump (base+2)]) (b:=[.jump _]))
    exact f.trans j
  | @iter g a s t u p q test h k ih ik =>
    have pair := placed.left.left
    have f := branch_yes (input:=input) (tape:=tape) s (pair.left (a:=[g.jump (base+2)]) (b:=[.jump _])) test
    have e := ih (base+2) (by simpa using placed.left.right)
    have j := jump (input:=input) (tape:=tape) t (by simpa +arith using placed.right :
      Placed P (base+2+a.width) [.jump base])
    exact ((f.trans e).trans j).trans (ik base placed)

  | @untilDone g a s test =>
    exact branch_yes (tape:=tape) s placed.left.left test
  | @untilIter g a s t u p q test h k ih ik =>
    have f := branch_no (input:=input) (tape:=tape) s placed.left.left test
    have e := ih (base+1) (by simpa using placed.left.right)
    have j := jump (input:=input) (tape:=tape) t (by simpa +arith using placed.right :
      Placed P (base+1+a.width) [.jump base])
    exact ((f.trans e).trans j).trans (ik base placed)

/-- Append the actual halt instruction to a compiled program. -/
def program (cmd : Stmt) : Program := compile 0 cmd ++ [.halt]

/-- A sufficient credit bound pays for the command, every dispatch and its
terminal halt. The result includes the exact words emitted by the command. -/
theorem run_compiled {k d s R t n c : ℕ} {cmd : Stmt} {final_ : State} {tape : Tape d n}
    (h : Executes (unaryInput k d s R t) tape cmd {} final_ c) (cap : c+8 ≤ n) :
    Machine.run (program cmd) k d s R t n tape = some final_.outputRev.reverse := by
  let P := program cmd
  have placed : Placed P 0 (compile 0 cmd) := ⟨[],[.halt],rfl,by simp [P,program]⟩
  obtain ⟨m,hm⟩ := compile_exec h P 0 placed
  have hc := hm.steps_le_charge
  have haltPlaced : Placed P cmd.width [.halt] := ⟨compile 0 cmd,[],compile_length ..,by simp [P,program]⟩
  have haltFetch := haltPlaced.fetch
  let rem := n-m-1
  have sz : m+(rem+1)=n := by dsimp [rem]; omega
  have cr : c+(n-c)=n := by omega
  have tail := hm.resume (rem+1) (n-c)
  rw [sz,cr] at tail
  change runFrom P _ tape n n (place {} 0) = _
  rw [tail]
  have hh : ¬(Instr.halt.charge d > n-c) := by change ¬(8>n-c); omega
  simp [runFrom,place,haltFetch,hh,step]

end SeparatedGMM.MachineCompiler
