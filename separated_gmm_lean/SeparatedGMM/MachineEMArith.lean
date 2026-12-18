import SeparatedGMM.MachineEMLoops

/-! Checked lowering of the EM straight-line arithmetic. All operations have
machine implementations with positive guards. The semantic side conditions
are only the guards evaluated on intermediate register values. -/
namespace SeparatedGMM.MachineEMArith
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops

inductive Scalar where
  | lit (v : ℕ) (q : ℚ)
  | cp (v x : ℕ)
  | plus (v x y : ℕ)
  | sub (v x y : ℕ)
  | mul (v x y : ℕ)
  | div (v x y : ℕ)
  | sqrt (v x : ℕ)

def Scalar.op : Scalar → Op
  | .lit v q => .literal v q | .cp v x => .copy v x
  | .plus v x y => .plus v x y | .sub v x y => .minus v x y
  | .mul v x y => .times v x y | .div v x y => .quotient v x y
  | .sqrt v x => .root v x

def readR (s : State) (v : ℕ) := realReg s (ptr v)
def storeR (s : State) (v : ℕ) (y : ℝ) := setR s (ptr v) y

noncomputable def Scalar.run (s : State) : Scalar → State
  | .lit v q => storeR s v q
  | .cp v x => storeR s v (readR s x)
  | .plus v x y => storeR s v (readR s x+readR s y)
  | .sub v x y => storeR s v (readR s x-readR s y)
  | .mul v x y => storeR s v (readR s x*readR s y)
  | .div v x y => storeR s v (readR s x/readR s y)
  | .sqrt v x => storeR s v (Real.sqrt (readR s x))

def Scalar.valid (s : State) : Scalar → Prop
  | .div _ _ y | .sqrt _ y => readR s 0=0 ∧ 0<readR s y
  | _ => True

theorem resetZero (s : State) (h : readR s 0=0) : setR s zeroPtr 0=place s 1 := by
  have eq : write s.reals (s.ints zeroPtr) 0 =s.reals := by
    funext j; by_cases hj : j=s.ints zeroPtr
    · simpa [write,hj,readR,realReg,zeroPtr] using h.symm
    · simp [write,hj]
  simp [setR,place,eq]

theorem scalarExec {d n} (xs : List Bool) (tape : Tape d n) (v : Scalar) (s : State)
    (ok : v.valid s) : ∃ c, Executes xs tape v.op.code s (v.run s) c ∧ c≤32 := by
  cases v with
  | lit v q | cp v q => exact ⟨8,.prim rfl,by decide⟩
  | plus v a b | sub v a b | mul v a b => exact ⟨8,.prim rfl,by decide⟩
  | div v a b | sqrt v b =>
    all_goals
      obtain ⟨zero,pos⟩ := ok
      have lit : Executes xs tape (.prim (.literal zeroPtr 0) rfl) s (place s 1) 8 := by
        rw [←resetZero s zero]; apply Executes.prim; simp [step,place,setR]
      have test : ¬(Guard.le (ptr b) zeroPtr).holds (place s 1) := by
        change ¬readR s b≤readR s 0; rwa [zero,not_le]
    all_goals first
    | exact ⟨32,lit.seq (.no test (MachineEMKernel.divExec xs tape (place s 1) _ _ _ pos.ne')),by decide⟩
    | have ex : Executes xs tape (.prim (.sqrt (ptr v) (ptr b)) rfl) (place s 1)
          ((Scalar.sqrt v b).run s) 8 := by
        apply Executes.prim
        simp [step,place,setR,Scalar.run,storeR,readR,realReg]; exact pos.le
      exact ⟨32,lit.seq (.no test ex),by decide⟩

def command : List Scalar → Block
  | [] => .skip | a::l => .seq (.op a.op) (command l)

noncomputable def run (s : State) : List Scalar → State
  | [] => s | a::l => run (a.run s) l

def Valid (s : State) : List Scalar → Prop
  | [] => True | a::l => a.valid s ∧ Valid (a.run s) l

theorem runExec {d n} (xs : List Bool) (tape : Tape d n) (l : List Scalar)
    (s : State) (dep : ℕ) (ok : Valid s l) :
    ∃ c, Executes xs tape ((command l).compile dep) s (run s l) c ∧ c≤32*l.length := by
  induction l generalizing s with
  | nil => exact ⟨0,.skip _,le_rfl⟩
  | cons a l ih =>
    obtain ⟨c,ex,bc⟩ := scalarExec xs tape a s ok.1
    obtain ⟨e,ek,be⟩ := ih (a.run s) ok.2
    exact ⟨c+e,ex.seq ek,by simp; omega⟩

@[simp] theorem read_store (s : State) (v w : ℕ) (y : ℝ) :
    readR (storeR s v y) w = if s.ints (ptr w)=s.ints (ptr v) then y else readR s w := rfl

@[simp] theorem ints_store (s : State) (v : ℕ) (y : ℝ) : (storeR s v y).ints=s.ints := rfl

theorem sameInts (s : State) (l : List Scalar) : (run s l).ints=s.ints := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [run,ih]; cases a <;> rfl

theorem noSamples (s : State) (l : List Scalar) : (run s l).samples=s.samples := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [run,ih]; cases a <;> rfl

def Scalar.dst : Scalar → ℕ
  | .lit v _ | .cp v _ | .plus v _ _ | .sub v _ _ | .mul v _ _ | .div v _ _ | .sqrt v _ => v

theorem runKeeps (s : State) (l : List Scalar) (j : ℕ)
    (avoid : ∀ op∈l,j≠s.ints (ptr op.dst)) : (run s l).reals j=s.reals j := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have ai : (a.run s).ints=s.ints := by cases a <;> rfl
    rw [run,ih _ (fun op h => by rw [ai]; exact avoid op (List.mem_cons_of_mem a h))]
    have neq := avoid a (List.mem_cons_self ..)
    cases a <;> simp [Scalar.dst] at neq <;> simp [Scalar.run,storeR,setR,write,neq]

/-- Layout of fixed real scalar cells for all user-level arithmetic blocks. -/
def Fixed (s : State) : Prop := ∀ v≤22, s.ints (ptr v)=v

def coordOps : List Scalar := [.sub 6 47 48,.div 6 6 12]
def normalizeOps : List Scalar := [.div 10 50 5]
def finalizeWeightOps : List Scalar := [.div 19 46 2]
def finalizeMeanOps : List Scalar :=
  [.div 20 46 2,.div 20 20 19,.mul 15 20 20,.plus 17 17 15,.mul 15 12 20,.plus 45 45 15]
def finalizeScaleOps : List Scalar :=
  [.div 18 46 2,.div 18 18 19,.sub 18 18 17,.mul 15 12 12,.div 15 15 3,.mul 18 15 18,.sqrt 45 18]

theorem coordSpec (s : State) (f : Fixed s) (z : readR s 0=0) (pos : 0<readR s 12) :
    Valid s coordOps ∧ readR (run s coordOps) 6 = (readR s 47-readR s 48)/readR s 12 := by
  simp [coordOps, Valid,run,Scalar.run,Scalar.valid,f 0 (by decide),f 6 (by decide),
    f 12 (by decide), z,pos]

theorem normalizeSpec (s : State) (z : readR s 0=0) (pos : 0<readR s 5) :
    Valid s normalizeOps ∧ readR (run s normalizeOps) 10 = readR s 50 / readR s 5 := by
  simp [normalizeOps,Valid,run,Scalar.run,Scalar.valid,z,pos]

theorem weightSpec (s : State) (z : readR s 0=0) (pos : 0<readR s 2) :
    Valid s finalizeWeightOps ∧ readR (run s finalizeWeightOps) 19 = readR s 46 / readR s 2 := by
  simp [finalizeWeightOps,Valid,run,Scalar.run,Scalar.valid,z,pos]

theorem meanSpec (s : State) (f : Fixed s) (arr : 22<s.ints (ptr 45))
    (z : readR s 0=0) (N : 0<readR s 2) (A : 0<readR s 19) :
    let shift := (readR s 46/readR s 2)/readR s 19
    Valid s finalizeMeanOps ∧
    readR (run s finalizeMeanOps) 45 = readR s 45+readR s 12*shift ∧
    readR (run s finalizeMeanOps) 17 = readR s 17+shift*shift := by
  have a (j : ℕ) (hj : j≤22) : s.ints (ptr 45)≠j := by omega
  have b (j : ℕ) (hj : j≤22) : j≠s.ints (ptr 45) := by omega
  simp [finalizeMeanOps,Valid,run,Scalar.run,Scalar.valid,read_store,ints_store,
    f 0 (by decide),f 12 (by decide),f 15 (by decide),f 17 (by decide),
    f 19 (by decide),f 20 (by decide),a 20 (by decide),a 17 (by decide),a 15 (by decide),
    b 17 (by decide),z,N,A]

theorem scaleSpec (s : State) (f : Fixed s)
    (z : readR s 0=0) (N : 0<readR s 2) (A : 0<readR s 19) (D : 0<readR s 3)
    (vpos : 0<((readR s 12)^2/readR s 3)*((readR s 46/readR s 2)/readR s 19-readR s 17)) :
    Valid s finalizeScaleOps ∧ readR (run s finalizeScaleOps) 45 =
      Real.sqrt (((readR s 12)^2/readR s 3)*((readR s 46/readR s 2)/readR s 19-readR s 17)) := by
  simp [sq] at vpos ⊢
  simp [finalizeScaleOps,Valid,run,Scalar.run,Scalar.valid,
    f 0 (by decide),f 3 (by decide),f 12 (by decide),f 15 (by decide),
    f 17 (by decide),f 18 (by decide),f 19 (by decide),z,N,A,D,vpos]

end SeparatedGMM.MachineEMArith
