import SeparatedGMM.MachineBasinDispatch
import SeparatedGMM.MachinePublicTape

/-! Fixed public-arithmetic compiler front end for the complete original
pilot dispatcher. All five addresses identifying data supplied by prior
stages are copied or incremented without loops over their absolute values. -/
namespace SeparatedGMM.MachineBasinDispatch
open Machine MachineCompiler MachineSchedule MachinePublicTape MachineAffineBatch

/-- Inputs 0,1,2 already hold d,k,s. The preceding affine/coarse stage
supplies rank, center base, origin base, row-major frame base and free heap
in 665–669. -/
def arguments (s : State) : Fin 8 → ℕ := ![s.ints 1,s.ints 0,s.ints 665,s.ints 2,s.ints 666,s.ints 667,s.ints 668,s.ints 669]

def inputIndex : Fin 8 → Fin 670 := ![1,0,665,2,666,667,668,669]

def pilotExpr : Expr 8 :=
  .times (.times (.nat 2) (.var 3)) (.times (.times (.nat 1000000) (.var 0)) (.plus (.plus (.var 2) (.var 3)) (.nat 1)))

def schedule : List (Expr 8) :=
  let d : Expr 8 := .var 1
  let heap : Expr 8 := .var 7
  let tr : Expr 8 := .plus heap (.times pilotExpr d)
  let lab : Expr 8 := .plus tr (.times d pilotExpr)
  let μ : Expr 8 := .plus lab pilotExpr
  [.var 0,d,.var 2,pilotExpr,.var 4,heap,tr,lab,μ,.var 5,.var 6,.plus μ d]

def allocate := compileList 670 (schedule.map (reindex inputIndex))
def allocateCost := costList schedule
def layoutOf (a : Fin 8 → ℕ) := contiguous (a 4) (a 5) (a 6) (a 7) (a 1)
  (BasinInitialization.pilotSize (a 0) (a 3) (a 2))

private theorem costRename {a b : ℕ} (r : Fin a → Fin b) (e : Expr a) :
    (reindex r e).cost=reindex r e.cost := by induction e <;> simp_all [reindex,Expr.cost]

private theorem costRenameList {a b : ℕ} (r : Fin a → Fin b) (es : List (Expr a)) :
    costList (es.map (reindex r))=reindex r (costList es) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [costList,reindex,ih,costRename]

/-- Scalar register charge is independent of the absolute addresses of the
coarse centers, origin, matrix and free heap. -/
theorem costIgnoresAddresses (a : Fin 8 → ℕ) :
    allocateCost.eval a=allocateCost.eval ![a 0,a 1,a 2,a 3,0,0,0,0] := rfl

theorem allocateExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    let a := arguments s
    ∃ t, Executes xs tape allocate s t (allocateCost.eval a) ∧
      Inputs t (layoutOf a) (a 0) (a 1) (a 2) (BasinInitialization.pilotSize (a 0) (a 3) (a 2)) ∧
      (∀ j<670,t.ints j=s.ints j) ∧ MachineNatural.SameData s t := by
  intro a
  let v := fun j : Fin 670 => s.ints j.val
  have h := compileListExec xs tape (schedule.map (reindex inputIndex)) 670 (le_refl _) v s (fun _ => rfl)
  have val : (fun j => v (inputIndex j))=a := by funext j; fin_cases j <;> rfl
  obtain ⟨t,ex,vals,low,data_⟩ := h
  rw [costRenameList,evalReindex,val] at ex
  have out (j : Fin schedule.length) : t.ints (670+j.val)=(schedule.get j).eval a := by
    have hj : j.val<(schedule.map (reindex inputIndex)).length := by simpa only [List.length_map] using j.isLt
    simpa [val] using vals ⟨j.val,hj⟩
  have vout (j : Fin 12) := out (show Fin schedule.length from j)
  refine ⟨t,ex,?_,low,data_⟩
  exact ⟨vout 0,vout 1,vout 2,vout 3,vout 4,vout 5,vout 6,vout 7,vout 8,vout 9,vout 10,vout 11⟩

theorem allocationPolynomial : ∃ B e : ℕ,∀ a : Fin 8 → ℕ,
    allocateCost.eval a ≤ B*(a 0+a 1+a 2+a 3+1)^e := by
  obtain ⟨B,e,b⟩ := polynomialBound allocateCost
  refine ⟨B,e,fun a=>?_⟩
  rw [costIgnoresAddresses]
  refine b _ _ (by omega) ?_
  intro j; fin_cases j <;> simp <;> omega

def full := Stmt.seq allocate program

/-- No sample-count or work-address oracle is needed. All temporary buffers
and downstream control words are obtained by this one fixed finite program. -/
theorem fullExec {d n} (xs : List Bool) (tape : Tape d n) (s : State)
    (dim : s.ints 0=d) (hk : 0<s.ints 1) (hw : 0<s.ints 2) (c : Fin (s.ints 1) → Point d)
    (safe : Ordered (layoutOf (arguments s)) (s.ints 1) d (s.ints 665) (BasinInitialization.pilotSize (s.ints 1) (s.ints 2) (s.ints 665)))
    (cap : s.samples+BasinInitialization.pilotSize (s.ints 1) (s.ints 2) (s.ints 665)≤n)
    (cc : rowMajor s (s.ints 666) c) :
    let a := arguments s
    let L := layoutOf a
    let N := BasinInitialization.pilotSize (s.ints 1) (s.ints 2) (s.ints 665)
    ∃ t, Executes xs tape full s t (allocateCost.eval a+cost (s.ints 1) d N) ∧
      Book t L (s.ints 1) d (s.ints 665) N ∧ Frame s t L d N ∧ Tables t L (rows tape s.samples N cap) c hk ∧
      t.reals 18=(d:ℝ) ∧ t.reals 20=(N:ℝ) := by
  intro a L N
  obtain ⟨u,eu,cfg,_,same⟩ := allocateExec xs tape s
  have cfg' : Inputs u L (s.ints 1) d (s.ints 665) N := by
    change Inputs u L (s.ints 1) (s.ints 0) (s.ints 665) N at cfg
    rwa [dim] at cfg
  have cu : u.samples+N≤n := by rw [same.2.2.1]; exact cap
  have cc' : rowMajor u L.coarse c := fun i j => (congrFun same.1 _).trans (cc i j)
  obtain ⟨t,et,book,fr,tables,dr,nr⟩ := pilotExec xs tape u L c hk hw cfg' safe cu cc'
  have eq : rows tape u.samples N cu=rows tape s.samples N cap := by
    funext i; unfold rows; congr 1; exact Fin.ext (by simp [same.2.2.1])
  refine ⟨t,eu.seq et,book,⟨fun j hj hr ht hl => (fr.cells j hj hr ht hl).trans (congrFun same.1 j),
    by rw [fr.samples,same.2.2.1],fr.coins.trans same.2.2.2.1,fr.inputPos.trans same.2.1,fr.output.trans same.2.2.2.2⟩,
    ?_,dr,nr⟩
  exact eq ▸ tables

/-- A single polynomial in public numerical inputs controls allocation,
sample reads, the transpose, the complete nearest scan and all index writes.
The bound does not depend on the values of pointers supplied by prior stages. -/
theorem fullCostPolynomial : ∃ B e : ℕ,∀ a : Fin 8 → ℕ,
    allocateCost.eval a+cost (a 0) (a 1) (BasinInitialization.pilotSize (a 0) (a 3) (a 2)) ≤
      B*(a 0+a 1+a 2+a 3+1)^e := by
  obtain ⟨b,e,h⟩ := allocationPolynomial
  refine ⟨b+2000*2000003^3,max e 9,fun a=>?_⟩
  let S := a 0+a 1+a 2+a 3+1
  have pos : 1≤S := by dsimp [S]; omega
  have cp : S≤S^3 := le_self_pow pos (by decide)
  have sizes : a 2+a 3+1≤S := by dsimp [S]; omega
  have hk : a 0≤S := by dsimp [S]; omega
  have hs : a 3≤S := by dsimp [S]; omega
  have hd : a 1≤S := by dsimp [S]; omega
  let N := BasinInitialization.pilotSize (a 0) (a 3) (a 2)
  have cap : N≤2000000*S^3 := by
    change 2*a 3*(1000000*a 0*(a 2+a 3+1))≤_
    calc
      _ ≤ (2*S)*(1000000*S*S) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) sizes)
      _ = _ := by ring
  have count := costBound (a 0) (a 1) N
  have p : N+a 0+a 1+1≤2000003*S^3 := by omega
  have alg : cost (a 0) (a 1) N≤(2000*2000003^3)*S^9 := by
    calc
      _ ≤ 2000*(2000003*S^3)^3 := count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _))
      _ = _ := by rw [mul_pow,←pow_mul]; ac_rfl
  change _≤_*S^(max e 9)
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h a).trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ pos (le_max_left e 9))))
    (alg.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ pos (le_max_right e 9))))

end SeparatedGMM.MachineBasinDispatch
