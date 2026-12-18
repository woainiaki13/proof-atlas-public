import SeparatedGMM.MachineJacobiUnpack
import SeparatedGMM.MachinePublicTape

/-! Compile the array offsets needed by each Jacobi iteration from the winning
indices and the two public matrix addresses. -/
namespace SeparatedGMM.MachineJacobiOffsets
open Machine MachineCompiler MachineSchedule MachinePublicTape

def slots : Fin 5 → Fin 728 := ![700,701,699,726,727]

def table : List (Expr 5) :=
  let n : Expr 5 := .var 0
  let a : Expr 5 := .var 1
  let u : Expr 5 := .var 2
  let i : Expr 5 := .var 3
  let j : Expr 5 := .var 4
  let twice (x : Expr 5) := Expr.times (.nat 2) x
  let addr (b row col : Expr 5) := Expr.plus b (twice (.plus (.times row n) col))
  let col (b k : Expr 5) := Expr.plus b (twice k)
  let row (b k : Expr 5) := Expr.plus b (twice (.times k n))
  [addr a i i,addr a j j,addr a i j,col a i,col a j,col u i,col u j,row a i,row a j,twice n]

def code := compileList 800 (table.map (reindex slots))
def cap (n a u : ℕ) := (costList table).eval ![n,a,u,n,n]

structure Offsets (s : State) (n a u i j : ℕ) : Prop where
  ai : s.ints 800=a+2*(i*n+i)
  aj : s.ints 801=a+2*(j*n+j)
  az : s.ints 802=a+2*(i*n+j)
  aci : s.ints 803=a+2*i
  acj : s.ints 804=a+2*j
  uci : s.ints 805=u+2*i
  ucj : s.ints 806=u+2*j
  ari : s.ints 807=a+2*(i*n)
  arj : s.ints 808=a+2*(j*n)
  twice : s.ints 809=2*n

private theorem costReindex {a b} (f : Fin a → Fin b) (e : Expr a) : (reindex f e).cost=reindex f e.cost := by
  induction e <;> simp_all [Expr.cost,reindex]

private theorem costTable {a b} (f : Fin a → Fin b) (es : List (Expr a)) :
    costList (es.map (reindex f))=reindex f (costList es) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [costList,costReindex,ih,reindex]

private theorem monotone {a} (e : Expr a) (v w : Fin a → ℕ) (h : ∀ i,v i≤w i) : e.eval v≤e.eval w := by
  induction e with
  | nat _ => rfl
  | var i => exact h i
  | plus _ _ l r => exact Nat.add_le_add l r
  | times _ _ l r => exact Nat.mul_le_mul l r

set_option maxHeartbeats 1800000 in
theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) {n a u i j : ℕ}
    (hn : s.ints 700=n) (ha : s.ints 701=a) (hu : s.ints 699=u)
    (hi : s.ints 726=i) (hj : s.ints 727=j) (il : i<n) (jl : j<n) :
    ∃ t c, Executes xs tape code s t c ∧ c≤cap n a u ∧ Offsets t n a u i j ∧
      (∀ k<800, t.ints k=s.ints k) ∧ MachineNatural.SameData s t := by
  let v : Fin 728 → ℕ := fun k => s.ints k.val
  let w : Fin 5 → ℕ := ![n,a,u,i,j]
  have eq : (fun k => v (slots k))=w := by
    funext k;fin_cases k <;> first | exact hn | exact ha | exact hu | exact hi | exact hj
  obtain ⟨t,ex,val,keep,dat⟩ := compileListExec xs tape (table.map (reindex slots)) 800 (by decide) v s (fun _ => rfl)
  have C : (costList (table.map (reindex slots))).eval v=(costList table).eval w := by
    rw [costTable,evalReindex,eq]
  have bound : (costList table).eval w≤cap n a u :=
    monotone (costList table) w ![n,a,u,n,n] (by intro k; fin_cases k <;> simp [w] <;> omega)
  have values (k : Fin 10) : t.ints (800+k)=(table.get ⟨k.val,k.isLt⟩).eval w := by
    have z := val ⟨k.val,by simpa only [List.length_map] using k.isLt⟩
    simpa [List.get_eq_getElem,eq] using z
  refine ⟨t,(costList (table.map (reindex slots))).eval v,ex,C.le.trans bound,?_,keep,dat⟩
  constructor
  · exact values 0
  · exact values 1
  · exact values 2
  · exact values 3
  · exact values 4
  · exact values 5
  · exact values 6
  · exact values 7
  · exact values 8
  · exact values 9

theorem costPolynomial : ∃ B e : ℕ, ∀ n a u, cap n a u≤B*(n+a+u+1)^e := by
  obtain ⟨B,e,h⟩ := polynomialBound (costList table)
  exact ⟨B,e,fun n a u => h _ _ (by omega) (by intro i;fin_cases i <;> simp <;> omega)⟩

end SeparatedGMM.MachineJacobiOffsets
