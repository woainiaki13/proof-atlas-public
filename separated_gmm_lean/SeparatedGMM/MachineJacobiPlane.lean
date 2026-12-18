import SeparatedGMM.MachineJacobiStride
import SeparatedGMM.MachineJacobiPivotAgreement
import SeparatedGMM.JacobiArray

/-! Right and adjoint-left multiplication of a physically stored complex matrix. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineJacobiPlane
open Machine JacobiLoop MachineEMArith MachineJacobiStride
open MachineJacobiMix (Pointers)
open MachineJacobiPivot (width)
variable {m : ℕ}

def index (q : Idx m) : ℕ := (finSumFinEquiv q).val

def address (base : ℕ) (r c : Idx m) := base+2*(index r*width m+index c)

def Stored (s : State) (base : ℕ) (A : Mat m) := ∀ i j,word s (address base i j)=A i j

def offset (rows : Bool) (n r q : ℕ) := if rows then q*n+r else r*n+q

def start (rows : Bool) (base n q : ℕ) := if rows then base+2*(q*n) else base+2*q

def stride (rows : Bool) (n : ℕ) := if rows then 2 else 2*n

def get (rows : Bool) (A : Mat m) (r q : Idx m) := if rows then A q r else A r q

def lineAddr (rows : Bool) (base : ℕ) (r q : Idx m) := base+2*offset rows (width m) (index r) (index q)

private theorem equalOffset {n r r' c c' : ℕ} (cr : c<n) (cs : c'<n)
    (h : r*n+c=r'*n+c') : r=r' ∧ c=c' := by
  have cn : 0<n := by omega
  have bc := congrArg (· % n) h
  simp [Nat.add_mod,Nat.mod_eq_of_lt cr,Nat.mod_eq_of_lt cs] at bc
  exact ⟨Nat.eq_of_mul_eq_mul_right cn (by omega),bc⟩

private theorem separateOffset (rows : Bool) {n r r' c c' : ℕ} (hr : r<n) (hr' : r'<n)
    (hc : c<n) (hc' : c'<n) (eq : offset rows n r c=offset rows n r' c') : r=r' ∧ c=c' := by
  cases rows
  · exact equalOffset hc hc' eq
  · exact (equalOffset hr hr' eq).symm

private theorem index_lt (q : Idx m) : index q<width m := (finSumFinEquiv q).isLt

private theorem index_inj {i j : Idx m} (h : index i=index j) : i=j :=
  finSumFinEquiv.injective (Fin.ext h)

private theorem addressApart (base i j : ℕ) (ne : i≠j) : apart (base+2*i) (base+2*j) := by
  unfold apart;omega

private theorem onLine (rows b : Bool) (base n i j t : ℕ) :
    addr (start rows base n i) (start rows base n j) (stride rows n) b t=
      base+2*offset rows n t (if b then j else i) := by
  cases rows <;> cases b <;> simp [addr,start,stride,offset] <;> ring

private theorem lineSep (rows : Bool) (base : ℕ) {i j : Idx m} (ne : i≠j) :
    separated (start rows base (width m) (index i)) (start rows base (width m) (index j))
      (stride rows (width m)) (width m) := by
  intro r hr t ht a b diff
  rw [onLine,onLine]; apply addressApart;intro eq
  have l (b : Bool) : (if b then index j else index i)<width m := by cases b <;> exact index_lt _
  obtain ⟨same,slot⟩ := separateOffset rows hr ht (l a) (l b) eq
  rcases diff with h|h
  · exact h same
  · have neq : index i≠index j := fun q => ne (index_inj q)
    cases a <;> cases b <;> simp_all

private theorem onStored (rows : Bool) {s : State} {base : ℕ} {A : Mat m} (st : Stored s base A) (r q : Idx m) :
    word s (lineAddr rows base r q)=get rows A r q := by
  cases rows
  · exact st r q
  · exact st q r

def updated (rows : Bool) (A : Mat m) (i j : Idx m) (c si : ℝ) (p : ℂ) : Mat m :=
  if rows then JacobiArray.left A i j (Jacobi.jacobiMatrix c si (conj p)) else
    JacobiArray.right A i j (Jacobi.jacobiMatrix c si p)

private theorem updated_at (rows : Bool) (A : Mat m) (i j : Idx m) (ne : i≠j) (c si : ℝ) (p : ℂ)
    (r q : Idx m) :
    get rows (updated rows A i j c si p) r q=
      if q=i then MachineJacobiMix.left c si p (get rows A r i) (get rows A r j)
      else if q=j then MachineJacobiMix.right c si p (get rows A r i) (get rows A r j)
      else get rows A r q := by
  cases rows <;>
    simp [get,updated,JacobiArray.right,JacobiArray.left,Jacobi.jacobiMatrix,
      MachineJacobiMix.left,MachineJacobiMix.right] <;> split_ifs <;> ring

structure Frame (s t : State) (base n : ℕ) : Prop extends MachineJacobiStride.IO s t where
  ints : ∀ j, ¬active j → j≠722 → j≠723 → t.ints j=s.ints j
  cells : ∀ j, safeCell j → (j<base ∨ base+2*(n*n)≤j) → t.reals j=s.reals j

/-- The same finite traversal handles columns and rows. For rows its supplied
phase is the conjugate of the phase in the original rotation. -/
theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (rows : Bool) (base : ℕ)
    (A : Mat m) (i j : Idx m) (ne : i≠j) (lo : 22<base) (st : Stored s base A)
    (ptrs : Pointers s (start rows base (width m) (index i)) (start rows base (width m) (index j)))
    (cnt : s.ints 722=width m) (stp : s.ints 721=stride rows (width m)) :
    ∃ t c, MachineCompiler.Executes xs tape MachineJacobiStride.code s t c ∧
      c≤(56*stride rows (width m)+872)*width m+8 ∧ Frame s t base (width m) ∧
      Stored t base (updated rows A i j (s.reals 7) (s.reals 8) (word s 9)) := by
  obtain ⟨t,c,ex,cap,h⟩ := MachineJacobiStride.execute xs tape s ptrs cnt stp (lineSep rows base ne)
  have offsetBound (a b : ℕ) (ha : a<width m) (hb : b<width m) : offset rows (width m) a b<width m*width m := by
    have bound (r c : ℕ) (hr : r<width m) (hc : c<width m) : r*width m+c<width m*width m := by
      calc _ < (r+1)*width m := by rw [Nat.add_mul,one_mul];omega
           _ ≤ _ := Nat.mul_le_mul_right _ hr
    cases rows
    · exact bound a b ha hb
    · exact bound b a hb ha
  have fr : Frame s t base (width m) := by
    refine ⟨h.toIO,h.stable,?_⟩
    intro k good out
    apply h.cells k good
    intro r hr b
    rw [onLine]
    have pos : (if b then index j else index i)<width m := by cases b <;> exact index_lt _
    have bound := offsetBound _ _ hr pos
    omega
  have value (r q : Idx m) : word t (lineAddr rows base r q)=
      get rows (updated rows A i j (s.reals 7) (s.reals 8) (word s 9)) r q := by
    rw [updated_at _ _ _ _ ne]
    have cells (b : Bool) : word t (lineAddr rows base r (if b then j else i))=
        (if b then MachineJacobiMix.right else MachineJacobiMix.left)
          (s.reals 7) (s.reals 8) (word s 9) (get rows A r i) (get rows A r j) := by
      have eq := h.values (index r) (index_lt r) b
      rw [if_pos (index_lt r)] at eq
      cases b <;>
        simpa [result,onLine,lineAddr,←onStored rows st r i,←onStored rows st r j] using eq
    by_cases qi : q=i
    · subst q; rw [if_pos rfl];exact cells false
    by_cases qj : q=j
    · subst q;rw [if_neg qi,if_pos rfl];exact cells true
    rw [if_neg qi,if_neg qj,←onStored rows st r q]
    let a := lineAddr rows base r q
    have ab (k : ℕ) (hk : k=a ∨ k=a+1) : outside
        (start rows base (width m) (index i)) (start rows base (width m) (index j)) (stride rows (width m)) (width m) k := by
      intro u hu b;rw [onLine]
      let col := if b then index j else index i
      have colLt : col<width m := by cases b <;> exact index_lt _
      have neq : offset rows (width m) (index r) (index q)≠offset rows (width m) u col := by
        intro eq;have same := (separateOffset rows (index_lt r) hu (index_lt q) colLt eq).2
        cases b
        · exact qi (index_inj same)
        · exact qj (index_inj same)
      have dis := addressApart base _ _ neq
      change apart a (base+2*offset rows (width m) u col) at dis
      change k≠base+2*offset rows (width m) u col ∧ k≠base+2*offset rows (width m) u col+1
      unfold apart at dis;omega
    have low : 22<a := by dsimp [a,lineAddr];omega
    have getWord (k : ℕ) (hk : k=a ∨ k=a+1) := h.cells k (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))) (ab k hk)
    change word t a=word s a
    simp [word,getWord _ (.inl rfl),getWord _ (.inr rfl)]
  refine ⟨t,c,ex,cap,fr,?_⟩
  intro a b
  cases rows
  · exact value a b
  · exact value b a

end SeparatedGMM.MachineJacobiPlane
