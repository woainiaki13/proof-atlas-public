import SeparatedGMM.MachineGroupSaved

/-! The row-major serialization used in §6 follows the manuscript's index-order
scan even when a history yields zero or repeated candidate centers. -/
noncomputable section
namespace SeparatedGMM.MachineGroupRecords
open Machine PhaseRecovery

def pack {q : ℕ} (r : Estimate (Vec q)) := List.ofFn (fun j=>r.center j) ++ [r.scale]
def words {q : ℕ} (rs : List (Estimate (Vec q))) := rs.flatMap pack
def blocks {m q : ℕ} (P : Panel (Vec q) m) (rad : ℝ) (h : ℕ) :=
  List.ofFn (fun x : Fin m => if x∈keys P.graph h then [saved P rad x] else [])
def earlier {m q : ℕ} (P : Panel (Vec q) m) (rad : ℝ) (h i : ℕ) := ((blocks P rad h).take i).flatten

@[simp] theorem packLength {q} (r : Estimate (Vec q)) : (pack r).length=q+1 := by simp [pack]
@[simp] theorem wordsLength {q} (rs : List (Estimate (Vec q))) : (words rs).length=rs.length*(q+1) := by
  induction rs with
  | nil => simp [words]
  | cons x xs ih => change (pack x ++ words xs).length=_;rw [List.length_append,ih,packLength];simp only [List.length_cons];ring
@[simp] theorem words_append {q} (rs ss : List (Estimate (Vec q))) : words (rs++ss)=words rs++words ss := by
  simp [words]
@[simp] theorem earlierZero {m q} (P : Panel (Vec q) m) (rad : ℝ) (h : ℕ) : earlier P rad h 0=[] := by simp [earlier]
@[simp] theorem earlierAll {m q} (P : Panel (Vec q) m) (rad : ℝ) (h : ℕ) : earlier P rad h m=entries P rad h := by
  have e : (blocks P rad h).length=m := List.length_ofFn
  simp [earlier,←e,List.take_length];rfl
theorem earlierNext {m q} (P : Panel (Vec q) m) (rad : ℝ) (h : ℕ) (x : Fin m) :
    earlier P rad h (x.val+1)=earlier P rad h x.val ++ (if x∈keys P.graph h then [saved P rad x] else []) := by
  have e : x.val<(blocks P rad h).length := by simpa only [blocks,List.length_ofFn] using x.isLt
  unfold earlier; rw [List.take_succ_eq_append_getElem e]; simp [blocks]
def stores (v : ℕ→ℝ) (start : ℕ) (a : List ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i<a.length), v (start+i)=a[i]
theorem storeAppend {v : ℕ→ℝ} {start : ℕ} {a b : List ℝ}
    (h : stores v start a) (g : stores v (start+a.length) b) : stores v start (a++b) := by
  intro i hi
  by_cases hb : i<a.length
  · rw [List.getElem_append_left hb];exact h _ hb
  · rw [List.getElem_append_right (by omega)]
    have bound : i-a.length<b.length := by rw [List.length_append] at hi;omega
    have g' := g _ bound
    rwa [show start+a.length+(i-a.length)=start+i by omega] at g'
theorem storePack {q} {v : ℕ→ℝ} {start : ℕ} {r : Estimate (Vec q)}
    (cen : ∀ j : Fin q, v (start+j.val)=r.center j) (scale : v (start+q)=r.scale) :
    stores v start (pack r) := by
  apply storeAppend
  · intro i lt; simp only [List.length_ofFn] at lt
    simpa using cen ⟨i,lt⟩
  · intro i lt;simp only [List.length_singleton] at lt
    obtain rfl : i=0 := by omega
    simpa using scale

end SeparatedGMM.MachineGroupRecords
