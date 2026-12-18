import SeparatedGMM.GridTraining

/-! Data representation of the *observed* retained Jacobi columns. Each
contraction uses only the physical signal and the previous real/imaginary
coordinate array. Null and over-cap levels carry an empty output array. -/
noncomputable section
open scoped BigOperators ComplexConjugate
namespace SeparatedGMM.TensorProgram
open Training Capture JacobiLoop RecursiveTraining

abbrev Coeff (r h v : ℕ) := Fin v → Fin r → Fin h → ℂ

def contract {r h v} (D : Coeff r h v) (w : Fin r → ℂ) (x : Fin h → ℂ) (b : Fin v) :=
  ∑ i, ∑ j, D b i j*(w i*x j)

inductive Layers (r : ℕ) : ℕ → ℕ → Type
  | base : Layers r 0 1
  | push {j h v} (previous : Layers r j h) (D : Coeff r h v) : Layers r (j+1) v

def Layers.eval {r j h} : Layers r j h → (Fin r → ℂ) → (Fin h → ℂ)
  | .base,_ => fun _ => 1
  | .push previous D,w => contract D w (previous.eval w)

def jacobiCoeff {r h} (hd : 2≤r*h) (B : OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2))))
    (s : Finset (Fin (2+(r*h-2)))) : Coeff r h s.card :=
  fun b i j => conj (B (name s b) ((slots r h hd).symm (i,j)))

theorem nextContract {r j h} (f : Features r j h) (hd : 2≤r*h)
    (B : OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2)))) (s : Finset (Fin (2+(r*h-2))))
    (w : V (Fin r)) (b : Fin s.card) :
    (nextFeatures f hd B s).eval w b = contract (jacobiCoeff hd B s) w (f.eval w) b := by
  change inner ℂ (B (name s b)) (compactFeature f hd w)=_
  rw [PiLp.inner_apply]
  let term (z : Fin r × Fin h) := jacobiCoeff hd B s b z.1 z.2*(w z.1*f.eval w z.2)
  have entry (y : Idx (r*h-2)) :
      inner ℂ ((B (name s b)) y) ((compactFeature f hd w) y)=term (slots r h hd y) := by
    have eq : (slots r h hd).symm (((slots r h hd y).1),((slots r h hd y).2))=y :=
      (slots r h hd).symm_apply_apply y
    simp [compactFeature,term,jacobiCoeff,mul_comm]
    exact Or.inl (congrArg (fun i => conj (B (name s b) i)) eq.symm)
  simp_rw [entry]
  rw [Equiv.sum_comp (slots r h hd) term,Fintype.sum_prod_type]
  rfl

def zeroCoeff {r h} : Coeff r h 0 := fun b => Fin.elim0 b

def Layers.words {r j h} : Layers r j h → ℕ
  | .base => 0
  | @Layers.push _ _ u v previous _ => previous.words+2*v*r*u

inductive Layers.WidthBound {r : ℕ} (M : ℕ) : {j h : ℕ} → Layers r j h → Prop
  | base : WidthBound M Layers.base
  | push {j h v : ℕ} {p : Layers r j h} {D : Coeff r h v} (hp : WidthBound M p) (hv : v≤M) :
    WidthBound M (p.push D)

theorem Layers.lastWidth {r j h M} {l : Layers r j h} (hw : l.WidthBound M) : h≤M+1 := by
  cases hw <;> omega

theorem Layers.storageBound {r j h M} {l : Layers r j h} (hw : l.WidthBound M) :
    l.words≤j*(2*(M+1)*r*(M+1)) := by
  induction hw with
  | base => simp [words]
  | push hp hv ih =>
    have hh := Layers.lastWidth hp
    exact (Nat.add_le_add ih (Nat.mul_le_mul (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 (Nat.le_succ_of_le hv))) hh)).trans_eq (Nat.succ_mul _ _).symm

structure Stored {r j : ℕ} (s : RecursiveTraining.State r j) (M : ℕ) where
  layers : Layers r j s.1
  width : layers.WidthBound M
  equals : ∀ (w : V (Fin r)) (b : Fin s.1), layers.eval w b=s.2.eval w b

def storeStep {r j N} (c : Schedule) (s : RecursiveTraining.State r j) (old : Stored s c.width)
    (batch : Batch r N) : Stored (step c s batch) c.width := by
  unfold step
  split
  next hd =>
    let B := solve s.2 hd c batch
    let chosen := selected B.2 c.threshold
    change Stored (assemble s.2 hd c B.1 chosen) c.width
    unfold assemble
    split
    next good =>
      refine ⟨old.layers.push (jacobiCoeff hd B.1 chosen),.push old.width good,?_⟩
      intro w b
      rw [nextContract]
      change contract _ _ (old.layers.eval w) _=_
      exact congrArg (fun x => contract (jacobiCoeff hd B.1 chosen) w x b) (funext (old.equals w))
    next =>
      exact ⟨old.layers.push zeroCoeff,.push old.width (Nat.zero_le _),fun _ b => Fin.elim0 b⟩
  next =>
    exact ⟨old.layers.push zeroCoeff,.push old.width (Nat.zero_le _),fun _ b => Fin.elim0 b⟩

/-- Construct exactly the matrices selected from each observed training batch.
Its input and the selected-column cap are the same as the statistical proof. -/
def stored {r N} (c : Schedule) : (j : ℕ) → (z : Fin j → Batch r N) → Stored (run c j z) c.width
  | 0,_ => ⟨.base,.base,fun _ _=>rfl⟩
  | j+1,z => storeStep c (run c j (fun i=>z i.castSucc)) (stored c j _) (z (Fin.last j))

theorem scoreSum {r j N} (c : Schedule) (z : Fin j → Batch r N) (w : V (Fin r)) :
    score (run c j z) w=∑ b, ‖(stored c j z).layers.eval w b‖^2 := by
  rw [RecursiveTraining.score,EuclideanSpace.norm_sq_eq]
  simp only [(stored c j z).equals]

end SeparatedGMM.TensorProgram
