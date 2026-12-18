import SeparatedGMM.TensorProgram

/-! Uniform rectangular storage for variable-rank Jacobi levels. Padding to the
public width plus one removes every data-dependent address-stride calculation
from the evaluation kernel. -/
noncomputable section
namespace SeparatedGMM.TensorPacked
open TensorProgram RecursiveTraining Training Capture

def pad {h : ℕ} (K : ℕ) (x : Fin h → ℂ) (i : Fin K) := if hi : i.val<h then x ⟨i,hi⟩ else 0

theorem sumPad {h K : ℕ} (f : Fin h → ℂ) (hk : h≤K) : ∑ i, pad K f i=∑ j, f j := by
  induction K, hk using Nat.le_induction with
  | base => simp [pad]
  | succ K hK ih =>
    rw [Fin.sum_univ_castSucc]
    have last : pad (K+1) f (Fin.last K)=0 := by simp [pad,show ¬K<h by omega]
    rw [last,add_zero,←ih]
    rfl

def dense {r h v} (K : ℕ) (D : Coeff r h v) : Coeff r K K :=
  fun b i k => if hb : (b:ℕ)<v then pad K (D ⟨b,hb⟩ i) k else 0

theorem contractPad {r h v K} (D : Coeff r h v) (w : Fin r → ℂ) (x : Fin h → ℂ)
    (hk : h≤K) : contract (dense K D) w (pad K x)=pad K (contract D w x) := by
  funext b
  by_cases hb : (b:ℕ)<v
  · simp only [contract,dense,pad,hb,dif_pos]
    apply Finset.sum_congr rfl
    intro i _
    rw [←sumPad (fun k => D ⟨b,hb⟩ i k*(w i*x k)) hk]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hh : (k:ℕ)<h <;> simp [pad,hh]
  · simp [contract,dense,pad,hb]

def data {r j h} (K : ℕ) : Layers r j h → List (Coeff r K K)
  | .base => []
  | .push old D => data K old ++ [dense K D]

@[simp] theorem lengthData {r j h} (K : ℕ) (p : Layers r j h) : (data K p).length=j := by
  induction p <;> simp_all [data]

def seed (K : ℕ) := pad K (fun _ : Fin 1 => (1:ℂ))

def evaluate {r K} (D : List (Coeff r K K)) (w : Fin r → ℂ) : Fin K → ℂ :=
  D.foldl (fun x layer => contract layer w x) (seed K)

theorem evaluateEq {r h j M} {p : Layers r j h} (hp : p.WidthBound M) (w : Fin r → ℂ) :
    evaluate (data (M+1) p) w=pad (M+1) (p.eval w) := by
  induction hp with
  | base => rfl
  | push hp _ ih =>
    simp only [evaluate,data,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [show List.foldl _ (seed (M+1)) _=pad (M+1) _ from ih,contractPad _ _ _ (Layers.lastWidth hp)]
    rfl

theorem normPad {h K} (x : Fin h → ℂ) (hk : h≤K) :
    (∑ b : Fin K, ‖pad K x b‖^2)=∑ b : Fin h, ‖x b‖^2 := by
  induction K, hk using Nat.le_induction with
  | base => simp [pad]
  | succ K hK ih =>
    rw [Fin.sum_univ_castSucc]
    have last : pad (K+1) x (Fin.last K)=0 := by simp [pad,show ¬K<h by omega]
    rw [last,norm_zero,zero_pow (by decide : 2≠0),add_zero,←ih]
    rfl

def trained {r n N} (c : Schedule) (t : Fin n → Batch r N) :=
  data (c.width+1) (stored c n t).layers

theorem scoreEq {r n N} (c : Schedule) (t : Fin n → Batch r N) (w : V (Fin r)) :
    score (run c n t) w=∑ b, ‖evaluate (trained c t) w b‖^2 := by
  rw [scoreSum]
  simp only [trained,evaluateEq (stored c n t).width,normPad _ (Layers.lastWidth (stored c n t).width)]

end SeparatedGMM.TensorPacked
