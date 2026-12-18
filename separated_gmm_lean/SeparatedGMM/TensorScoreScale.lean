import SeparatedGMM.TensorPhysicalArray

/-! Move normalization into the threshold for the dyadic scale scan, so the
same physical signal buffer can be passed to every compact score kernel. -/
noncomputable section
namespace SeparatedGMM.TensorScoreScale
open TensorProgram TensorPacked

theorem contractScale {r K} (D : Coeff r K K) (w : Fin r → ℂ) (x : Fin K → ℂ) (a b : ℂ) (i : Fin K) :
    contract D (fun j=>a*w j) (fun j=>b*x j) i=(a*b)*contract D w x i := by
  simp only [contract,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem foldScale {r K} (D : List (Coeff r K K)) (w : Fin r → ℂ) (x : Fin K → ℂ) (a b : ℂ) :
    D.foldl (fun u T=> contract T (fun j=>a*w j) u) (fun i=>b*x i) =
      fun i=> (a^D.length*b)*(D.foldl (fun u T=> contract T w u) x i) := by
  induction D generalizing x b with
  | nil => simp
  | cons Q L ih =>
    simp only [List.foldl_cons,List.length_cons]
    have first : contract Q (fun j=>a*w j) (fun j=>b*x j)=fun i => (a*b)*contract Q w x i :=
      funext (contractScale Q w x a b)
    rw [first,ih]
    funext i
    rw [pow_succ]
    ring

theorem evaluateScale {r K} (D : List (Coeff r K K)) (w : Fin r → ℂ) (a : ℂ) :
    evaluate D (fun j=>a*w j)=fun i=>a^D.length*(evaluate D w i) := by
  simpa [evaluate] using foldScale D w (seed K) a 1

theorem rescaled {r K} (D : List (Coeff r K K)) (w : Fin r → ℂ) {S : ℝ} (hS : 0<S) (cut : ℝ) :
    (∑ i, ‖evaluate D (fun j=>(S:ℂ)⁻¹*w j) i‖^2)<cut ↔
      (∑ i,‖evaluate D w i‖^2)<cut*(S^D.length)^2 := by
  rw [evaluateScale]
  simp only [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS,mul_pow,inv_pow,←Finset.mul_sum]
  have pos : 0<(S^D.length)^2 := by positivity
  rw [←div_lt_iff₀ pos]
  rw [div_eq_inv_mul]

end SeparatedGMM.TensorScoreScale
