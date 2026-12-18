import SeparatedGMM.GaussianOperator
import Mathlib.Tactic.FieldSimp

/-! Equality of the actual sum/difference Gaussian pair law and the Gaussian noise kernel
law used in the Mehler series. These are equal as measures on the full pair of real blocks. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SeparatedGMM.Coupling
open GaussianOperator
variable {ι : Type*} [Fintype ι]

abbrev std := gaussianReal 0 1
private def chr (a : ℝ) := Complex.exp ((a : ℂ)*Complex.I)
private theorem chr_add (a b : ℝ) : chr (a+b) = chr a * chr b := by
  simp [chr, add_mul, Complex.exp_add]
private theorem oneFourier (a : ℝ) : (∫ x, chr (a*x) ∂std) = Complex.exp (-((a:ℂ)^2)/2) := by
  simpa only [charFun_apply_real, chr, NNReal.coe_one, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_one,
    mul_zero, zero_mul, one_mul, zero_sub, neg_div] using charFun_gaussianReal (μ := 0) (v := 1) a
private theorem twoFourier (a b : ℝ) : (∫ p : ℝ × ℝ, chr (a*p.1+b*p.2) ∂std.prod std) =
    Complex.exp (-((a:ℂ)^2+(b:ℂ)^2)/2) := by
  simp_rw [chr_add]
  rw [integral_prod_mul (fun x => chr (a*x)) (fun y => chr (b*y)), oneFourier, oneFourier, ← Complex.exp_add]; congr 1; ring

def mirror (a b : ℝ) (p : ℝ × ℝ) := (a*p.1+b*p.2,b*p.1-a*p.2)

theorem mirrorPreserves (a b : ℝ) (h : a^2+b^2=1) :
    MeasurePreserving (mirror a b) (std.prod std) (std.prod std) := by
  have meas : Measurable (mirror a b) := by unfold mirror; fun_prop
  refine ⟨meas, Measure.ext_of_charFunDual ?_⟩
  funext L
  rw [charFunDual_apply, charFunDual_apply, integral_map meas.aemeasurable (by fun_prop)]
  let A := L.comp (.inl ℝ ℝ ℝ) 1
  let B := L.comp (.inr ℝ ℝ ℝ) 1
  have form (p : ℝ × ℝ) : L p = A*p.1+B*p.2 := by
    have lin (f : ℝ →L[ℝ] ℝ) (x : ℝ) : f x = f 1*x := by simpa [mul_comm] using f.map_smul x (1:ℝ)
    rw [← L.comp_inl_add_comp_inr, lin (L.comp (.inl ℝ ℝ ℝ)), lin (L.comp (.inr ℝ ℝ ℝ))]
  have rot (p : ℝ × ℝ) : L (mirror a b p) = (A*a+B*b)*p.1+(A*b-B*a)*p.2 := by rw [form]; unfold mirror; ring
  change (∫ p, chr (L (mirror a b p)) ∂std.prod std) = ∫ p, chr (L p) ∂std.prod std
  simp_rw [rot, form]
  rw [twoFourier, twoFourier]
  have hc : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
  congr 1; push_cast; linear_combination (-(A:ℂ)^2/2-(B:ℂ)^2/2) * hc

def blockMirror (a b : ℝ) (p : (ι → ℝ) × (ι → ℝ)) :=
  (fun i => a * p.1 i + b * p.2 i, fun i => b * p.1 i - a * p.2 i)

theorem blockMirrorPreserves (a b : ℝ) (h : a^2+b^2=1) :
    MeasurePreserving (blockMirror (ι := ι) a b) ((γ ι).prod (γ ι)) ((γ ι).prod (γ ι)) := by
  let swap := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => std) (fun _ => std)
  exact swap.comp ((measurePreserving_pi _ _ (fun _ : ι => mirrorPreserves a b h)).comp swap.symm)

/-- The law of `aX+bG, aX-bG`, with independent standard blocks `X,G`, in the
standard innovation coordinates. Shared and injected variances enter separately. -/
theorem sumDifferenceLaw (a b : ℝ) (h : a^2+b^2=1) :
    ((γ ι).prod (γ ι)).map (fun p => (fun i => a*p.1 i+b*p.2 i, fun i => a*p.1 i-b*p.2 i)) =
    ((γ ι).prod (γ ι)).map (fun p => (p.1, second (a^2-b^2) (2*a*b) p)) := by
  let K := fun p : (ι → ℝ) × (ι → ℝ) => (p.1, second (a^2-b^2) (2*a*b) p)
  have meas : Measurable K := measurable_fst.prodMk (measurable_pi_lambda _ (fun i => by unfold second; fun_prop))
  have mir := blockMirrorPreserves (ι := ι) a b h
  have same : (fun p : (ι → ℝ) × (ι → ℝ) => (fun i => a*p.1 i+b*p.2 i, fun i => a*p.1 i-b*p.2 i)) = K ∘ blockMirror a b := by
    funext p; refine Prod.ext ?_ ?_
    · rfl
    · funext i; dsimp [K,second,blockMirror,Function.comp_def]
      linear_combination (-(a*p.1 i-b*p.2 i)) * h
  rw [same, ← Measure.map_map meas mir.measurable, mir.map_eq]

theorem varianceWeights (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) (hs : 0 < t+v) :
    let a := Real.sqrt t / Real.sqrt (t+v)
    let b := Real.sqrt v / Real.sqrt (t+v)
    a^2+b^2=1 ∧ a^2-b^2=(t-v)/(t+v) ∧ (a^2-b^2)^2 + (2*a*b)^2=1 := by
  dsimp only
  have h1 : (Real.sqrt t / Real.sqrt (t+v))^2 + (Real.sqrt v / Real.sqrt (t+v))^2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt ht, Real.sq_sqrt hv, Real.sq_sqrt hs.le, ← add_div, div_self hs.ne']
  refine ⟨h1, ?_, ?_⟩
  · rw [div_pow, div_pow, Real.sq_sqrt ht, Real.sq_sqrt hv, Real.sq_sqrt hs.le, sub_div]
  · linear_combination ((Real.sqrt t / Real.sqrt (t+v))^2 + (Real.sqrt v / Real.sqrt (t+v))^2 + 1) * h1

end SeparatedGMM.Coupling
