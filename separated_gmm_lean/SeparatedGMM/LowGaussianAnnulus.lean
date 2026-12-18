import SeparatedGMM.AffineMoments
import SeparatedGMM.ScalePilot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! A direct annular mass bound via rotations of two independent Gaussian
vectors. Only inverse-polynomial annular mass is required by the pilot. -/
noncomputable section
set_option maxHeartbeats 600000
open MeasureTheory ProbabilityTheory Set
namespace SeparatedGMM.LowGaussianAnnulus
open GaussianOperator AffineSampling
variable {d : ℕ}

private theorem trigBounds (a b : ℝ) :
    |Real.cos a-Real.cos b| ≤ |a-b| ∧ |Real.sin a-Real.sin b| ≤ |a-b| := by
  have ss : |Real.sin ((a-b)/2)| ≤ |a-b|/2 := by simpa [abs_div] using (Real.abs_sin_le_abs (x:=(a-b)/2))
  have sx : |Real.sin ((a+b)/2)|≤1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have cx : |Real.cos ((a+b)/2)|≤1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  constructor
  · rw [Real.cos_sub_cos,abs_mul,abs_mul]; norm_num
    nlinarith only [mul_le_mul sx ss (abs_nonneg _) (by norm_num : (0:ℝ)≤1)]
  · rw [Real.sin_sub_sin,abs_mul,abs_mul]; norm_num
    nlinarith only [mul_le_mul ss cx (abs_nonneg _) (by positivity : 0 ≤ |a-b|/2)]

private theorem step (x y : Vec d) (a b L : ℝ) (hx : ‖x‖≤L) (hy : ‖y‖≤L) :
    dist ((Real.cos a) • x+(Real.sin a) • y) ((Real.cos b) • x+(Real.sin b) • y) ≤ 2*|a-b| * L := by
  rw [dist_eq_norm,show Real.cos a • x+Real.sin a • y-(Real.cos b • x+Real.sin b • y) =
    (Real.cos a-Real.cos b) • x+(Real.sin a-Real.sin b) • y by rw [sub_smul,sub_smul]; abel]
  have h := norm_add_le ((Real.cos a-Real.cos b) • x) ((Real.sin a-Real.sin b) • y)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact h.trans ((add_le_add (mul_le_mul (trigBounds a b).1 hx (norm_nonneg _) (abs_nonneg _))
    (mul_le_mul (trigBounds a b).2 hy (norm_nonneg _) (abs_nonneg _))).trans_eq (by ring))

private theorem cross (u : ℕ → ℝ) (n : ℕ) {r : ℝ} (h0 : u 0 ≤ r) (hn : r < u n)
    (steps : ∀ j<n, u (j+1) ≤ u j+r) : ∃ j : Fin (n+1), r < u j ∧ u j ≤ 2*r := by
  classical
  let h : ∃ j, r<u j := ⟨n,hn⟩
  let j := Nat.find h
  have jp : r<u j := Nat.find_spec h
  have jn : j≤n := Nat.find_min' h hn
  have jz : j≠0 := fun e => (not_lt_of_ge h0) (e ▸ jp)
  have small : ¬r<u (j-1) := Nat.find_min h (by omega : j-1<j)
  have hstep := steps (j-1) (by omega)
  rw [show j-1+1=j by omega] at hstep
  exact ⟨⟨j,by omega⟩,jp,by linarith only [hstep,le_of_not_gt small]⟩

/-- If two Gaussian endpoints reach the inner ball and the exterior while
staying in a bounded norm range, a mesh of Gaussian marginals must hit the
intermediate annulus. The center is arbitrary. -/
theorem rotateBound (c : Vec d) {r L : ℝ} (hr : 0<r) (n : ℕ) (hn : 0<n)
    (mesh : Real.pi*L ≤ n*r) :
    (γ (Fin d)).real {x | dist (vec x) c ≤ r ∧ ‖vec x‖ ≤ L} *
    (γ (Fin d)).real {x | 2*r < dist (vec x) c ∧ ‖vec x‖ ≤ L} ≤
    (n+1:ℕ)*(γ (Fin d)).real {x | r < dist (vec x) c ∧ dist (vec x) c ≤ 2*r} := by
  let G := γ (Fin d)
  let A := {x : Point d | dist (vec x) c ≤ r ∧ ‖vec x‖ ≤ L}
  let B := {x : Point d | 2*r<dist (vec x) c ∧ ‖vec x‖ ≤ L}
  let C := {x : Point d | r<dist (vec x) c ∧ dist (vec x) c ≤ 2*r}
  let θ (j : ℕ) := (j:ℝ)*Real.pi/(2*n)
  let f (j : ℕ) := second (ι:=Fin d) (Real.cos (θ j)) (Real.sin (θ j))
  have hfn (j) := secondPreserves (ι:=Fin d) (Real.cos (θ j)) (Real.sin (θ j)) (Real.cos_sq_add_sin_sq _)
  have θ0 : θ 0=0 := by simp [θ]
  have pn : (0:ℝ)<n := by exact_mod_cast hn
  have θn : θ n=Real.pi/2 := by dsimp [θ]; field_simp
  have θs (j) : θ (j+1)-θ j=Real.pi/(2*n) := by dsimp [θ]; push_cast; ring
  have ve (j : ℕ) (v : Point d × Point d) : vec (f j v) =
      Real.cos (θ j) • vec v.1 + Real.sin (θ j) • vec v.2 := rfl
  have inc : A ×ˢ B ⊆ ⋃ j : Fin (n+1), f j ⁻¹' C := by
    rintro ⟨x,y⟩ ⟨⟨hx,hxn⟩,⟨hy,hyn⟩⟩
    let u (j : ℕ) := dist (vec (f j (x,y))) c
    have endpoint₀ : u 0=dist (vec x) c := by simp [u,ve,θ0]
    have endpoint₁ : u n=dist (vec y) c := by simp [u,ve,θn]
    have jump (j : ℕ) (_ : j<n) : u (j+1) ≤ u j+r := by
      have est := step (vec x) (vec y) (θ (j+1)) (θ j) L hxn hyn
      rw [θs, abs_of_nonneg (by positivity : 0 ≤ Real.pi/(2*n))] at est
      have e : 2*(Real.pi/(2*n))*L ≤ r := by
        calc
          _ = Real.pi*L/n := by ring
          _ ≤ r := (div_le_iff₀ pn).mpr (by simpa [mul_comm] using mesh)
      have ds := dist_triangle (vec (f (j+1) (x,y))) (vec (f j (x,y))) c
      have sdist : dist (vec (f (j+1) (x,y))) (vec (f j (x,y))) ≤ r := by
        rw [ve,ve]; exact est.trans e
      exact ds.trans ((add_le_add_right sdist (u j)).trans_eq (add_comm r (u j)))
    have h₀ : u 0 ≤ r := endpoint₀.trans_le hx
    have h₁ : r < u n := by rw [endpoint₁]; linarith
    obtain ⟨j,jl,ju⟩ := cross u n h₀ h₁ jump
    exact mem_iUnion.mpr ⟨j,jl,ju⟩
  have cm : MeasurableSet C :=
    (measurableSet_lt measurable_const ((mvec d).dist measurable_const)).inter
    (measurableSet_le ((mvec d).dist measurable_const) measurable_const)
  change G.real A * G.real B ≤ _*G.real C
  rw [←measureReal_prod_prod]
  refine (measureReal_mono (μ:=G.prod G) inc).trans ((measureReal_iUnion_fintype_le _).trans_eq ?_)
  have per (j : Fin (n+1)) : (G.prod G).real (f j ⁻¹' C)=G.real C :=
    congrArg ENNReal.toReal ((hfn j).measure_preimage cm.nullMeasurableSet)
  simp [per]

theorem smallBall (hd : 0<d) (c : Vec d) {r : ℝ} (hr : 0≤r) :
    (γ (Fin d)).real {x | dist (vec x) c≤r} ≤ 2*r := by
  let i : Fin d := ⟨0,hd⟩
  have h₁ := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  have h₂ : MeasurePreserving (fun u : ℝ => u-c i) (gaussianReal 0 1) (gaussianReal (-c i) 1) :=
    ⟨by fun_prop,by simpa using gaussianReal_map_sub_const (μ:=0) (v:=1) (c i)⟩
  have sub : {x : Point d | dist (vec x) c≤r} ⊆ (fun x => x i-c i) ⁻¹' Icc (-r) r := by
    intro x hx
    have h := (PiLp.dist_apply_le (vec x) c i).trans hx
    change |x i-c i| ≤ r at h
    exact abs_le.mp h
  have mp := congrArg ENNReal.toReal ((h₂.comp h₁).measure_preimage (s:=Icc (-r) r) measurableSet_Icc.nullMeasurableSet)
  have est := ScalePilot.scalarInterval (v:=1) (-c i) (by norm_num : (0:ℝ)<1) (by norm_num) hr
  exact (measureReal_mono (μ:=γ (Fin d)) sub).trans (mp.trans_le (by simpa using est))

private theorem truncation {L : ℝ} (hL : 0<L) :
    (γ (Fin d)).real {x | L<‖vec x‖} ≤ d/L^2 := by
  obtain ⟨lp,_,mom⟩ := vecMoments d
  have mk := mul_meas_ge_le_integral_of_nonneg (μ:=γ (Fin d)) (ae_of_all _ fun x => sq_nonneg ‖vec x‖)
    (lp.integrable_norm_pow (by decide : 2≠0)) (L^2)
  have sub : {x : Point d | L<‖vec x‖} ⊆ {x | L^2≤‖vec x‖^2} :=
    fun _ h => pow_le_pow_left₀ hL.le h.le 2
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ (γ (Fin d)).real {x | L^2≤‖vec x‖^2} * L^2 := mul_le_mul_of_nonneg_right
      (measureReal_mono sub) (sq_nonneg _)
    _ ≤ _ := (mul_comm _ _).trans_le (mk.trans_eq mom)

def meshCount (s d : ℕ) := 3200*s^2*(d+1)

/-- At empirical-test mass scale 1/(4s), the population annulus has at
least inverse-polynomial mass for every center and every positive radius. -/
theorem mass (hd : 0<d) (s : ℕ) (hs : 1≤s) (c : Vec d) {r : ℝ} (hr : 0<r)
    (inner : 1/(4*s:ℝ) ≤ (γ (Fin d)).real {x | dist (vec x) c ≤ r})
    (outer : 1/(4*s:ℝ) ≤ (γ (Fin d)).real {x | 2*r<dist (vec x) c}) :
    1/(64*(s:ℝ)^2*(meshCount s d+1:ℕ)) ≤
      (γ (Fin d)).real {x | r<dist (vec x) c ∧ dist (vec x) c ≤ 2*r} := by
  let G := γ (Fin d)
  let L : ℝ := 100*s*(d+1)
  let n := meshCount s d
  have sp : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have s1 : (1:ℝ)≤s := by exact_mod_cast hs
  have dp : (0:ℝ)≤d := Nat.cast_nonneg d
  have hL : 0<L := by dsimp [L]; positivity
  have nval : (n:ℝ)=3200*(s:ℝ)^2*(d+1) := by dsimp [n,meshCount]; push_cast; ring
  have np : (0:ℝ)<n := by rw [nval]; positivity
  have radius := inner.trans (smallBall hd c hr.le)
  have rr : 1 ≤ 8*(s:ℝ)*r := by
    have val := (div_le_iff₀ (show (0:ℝ)<4*s by positivity)).mp radius
    linarith only [val]
  have mesh : Real.pi*L ≤ (n:ℝ)*r := by
    have a := mul_le_mul_of_nonneg_right Real.pi_le_four hL.le
    rw [nval]; dsimp [L] at *
    nlinarith only [a,mul_le_mul_of_nonneg_right rr (by positivity : (0:ℝ)≤400*s*(d+1))]
  have tails : G.real {x | L<‖vec x‖} ≤ 1/(8*s:ℝ) := by
    refine (truncation hL).trans ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos hL) (by positivity)]
    dsimp [L]
    have dsq : (d:ℝ) ≤ (d+1:ℝ)^2 := by nlinarith only [dp,sq_nonneg (d:ℝ)]
    have s2 : (s:ℝ) ≤ (s:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr s1) sp.le]
    nlinarith only [mul_le_mul s2 dsq dp (sq_nonneg (s:ℝ)),
      mul_nonneg (sq_nonneg (s:ℝ)) (sq_nonneg (d+1:ℝ))]
  have keep (P : Point d → Prop) (h : 1/(4*s:ℝ) ≤ G.real {x | P x}) :
      1/(8*s:ℝ) ≤ G.real {x | P x ∧ ‖vec x‖ ≤ L} := by
    have inc : {x | P x} ⊆ {x | P x ∧ ‖vec x‖ ≤ L} ∪ {x | L<‖vec x‖} := by
      intro x hx; rcases le_or_gt ‖vec x‖ L with h|h; exact Or.inl ⟨hx,h⟩; exact Or.inr h
    have tot := (measureReal_mono (μ:=G) inc).trans (measureReal_union_le _ _)
    have twice : 1/(4*s:ℝ)=1/(8*s:ℝ)+1/(8*s:ℝ) := by field_simp; ring
    linarith only [h,tot,tails,twice]
  have ob := rotateBound c hr n (by exact_mod_cast np) mesh
  have low := mul_le_mul (keep _ inner) (keep _ outer) (by positivity) measureReal_nonneg
  have pr := low.trans ob
  change 1 / (64*(s:ℝ)^2*(n+1:ℕ)) ≤ _
  rw [div_le_iff₀ (by positivity)]
  have e : 1/(8*s:ℝ) * (1/(8*s:ℝ)) * (64*(s:ℝ)^2) = 1 := by field_simp; ring
  nlinarith only [mul_le_mul_of_nonneg_right pr (by positivity : 0 ≤ 64*(s:ℝ)^2),e]

/-- The same quantitative bound holds under translation and arbitrary
positive spherical scaling. The ball is measured in the Euclidean metric. -/
theorem sphericalMass (hd : 0<d) (s : ℕ) (hs : 1≤s) (μ : Point d) (σ : NNReal)
    (hσ : 0<σ) (c : Vec d) {r : ℝ} (hr : 0<r)
    (inner : 1/(4*s:ℝ) ≤ (Screen.spherical μ σ).real {x | dist (vec x) c ≤ r})
    (outer : 1/(4*s:ℝ) ≤ (Screen.spherical μ σ).real {x | 2*r<dist (vec x) c}) :
    1/(64*(s:ℝ)^2*(meshCount s d+1:ℕ)) ≤
      (Screen.spherical μ σ).real {x | r<dist (vec x) c ∧ dist (vec x) c ≤ 2*r} := by
  let z := (σ:ℝ)⁻¹ • (c-vec μ)
  let f := fun (x : Point d) j => μ j+(σ:ℝ)*x j
  have sp : (0:ℝ)<σ := hσ
  have cv : c=vec μ+(σ:ℝ) • z := by simp [z,smul_smul,sp.ne']
  have transform (x : Point d) : dist (vec (f x)) c = (σ:ℝ)*dist (vec x) z := by
    change dist (vec μ+(σ:ℝ) • vec x) c = _
    rw [cv,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg sp.le]
  have le₁ (x : Point d) : dist (vec (f x)) c ≤ r ↔ dist (vec x) z ≤ r/σ := by
    rw [transform,le_div_iff₀ sp,mul_comm]
  have le₂ (x : Point d) : dist (vec (f x)) c ≤ 2*r ↔ dist (vec x) z ≤ 2*(r/σ) := by
    rw [← mul_div_assoc,transform,le_div_iff₀ sp,mul_comm (σ:ℝ)]
  have ht (P : ℝ → Prop) (hm : MeasurableSet {u | P u}) :
      (Screen.spherical μ σ).real {x | P (dist (vec x) c)} =
      (γ (Fin d)).real {x | P (dist (vec (f x)) c)} :=
    congrArg ENNReal.toReal ((Screen.affinePreserving μ σ).measure_preimage
      (((mvec d).dist measurable_const) hm).nullMeasurableSet).symm
  rw [ht (· ≤ r) measurableSet_Iic,show {x | dist (vec (f x)) c ≤ r} = {x | dist (vec x) z ≤ r/σ}
    by ext x; exact le₁ x] at inner
  rw [ht (2*r < ·) measurableSet_Ioi,show {x | 2*r < dist (vec (f x)) c} = {x | 2*(r/σ) < dist (vec x) z}
    by ext x; exact lt_iff_lt_of_le_iff_le (le₂ x)] at outer
  rw [ht (fun u => r<u ∧ u≤2*r) measurableSet_Ioc]
  convert mass hd s hs z (div_pos hr sp) inner outer using 2
  ext x; exact and_congr (lt_iff_lt_of_le_iff_le (le₁ x)) (le₂ x)

end SeparatedGMM.LowGaussianAnnulus
