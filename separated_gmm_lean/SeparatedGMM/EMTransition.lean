import SeparatedGMM.EMCentering

/-! The observable EM transition on a fresh iid batch, including statistical
and arithmetic errors about the true components. -/
noncomputable section
open MeasureTheory
namespace SeparatedGMM.EMTransition
open ObservedEM PhysicalPopulation EMSampling EMCentering
variable {k d n : ℕ}

def factor (d : ℕ) : ℕ := 10*(d+1)

def centerTest (p : Parameters k d) (i : Fin k) (c : Coordinate d) (x : Point d) : ℝ :=
  match c with
  | .inl true => (radiusSq p i x - d)/Real.sqrt d
  | .inl false => 1
  | .inr j => z p i x j

theorem meastest (p : Parameters k d) (i : Fin k) (c : Coordinate d) :
    Measurable (centerTest p i c) := by
  rcases c with b|j
  · cases b <;> unfold centerTest <;> first | exact measurable_const | unfold radiusSq z; fun_prop
  · unfold centerTest z; fun_prop

theorem radius_change (p q : Parameters k d) (hd : 1≤d) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (i : Fin k) (x : Point d) :
    radiusSq p i x ≤ 1+3*radiusSq q i x := by
  let a := (p.scale i:ℝ)
  let b := (q.scale i:ℝ)
  let B := ∑ j,(p.center i j-q.center i j)^2
  have ap : 0<a := p.positive i
  have bp : 0<b := q.positive i
  have b0 : 0≤B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bm : Real.sqrt B ≤ a/2 := ((bas i).2.1.trans (mul_le_mul_of_nonneg_left hD ap.le)).trans_eq (by ring)
  have bm2 := pow_le_pow_left₀ (Real.sqrt_nonneg B) bm 2
  rw [Real.sq_sqrt b0] at bm2
  have geom : a^2*radiusSq p i x ≤ 2*B+2*b^2*radiusSq q i x := by
    dsimp [B,radiusSq]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    unfold z
    change a^2*((x j-p.center i j)/a)^2 ≤ 2*_+2*b^2*((x j-q.center i j)/b)^2
    field_simp [ap.ne',bp.ne']
    nlinarith only [sq_nonneg (x j-2*q.center i j+p.center i j)]
  have sb : b^2 ≤ 3*a^2/2 := (scaleBounds p q hd hD bas i).2
  apply le_of_mul_le_mul_left (a:=a^2) _ (sq_pos_of_pos ap)
  nlinarith [mul_le_mul_of_nonneg_right sb (radius_nonneg q i x),sq_nonneg a]

theorem centerTest_bound (p q : Parameters k d) (hd : 1≤d) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (i : Fin k) (c : Coordinate d) (x : Point d) :
    |centerTest p i c x| ≤ (factor d:ℝ)*(1+radiusSq q i x) := by
  have eq := radius_change p q hd hD bas i x
  have nn := radius_nonneg q i x
  have pn := radius_nonneg p i x
  have dp : (0:ℝ)≤d := by positivity
  have sr : 1≤Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast (by simpa using hd : 1^2≤d))
  have m := mul_nonneg dp nn
  unfold factor; push_cast
  rcases c with b|j
  · cases b
    · simp only [centerTest,abs_one]; nlinarith
    · change |(radiusSq p i x-d)/Real.sqrt d| ≤ _
      rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply (div_le_self (abs_nonneg _) sr).trans
      have a := abs_sub (radiusSq p i x) (d:ℝ)
      rw [abs_of_nonneg pn,abs_of_nonneg dp] at a
      nlinarith
  · have a := test_bound p i (.inr j) x
    change |z p i x j| ≤ _ at a ⊢
    nlinarith

def raw (p q : Parameters k d) (i : Fin k) (c : Coordinate d) (x : Point d) :=
  posterior q i x * centerTest p i c x

def varCap (d s R : ℕ) := 4*(factor d)^2 * secondBound d s R

theorem raw_second (p q : Parameters k d) (hk : 0<k) (hd : 1≤d) {s R C : ℕ}
    (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R C) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (i : Fin k) (c : Coordinate d) :
    MemLp (raw p q i c) 2 p.law ∧
      (∫ x,(raw p q i c x)^2 ∂p.law) ≤ varCap d s R := by
  let a := statistic q i (.inl false)
  let b := statistic q i (.inl true)
  let K : ℝ := factor d
  have Kn : 0≤K := by dsimp [K]; positivity
  have mraw : Measurable (raw p q i c) := (measurable_posterior ..).mul (meastest ..)
  have ha := statistic_second p q hk hd hs hR hp hD bas i (.inl false)
  have hb := statistic_second p q hk hd hs hR hp hD bas i (.inl true)
  have bnd (x : Point d) : (raw p q i c x)^2 ≤ 2*K^2*((a x)^2+(b x)^2) := by
    have wnn := (posterior_mem q i x).1
    have h : |raw p q i c x| ≤ K*(a x+b x) := by
      rw [raw,abs_mul,abs_of_nonneg wnn]
      apply (mul_le_mul_of_nonneg_left (centerTest_bound p q hd hD bas i c x) wnn).trans_eq
      dsimp [a,b,statistic,test,K]; ring
    have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at sq
    nlinarith only [sq,mul_nonneg (sq_nonneg K) (sq_nonneg (a x-b x))]
  have ai : Integrable (fun x => (a x)^2) p.law := ha.1.integrable_sq
  have bi : Integrable (fun x => (b x)^2) p.law := hb.1.integrable_sq
  have ei : Integrable (fun x => 2*K^2*((a x)^2+(b x)^2)) p.law := (ai.add bi).const_mul _
  have fi : Integrable (fun x => (raw p q i c x)^2) p.law := ei.mono'
    (mraw.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (raw p q i c x))]; exact bnd x)
  refine ⟨(memLp_two_iff_integrable_sq mraw.aestronglyMeasurable).mpr fi,(integral_mono fi ei bnd).trans ?_⟩
  rw [integral_const_mul,integral_add ai bi]
  have x : (∫ x,(a x)^2 ∂p.law)+(∫ x,(b x)^2 ∂p.law) ≤ 2*(secondBound d s R:ℝ) := by linarith only [ha.2,hb.2]
  apply (mul_le_mul_of_nonneg_left x (by positivity : 0≤2*K^2)).trans_eq
  dsimp [K,varCap]; push_cast; ring

theorem raw_batch (p q : Parameters k d) (hk : 0<k) (hd : 1≤d) {s R C : ℕ}
    (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R C) {D : ℝ} (hD : D≤1/2)
    (bas : InBasin p q D) (hn : 0<n) {tau : ℝ} (ht : 0<tau) :
    (Empirical.batchLaw p.law n).real {t | ∃ i c, tau ≤
      |avg (fun j => raw p q i c (t j)) - ∫ x,raw p q i c x ∂p.law|} ≤
        (k:ℝ)*(d+2)*varCap d s R / ((n:ℝ)*tau^2) := by
  let bad (ic : Fin k × Coordinate d) := {t : Fin n → Point d | tau ≤
    |avg (fun j => raw p q ic.1 ic.2 (t j)) - ∫ x,raw p q ic.1 ic.2 x ∂p.law|}
  have eq : {t : Fin n → Point d | ∃ i c, tau ≤
      |avg (fun j => raw p q i c (t j)) - ∫ x,raw p q i c x ∂p.law|} = ⋃ ic,bad ic := by
    ext t; simp [bad]
  rw [eq]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : Fin k × Coordinate d, (varCap d s R:ℝ)/((n:ℝ)*tau^2) := by
      apply Finset.sum_le_sum; rintro ⟨i,c⟩ _
      have b := raw_second p q hk hd hs hR hp hD bas i c
      exact scalar_tail b.1 hn b.2 ht
    _ = _ := by simp [Coordinate]; ring

/-- The only population input, expressed as the three integrals under the physical law. -/
def PopulationBound (p q : Parameters k d) (D : ℝ) : Prop := ∀ i,
  |(∫ x,raw p q i (.inl false) x ∂p.law)-(p.weight i:ℝ)| ≤ (p.weight i:ℝ)*D/16 ∧
  ‖vec (fun j => ∫ x,raw p q i (.inr j) x ∂p.law)‖ ≤ (p.weight i:ℝ)*D/16 ∧
  |∫ x,raw p q i (.inl true) x ∂p.law| ≤ (p.weight i:ℝ)*D/16

theorem avg_abs (f g : Fin n → ℝ) (hn : 0<n) {a : ℝ} (h : ∀ j, |f j-g j| ≤ a) :
    |avg f-avg g| ≤ a := by
  rw [←avg_sub,avg,abs_div,abs_of_nonneg (show (0:ℝ)≤n from Nat.cast_nonneg _),div_le_iff₀ (by exact_mod_cast hn)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => h j)).trans_eq
    (by simp [mul_comm]))

theorem rad_avg (p : Parameters k d) (w : Fin k → Point d → ℝ) (t : Fin n → Point d) (i : Fin k) :
    radial (moments w p t) i = avg (fun j => w i (t j)*centerTest p i (.inl true) (t j)) := by
  unfold radial moments centerTest
  rw [div_eq_inv_mul,←avg_const_mul,←avg_sub,←avg_const_mul]
  apply congrArg avg; funext j; ring

theorem vec_bound (f g : Point d) {a : ℝ} (hn : 0≤a) (h : ∀ j, |f j-g j| ≤ a) :
    ‖vec f-vec g‖ ≤ (d:ℝ)*a := by
  have eq : vec f-vec g=vec fun j => f j-g j := rfl
  rw [eq]
  have sq : ‖vec (fun j => f j-g j)‖^2 ≤ (d:ℝ)*a^2 := by
    rw [vec_sq]
    exact (Finset.sum_le_sum (fun j _ => (sq_le_sq' (abs_le.mp (h j)).1 (abs_le.mp (h j)).2))).trans_eq (by simp)
  by_cases hd : d=0
  · subst d; simp [vec,Subsingleton.elim (WithLp.toLp 2 (fun j : Fin 0 => f j-g j)) 0]
  · have one : (1:ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg d) hn)).mp
    nlinarith [mul_le_mul_of_nonneg_right one (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg a))]

def step (hk : 0<k) (hn : 0<n) (H : ℕ) (q : Parameters k d) (t : Fin n → Point d) :=
  update hk hn H q (minimum q hk) (minimum_pos q hk) t

theorem one_good (p q : Parameters k d) (hk : 0<k) (hd : 1≤d) (hn : 0<n) {s R sep W U : ℕ}
    (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R sep) {D eps : ℝ} (hD : 0≤D)
    (he : 0≤eps) (small : D+eps≤1/2) (bas : InBasin p q D) (pop : PopulationBound p q D)
    (hU : 0<U) (budget : (d:ℝ)*((factor d:ℝ)+1)/(U:ℝ) ≤ eps/(16*s))
    (t : Fin n → Point d) (typ : ∀ j, t j ∈ typical p W)
    (est : ∀ i c, |avg (fun j => raw p q i c (t j))-∫ x,raw p q i c x ∂p.law| ≤ 1/(U:ℝ)) :
    InBasin p (step hk hn (precision d k s R W U) q t) ((D+eps)/4) := by
  let H := precision d k s R W U
  let w := resp H q (minimum q hk)
  let m := moments w p t
  let a := ((factor d:ℝ)+1)/(U:ℝ)
  have sp : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have up : 0<(U:ℝ) := by exact_mod_cast hU
  have an : 0≤a := by dsimp [a]; positivity
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hD' : D≤1/2 := by linarith
  have err (i : Fin k) (c : Coordinate d) : |avg (fun j => w i (t j)*centerTest p i c (t j)) -
      ∫ x,raw p q i c x ∂p.law| ≤ a := by
    have point (j : Fin n) : |w i (t j)*centerTest p i c (t j) - raw p q i c (t j)| ≤
        (factor d:ℝ)/(U:ℝ) := by
      rw [raw,←sub_mul,abs_mul]
      have h := numerical_weighted p q hk hd hs hR hp hD' bas hU i (t j) (typ j)
      apply (mul_le_mul_of_nonneg_left (centerTest_bound p q hd hD' bas i c (t j)) (abs_nonneg _)).trans
      calc
        _ = (factor d:ℝ)*((1+radiusSq q i (t j))*|w i (t j)-posterior q i (t j)|) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (factor d))).trans_eq (by ring)
    exact (abs_sub_le _ _ _).trans ((add_le_add (avg_abs _ _ hn point) (est i c)).trans_eq (by dsimp [a]; ring))
  have aux (i : Fin k) : (d:ℝ)*a ≤ (p.weight i:ℝ)*eps/16 := by
    have lo := mul_le_mul_of_nonneg_right (hp.1 i) he
    have h : eps/(16*(s:ℝ)) ≤ (p.weight i:ℝ)*eps/16 := by
      calc
        _ = (1/(s:ℝ))*eps/16 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right lo (by norm_num)
    exact (by simpa [a,mul_div_assoc] using budget : (d:ℝ)*a ≤ eps/(16*s)).trans h
  apply basin_of_moments p q hk hd hn H (minimum_pos q hk) t (add_nonneg hD he) small
    (fun i => show (0:ℝ)<p.weight i from (one_div_pos.mpr sp).trans_le (hp.1 i))
  intro i
  have a1 := (le_mul_of_one_le_left an hd').trans (aux i)
  have mass : |m.mass i - ∫ x,raw p q i (.inl false) x ∂p.law| ≤ a := by
    simpa [m,moments,centerTest] using err i (.inl false)
  have first (j) : |m.first i j - ∫ x,raw p q i (.inr j) x ∂p.law| ≤ a := err i (.inr j)
  have vr := vec_bound _ _ an first
  have rr : |radial m i - ∫ x,raw p q i (.inl true) x ∂p.law| ≤ a := by
    rw [rad_avg]; exact err i (.inl true)
  refine ⟨?_,?_,?_⟩
  · linarith [(abs_sub_le (m.mass i) (∫ x,raw p q i (.inl false) x ∂p.law) (p.weight i:ℝ)),
      (pop i).1]
  · have tr := norm_le_norm_sub_add (vec (m.first i)) (vec fun j => ∫ x,raw p q i (.inr j) x ∂p.law)
    linarith [(pop i).2.1,aux i]
  · have tr := abs_sub_le (radial m i) (∫ x,raw p q i (.inl true) x ∂p.law) 0
    simp only [sub_zero] at tr
    linarith [(pop i).2.2]

theorem one_failure (p q : Parameters k d) (hk : 0<k) (hd : 1≤d) (hn : 0<n)
    {s R sep W U : ℕ} (hs : 1≤s) (hR : 1≤R) (hp : p.Promised s R sep) {D eps : ℝ}
    (hD : 0≤D) (he : 0≤eps) (small : D+eps≤1/2) (bas : InBasin p q D)
    (pop : PopulationBound p q D) (hU : 0<U) (hW : 0<W)
    (budget : (d:ℝ)*((factor d:ℝ)+1)/(U:ℝ) ≤ eps/(16*s)) :
    (Empirical.batchLaw p.law n).real {t | ¬InBasin p (step hk hn (precision d k s R W U) q t)
       ((D+eps)/4)} ≤ (k:ℝ)*(d+2)*varCap d s R/((n:ℝ)*(1/(U:ℝ))^2) +
         n*((d:ℝ)*(d+2)/(W:ℝ)^2) := by
  let stat := {t : Fin n → Point d | ∃ i c, 1/(U:ℝ) ≤
    |avg (fun j => raw p q i c (t j))-∫ x,raw p q i c x ∂p.law|}
  let tail := {t : Fin n → Point d | ∃ j,t j ∉ typical p W}
  have inc : {t | ¬InBasin p (step hk hn (precision d k s R W U) q t) ((D+eps)/4)} ⊆ stat ∪ tail := by
    intro t bad
    by_contra! avoid
    have a : t ∉ stat := fun f => avoid (Or.inl f)
    have b : t ∉ tail := fun f => avoid (Or.inr f)
    exact bad (one_good p q hk hd hn hs hR hp hD he small bas pop hU budget t
      (fun j => by by_contra no; exact b ⟨j,no⟩)
      (fun i c => le_of_lt (lt_of_not_ge (fun no => a ⟨i,c,no⟩))))
  apply (measureReal_mono inc).trans ((measureReal_union_le _ _).trans _)
  exact add_le_add (raw_batch p q hk hd hs hR hp (by linarith) bas hn (by positivity))
    (atypical_batch p hd W hW)

end SeparatedGMM.EMTransition
