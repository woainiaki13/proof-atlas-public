import SeparatedGMM.JacobiLoop
import SeparatedGMM.FreshBatches

/-! Recursive tensor training on masked, scaled physical views. The learner
receives only an optional pair of complex vectors for each raw draw. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace SeparatedGMM.RecursiveTraining
open Training Capture JacobiLoop

abbrev Word (r j : ℕ) := Fin j → Fin r
abbrev Frame (r j h : ℕ) := V (Fin h) →ₗᵢ[ℂ] TensorSpace r j
abbrev View (r : ℕ) := Option (V (Fin r) × V (Fin r))
variable {r j h N : ℕ}

private def subrow (v : V (Fin r × Fin h)) (i : Fin r) : V (Fin h) :=
  WithLp.toLp 2 (fun l => v (i,l))

private def liftVal (e : Frame r j h) (v : V (Fin r × Fin h)) : TensorSpace r (j+1) :=
  WithLp.toLp 2 (fun w => e (subrow v (w 0)) (Fin.tail w))

private theorem normLift (e : Frame r j h) (v : V (Fin r × Fin h)) : ‖liftVal e v‖=‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg (liftVal e v)) (norm_nonneg v)).mp
  let split := Fin.consEquiv (fun _ : Fin (j+1) => Fin r)
  have hsum := Equiv.sum_comp split (fun t => ‖liftVal e v t‖^2)
  rw [Fintype.sum_prod_type] at hsum
  have cell (i : Fin r) (l : Word r j) : ‖liftVal e v (split (i,l))‖^2=‖e (subrow v i) l‖^2 := by
    change ‖e (subrow v ((Fin.cons (α:=fun _ : Fin (j+1) => Fin r) i l) 0)) (Fin.tail (Fin.cons (α:=fun _ : Fin (j+1) => Fin r) i l))‖^2 = _
    rw [Fin.cons_zero,Fin.tail_cons]
  have row (i : Fin r) : ∑ l : Word r j, ‖e (subrow v i) l‖^2 = ∑ l : Fin h, ‖v (i,l)‖^2 := by
    calc _ = ‖e (subrow v i)‖^2 := (EuclideanSpace.norm_sq_eq _).symm
         _ = ‖subrow v i‖^2 := by rw [e.norm_map]
         _ = _ := EuclideanSpace.norm_sq_eq _
  rw [EuclideanSpace.norm_sq_eq (liftVal e v),←hsum,EuclideanSpace.norm_sq_eq v,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => (Finset.sum_congr rfl (fun l _ => cell i l)).trans (row i))

/-- Add one tensor coordinate to an inherited compressed basis. No basis
extension is selected; the result acts on each coordinate slice by the stored frame. -/
def lift (e : Frame r j h) : V (Fin r × Fin h) →ₗᵢ[ℂ] TensorSpace r (j+1) where
  toFun := liftVal e
  map_add' v w := by
    ext t
    change e (subrow (v+w) (t 0)) (Fin.tail t) = _
    rw [show subrow (v+w) (t 0) = subrow v (t 0)+subrow w (t 0) from rfl,map_add]
    rfl
  map_smul' c v := by
    ext t
    change e (subrow (c • v) (t 0)) (Fin.tail t) = _
    rw [show subrow (c • v) (t 0) = c • subrow v (t 0) from rfl,map_smul]
    rfl
  norm_map' := normLift e

theorem liftRange (e : Frame r j h) :
    LinearMap.range (lift e).toLinearMap = liftedSpace (LinearMap.range e.toLinearMap) := by
  ext v
  constructor
  · rintro ⟨a,rfl⟩ i
    refine ⟨subrow a i,?_⟩
    ext w
    change e (subrow a i) w = e (subrow a ((Fin.cons (α:=fun _ : Fin (j+1) => Fin r) i w) 0)) (Fin.tail (Fin.cons (α:=fun _ : Fin (j+1) => Fin r) i w))
    rw [Fin.cons_zero,Fin.tail_cons]
  · intro hv
    change ∀ i, tensorSlice v i ∈ LinearMap.range e.toLinearMap at hv
    choose a ha using hv
    let x : V (Fin r × Fin h) := WithLp.toLp 2 (fun il => a il.1 il.2)
    refine ⟨x,?_⟩
    ext w
    change e (subrow x (w 0)) (Fin.tail w) = v w
    rw [show subrow x (w 0)=a (w 0) from rfl]
    change e.toLinearMap (a (w 0)) (Fin.tail w) = _
    rw [ha]
    change v (Fin.cons (w 0) (Fin.tail w)) = _
    rw [Fin.cons_self_tail]

/-- The order-zero coordinate is the single scalar coefficient. -/
def initial (r : ℕ) : Frame r 0 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.ofUnique (Fin 1) (Word r 0))).toLinearIsometry

theorem initialRange (r : ℕ) : LinearMap.range (initial r).toLinearMap = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.ofUnique (Fin 1) (Word r 0))).surjective

def slots (r h : ℕ) (hd : 2 ≤ r*h) : Idx (r*h-2) ≃ Fin r × Fin h :=
  (finSumFinEquiv.trans (finCongr (by omega : 2+(r*h-2) = r*h))).trans finProdFinEquiv.symm

def inherited (e : Frame r j h) (hd : 2 ≤ r*h) :
    V (Idx (r*h-2)) →ₗᵢ[ℂ] TensorSpace r (j+1) :=
  (lift e).comp (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (slots r h hd)).toLinearIsometry

theorem inheritedRange (e : Frame r j h) (hd : 2 ≤ r*h) :
    LinearMap.range (inherited e hd).toLinearMap = liftedSpace (LinearMap.range e.toLinearMap) := by
  rw [←liftRange]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (slots r h hd)).surjective


def selected {m : ℕ} (a : Idx m → ℝ) (θ : ℝ) : Finset (Fin (2+m)) :=
  Finset.univ.filter (fun i => θ < a (finSumFinEquiv.symm i))

def name {m : ℕ} (s : Finset (Fin (2+m))) : Fin s.card ↪ Idx m :=
  (s.orderEmbOfFin rfl).toEmbedding.trans finSumFinEquiv.symm.toEmbedding

abbrev std {ι : Type*} [Fintype ι] [DecidableEq ι] := EuclideanSpace.basisFun ι ℂ

/-- Pack a list of selected orthogonal columns in ascending numerical order.
The matrix consists exactly of those columns, including the empty list. -/
def packed {m : ℕ} (B : OrthonormalBasis (Idx m) ℂ (V (Idx m))) (s : Finset (Fin (2+m))) :
    V (Fin s.card) →ₗᵢ[ℂ] V (Idx m) :=
  let v := fun i => B (name s i)
  let b := std (ι:=Fin s.card)
  let f := b.toBasis.constr ℂ v
  f.isometryOfOrthonormal (v:=b.toBasis) b.orthonormal (by
    have eq : f ∘ b.toBasis = v := by funext i; exact b.toBasis.constr_basis ℂ v i
    rw [eq]; exact B.orthonormal.comp _ (name s).injective)

theorem packedColumn {m : ℕ} (B : OrthonormalBasis (Idx m) ℂ (V (Idx m))) (s : Finset (Fin (2+m)))
    (i : Fin s.card) : packed B s (std i) = B (name s i) := by
  change std.toBasis.constr ℂ _ (std.toBasis i) = _
  exact Module.Basis.constr_basis .. 

theorem packedRange {m : ℕ} (B : OrthonormalBasis (Idx m) ℂ (V (Idx m))) (a : Idx m → ℝ) (θ : ℝ) :
    LinearMap.range (packed B (selected a θ)).toLinearMap = Jacobi.retained B a θ := by
  let s := selected a θ
  change LinearMap.range (std.toBasis.constr ℂ (fun i : Fin s.card => B (name s i))) = _
  rw [Module.Basis.constr_range]
  unfold Jacobi.retained
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    have hm := s.orderEmbOfFin_mem rfl i
    exact ⟨⟨name s i,(Finset.mem_filter.mp hm).2⟩,rfl⟩
  · rintro ⟨⟨i,hi⟩,rfl⟩
    have hm : finSumFinEquiv i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hi⟩
    let t := (s.orderIsoOfFin rfl).symm ⟨finSumFinEquiv i,hm⟩
    refine ⟨t,?_⟩
    have he : (s.orderEmbOfFin rfl) t = finSumFinEquiv i := congrArg Subtype.val
      ((s.orderIsoOfFin rfl).apply_symm_apply ⟨finSumFinEquiv i,hm⟩)
    simp [name,he]

def emptyFrame (r j : ℕ) : Frame r j 0 where
  toLinearMap := 0
  norm_map' := fun x => by rw [Subsingleton.elim x 0]; simp

theorem emptyRange (r j : ℕ) : LinearMap.range (emptyFrame r j).toLinearMap = ⊥ := by
  change LinearMap.range (0 : V (Fin 0) →ₗ[ℂ] TensorSpace r j) = ⊥
  simp


structure Features (r j h : ℕ) where
  frame : Frame r j h
  eval : V (Fin r) → V (Fin h)
  represents : ∀ w, eval w = frame.toContinuousLinearMap.adjoint (tensorPower j w)

abbrev State (r j : ℕ) := (h : ℕ) × Features r j h

def padded {h : ℕ} (e : Frame r j h) (k : ℕ) (v : Word r j) : ℂ :=
  if hk : k<h then e (std ⟨k,hk⟩) v else 0

/-- The measurable coordinates of the state are the actual retained width and
its columns; extend the list by zero solely to give it a fixed coding type. -/
def encode (s : State r j) : ℕ × (ℕ → Word r j → ℂ) := (s.1,padded s.2.frame)

def BorelState {Ω : Type*} [MeasurableSpace Ω] (s : Ω → State r j) :=
  Measurable (fun x => encode (s x))

theorem glue {Ω ι Z : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] [MeasurableSpace Z] (g : Ω → ι) (hg : Measurable g) (f : Ω → Z)
    (hf : ∀ i, Measurable (fun x : {ω // g ω=i} => f x.val)) : Measurable f := by
  intro S hS
  let U (i) := Subtype.val '' ((fun x : {ω // g ω=i} => f x.val) ⁻¹' S)
  have eq : f ⁻¹' S = ⋃ i, U i := by
    ext x
    constructor
    · intro hx; exact Set.mem_iUnion.mpr ⟨g x,⟨x,rfl⟩,hx,rfl⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i,z,hz,rfl⟩
      exact hz
  rw [eq]
  exact MeasurableSet.iUnion (fun i => (MeasurableEmbedding.subtype_coe (hg (measurableSet_singleton i))).measurableSet_image' (hf i hS))

private abbrev Op {ι κ : Type*} [Fintype ι] [Fintype κ] := V ι →ₗᵢ[ℂ] V κ

def BorelOp {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (T : Ω → Op (ι:=ι) (κ:=κ)) :=
  ∀ i l, Measurable (fun ω => T ω (std i) l)

theorem operatorEval {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (T : Ω → Op (ι:=ι) (κ:=κ)) (hT : BorelOp T) (x : Ω → V ι) (hx : Measurable x) :
    Measurable (fun ω => T ω (x ω)) := by
  let E := fun ω l => ∑ i : ι, x ω i * T ω (std i) l
  have hm : Measurable E := measurable_pi_lambda _ (fun l => Finset.measurable_sum _ (fun i _ =>
    (((PiLp.continuous_apply 2 (fun _ : ι => ℂ) i).measurable.comp hx).mul (hT i l))))
  have eq : (fun ω => T ω (x ω)) = fun ω => WithLp.toLp 2 (E ω) := by
    funext ω
    have decomp : ∑ i : ι, x ω i • std i = x ω := std.sum_repr (x ω)
    conv_lhs => rw [←decomp,map_sum]
    simp_rw [map_smul]
    ext l
    change (∑ i : ι, x ω i • T ω (std i)) l = _
    rw [show (∑ i : ι, x ω i • T ω (std i)) l = ∑ i : ι, (x ω i • T ω (std i)) l from
      map_sum (PiLp.proj (𝕜:=ℂ) 2 (fun _ : κ => ℂ) l) _ _]
    rfl
  rw [eq]
  exact (PiLp.continuous_toLp 2 (fun _ : κ => ℂ)).measurable.comp hm

theorem adjointEval {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (T : Ω → Op (ι:=ι) (κ:=κ)) (hT : BorelOp T) (x : Ω → V κ) (hx : Measurable x) :
    Measurable (fun ω => (T ω).toContinuousLinearMap.adjoint (x ω)) := by
  let E (ω) (i : ι) := inner ℂ (T ω (std i)) (x ω)
  have hm : Measurable E := by
    apply measurable_pi_lambda
    intro i
    have mcol := operatorEval T hT (fun _ => std i) measurable_const
    exact continuous_inner.measurable.comp (mcol.prodMk hx)
  have eq : (fun ω => (T ω).toContinuousLinearMap.adjoint (x ω)) = fun ω => WithLp.toLp 2 (E ω) := by
    funext ω
    ext i
    change (T ω).toContinuousLinearMap.adjoint (x ω) i = inner ℂ (T ω (std i)) (x ω)
    change _ = inner ℂ ((T ω).toContinuousLinearMap (std i)) (x ω)
    rw [←ContinuousLinearMap.adjoint_inner_right]
    simp [std,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
  rw [eq]
  exact (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).measurable.comp hm

theorem inheritedMeas {Ω : Type*} [MeasurableSpace Ω] (e : Ω → Frame r j h)
    (he : BorelOp e) (hd : 2 ≤ r*h) : BorelOp (fun ω => inherited (e ω) hd) := by
  intro i w
  let re := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (slots r h hd)
  let v := subrow (re (std i)) (w 0)
  exact (PiLp.continuous_apply 2 (fun _ : Word r j => ℂ) (Fin.tail w)).measurable.comp
    (operatorEval e he (fun _ => v) measurable_const)

def fixedFrame {Ω : Type*} (s : Ω → State r j) (h : ℕ) (x : {ω // (s ω).1=h}) : Frame r j h :=
  x.property ▸ (s x.val).2.frame

theorem fixedMeas {Ω : Type*} [MeasurableSpace Ω] (s : Ω → State r j)
    (hs : BorelState s) (h : ℕ) : BorelOp (fixedFrame s h) := by
  intro i v
  have hp : Measurable (fun x : {ω // (s ω).1=h} => (encode (s x.val)).2 i.val v) := (measurable_pi_apply v).comp ((measurable_pi_apply i.val).comp (hs.snd.comp measurable_subtype_coe))
  convert hp using 1
  funext x
  have aux (z : State r j) (H : z.1=h) :
      (H ▸ z.2.frame : Frame r j h) (std i) v = (encode z).2 i.val v := by
    rcases z with ⟨w,feat⟩
    cases H
    simp [encode,padded]
  exact aux (s x.val) x.property


theorem adjEntry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (e : V α →ₗᵢ[ℂ] V β) (v : V β) (i : α) :
    e.toContinuousLinearMap.adjoint v i = inner ℂ (e (std i)) v := by
  change _ = inner ℂ (e.toContinuousLinearMap (std i)) v
  rw [← ContinuousLinearMap.adjoint_inner_right]
  simp [std,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

private theorem innerExtended (v : V (Fin r × Fin h)) (e : Frame r j h)
    (w : V (Fin r)) (X : TensorSpace r j) :
    inner ℂ (lift e v) (tensorExtend w X) =
      inner ℂ v (WithLp.toLp 2 fun il => w il.1 * e.toContinuousLinearMap.adjoint X il.2) := by
  let split := Fin.consEquiv (fun _ : Fin (j+1) => Fin r)
  have hi := Equiv.sum_comp split (fun t => inner ℂ (lift e v t) (tensorExtend w X t))
  rw [Fintype.sum_prod_type] at hi
  rw [PiLp.inner_apply,←hi,PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have cell (l : Word r j) : inner ℂ (lift e v (split (i,l))) (tensorExtend w X (split (i,l))) =
      w i * inner ℂ (e (subrow v i) l) (X l) := by
    change inner ℂ (e (subrow v ((Fin.cons (α:=fun _ : Fin (j+1) => Fin r) i l) 0))
        (Fin.tail (Fin.cons (α:=fun _ : Fin (j+1) => Fin r) i l)))
      (w ((Fin.cons (α:=fun _ : Fin (j+1) => Fin r) i l) 0)*
        X (Fin.tail (Fin.cons (α:=fun _ : Fin (j+1) => Fin r) i l))) = _
    rw [Fin.cons_zero, Fin.tail_cons]
    simp only [RCLike.inner_apply']; ring
  simp_rw [cell]
  rw [←Finset.mul_sum,←PiLp.inner_apply]
  change w i * inner ℂ (e.toContinuousLinearMap (subrow v i)) X = _
  rw [← ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change w i * inner ℂ (v (i,l)) (e.toContinuousLinearMap.adjoint X l) =
    inner ℂ (v (i,l)) (w i*e.toContinuousLinearMap.adjoint X l)
  simp only [RCLike.inner_apply']; ring

def compactFeature (f : Features r j h) (hd : 2 ≤ r*h) (w : V (Fin r)) : V (Idx (r*h-2)) :=
  WithLp.toLp 2 fun l => w ((slots r h hd) l).1 * f.eval w ((slots r h hd) l).2

theorem compactRepresents (f : Features r j h) (hd : 2 ≤ r*h) (w : V (Fin r)) :
    compactFeature f hd w = (inherited f.frame hd).toContinuousLinearMap.adjoint (tensorPower (j+1) w) := by
  ext l
  rw [adjEntry]
  let re := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (slots r h hd)
  have hp : tensorPower (j+1) w=tensorExtend w (tensorPower j w) := by
    ext p; simp [tensorPower,tensorExtend,Fin.prod_univ_succ,Fin.tail]
  change _ = inner ℂ (lift f.frame (re (std l))) _
  rw [hp,innerExtended]
  simp only [std,EuclideanSpace.basisFun_apply,EuclideanSpace.piLpCongrLeft_single,
    EuclideanSpace.inner_single_left,map_one,one_mul,re]
  change w _ * f.eval w _ = _
  rw [f.represents]
  rfl

def baseFeatures (r : ℕ) : Features r 0 1 where
  frame := initial r
  eval := fun _ => WithLp.toLp 2 fun _ => 1
  represents := by
    intro w
    ext i
    rw [adjEntry]
    simp only [initial,std,EuclideanSpace.basisFun_apply,LinearIsometryEquiv.coe_toLinearIsometry,
      EuclideanSpace.piLpCongrLeft_single,EuclideanSpace.inner_single_left,map_one,one_mul]
    simp [tensorPower]

def nullFeatures (r j : ℕ) : Features r j 0 where
  frame := emptyFrame r j
  eval := fun _ => 0
  represents := fun _ => Subsingleton.elim .. 

def nextFeatures (f : Features r j h) (hd : 2 ≤ r*h)
    (B : OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2)))) (s : Finset (Fin (2+(r*h-2)))) :
    Features r (j+1) s.card where
  frame := (inherited f.frame hd).comp (packed B s)
  eval := fun w => WithLp.toLp 2 (fun i => inner ℂ (B (name s i)) (compactFeature f hd w))
  represents := by
    intro w
    ext i
    rw [adjEntry]
    change inner ℂ (B _) (compactFeature f hd w) =
      inner ℂ ((inherited f.frame hd).toContinuousLinearMap (packed B s (std i))) _
    rw [packedColumn,← ContinuousLinearMap.adjoint_inner_right,compactRepresents]

theorem nextRange (f : Features r j h) (hd : 2 ≤ r*h)
    (B : OrthonormalBasis (Idx (r*h-2)) ℂ (V (Idx (r*h-2)))) (a : Idx (r*h-2) → ℝ) (θ : ℝ) :
    LinearMap.range (nextFeatures f hd B (selected a θ)).frame.toLinearMap =
      (Jacobi.retained B a θ).map (inherited f.frame hd).toLinearMap := by
  change LinearMap.range ((inherited f.frame hd).toLinearMap.comp (packed B _).toLinearMap) = _
  rw [LinearMap.range_comp,packedRange]

theorem selectedCount {m : ℕ} (a : Idx m → ℝ) (θ : ℝ)
    (B : OrthonormalBasis (Idx m) ℂ (V (Idx m))) :
    (selected a θ).card = Module.finrank ℂ (Jacobi.retained B a θ) := by
  classical
  rw [Jacobi.retainedCount,selected]
  exact Finset.card_bij' (fun i _ => finSumFinEquiv.symm i) (fun i _ => finSumFinEquiv i)
    (fun i h => by simpa using h) (fun i h => by simpa using h) (fun _ _ => by simp) (fun _ _ => by simp)

end SeparatedGMM.RecursiveTraining
