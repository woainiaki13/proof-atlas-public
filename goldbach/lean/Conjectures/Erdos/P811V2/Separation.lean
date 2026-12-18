import Conjectures.Erdos.P811V2.Sampling
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 80000000 in
section
set_option maxRecDepth 64000 in
section
namespace P811

/- Avoiding repeated vertices on dense walks -/

section
open Matrix Finset
namespace Erdos811Walks
variable {V: Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
lemma left_bound {A B: Matrix V V ℝ} {d k: ℝ} (hk: 0≤ k)
    (ha : ∀ i j,0≤ A i j) (hd : ∀ i, ∑ j,A i j≤ d)
    (hb : ∀ i j,B i j≤ k) (i j: V): (A*B) i j≤ d*k:= by
  calc
    (A*B) i j ≤ ∑ l,A i l* k:= by
      rw [Matrix.mul_apply]
      exact sum_le_sum (fun l _=> mul_le_mul_of_nonneg_left (hb l j) (ha i l))
    _= (∑ l,A i l)*k:= (sum_mul _ _ _).symm
    _≤ d*k:= mul_le_mul_of_nonneg_right (hd i) hk
omit [DecidableEq V] in
lemma right_bound {A B: Matrix V V ℝ} {d k: ℝ} (hk: 0≤ k)
    (ha : ∀ i j,A i j≤ k) (hb : ∀ i j,0≤ B i j)
    (hd : ∀ j, ∑ i,B i j≤ d) (i j: V): (A*B) i j≤ k*d:= by
  calc
    (A*B) i j ≤ ∑ l,k* B l j:= by
      rw [Matrix.mul_apply]
      exact sum_le_sum (fun l _=> mul_le_mul_of_nonneg_right (ha i l) (hb l j))
    _= k*(∑ l,B l j):= (mul_sum _ _ _).symm
    _≤ k*d:= mul_le_mul_of_nonneg_left (hd j) hk
lemma repeated_color_bounds {A H: Matrix V V ℝ} {d: ℝ} (hd: 0≤ d)
    (ha : ∀ i j,0≤ A i j) (row : ∀ i, ∑ j,A i j≤ d)
    (col : ∀ j, ∑ i,A i j≤ d) (cap : ∀ i j,H i j≤ 1) (i j: V) :
    (A^2*H) i j≤ d^2∧ (H*A^2) i j≤ d^2∧ (A*H*A) i j≤ d^2:= by
  have ah (i j: V): (A*H) i j≤ d:= by
    simpa using left_bound (by norm_num: (0:ℝ)≤ 1) ha row cap i j
  have ha' (i j: V): (H*A) i j≤ d:= by
    simpa using right_bound (by norm_num: (0:ℝ)≤ 1) cap ha col i j
  constructor
  · simpa [pow_two,mul_assoc] using left_bound hd ha row ah i j
  constructor
  · simpa [pow_two, ← mul_assoc] using right_bound hd ha' ha col i j
  · simpa [pow_two,mul_assoc] using left_bound hd ha row ha' i j
def rainbow (a b c: Matrix V V ℝ) :=
  a*b*c+ a*c*b+ b*a*c+ b*c*a+ c*a*b+ c*b*a
lemma rainbow_bound {a b c: Matrix V V ℝ} {d: ℝ} (hd: 0≤ d)
    (valid : ∀ A ∈ ({a,b,c}: Finset (Matrix V V ℝ)),
      (∀ i j,0≤ A i j)∧ (∀ i, ∑ j,A i j≤ d)∧ (∀ j, ∑ i,A i j≤ d))
    (cap : ∀ i j,(a+b+c) i j≤ 1) (i j: V) :
    ((a+b+c)^3) i j - 9*d^2+ 2*((a^3+b^3+c^3) i j)≤ rainbow a b c i j:= by
  classical
  have bound (A: Matrix V V ℝ) (h: A ∈ ({a,b,c}: Finset _)) :=
    repeated_color_bounds hd (valid A h).1 (valid A h).2.1 (valid A h).2.2 cap i j
  obtain ⟨a1,a2,a3⟩ := bound a (by simp)
  obtain ⟨b1,b2,b3⟩ := bound b (by simp)
  obtain ⟨c1,c2,c3⟩ := bound c (by simp)
  rw [rainbow,Erdos811Moments.three_color_walks]
  simp only [two_mul,add_mul,mul_add,Matrix.add_apply,Matrix.sub_apply] at *
  linarith
lemma power_loss {H J: Matrix V V ℝ} {D: ℝ}
    (hH : ∀ i j,0≤ H i j∧ H i j≤ 1)
    (hJ : ∀ i j,0≤ J i j∧ J i j≤ 1)
    (diff : ∀ i j,H i j≤ J i j)
    (row : ∀ i, ∑ j,(J-H) i j≤ D)
    (col : ∀ j, ∑ i,(J-H) i j≤ D) (i j: V) :
    (J^3) i j - (H^3) i j≤ 3*D*(Fintype.card V: ℝ):= by
  let K:= J-H
  have hK (x y: V): 0≤ K x y:= sub_nonneg.mpr (diff x y)
  have nH (x: V): (∑ y,H x y)≤ (Fintype.card V: ℝ):= by
    simpa using (sum_le_sum (s:= (univ: Finset V)) (fun y _=> (hH x y).2))
  have nJ (y: V): (∑ x,J x y)≤ (Fintype.card V: ℝ):= by
    simpa using (sum_le_sum (s:= (univ: Finset V)) (fun x _=> (hJ x y).2))
  have d₀: 0≤ D:= (sum_nonneg (fun x _=> hK i x)).trans (row i)
  have KJ (x y: V): (K*J) x y≤ D:= by
    simpa using left_bound (by norm_num: (0:ℝ)≤ 1) hK row (fun a b=> (hJ a b).2) x y
  have HK (x y: V): (H*K) x y≤ D:= by
    simpa using right_bound (by norm_num: (0:ℝ)≤ 1) (fun a b=> (hH a b).2) hK col x y
  have a₁:= right_bound d₀ KJ (fun a b=> (hJ a b).1) nJ i j
  have a₂:= right_bound d₀ HK (fun a b=> (hJ a b).1) nJ i j
  have a₃:= left_bound d₀ (fun a b=> (hH a b).1) nH HK i j
  have expand: J^3-H^3= (K*J)*J+(H*K)*J+H*(H*K):= by
    dsimp [K]
    noncomm_ring
  have e:= congrArg (fun M: Matrix V V ℝ=> M i j) expand
  simp only [Matrix.sub_apply,Matrix.add_apply] at e
  nlinarith only [a₁,a₂,a₃,e]
def completeParity (side: V→ Bool) (crossing: Bool): Matrix V V ℝ :=
  fun x y=> if side y= (side x ^^ crossing) then 1 else 0
def sideCount (side: V→ Bool) (b: Bool): ℕ :=
  (univ.filter (fun x=> side x= b)).card
lemma completeParity_square (side: V→ Bool) (crossing: Bool) (x z: V) :
    ((completeParity side crossing)^2) x z =
      if side x= side z then (sideCount side (side x ^^ crossing): ℝ) else 0:= by
  have identity (a b d e: Bool): (b= (a ^^ e)∧ d= (b ^^ e))↔ (a= d∧ b= (a ^^ e)):= by
    cases a <;> cases b <;> cases d <;> cases e <;> simp
  rw [pow_two,Matrix.mul_apply]
  simp only [completeParity]
  by_cases h: side x= side z
  · rw [if_pos h]
    rw [sideCount,Finset.natCast_card_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy: side y= (side x ^^ crossing)
    · have hz:= (identity (side x) (side y) (side z) crossing).mpr ⟨h,hy⟩
      simp [hy,hz.2]
    · simp [hy]
  · rw [if_neg h]
    apply sum_eq_zero
    intro y _
    by_cases hy: side y= (side x ^^ crossing)
    · simp [hy,Ne.symm h]
    · simp [hy]
lemma completeParity_cube (side: V→ Bool) (crossing: Bool) (x z: V) :
    ((completeParity side crossing)^3) x z =
      if side z= (side x ^^ crossing) then
        (sideCount side (side x ^^ crossing): ℝ)* (sideCount side (side x): ℝ) else 0:= by
  rw [pow_succ,Matrix.mul_apply]
  simp_rw [completeParity_square]
  by_cases h: side z= (side x ^^ crossing)
  · have count: (sideCount side (side x): ℝ) =
        ∑ y: V,if side y= side x then (1:ℝ) else 0:= by
      rw [sideCount,Finset.natCast_card_filter]
    rw [if_pos h,count,Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hy: side x= side y
    · simp [completeParity,hy.symm,h]
    · simp [hy,Ne.symm hy]
  · rw [if_neg h]
    apply sum_eq_zero
    intro y _
    by_cases hy: side x= side y
    · simp [completeParity,hy.symm,h]
    · simp [hy]
end Erdos811Walks
end

/- Cores and rainbow paths -/

section
open Finset Matrix
open P811
open Erdos811Moments Erdos811ParityApprox Erdos811Mixed
namespace Erdos811Core
def defects {n: ℕ} (c:Sym2 (Fin n)→Fin 6) (H:Finset (Fin 6))
    (side:Fin n→Bool) (v:Fin n):Finset (Fin n):=
  univ.filter (fun w=>w ≠ v∧ ¬ (c s(v,w)∈H↔ side w ≠ side v))
def neighbors {n: ℕ} (c:Sym2 (Fin n)→Fin 6) (v:Fin n) (i:Fin 6):Finset (Fin n):=
  univ.filter (fun w=>w ≠ v∧c s(v,w)=i)
def correctNeighbors {n: ℕ} (c:Sym2 (Fin n)→Fin 6) (H:Finset (Fin 6))
    (side:Fin n→Bool) (S:Finset (Fin n)) (v:Fin n) (i:Fin 6):Finset (Fin n):=
  neighbors c v i ∩ (S \ defects c H side v)
lemma core_color_degree {n: ℕ} {c:Sym2 (Fin n)→Fin 6} (balanced:Balanced c)
    (H:Finset (Fin 6)) (side:Fin n→Bool) (S:Finset (Fin n)) (v:Fin n) (i:Fin 6) :
    (correctNeighbors c H side S v i).card≤n/6∧
      n/6≤(correctNeighbors c H side S v i).card+ (defects c H side v).card+ Sᶜ.card:=by
  let N:=neighbors c v i
  let G:=correctNeighbors c H side S v i
  let D:=defects c H side v
  have hN:N.card=n/6:=balanced v i
  have sub:G ⊆ N:=inter_subset_left
  have loss:N \ G ⊆ D ∪ Sᶜ:=by
    intro w hw
    change w∈N \ (N ∩ (S \ D)) at hw
    simp only [mem_sdiff,mem_inter,mem_union,mem_compl] at hw ⊢
    tauto
  have loss_card:=(card_le_card loss).trans (card_union_le D Sᶜ)
  have partition: (N \ G).card+ G.card=N.card:=card_sdiff_add_card_eq_card sub
  have upper:=card_le_card sub
  change G.card≤n/6∧n/6≤G.card+ D.card+ Sᶜ.card
  omega
lemma correctNeighbor_side {n: ℕ} (c:Sym2 (Fin n)→Fin 6) (H:Finset (Fin 6))
    (side:Fin n→Bool) (S:Finset (Fin n)) (v:Fin n) (i:Fin 6)
    {w:Fin n} (hw:w∈correctNeighbors c H side S v i) :
    (i∈H↔ side w ≠ side v):=by
  obtain ⟨neighbor,good⟩ :=mem_inter.mp hw
  obtain ⟨_,notDefect⟩ :=mem_sdiff.mp good
  obtain ⟨distinct,hue⟩ :=(mem_filter.mp neighbor).2
  simp only [defects,mem_filter,mem_univ,true_and] at notDefect
  exact hue ▸ (show c s(v,w)∈H↔ side w ≠ side v by tauto)
lemma core_sides_close {n: ℕ} {c:Sym2 (Fin n)→Fin 6} (balanced:Balanced c)
    (H:Finset (Fin 6)) (hH:H.card=3) (side:Fin n→Bool) (v:Fin n) :
    let width:=(univ.filter (fun w=>side w ≠ side v)).card
    width≤3*(n/6)+ (defects c H side v).card∧3*(n/6)≤width+ (defects c H side v).card:=by
  let P:=(univ:Finset (Fin n)).filter (fun w=>w ≠ v∧c s(v,w)∈H)
  let Q:=(univ:Finset (Fin n)).filter (fun w=>side w ≠ side v)
  let D:=defects c H side v
  have hp:P.card=3*(n/6):=by rw [← hH]; exact Erdos811Finite.palette_degree balanced v H
  have difference₁:P \ Q ⊆ D:=by
    intro w hw
    simp only [P,Q,D,defects,mem_sdiff,mem_filter,mem_univ,true_and] at hw ⊢
    tauto
  have difference₂:Q \ P ⊆ D:=by
    intro w hw
    simp only [P,Q,D,defects,mem_sdiff,mem_filter,mem_univ,true_and] at hw ⊢
    have identity:w ≠ v:=fun h=>hw.1 (congrArg side h)
    tauto
  have gain:=card_le_card difference₁
  have loss:=card_le_card difference₂
  have distribute (A B:Finset (Fin n)):A \ (A ∩ B)=A \ B:=by
    ext w
    simp only [mem_sdiff,mem_inter]
    tauto
  have pSplit: (P \ Q).card+ (P∩Q).card=P.card:=by
    rw [← distribute P Q]
    exact card_sdiff_add_card_eq_card inter_subset_left
  have qSplit: (Q \ P).card+ (P∩Q).card= Q.card:=by
    rw [inter_comm P Q]
    rw [← distribute Q P]
    exact card_sdiff_add_card_eq_card inter_subset_left
  change Q.card≤3*(n/6)+D.card∧3*(n/6)≤Q.card+D.card
  omega
def core {n: ℕ} (c:Sym2 (Fin n)→Fin 6) (H:Finset (Fin 6))
    (side:Fin n→Bool) (D: ℕ):Finset (Fin n):=
  univ.filter (fun x=>(defects c H side x).card≤D)
lemma core_discard_bound {n: ℕ} (c:Sym2 (Fin n)→Fin 6) (H:Finset (Fin 6))
    (side:Fin n→Bool) (D: ℕ) :
    (D+1)*(core c H side D)ᶜ.card≤ ∑ x,(defects c H side x).card:=by
  calc
    (D+1)*(core c H side D)ᶜ.card =
        ∑ _x∈(core c H side D)ᶜ,(D+1):=by simp [mul_comm]
    _≤ ∑ x∈(core c H side D)ᶜ,(defects c H side x).card:=by
      apply sum_le_sum
      intro x hx
      simp only [mem_compl,core,mem_filter,mem_univ,true_and,not_le] at hx
      omega
    _≤ ∑ x,(defects c H side x).card:=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
lemma defect_total_bound {n: ℕ} (hn: 0< n) (c:Sym2 (Fin n)→Fin 6)
    (H:Finset (Fin 6)) (side:Fin n→Bool) :
    (∑ x,((defects c H side x).card: ℝ))≤
      error (fun x y=>palette H (c s(x,y))) side side* (n:ℝ)^2:=by
  have point (x y:Fin n) :
      (if y ≠ x∧ ¬ (c s(x,y)∈H↔ side y ≠ side x) then (1:ℝ) else 0)≤
        bit (palette H (c s(x,y)) != (side x ^^ side y)):=by
    by_cases h:c s(x,y)∈H
    all_goals
      cases hs:side x <;> cases ht:side y <;>
        simp [bit,palette,h,hs,ht] <;> split <;> norm_num
  have ev:error (fun x y=>palette H (c s(x,y))) side side* (n:ℝ)^2 =
      ∑ x, ∑ y,bit (palette H (c s(x,y)) != (side x ^^ side y)):=by
    have ne: (n:ℝ) ≠ 0:=by exact_mod_cast hn.ne'
    simp only [error,avg,Fintype.card_fin, ← sum_div]
    field_simp
  rw [ev]
  apply sum_le_sum
  intro x _
  rw [defects,Finset.natCast_card_filter]
  exact sum_le_sum (fun y _=>point x y)
lemma large_neighborhood {U V:Type*} [DecidableEq U] [DecidableEq V]
    (S:Finset U) (T:Finset V) (r:U→V→Prop) [DecidableRel r]
    {lo hi: ℕ} (row : ∀ x∈S,lo≤(T.filter (fun y=>r x y)).card)
    (col : ∀ y∈T,(S.filter (fun x=>r x y)).card≤hi) :
    S.card*lo≤(T.filter (fun y=> ∃ x∈S,r x y)).card*hi:=by
  classical
  have count: (∑ x∈S,(T.filter (fun y=>r x y)).card) =
      ∑ y∈T,(S.filter (fun x=>r x y)).card:=by
    have l (x:U): (T.filter (r x)).card= ∑ y∈T,if r x y then 1 else 0:=by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ) (r x) T)
    have rgt (y:V): (S.filter (fun x=>r x y)).card= ∑ x∈S,if r x y then 1 else 0:=by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ) (fun x=>r x y) S)
    simp_rw [l,rgt]
    exact sum_comm
  have restrict: (∑ y∈T,(S.filter (fun x=>r x y)).card) =
      ∑ y∈T.filter (fun y=> ∃ x∈S,r x y),(S.filter (fun x=>r x y)).card:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hNot
    have empty:S.filter (fun x=>r x y)= ∅ :=by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      obtain ⟨hxS,hxy⟩ :=mem_filter.mp hx
      exact hNot (mem_filter.mpr ⟨hy,⟨x,hxS,hxy⟩⟩)
    simp [empty]
  calc
    S.card*lo= ∑ _x∈S,lo:=by simp [mul_comm]
    _≤ ∑ x∈S,(T.filter (fun y=>r x y)).card:=sum_le_sum row
    _= ∑ y∈T.filter (fun y=> ∃ x∈S,r x y),(S.filter (fun x=>r x y)).card:=
      count.trans restrict
    _≤ ∑ _y∈T.filter (fun y=> ∃ x∈S,r x y),hi:=
      sum_le_sum (fun y hy=>col y (mem_filter.mp hy).1)
    _=_:=by simp [mul_comm]
end Erdos811Core
end
section
open Finset
namespace Erdos811DenseWalks
variable {V W:Type*} [Fintype V] [Fintype W]
lemma three_walk_density (A:V→W→ℝ) (hA : ∀ i j,0≤A i j) {t: ℝ}
    (ht: 0≤t) :
    let r:V→ℝ:=fun i=> ∑ j,A i j
    let s:W→ℝ:=fun j=> ∑ i,A i j
    t^2* ((∑ i,r i) - ((Fintype.card V: ℝ)+ (Fintype.card W: ℝ))*t)≤
      ∑ i, ∑ j,r i* A i j* s j:=by
  classical
  dsimp only
  let r:V→ℝ:=fun i=> ∑ j,A i j
  let s:W→ℝ:=fun j=> ∑ i,A i j
  change t^2* ((∑ i,r i) - ((Fintype.card V: ℝ)+ (Fintype.card W: ℝ))*t)≤
      ∑ i, ∑ j,r i* A i j* s j
  have hr (i:V): 0≤ r i:=sum_nonneg (fun j _=>hA i j)
  have hs (j:W): 0≤ s j:=sum_nonneg (fun i _=>hA i j)
  let rowLow (i:V) (j:W):=if r i< t then A i j else 0
  let colLow (i:V) (j:W):=if s j< t then A i j else 0
  have point (i:V) (j:W) :
      t^2* A i j≤ r i* A i j* s j+ t^2*rowLow i j+ t^2*colLow i j:=by
    by_cases hri:r i< t <;> by_cases hsj:s j< t
    all_goals simp only [rowLow,colLow,hri,hsj,if_true,if_false,mul_zero,add_zero]
    · nlinarith [mul_nonneg (mul_nonneg (hr i) (hA i j)) (hs j),mul_nonneg (sq_nonneg t) (hA i j)]
    · linarith [mul_nonneg (mul_nonneg (hr i) (hA i j)) (hs j)]
    · linarith [mul_nonneg (mul_nonneg (hr i) (hA i j)) (hs j)]
    · have h:=mul_le_mul (le_of_not_gt hri) (le_of_not_gt hsj) ht (hr i)
      nlinarith [mul_le_mul_of_nonneg_right h (hA i j)]
  have lr (i:V): (∑ j,rowLow i j)≤t:=by
    by_cases h:r i< t
    · simpa [rowLow,h,r] using h.le
    · simp [rowLow,h,ht]
  have ls (j:W): (∑ i,colLow i j)≤t:=by
    by_cases h:s j< t
    · simpa [colLow,h,s] using h.le
    · simp [colLow,h,ht]
  have hrSum: (∑ i, ∑ j,rowLow i j)≤(Fintype.card V: ℝ)*t:=by
    simpa using (sum_le_sum (s:=(univ:Finset V)) (fun i _=>lr i))
  have hsSum: (∑ i, ∑ j,colLow i j)≤(Fintype.card W: ℝ)*t:=by
    rw [sum_comm]
    simpa using (sum_le_sum (s:=(univ:Finset W)) (fun j _=>ls j))
  have sumBound:=sum_le_sum (s:=(univ:Finset V))
    (fun i _=>sum_le_sum (s:=(univ:Finset W)) (fun j _=>point i j))
  simp only [sum_add_distrib,← mul_sum] at sumBound
  change t^2* (∑ i,r i)≤_ at sumBound
  nlinarith only [sumBound,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hrSum),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hsSum)]
lemma three_walk_count (A:V→W→ℝ) :
    (∑ x, ∑ y, ∑ u, ∑ v,A x u* A v u* A v y) =
      ∑ v, ∑ u,(∑ y,A v y)* A v u* (∑ x,A x u):=by
  let reverse:V × (W × (W × V)) ≃ V × (W × (W × V)):=
    { toFun:=fun ⟨a,b,c,d⟩ => ⟨d,c,b,a⟩
      invFun:=fun ⟨a,b,c,d⟩ => ⟨d,c,b,a⟩
      left_inv:=fun ⟨_,_,_,_⟩ =>rfl
      right_inv:=fun ⟨_,_,_,_⟩ =>rfl }
  let G (s:V × (W × (W × V))):=A s.1 s.2.2.1 *
    A s.2.2.2 s.2.2.1* A s.2.2.2 s.2.1
  have h:=(reverse.sum_comp G).symm
  simp only [G,reverse,Fintype.sum_prod_type,Equiv.coe_fn_mk] at h
  rw [h]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring
lemma three_walk_density_endpoints (A:V→W→ℝ)
    (hA : ∀ i j,0≤A i j) {t: ℝ} (ht: 0≤t) :
    t^2* ((∑ i, ∑ j,A i j) - ((Fintype.card V: ℝ)+ (Fintype.card W: ℝ))*t)≤
      ∑ x, ∑ y, ∑ u, ∑ v,A x u* A v u* A v y:=by
  rw [three_walk_count]
  exact three_walk_density A hA ht
lemma matrix_cube_count [DecidableEq V] (A:Matrix V V ℝ) (x y:V) :
    (A^3) x y= ∑ u, ∑ v,A x u* A u v* A v y:=by
  rw [pow_succ,pow_two,Matrix.mul_apply]
  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  exact sum_comm
lemma dense_mono_walks [DecidableEq V] (A:Matrix V V ℝ)
    (symmetric : ∀ x y,A x y=A y x) (nonnegative : ∀ x y,0≤A x y)
    (S T:Finset V) {t: ℝ} (ht: 0≤t) :
    t^2* ((∑ i∈S, ∑ j∈T,A i j) - ((S.card: ℝ)+(T.card: ℝ))*t)≤
      ∑ x∈S, ∑ y∈T,(A^3) x y:=by
  have density:=three_walk_density_endpoints
    (fun (x:S) (y:T)=>A x y) (fun x y=>nonnegative x y) ht
  have subtypeSum (U:Finset V) (f:V→ℝ) :
      (∑ x:U,f x)= ∑ x∈U,f x:=by
    rw [Finset.univ_eq_attach,Finset.sum_attach]
  have doubleSum (U Z:Finset V) (f:V→V→ℝ) :
      (∑ u:U, ∑ z:Z,f u z)= ∑ u∈U, ∑ z∈Z,f u z:=by
    calc
      _= ∑ u:U, ∑ z∈Z,f u z:=sum_congr rfl (fun u _=>subtypeSum Z (f u))
      _=_:=subtypeSum U (fun u=> ∑ z∈Z,f u z)
  have restricted (x y:V) :
      (∑ u:T, ∑ v:S,A x u* A v u* A v y) =
      ∑ u∈T, ∑ v∈S,A x u* A v u* A v y:=
    doubleSum T S (fun u v=>A x u* A v u* A v y)
  simp only [Fintype.card_coe] at density
  rw [doubleSum S T (fun x y=>A x y)] at density
  simp_rw [restricted] at density
  rw [doubleSum S T (fun x y=> ∑ u∈T, ∑ v∈S,A x u* A v u* A v y)] at density
  refine density.trans ?_
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  rw [matrix_cube_count]
  have same :
      (∑ u∈T, ∑ v∈S,A x u* A v u* A v y) =
      ∑ u∈T, ∑ v∈S,A x u* A u v* A v y:=by
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [symmetric v u]
  rw [same]
  calc
    _≤ ∑ u∈T, ∑ v,A x u* A u v* A v y:=by
      apply sum_le_sum
      intro u _
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _=>
        mul_nonneg (mul_nonneg (nonnegative x u) (nonnegative u v)) (nonnegative v y))
    _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _=>
      sum_nonneg (fun v _=>mul_nonneg (mul_nonneg (nonnegative x u) (nonnegative u v)) (nonnegative v y)))
end Erdos811DenseWalks
end
section
open Finset Matrix Erdos811Walks
namespace Erdos811WalkAvoidance
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma walk_bound (A B C:Matrix V V ℝ) (F:Finset V) (x y:V)
    (hA : ∀ i j,0≤A i j∧A i j≤1)
    (hB : ∀ i j,0≤B i j∧B i j≤1)
    (hC : ∀ i j,0≤C i j∧C i j≤1)
    (absent : ∀ u ∉ F, ∀ v ∉ F, ¬ (0< A x u∧0< B u v∧0< C v y)) :
    (A*B*C) x y≤2*(F.card: ℝ)*(Fintype.card V: ℝ):=by
  let bad (z:V): ℝ:=if z∈F then 1 else 0
  have bad_count : ∑ z,bad z=F.card:=by
    simp [bad]
  have point (u v:V):A x u* B u v* C v y≤bad u+ bad v:=by
    have cap:A x u* B u v* C v y≤1:=by
      have h:=mul_le_mul (hA x u).2 (hB u v).2 (hB u v).1 (by norm_num: (0:ℝ)≤1)
      simpa using mul_le_mul h (hC v y).2 (hC v y).1 (by norm_num: (0:ℝ)≤1*1)
    by_cases hU:u∈F <;> by_cases hV:v∈F
    · norm_num [bad,hU,hV]; linarith
    · simpa [bad,hU,hV] using cap
    · simpa [bad,hU,hV] using cap
    · have zero:A x u* B u v* C v y≤0:=by
        by_contra! pos
        obtain ⟨ab,c⟩ :=mul_ne_zero_iff.mp pos.ne'
        obtain ⟨a,b⟩ :=mul_ne_zero_iff.mp ab
        exact absent u hU v hV ⟨lt_of_le_of_ne (hA x u).1 a.symm,
          lt_of_le_of_ne (hB u v).1 b.symm,lt_of_le_of_ne (hC v y).1 c.symm⟩
      simpa [bad,hU,hV] using zero
  have sum_bound: (∑ u, ∑ v,A x u* B u v* C v y)≤ ∑ u, ∑ v,(bad u+ bad v):=
    sum_le_sum (fun u _=>sum_le_sum (fun v _=>point u v))
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_bound.trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,bad_count,
    ← Finset.mul_sum]
  ring
def hasWalk (A B C:Matrix V V ℝ) (F:Finset V) (x y:V):Prop:=
  ∃ u ∉ F, ∃ v ∉ F,0< A x u∧0< B u v∧0< C v y
lemma rainbow_avoids (A B C:Matrix V V ℝ) (F:Finset V) (x y:V)
    (hA : ∀ i j,0≤A i j∧A i j≤1)
    (hB : ∀ i j,0≤B i j∧B i j≤1)
    (hC : ∀ i j,0≤C i j∧C i j≤1)
    (positive: 12*(F.card: ℝ)*(Fintype.card V: ℝ)< rainbow A B C x y) :
    hasWalk A B C F x y∨hasWalk A C B F x y∨hasWalk B A C F x y∨
      hasWalk B C A F x y∨hasWalk C A B F x y∨hasWalk C B A F x y:=by
  by_contra! no
  obtain ⟨abc,acb,bac,bca,cab,cba⟩ :=no
  have out (M N P:Matrix V V ℝ)
      (m : ∀ i j,0≤M i j∧M i j≤1) (n : ∀ i j,0≤N i j∧N i j≤1)
      (p : ∀ i j,0≤P i j∧P i j≤1) (h : ¬ hasWalk M N P F x y):=
    walk_bound M N P F x y m n p (fun u hu v hv hpositive=>h ⟨u,hu,v,hv,hpositive⟩)
  simp only [rainbow,Matrix.add_apply] at positive
  linarith only [positive,out A B C hA hB hC abc,out A C B hA hC hB acb,
    out B A C hB hA hC bac,out B C A hB hC hA bca,
    out C A B hC hA hB cab,out C B A hC hB hA cba]
end Erdos811WalkAvoidance
end
section
open Finset Matrix Erdos811DenseWalks Erdos811Walks
namespace Erdos811DenseRainbow
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma aggregate_rainbow (A B C:Matrix V V ℝ) {d t loss: ℝ} (hd: 0≤d)
    (ht: 0≤t) (S T:Finset V)
    (valid : ∀ M∈({A,B,C}:Finset (Matrix V V ℝ)),
      (∀ i j,0≤M i j)∧(∀ i, ∑ j,M i j≤d)∧(∀ j, ∑ i,M i j≤d))
    (cap : ∀ i j,(A+B+C) i j≤1) (symmetricA : ∀ x y,A x y=A y x)
    (walks : ∀ x∈S, ∀ y∈T,9*d^2-loss≤((A+B+C)^3) x y) :
    2*t^2*((∑ x∈S, ∑ y∈T,A x y) - ((S.card: ℝ)+(T.card: ℝ))*t) -
      loss*(S.card: ℝ)*(T.card: ℝ)≤ ∑ x∈S, ∑ y∈T,rainbow A B C x y:=by
  classical
  have nonnegCube {M:Matrix V V ℝ} (h : ∀ i j,0≤M i j) (x y:V): 0≤(M^3) x y:=by
    rw [matrix_cube_count]
    exact sum_nonneg (fun u _=>sum_nonneg (fun v _=>mul_nonneg (mul_nonneg (h x u) (h u v)) (h v y)))
  have lower (x:V) (hx:x∈S) (y:V) (hy:y∈T) :
      2*(A^3) x y-loss≤rainbow A B C x y:=by
    have bound:=rainbow_bound hd valid cap x y
    have b₀:=nonnegCube (M:=B) (valid B (by simp)).1 x y
    have c₀:=nonnegCube (M:=C) (valid C (by simp)).1 x y
    simp only [Matrix.add_apply] at bound
    linarith [walks x hx y hy]
  have sumLower: (∑ x∈S, ∑ y∈T,(2*(A^3) x y-loss))≤ ∑ x∈S, ∑ y∈T,rainbow A B C x y:=
    sum_le_sum (fun x hx=>sum_le_sum (fun y hy=>lower x hx y hy))
  have density:=dense_mono_walks A symmetricA (valid A (by simp)).1 S T ht
  simp only [sum_sub_distrib, ← mul_sum,sum_const,nsmul_eq_mul] at sumLower
  nlinarith only [sumLower,density]
omit [DecidableEq V] in
lemma exists_allowed_endpoints (S T:Finset V) (forbidden:V→Finset V)
    (count:V→V→ℝ) {maxCount threshold: ℝ} (hMax: 0≤ maxCount) (hThreshold: 0≤threshold)
    (K: ℕ) (size : ∀ y∈T,(forbidden y).card≤K) (cap : ∀ x y,count x y≤ maxCount)
    (many: (T.card: ℝ)*((S.card: ℝ)*threshold+(K: ℝ)*maxCount) <
      ∑ x∈S, ∑ y∈T,count x y) :
    ∃ x∈S, ∃ y∈T,x ∉ forbidden y∧threshold< count x y:=by
  classical
  by_contra! all
  have one (y:V) (hy:y∈T) :
      (∑ x∈S,count x y)≤(S.card: ℝ)*threshold+(K: ℝ)*maxCount:=by
    have point (x:V) (hx:x∈S) :
        count x y≤threshold+ (if x∈forbidden y then maxCount else 0):=by
      by_cases h:x∈forbidden y
      · simp only [h,if_true]
        linarith [cap x y]
      · simpa [h] using all x hx y hy h
    have card: ((S ∩ forbidden y).card: ℝ)≤K:=by
      exact_mod_cast (card_le_card inter_subset_right).trans (size y hy)
    calc
      _≤ ∑ x∈S,(threshold+ (if x∈forbidden y then maxCount else 0)):=
        sum_le_sum point
      _=(S.card: ℝ)*threshold+ ((S ∩ forbidden y).card: ℝ)*maxCount:=by
        simp [sum_add_distrib,nsmul_eq_mul]
      _≤_:=add_le_add_right (mul_le_mul_of_nonneg_right card hMax) _
  rw [sum_comm] at many
  have e: (∑ y∈T, ∑ x∈S,count x y)≤
      ∑ _y∈T,((S.card: ℝ)*threshold+(K: ℝ)*maxCount):=sum_le_sum one
  simp only [sum_const,nsmul_eq_mul] at e
  exact (not_lt_of_ge e) many
end Erdos811DenseRainbow
end
section
open Finset Matrix Erdos811Core Erdos811Walks
open P811
namespace Erdos811CoreMatrices
def colorsIn (H: Finset (Fin 6)) (crossing: Bool): Finset (Fin 6) :=
  if crossing then H else Hᶜ
lemma colorsIn_card (H: Finset (Fin 6)) (hH: H.card= 3) (crossing: Bool) :
    (colorsIn H crossing).card= 3:= by
  cases crossing <;> simp [colorsIn,hH,Finset.card_compl]
def adjacency {n: ℕ} (S: Finset (Fin n)) (c: Sym2 (Fin n)→ Fin 6)
    (side: Fin n→ Bool) (crossing: Bool) (hue: Fin 6): Matrix S S ℝ :=
  fun x y=> if (x: Fin n) ≠ y∧ c s(x,y)= hue∧ side y= (side x ^^ crossing)
    then 1 else 0
lemma adjacency_symm {n: ℕ} (S: Finset (Fin n)) (c: Sym2 (Fin n)→ Fin 6)
    (side: Fin n→ Bool) (crossing: Bool) (hue: Fin 6) (x y: S) :
    adjacency S c side crossing hue x y= adjacency S c side crossing hue y x:= by
  have flip (a b k: Bool): (a= (b ^^ k))↔ (b= (a ^^ k)):= by
    cases a <;> cases b <;> cases k <;> decide
  unfold adjacency
  rw [show c s(↑x,↑y)= c s(↑y,↑x) from congrArg c Sym2.eq_swap]
  simp only [ne_comm (a:= (x: Fin n)) (b:= (y: Fin n)),flip (side y) (side x) crossing]
lemma adjacency_bounds {n: ℕ} (S: Finset (Fin n)) (c: Sym2 (Fin n)→ Fin 6)
    (side: Fin n→ Bool) (crossing: Bool) (hue: Fin 6) (x y: S) :
    0≤ adjacency S c side crossing hue x y∧ adjacency S c side crossing hue x y≤ 1:= by
  unfold adjacency
  split <;> norm_num
lemma adjacency_degree {n: ℕ} (S: Finset (Fin n)) {c: Sym2 (Fin n)→ Fin 6}
    (balanced: Balanced c) (side: Fin n→ Bool) (crossing: Bool) (hue: Fin 6) (x: S) :
    (∑ y,adjacency S c side crossing hue x y)≤ ((n/6: ℕ): ℝ):= by
  change ∑ y: S,(if (x: Fin n) ≠ y∧ c s(x,y)= hue∧ side y= (side x ^^ crossing)
    then (1:ℝ) else 0)≤ _
  let f (y: Fin n): ℝ :=
    if (x: Fin n) ≠ y∧ c s(x,y)= hue∧ side y= (side x ^^ crossing) then 1 else 0
  change (∑ y: S,f y)≤ _
  rw [Finset.univ_eq_attach,Finset.sum_attach S f]
  have cap (y: Fin n) :
      (if (x: Fin n) ≠ y∧ c s(x,y)= hue∧ side y= (side x ^^ crossing) then (1:ℝ) else 0) ≤
        (if y ≠ (x: Fin n)∧ c s(x,y)= hue then (1:ℝ) else 0):= by
    by_cases h: y ≠ (x: Fin n)∧ c s(x,y)= hue
    · rw [if_pos h]
      split <;> norm_num
    · have not : ¬((x: Fin n) ≠ y∧ c s(x,y)= hue∧ side y= (side x ^^ crossing)) :=
        fun p=> h ⟨p.1.symm,p.2.1⟩
      simp [h,not]
  calc
    _ ≤ ∑ y ∈ S,if y ≠ (x: Fin n)∧ c s(x,y)= hue then (1:ℝ) else 0 :=
      sum_le_sum (fun y _=> cap y)
    _ ≤ ∑ y,if y ≠ (x: Fin n)∧ c s(x,y)= hue then (1:ℝ) else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _=> by split <;> norm_num)
    _= _:= by rw [← Finset.natCast_card_filter,balanced x hue]
noncomputable def paletteMatrix {n: ℕ} (S: Finset (Fin n)) (c: Sym2 (Fin n)→ Fin 6)
    (H: Finset (Fin 6)) (side: Fin n→ Bool) (crossing: Bool): Matrix S S ℝ :=
  ∑ hue ∈ colorsIn H crossing,adjacency S c side crossing hue
lemma paletteMatrix_apply {n: ℕ} (S: Finset (Fin n)) (c: Sym2 (Fin n)→ Fin 6)
    (H: Finset (Fin 6)) (side: Fin n→ Bool) (crossing: Bool) (x y: S) :
    paletteMatrix S c H side crossing x y =
      if (x: Fin n) ≠ y∧ c s(x,y) ∈ colorsIn H crossing∧ side y= (side x ^^ crossing)
      then 1 else 0:= by
  simp only [paletteMatrix,Matrix.sum_apply,adjacency]
  by_cases dist: (x: Fin n) ≠ y <;> by_cases par: side y= (side x ^^ crossing)
  all_goals simp [dist,par,eq_comm]
lemma matrix_defect_entries {n: ℕ} (S: Finset (Fin n)) (c: Sym2 (Fin n)→ Fin 6)
    (H: Finset (Fin 6)) (side: Fin n→ Bool) (crossing: Bool) (x y: S) :
    (completeParity (fun v: S=> side v) crossing - paletteMatrix S c H side crossing) x y ≤
      if (y: Fin n) ∈ insert (x: Fin n) (defects c H side x) then 1 else 0:= by
  rw [Matrix.sub_apply,paletteMatrix_apply,completeParity]
  by_cases distance: (x: Fin n)= y
  · simp [distance]
    split <;> norm_num
  have reverse: (y: Fin n) ≠ x:= Ne.symm distance
  simp only [mem_insert,reverse,false_or]
  by_cases defect: (y: Fin n) ∈ defects c H side x
  · simp only [defect,if_true]
    split <;> split <;> norm_num
  · have hs: c s(x,y) ∈ H↔ side y ≠ side x:= by
      simp [defects,reverse] at defect
      exact defect
    have implication: side y= (side x ^^ crossing)→ c s(x,y) ∈ colorsIn H crossing:= by
      intro parity
      cases h₀: side x <;> cases h₁: side y <;> cases crossing <;>
        simp [h₀,h₁,colorsIn] at parity hs ⊢ <;> tauto
    by_cases par: side y= (side x ^^ crossing)
    · have ne: x ≠ y:= fun h=> distance (congrArg Subtype.val h)
      simp [defect,par,implication par,ne]
    · simp [defect,par]
lemma core_cube_bound {n: ℕ} (S: Finset (Fin n)) (c: Sym2 (Fin n)→ Fin 6)
    (H: Finset (Fin 6)) (side: Fin n→ Bool) (crossing: Bool)
    {D a: ℕ} (good : ∀ x: S,(defects c H side x).card≤ D)
    (sideSize : ∀ b,a≤ sideCount (fun x: S=> side x) b)
    (x y: S) (endpoints: side y= (side x ^^ crossing)) :
    (a:ℝ)^2 - 3*((D:ℝ)+1)*(S.card:ℝ)≤ (paletteMatrix S c H side crossing ^ 3) x y:= by
  classical
  let full:= completeParity (fun v: S=> side v) crossing
  let adj:= paletteMatrix S c H side crossing
  have hfull (u v: S): 0≤ full u v∧ full u v≤ 1:= by
    unfold full completeParity
    split <;> norm_num
  have hadj (u v: S): 0≤ adj u v∧ adj u v≤ 1:= by
    unfold adj
    rw [paletteMatrix_apply]
    split <;> norm_num
  have contained (u v: S): adj u v≤ full u v:= by
    unfold adj full completeParity
    rw [paletteMatrix_apply]
    by_cases h: side v= (side u ^^ crossing)
    · simp only [h,if_true]
      split <;> norm_num
    · simp [h]
  have row (u: S): (∑ v,(full-adj) u v)≤ (D:ℝ)+1:= by
    let extra:= insert (u: Fin n) (defects c H side u)
    have sub: extra.card≤ D+1:= (card_insert_le _ _).trans (Nat.add_le_add_right (good u) 1)
    calc
      _ ≤ ∑ v: S,if (v: Fin n) ∈ extra then (1:ℝ) else 0 :=
        sum_le_sum (fun v _=> matrix_defect_entries S c H side crossing u v)
      _ = ∑ v ∈ S,if v ∈ extra then (1:ℝ) else 0:= by
        let f (v: Fin n): ℝ:= if v ∈ extra then 1 else 0
        change (∑ v: S,f v) = ∑ v ∈ S,f v
        rw [Finset.univ_eq_attach,Finset.sum_attach S f]
      _ ≤ ∑ v,if v ∈ extra then (1:ℝ) else 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _=> by split <;> norm_num)
      _= (extra.card: ℝ):= by simp
      _≤ _:= by exact_mod_cast sub
  have sym (u v: S): (full-adj) u v= (full-adj) v u:= by
    have full_eq: full u v= full v u:= by
      unfold full completeParity
      have flip (p q b: Bool): (q= (p ^^ b))↔ (p= (q ^^ b)):= by
        cases p <;> cases q <;> cases b <;> decide
      by_cases h: side v= (side u ^^ crossing)
      · rw [if_pos h,if_pos ((flip _ _ _).mp h)]
      · have h' := mt (flip (side u) (side v) crossing).mpr h
        rw [if_neg h,if_neg h']
    have adj_eq: adj u v= adj v u:= by
      simp only [adj,paletteMatrix,Matrix.sum_apply]
      exact sum_congr rfl (fun hue _=> adjacency_symm S c side crossing hue u v)
    rw [Matrix.sub_apply,Matrix.sub_apply,full_eq,adj_eq]
  have col (v: S): (∑ u,(full-adj) u v)≤ (D:ℝ)+1:= by
    simp_rw [sym _ v]
    exact row v
  have count:= power_loss hadj hfull contained row col x y
  change (a:ℝ)^2 - 3*((D:ℝ)+1)*(S.card:ℝ)≤ (adj^3) x y
  have fullCube: (a:ℝ)^2≤ (full^3) x y:= by
    change _≤ (completeParity (fun v: S=> side v) crossing ^ 3) x y
    rw [completeParity_cube,if_pos endpoints,pow_two]
    exact mul_le_mul (by exact_mod_cast sideSize (side x ^^ crossing))
      (by exact_mod_cast sideSize (side x)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Fintype.card_coe] at count
  linarith
lemma core_edge_bound {n: ℕ} (S: Finset (Fin n)) (c: Sym2 (Fin n)→ Fin 6)
    (H: Finset (Fin 6)) (side: Fin n→ Bool) (crossing: Bool)
    {D: ℕ} (good : ∀ x: S,(defects c H side x).card≤ D)
    (A B: Finset S) (ends : ∀ x ∈ A, ∀ y ∈ B,side y= (side x ^^ crossing)) :
    (A.card:ℝ)*((B.card:ℝ)-((D:ℝ)+1)) ≤
      ∑ x ∈ A, ∑ y ∈ B,paletteMatrix S c H side crossing x y:= by
  classical
  have row (x: S) (hx: x ∈ A) :
      (B.card:ℝ)-((D:ℝ)+1) ≤ ∑ y ∈ B,paletteMatrix S c H side crossing x y:= by
    let extra:= insert (x: Fin n) (defects c H side x)
    let bad (v: Fin n): ℝ:= if v ∈ extra then 1 else 0
    have cardBound: extra.card≤ D+1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (good x) 1)
    have sub (v: S) (hv: v ∈ B) :
        1-paletteMatrix S c H side crossing x v≤ bad v:= by
      have h:= matrix_defect_entries S c H side crossing x v
      simpa only [Matrix.sub_apply,completeParity,ends x hx v hv,if_true] using h
    have budget: (∑ v ∈ B,bad v)≤ (D:ℝ)+1:= by
      calc
        _ ≤ ∑ v: S,bad v :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _=> by
            dsimp [bad]
            split <;> norm_num)
        _ = ∑ v ∈ S,bad v:= by rw [Finset.univ_eq_attach,Finset.sum_attach S bad]
        _ ≤ ∑ v,bad v :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _=> by
            dsimp [bad]
            split <;> norm_num)
        _= (extra.card:ℝ):= by simp [bad]
        _≤ _:= by exact_mod_cast cardBound
    have deficit:= (sum_le_sum sub).trans budget
    simpa only [sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,sub_le_iff_le_add,
      sub_le_iff_le_add',add_comm] using deficit
  simpa only [Finset.sum_const,nsmul_eq_mul] using sum_le_sum row
end Erdos811CoreMatrices
end
section
open Finset Matrix Erdos811Walks Erdos811DenseWalks Erdos811DenseRainbow
namespace Erdos811PathEstimate
variable {V: Type*} [Fintype V] [DecidableEq V]
lemma rainbow_upper (A B C: Matrix V V ℝ)
    (bounds : ∀ M ∈ ({A,B,C}: Finset (Matrix V V ℝ)), ∀ i j,0≤ M i j∧ M i j≤ 1)
    (x y: V): rainbow A B C x y≤ 6*(Fintype.card V: ℝ)^2:= by
  have one (M N P: Matrix V V ℝ) (hm: M ∈ ({A,B,C}: Finset _))
      (hn: N ∈ ({A,B,C}: Finset _)) (hp: P ∈ ({A,B,C}: Finset _)) :
      (M*N*P) x y≤ (Fintype.card V: ℝ)^2:= by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _u: V, ∑ _v: V,(1:ℝ):= by
        refine sum_le_sum (fun u _=> sum_le_sum (fun v _ => ?_))
        have e:= mul_le_mul (bounds M hm x u).2 (bounds N hn u v).2
          (bounds N hn u v).1 (by norm_num: (0:ℝ)≤ 1)
        simpa only [mul_one] using mul_le_mul e (bounds P hp v y).2
          (bounds P hp v y).1 (by norm_num: (0:ℝ)≤ 1*1)
      _= _:= by simp [pow_two,nsmul_eq_mul]
  simp only [rainbow,Matrix.add_apply]
  linarith only [one A B C (by simp) (by simp) (by simp),
    one A C B (by simp) (by simp) (by simp),one B A C (by simp) (by simp) (by simp),
    one B C A (by simp) (by simp) (by simp),one C A B (by simp) (by simp) (by simp),
    one C B A (by simp) (by simp) (by simp)]
lemma paths (A B C: Matrix V V ℝ) {d a loss threshold: ℝ}
    (hd: 0≤ d) (ha: 0< a) (hThreshold: 0≤ threshold)
    (S T: Finset V) (sizeS: a≤ S.card) (sizeT: a≤ T.card)
    (valid : ∀ M ∈ ({A,B,C}: Finset (Matrix V V ℝ)),
      (∀ i j,0≤ M i j∧ M i j≤ 1)∧ (∀ i, ∑ j,M i j≤ d) ∧
      (∀ j, ∑ i,M i j≤ d))
    (cap : ∀ i j,(A+B+C) i j≤ 1)
    (symmetricA : ∀ x y,A x y= A y x)
    (density: (S.card: ℝ)*(T.card: ℝ)/6 ≤ ∑ x ∈ S, ∑ y ∈ T,A x y)
    (walks : ∀ x ∈ S, ∀ y ∈ T,9*d^2-loss≤ ((A+B+C)^3) x y)
    (lossSmall: loss≤ a^2 / 10000)
    (forbidden: V→ Finset V) (K: ℕ) (bound : ∀ y ∈ T,(forbidden y).card≤ K)
    (long: a*threshold+(K:ℝ)*(6*(Fintype.card V: ℝ)^2)< a*(a^2/200000)) :
    ∃ x ∈ S, ∃ y ∈ T,x ∉ forbidden y∧ threshold< rainbow A B C x y:= by
  have sPos: (0:ℝ)< S.card:= ha.trans_le sizeS
  have tPos: (0:ℝ)< T.card:= ha.trans_le sizeT
  have lower:= aggregate_rainbow A B C hd (show 0≤ a/48 by positivity) S T
    (fun M hM=> ⟨fun x y=> ((valid M hM).1 x y).1,(valid M hM).2⟩)
    cap symmetricA walks
  have sizes: ((S.card: ℝ)+(T.card: ℝ))*(a/48)≤ (S.card: ℝ)*(T.card: ℝ)/24:= by
    nlinarith only [mul_le_mul_of_nonneg_right sizeS tPos.le,
      mul_le_mul_of_nonneg_right sizeT sPos.le]
  have mono: (S.card: ℝ)*(T.card: ℝ)/8 ≤
      (∑ x ∈ S, ∑ y ∈ T,A x y) - ((S.card: ℝ)+(T.card: ℝ))*(a/48):= by
    linarith only [sizes,density]
  have gain: (a^2/200000)*(S.card: ℝ)*(T.card: ℝ) ≤
      ∑ x ∈ S, ∑ y ∈ T,rainbow A B C x y:= by
    have hMono:= mul_le_mul_of_nonneg_left mono (show 0≤ 2*(a/48)^2 by positivity)
    have hLoss:= mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right lossSmall sPos.le) tPos.le
    have hProduct: 0≤ a^2*(S.card: ℝ)*(T.card: ℝ):= by positivity
    nlinarith only [lower,hMono,hLoss,hProduct]
  have gainPos: 0< a^2/200000-threshold:= by
    by_contra! bad
    have mulBad:= mul_le_mul_of_nonneg_left (show a^2/200000≤ threshold by linarith) ha.le
    have nonneg: 0≤ (K:ℝ)*(6*(Fintype.card V: ℝ)^2):= by positivity
    linarith only [long,mulBad,nonneg]
  have endpointStrict: (S.card: ℝ)*threshold+(K:ℝ)*(6*(Fintype.card V: ℝ)^2) <
      (S.card: ℝ)*(a^2/200000):= by
    have scaled:= mul_le_mul_of_nonneg_right sizeS gainPos.le
    linarith only [long,scaled]
  refine exists_allowed_endpoints S T forbidden (rainbow A B C) (by positivity)
    hThreshold K bound (rainbow_upper A B C (fun M hM=> (valid M hM).1)) ?_
  have e:= mul_lt_mul_of_pos_left endpointStrict tPos
  linarith only [gain,e]
end Erdos811PathEstimate
end
section
open Finset Matrix Erdos811Core Erdos811CoreMatrices Erdos811Walks
open Erdos811PathEstimate Erdos811WalkAvoidance P811
namespace Erdos811CorePath
lemma dense_triple {U: Type*} [DecidableEq U] (P: Finset U) (hP: P.card= 3)
    (f: U→ ℝ) {mass: ℝ} (hMass: 3*mass ≤ ∑ i ∈ P,f i) :
    ∃ i j k,i ≠ j∧ i ≠ k∧ j ≠ k∧ P= {i,j,k}∧ mass≤ f i:= by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hP
  have total: 3*mass≤ f i+f j+f k:= by
    simpa [sum_insert,show i ∉ ({j,k}: Finset U) by simp [hij,hik],
      show j ∉ ({k}: Finset U) by simpa using hjk,add_assoc] using hMass
  by_cases hi: mass≤ f i
  · exact ⟨i,j,k,hij,hik,hjk,rfl,hi⟩
  by_cases hj: mass≤ f j
  · exact ⟨j,i,k,hij.symm,hjk,hik,by ext x; simp; tauto,hj⟩
  · exact ⟨k,i,j,hik.symm,hjk.symm,hij,by ext x; simp; tauto,by linarith⟩
lemma adjacency_positive {n: ℕ} (S: Finset (Fin n)) (c: Sym2 (Fin n)→ Fin 6)
    (side: Fin n→ Bool) (crossing: Bool) (i: Fin 6) (x y: S)
    (h: 0< adjacency S c side crossing i x y) :
    (x: Fin n) ≠ y∧ c s(↑x,↑y)= i:= by
  unfold adjacency at h
  split at h
  next h₁=> exact ⟨h₁.1,h₁.2.1⟩
  next=> norm_num at h
lemma core_rainbow_path {n: ℕ} (S: Finset (Fin n)) {c: Sym2 (Fin n)→ Fin 6}
    (balanced: Balanced c) (H: Finset (Fin 6)) (hH: H.card= 3) (side: Fin n→ Bool)
    (crossing: Bool) {D shore: ℕ} (good : ∀ x: S,(defects c H side x).card≤ D)
    (sideSize : ∀ b,shore≤ sideCount (fun x: S=> side x) b)
    (A B: Finset S) (ends : ∀ x ∈ A, ∀ y ∈ B,side y= (side x ^^ crossing))
    {a: ℝ} (ha: 0< a) (sizeA: a≤ A.card) (sizeB: a≤ B.card)
    (sparse: 2*((D:ℝ)+1)≤ a)
    (lossSmall: 9*((n/6: ℕ):ℝ)^2-(shore:ℝ)^2+3*((D:ℝ)+1)*(S.card:ℝ)≤ a^2/10000)
    (blocked internals: S→ Finset S) (K L: ℕ)
    (blockCount : ∀ y ∈ B,(blocked y).card≤ K)
    (intCount : ∀ y ∈ B,(internals y).card≤ L)
    (long: a*(12*((L:ℝ)+2)*(S.card:ℝ))+(K:ℝ)*(6*(S.card:ℝ)^2)< a*(a^2/200000)) :
    ∃ x ∈ A, ∃ y ∈ B,x ∉ blocked y ∧
      ∃ u ∉ internals y, ∃ v ∉ internals y,u ≠ x∧ v ≠ x∧ u ≠ y∧ v ≠ y∧ u ≠ v ∧
        ∃ i j k,i ≠ j∧ i ≠ k∧ j ≠ k ∧
          i ∈ colorsIn H crossing∧ j ∈ colorsIn H crossing∧ k ∈ colorsIn H crossing ∧
          c s(↑x,↑u)= i∧ c s(↑u,↑v)= j∧ c s(↑v,↑y)= k:= by
  classical
  let P:= colorsIn H crossing
  let M:= adjacency S c side crossing
  let W (i: Fin 6) := ∑ x ∈ A, ∑ y ∈ B,M i x y
  have mass: (A.card:ℝ)*(B.card:ℝ)/2 ≤ ∑ i ∈ P,W i:= by
    have lower:= core_edge_bound S c H side crossing good A B ends
    have massEq :
        (∑ x ∈ A, ∑ y ∈ B,paletteMatrix S c H side crossing x y) =
          ∑ i ∈ P,W i:= by
      simp only [P,W,M,paletteMatrix,Matrix.sum_apply]
      calc
        _ = ∑ x ∈ A, ∑ i ∈ colorsIn H crossing, ∑ y ∈ B,M i x y :=
          sum_congr rfl (fun _ _=> sum_comm)
        _= _:= sum_comm
    rw [massEq] at lower
    have small: (B.card:ℝ)/2≤ (B.card:ℝ)-((D:ℝ)+1):= by linarith only [sparse,sizeB]
    nlinarith only [lower,mul_le_mul_of_nonneg_left small
      (Nat.cast_nonneg A.card: (0:ℝ)≤ A.card)]
  obtain ⟨i,j,k,hij,hik,hjk,paletteEq,density⟩ :=
    dense_triple P (colorsIn_card _ hH _) W
      (mass:= (A.card:ℝ)*(B.card:ℝ)/6) (by linarith only [mass])
  have hue (t: Fin 6) (ht: t= i∨ t= j∨ t= k): t ∈ P:= by
    rw [paletteEq]
    simpa using ht
  have matrixEq: paletteMatrix S c H side crossing= M i+ M j+ M k:= by
    change ∑ t ∈ P,M t= _
    rw [paletteEq]
    simp [sum_insert,show i ∉ ({j,k}: Finset (Fin 6)) by simp [hij,hik],
      show j ∉ ({k}: Finset (Fin 6)) by simpa using hjk,add_assoc]
  have valid : ∀ Q ∈ ({M i,M j,M k}: Finset (Matrix S S ℝ)),
      (∀ x y,0≤ Q x y∧ Q x y≤ 1)∧ (∀ x, ∑ y,Q x y≤ ((n/6:ℕ):ℝ)) ∧
        (∀ y, ∑ x,Q x y≤ ((n/6:ℕ):ℝ)):= by
    have one (t: Fin 6): (∀ x y,0≤ M t x y∧ M t x y≤ 1) ∧
        (∀ x, ∑ y,M t x y≤ ((n/6:ℕ):ℝ))∧ (∀ y, ∑ x,M t x y≤ ((n/6:ℕ):ℝ)):= by
      refine ⟨adjacency_bounds S c side crossing t,adjacency_degree S balanced side crossing t,
        fun y => ?_⟩
      calc
        _ = ∑ x,M t y x:= sum_congr rfl (fun x _=> adjacency_symm S c side crossing t x y)
        _≤ _:= adjacency_degree S balanced side crossing t y
    intro Q hQ
    simp only [mem_insert,mem_singleton] at hQ
    rcases hQ with h | h | h <;> rw [h] <;> exact one _
  have upper (x y: S): (M i+M j+M k) x y≤ 1:= by
    rw [← matrixEq,paletteMatrix_apply]
    split <;> norm_num
  have cubes (x: S) (hx: x ∈ A) (y: S) (hy: y ∈ B) :
      9*((n/6:ℕ):ℝ)^2-(9*((n/6:ℕ):ℝ)^2-(shore:ℝ)^2+3*((D:ℝ)+1)*(S.card:ℝ)) ≤
        ((M i+M j+M k)^3) x y:= by
    rw [← matrixEq]
    linarith only [core_cube_bound S c H side crossing good sideSize x y (ends x hx y hy)]
  obtain ⟨x,hx,y,hy,available,count⟩ := paths (M i) (M j) (M k)
    (Nat.cast_nonneg _) ha (threshold:= 12*((L:ℝ)+2)*(S.card:ℝ)) (by positivity)
    A B sizeA sizeB valid upper (adjacency_symm S c side crossing i)
    density cubes lossSmall blocked K blockCount (by simpa only [Fintype.card_coe] using long)
  let F:= insert x (insert y (internals y))
  have cards: F.card≤ L+2:= by
    have t:= card_insert_le x (insert y (internals y))
    have w:= card_insert_le y (internals y)
    have r:= intCount y hy
    dsimp [F]
    omega
  have possible: 12*(F.card:ℝ)*(Fintype.card S:ℝ)< rainbow (M i) (M j) (M k) x y:= by
    rw [Fintype.card_coe]
    have bound: (F.card:ℝ)≤ (L:ℝ)+2:= by exact_mod_cast cards
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bound (by norm_num)) (Nat.cast_nonneg _)) count
  obtain walk:= rainbow_avoids (M i) (M j) (M k) F x y
    (adjacency_bounds S c side crossing i) (adjacency_bounds S c side crossing j)
    (adjacency_bounds S c side crossing k) possible
  refine ⟨x,hx,y,hy,available,?_⟩
  have finish (p q r: Fin 6) (hpq: p ≠ q) (hpr: p ≠ r) (hqr: q ≠ r)
      (hp: p ∈ P) (hq: q ∈ P) (hr: r ∈ P) (w: hasWalk (M p) (M q) (M r) F x y) :
      ∃ u ∉ internals y, ∃ v ∉ internals y,u ≠ x∧ v ≠ x∧ u ≠ y∧ v ≠ y∧ u ≠ v ∧
        ∃ i j k,i ≠ j∧ i ≠ k∧ j ≠ k∧ i ∈ P∧ j ∈ P∧ k ∈ P ∧
          c s(↑x,↑u)= i∧ c s(↑u,↑v)= j∧ c s(↑v,↑y)= k:= by
    obtain ⟨u,hu,v,hv,e₁,e₂,e₃⟩ := w
    have a₁:= adjacency_positive S c side crossing p x u e₁
    have a₂:= adjacency_positive S c side crossing q u v e₂
    have a₃:= adjacency_positive S c side crossing r v y e₃
    simp only [F,mem_insert,not_or] at hu hv
    exact ⟨u,hu.2.2,v,hv.2.2,hu.1,hv.1,hu.2.1,hv.2.1,
      fun he=> a₂.1 (congrArg Subtype.val he),p,q,r,hpq,hpr,hqr,hp,hq,hr,a₁.2,a₂.2,a₃.2⟩
  rcases walk with h | h | h | h | h | h
  · exact finish i j k hij hik hjk (hue i (by simp)) (hue j (by simp)) (hue k (by simp)) h
  · exact finish i k j hik hij hjk.symm (hue i (by simp)) (hue k (by simp)) (hue j (by simp)) h
  · exact finish j i k hij.symm hjk hik (hue j (by simp)) (hue i (by simp)) (hue k (by simp)) h
  · exact finish j k i hjk hij.symm hik.symm (hue j (by simp)) (hue k (by simp)) (hue i (by simp)) h
  · exact finish k i j hik.symm hjk.symm hij (hue k (by simp)) (hue i (by simp)) (hue j (by simp)) h
  · exact finish k j i hjk.symm hik.symm hij.symm (hue k (by simp)) (hue j (by simp)) (hue i (by simp)) h
end Erdos811CorePath
end

/- Joining paths and excluding near-parity colourings -/

section
open Finset Erdos811Core Erdos811CoreMatrices Erdos811Walks P811
namespace Erdos811CoreShores
lemma subtype_card {U:Type*} [DecidableEq U] (S T:Finset U) :
    (T.subtype (· ∈S)).card=(T ∩ S).card:=by
  rw [Finset.card_subtype]
  exact congrArg Finset.card (by ext x; simp)
lemma loses_at_most_complement {U:Type*} [Fintype U] [DecidableEq U]
    (S T:Finset U):T.card≤(T ∩ S).card+ Sᶜ.card:=by
  have cover:T \ (T ∩ S) ⊆ Sᶜ:=by
    intro x hx
    simp only [mem_sdiff,mem_inter,mem_compl] at hx ⊢
    tauto
  have split:=card_sdiff_add_card_eq_card (s:=T ∩ S) (t:=T) inter_subset_left
  have cap:=card_le_card cover
  omega
lemma bool_shores {U:Type*} [Fintype U] (side:U→Bool) :
    sideCount side false+ sideCount side true=Fintype.card U:=by
  have h:=card_filter_add_card_filter_not (s:=(univ:Finset U)) (fun u=>side u=false)
  simpa [sideCount] using h
lemma sideCount_subtype {n: ℕ} (S:Finset (Fin n)) (side:Fin n→Bool) (b:Bool) :
    sideCount side b≤sideCount (fun v:S=>side v) b+ Sᶜ.card:=by
  let T:=(univ:Finset (Fin n)).filter (fun v=>side v=b)
  have h:T.subtype (· ∈S)=(univ:Finset S).filter (fun v:S=>side v=b):=by
    ext v
    simp [T]
  change T.card≤((univ:Finset S).filter (fun v:S=>side v=b)).card+ Sᶜ.card
  rw [← h,subtype_card]
  exact loses_at_most_complement S T
lemma shore_bounds {n: ℕ} {c:Sym2 (Fin n)→Fin 6} (balanced:Balanced c)
    (adm:n % 6=1) (H:Finset (Fin 6)) (hH:H.card=3) (side:Fin n→Bool)
    (v:Fin n) {D: ℕ} (good: (defects c H side v).card≤D) (b:Bool) :
    3*(n/6)≤sideCount side b+ D∧sideCount side b≤3*(n/6)+D+1:=by
  have close:=core_sides_close balanced H hH side v
  have total:=bool_shores side
  rw [Fintype.card_fin] at total
  cases w:side v <;> cases b
  all_goals
    simp [w] at close
    simp only [sideCount] at total ⊢
    omega
def shoreNeighbors {n: ℕ} (S:Finset (Fin n)) (c:Sym2 (Fin n)→Fin 6)
    (side:Fin n→Bool) (v:Fin n) (i:Fin 6) (b:Bool):Finset S:=
  ((neighbors c v i).filter (fun u=>side u=b)).subtype (· ∈S)
lemma mem_shoreNeighbors {n: ℕ} (S:Finset (Fin n)) (c:Sym2 (Fin n)→Fin 6)
    (side:Fin n→Bool) (v:Fin n) (i:Fin 6) (b:Bool) (u:S) :
    u∈shoreNeighbors S c side v i b↔ (u:Fin n) ≠ v∧c s(v,↑u)=i∧side u=b:=by
  simp [shoreNeighbors,neighbors,and_assoc]
lemma shoreNeighbor_partition {n: ℕ} (S:Finset (Fin n)) {c:Sym2 (Fin n)→Fin 6}
    (balanced:Balanced c) (side:Fin n→Bool) (v:Fin n) (i:Fin 6) :
    n/6≤(shoreNeighbors S c side v i false).card +
      (shoreNeighbors S c side v i true).card+ Sᶜ.card:=by
  have loss:=loses_at_most_complement S (neighbors c v i)
  rw [show (neighbors c v i).card=n/6 from balanced v i, ← subtype_card] at loss
  have hsplit:=card_filter_add_card_filter_not
    (s:=(neighbors c v i).subtype (· ∈S)) (fun u=>side (u:Fin n)=false)
  have hFalse: (shoreNeighbors S c side v i false) =
      ((neighbors c v i).subtype (· ∈S)).filter (fun u:S=>side u=false):=by
    ext u
    simp [shoreNeighbors]
  have hTrue: (shoreNeighbors S c side v i true) =
      ((neighbors c v i).subtype (· ∈S)).filter (fun u:S=> ¬ side u=false):=by
    ext u
    simp [shoreNeighbors]
  rw [hFalse,hTrue,hsplit]
  exact loss
lemma correct_on_shore {n: ℕ} (S:Finset (Fin n)) {c:Sym2 (Fin n)→Fin 6}
    (balanced:Balanced c) (H:Finset (Fin 6)) (side:Fin n→Bool) (v:Fin n)
    (i:Fin 6) (b:Bool) (proper:b=(side v ^^ decide (i∈H))) :
    n/6≤(shoreNeighbors S c side v i b).card+ (defects c H side v).card+ Sᶜ.card:=by
  have base:=(core_color_degree balanced H side S v i).2
  have fits:correctNeighbors c H side S v i ⊆
      ((neighbors c v i).filter (fun w=>side w=b)) ∩ S:=by
    intro w hw
    obtain ⟨neighbor,good⟩ :=mem_inter.mp hw
    have h:=correctNeighbor_side c H side S v i hw
    have whereAt:side w=b:=by
      by_cases m:i∈H <;> cases sv:side v <;> cases sw:side w <;>
        simp_all
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨neighbor,whereAt⟩,(mem_sdiff.mp good).1⟩
  have cap:=card_le_card fits
  rw [← subtype_card] at cap
  change _≤(shoreNeighbors S c side v i b).card at cap
  omega
end Erdos811CoreShores
end
section
open Finset P811 Erdos811CoreMatrices
namespace Erdos811CycleJoin
lemma otherPalette {H:Finset (Fin 6)} {i:Fin 6} (crossing:Bool) :
    i∈colorsIn H (!crossing)↔ i ∉ colorsIn H crossing:=by
  cases crossing <;> simp [colorsIn]
lemma colorList {P:Finset (Fin 6)} {p q r i j k:Fin 6}
    (hp:p∈P) (hq:q∈P) (hr:r∈P)
    (hi:i ∉ P) (hj:j ∉ P) (hk:k ∉ P)
    (hpq:p ≠ q) (hpr:p ≠ r) (hqr:q ≠ r)
    (hij:i ≠ j) (hik:i ≠ k) (hjk:j ≠ k) :
    ([p,q,r,i,j,k]:List (Fin 6)).Nodup:=by
  have opposite {a b:Fin 6} (ha:a∈P) (hb:b ∉ P):a ≠ b:=
    fun h=>hb (h ▸ ha)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,and_true,not_or,not_false_eq_true]
  exact ⟨⟨hpq,hpr,opposite hp hi,opposite hp hj,opposite hp hk⟩,
    ⟨hqr,opposite hq hi,opposite hq hj,opposite hq hk⟩,
    ⟨opposite hr hi,opposite hr hj,opposite hr hk⟩,⟨hij,hik⟩,hjk⟩
lemma join {n: ℕ} {c:Sym2 (Fin n)→Fin 6} {P:Finset (Fin 6)}
    {y a b x u v:Fin n} {p q r i j k:Fin 6}
    (distinct: ([y,a,b,x,u,v]:List (Fin n)).Nodup)
    (hp:p∈P) (hq:q∈P) (hr:r∈P)
    (hi:i ∉ P) (hj:j ∉ P) (hk:k ∉ P)
    (hpq:p ≠ q) (hpr:p ≠ r) (hqr:q ≠ r)
    (hij:i ≠ j) (hik:i ≠ k) (hjk:j ≠ k)
    (e₁:c s(y,a)=p) (e₂:c s(a,b)=q) (e₃:c s(b,x)=r)
    (e₄:c s(x,u)=i) (e₅:c s(u,v)=j) (e₆:c s(v,y)=k) :
    ∃ f,RainbowC6 c f:=
  Erdos811Finite.rainbow_of_lists c distinct
    (colorList hp hq hr hi hj hk hpq hpr hqr hij hik hjk) e₁ e₂ e₃ e₄ e₅ e₆
end Erdos811CycleJoin
end
section
open Finset Erdos811Core Erdos811CoreMatrices Erdos811CorePath Erdos811CoreShores Erdos811CycleJoin
open Erdos811Walks P811
namespace Erdos811CloseHost
structure Bounds {n: ℕ} (S:Finset (Fin n)) (c:Sym2 (Fin n)→Fin 6)
    (H:Finset (Fin 6)) (side:Fin n→Bool) (D shore: ℕ) (a: ℝ):Prop where
  balanced:Balanced c
  hH:H.card=3
  good : ∀ x:S,(defects c H side x).card≤D
  sideSize : ∀ b,shore≤sideCount (fun x:S=>side x) b
  positive: 0< a
  sparse: 2*((D:ℝ)+1)≤a
  loss: 9*((n/6: ℕ):ℝ)^2-(shore:ℝ)^2+3*((D:ℝ)+1)*(S.card:ℝ)≤a^2/10000
  long:a*(12*((2:ℝ)+2)*(S.card:ℝ))+(2:ℝ)*(6*(S.card:ℝ)^2)< a*(a^2/200000)
def marked {n: ℕ} (S:Finset (Fin n)) (a b:Fin n):Finset S:=
  ({a,b}:Finset (Fin n)).subtype (· ∈S)
lemma mem_marked {n: ℕ} (S:Finset (Fin n)) (a b:Fin n) (x:S) :
    x∈marked S a b↔ (x:Fin n)=a∨(x:Fin n)=b:=by
  simp [marked]
lemma marked_card {n: ℕ} (S:Finset (Fin n)) (a b:Fin n) :
    (marked S a b).card≤2:=by
  rw [marked,subtype_card]
  exact (card_le_card inter_subset_left).trans ((card_insert_le _ _).trans (by simp))
lemma extend_neighbors {n: ℕ} (S:Finset (Fin n)) {c:Sym2 (Fin n)→Fin 6}
    (balanced:Balanced c) (H:Finset (Fin 6)) (side:Fin n→Bool)
    {D: ℕ} (good : ∀ x:S,(defects c H side x).card≤D)
    (positive: 0< n/6) (ample: 4*(D+Sᶜ.card)≤n/6) (B:Finset S)
    (t:Fin 6) (b:Bool) (uniform : ∀ x∈B,side x=b) (excluded:Fin n)
    (m: ℕ) (hMin: 4≤ m) (hB:m≤B.card) :
    ∃ T:Finset S,(m:ℝ)/2≤T.card∧
      ∀ y∈T,(y:Fin n) ≠ excluded∧side y=(b ^^ decide (t∈H))∧
        ∃ x∈B,x ≠ y∧c s(↑x,↑y)=t:=by
  classical
  let r (x y:S):=(y:Fin n) ≠ x∧c s(↑x,↑y)=t∧
    side y=(b ^^ decide (t∈H))
  let T:=(univ:Finset S).filter (fun y=> ∃ x∈B,r x y)
  let Q:Finset S:=T.filter (fun y:S=>(y:Fin n) ≠ excluded)
  let d:=n/6
  have row (x:S) (hx:x∈B) :
      d-(D+Sᶜ.card)≤((univ:Finset S).filter (r x)).card:=by
    have eq: ((univ:Finset S).filter (r x)) =
        shoreNeighbors S c side x t (b ^^ decide (t∈H)):=by
      ext y
      simp [r,mem_shoreNeighbors]
    rw [eq]
    have lower:=correct_on_shore S balanced H side x t (b ^^ decide (t∈H)) (by rw [uniform x hx])
    have cap:=good x
    dsimp [d]
    omega
  have col (y:S) (_:y∈(univ:Finset S)): (B.filter (fun x=>r x y)).card≤d:=by
    have sub:B.filter (fun x=>r x y) ⊆ (neighbors c y t).subtype (· ∈S):=by
      intro x hx
      simp only [mem_filter,r] at hx
      rw [mem_subtype]
      simp [neighbors,hx.2.1.symm,← Sym2.eq_swap (a:=(x:Fin n)) (b:=y),hx.2.2.1]
    have cap:=card_le_card sub
    rw [subtype_card] at cap
    exact cap.trans ((card_le_card inter_subset_left).trans (balanced y t).le)
  have edge:=large_neighborhood B univ r row col
  change B.card*(d-(D+Sᶜ.card))≤T.card*d at edge
  have lost:T.card≤Q.card+1:=by
    have hsum:=card_filter_add_card_filter_not (s:=T) (fun y:S=>(y:Fin n) ≠ excluded)
    have one: (T.filter (fun y:S=> ¬ (y:Fin n) ≠ excluded)).card≤1:=by
      apply card_le_one.mpr
      intro y hy z hz
      apply Subtype.ext
      exact (not_not.mp (mem_filter.mp hy).2).trans (not_not.mp (mem_filter.mp hz).2).symm
    change Q.card+ _=T.card at hsum
    omega
  have enough: (3*(m:ℝ))/4≤T.card:=by
    have hd:d-(D+Sᶜ.card)+ (D+Sᶜ.card)=d:=Nat.sub_add_cancel (by omega)
    have hdpos: (0:ℝ)< d:=by exact_mod_cast positive
    have castd: ((d-(D+Sᶜ.card):ℕ):ℝ)=(d:ℝ)-((D:ℝ)+Sᶜ.card):=by
      have hc: ((d-(D+Sᶜ.card):ℕ):ℝ)+((D:ℝ)+Sᶜ.card)=d:=by exact_mod_cast hd
      linarith only [hc]
    have e₁: (B.card:ℝ)*((d:ℝ)-((D:ℝ)+Sᶜ.card))≤(T.card:ℝ)*d:=by
      rw [← castd]
      exact_mod_cast (show B.card*(d-(D+Sᶜ.card))≤T.card*d from edge)
    have e₂: 4*((D:ℝ)+Sᶜ.card)≤d:=by exact_mod_cast ample
    have e₃: (m:ℝ)≤B.card:=by exact_mod_cast hB
    apply (mul_le_mul_iff_of_pos_right hdpos).mp
    have lb1:=mul_le_mul_of_nonneg_right e₃ (show 0≤((d:ℝ)-((D:ℝ)+Sᶜ.card)) by linarith)
    have lb2:=mul_le_mul_of_nonneg_left (show 3*(d:ℝ)/4≤(d:ℝ)-((D:ℝ)+Sᶜ.card) by linarith)
      (Nat.cast_nonneg m)
    nlinarith only [e₁,lb1,lb2]
  refine ⟨Q,?_,?_⟩
  · have e₁: (T.card:ℝ)≤(Q.card:ℝ)+1:=by exact_mod_cast lost
    have e₂: (4:ℝ)≤ m:=by exact_mod_cast hMin
    linarith only [e₁,e₂,enough]
  · intro y hy
    obtain ⟨ht,hne⟩ :=mem_filter.mp hy
    obtain ⟨x,hx,hxy,he,hside⟩ :=(mem_filter.mp ht).2
    exact ⟨hne,hside,x,hx,fun hh=>hxy (congrArg Subtype.val hh.symm),he⟩
end Erdos811CloseHost
end
section
open Finset Erdos811Core Erdos811CoreMatrices Erdos811CorePath Erdos811CoreShores Erdos811CycleJoin
open Erdos811Walks Erdos811CloseHost P811
namespace Erdos811CloseCycles
lemma paletteBool {H:Finset (Fin 6)} {i:Fin 6} {crossing:Bool}
    (h:i∈colorsIn H crossing):decide (i∈H)=crossing:=by
  cases crossing <;> simp_all [colorsIn]
lemma noOpposite {n: ℕ} {c:Sym2 (Fin n)→Fin 6}
    (H:Finset (Fin 6)) (side:Fin n→Bool) (S:Finset (Fin n)) {D shore m: ℕ}
    (host:Bounds S c H side D shore ((m:ℝ)/2))
    (positive: 0< n/6) (ample: 4*(D+Sᶜ.card)≤n/6) (hMin: 4≤ m)
    (free : ∀ f, ¬ RainbowC6 c f) (w:Fin n) (b crossing:Bool) {i j:Fin 6}
    (hi:i∈colorsIn H crossing) (hj:j∈colorsIn H crossing) (hij:i ≠ j)
    (hA:m≤(shoreNeighbors S c side w i b).card)
    (hB:m≤(shoreNeighbors S c side w j (!b)).card):False:=by
  classical
  let P:=colorsIn H crossing
  have rem: (P \ {i,j}).card=1:=by
    have sub: ({i,j}:Finset (Fin 6)) ⊆ P:=by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [card_sdiff_of_subset sub,colorsIn_card _ host.hH]
    simp [hij]
  obtain ⟨k,hk⟩ :=card_pos.mp (show 0< (P \ {i,j}).card by omega)
  obtain ⟨hkP,hkN⟩ :=mem_sdiff.mp hk
  simp only [mem_insert,mem_singleton,not_or] at hkN
  let A:=shoreNeighbors S c side w i b
  let B:=shoreNeighbors S c side w j (!b)
  have hAshore (x:S) (hx:x∈A):=((mem_shoreNeighbors S c side w i b x).mp hx).2.2
  have hBshore (x:S) (hx:x∈B):=((mem_shoreNeighbors S c side w j (!b) x).mp hx).2.2
  obtain ⟨T,sizeT,hT⟩ :=extend_neighbors S host.balanced H side host.good positive ample B k (!b)
    hBshore w m hMin hB
  choose z hzB hzY hzE using (fun y:T=>(hT y y.property).2.2)
  let z' (y:S):S:=if hy:y∈T then z ⟨y,hy⟩ else y
  have getZ (y:S) (hy:y∈T):z' y∈B∧z' y ≠ y∧c s((z' y:Fin n),↑y)=k:=by
    simp only [z',dif_pos hy]
    exact ⟨hzB ⟨y,hy⟩,hzY ⟨y,hy⟩,hzE ⟨y,hy⟩⟩
  have endpoints (x:S) (hx:x∈A) (y:S) (hy:y∈T):side y=(side x ^^ !crossing):=by
    rw [hAshore x hx,(hT y hy).2.1,paletteBool hkP]
    cases b <;> cases crossing <;> rfl
  have sizeA: (m:ℝ)/2≤A.card:=by
    have h: (m:ℝ)≤A.card:=by exact_mod_cast hA
    linarith only [h,Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨x,hx,y,hy,hBlock,u,hu,v,hv,huX,hvX,huY,hvY,huv,p,q,r,hpq,hpr,hqr,hp,hq,hr,e₁,e₂,e₃⟩ :=
    core_rainbow_path S host.balanced H host.hH side (!crossing) host.good host.sideSize
      A T endpoints host.positive sizeA sizeT host.sparse host.loss
      (fun y=>marked S y (z' y)) (fun y=>marked S w (z' y)) 2 2
      (fun _ _=>marked_card _ _ _) (fun _ _=>marked_card _ _ _) host.long
  obtain ⟨hxw,hxi,_⟩ :=(mem_shoreNeighbors S c side w i b x).mp hx
  obtain ⟨hzB,hzy,hzE⟩ :=getZ y hy
  obtain ⟨hzw,hzj,_⟩ :=(mem_shoreNeighbors S c side w j (!b) (z' y)).mp hzB
  have hyw:=(hT y hy).1
  simp only [mem_marked,not_or] at hBlock hu hv
  have subtype_ne_value {a b:S} (h:a ≠ b): (a:Fin n) ≠ b:=fun he=>h (Subtype.ext he)
  have distinct: ([(y:Fin n),(z' y:Fin n),w,(x:Fin n),(u:Fin n),(v:Fin n)] :
      List (Fin n)).Nodup:=by
    have a₁:=subtype_ne_value hzy
    have a₂:=subtype_ne_value huX
    have a₃:=subtype_ne_value hvX
    have a₄:=subtype_ne_value huY
    have a₅:=subtype_ne_value hvY
    have a₆:=subtype_ne_value huv
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    grind
  have flip {a b:Fin n} {t:Fin 6} (h:c s(a,b)=t):c s(b,a)=t:=by
    rwa [Sym2.eq_swap]
  obtain ⟨f,hf⟩ :=join distinct hkP hj hi ((otherPalette _).1 hp) ((otherPalette _).1 hq)
    ((otherPalette _).1 hr) hkN.2 hkN.1 hij.symm hpq hpr hqr (flip hzE) (flip hzj) hxi e₁ e₂ e₃
  exact free f hf
lemma otherTwo {U:Type*} [DecidableEq U] (P:Finset U) (hP:P.card=3) {k:U}
    (hk:k∈P) : ∃ i∈P, ∃ j∈P,i ≠ j∧i ≠ k∧j ≠ k:=by
  have count: (P.erase k).card=2:=by
    have e:=card_erase_add_one hk
    omega
  obtain ⟨i,j,hij,eq⟩ :=card_eq_two.mp count
  have hi:i∈P.erase k:=by simp [eq]
  have hj:j∈P.erase k:=by simp [eq]
  rw [mem_erase] at hi hj
  exact ⟨i,hi.2,j,hj.2,hij,hi.1,hj.1⟩
lemma rainbow_from_defect {n: ℕ} {c:Sym2 (Fin n)→Fin 6} (H:Finset (Fin 6))
    (side:Fin n→Bool) {D shore: ℕ} {a: ℝ}
    (host:Bounds (univ:Finset (Fin n)) c H side D shore a)
    (large:a+(D:ℝ)≤((n/6:ℕ):ℝ)) {w z:Fin n} (wz:w ≠ z)
    (defect : ¬(c s(w,z)∈H↔ side w ≠ side z)) : ∃ f,RainbowC6 c f:=by
  classical
  let S:Finset (Fin n):=univ
  let k:=c s(w,z)
  let crossing:=decide (k∈H)
  let P:=colorsIn H crossing
  have hk:k∈P:=by
    by_cases h:k∈H <;> simp [P,crossing,colorsIn,h]
  obtain ⟨i,hi,j,hj,hij,hik,hjk⟩ :=otherTwo P (colorsIn_card _ host.hH _) hk
  let A:=shoreNeighbors S c side z i (side z ^^ crossing)
  let B:=shoreNeighbors S c side w j (side w ^^ crossing)
  have properA:=correct_on_shore S host.balanced H side z i (side z ^^ crossing)
    (by rw [paletteBool hi])
  have properB:=correct_on_shore S host.balanced H side w j (side w ^^ crossing)
    (by rw [paletteBool hj])
  change n/6≤A.card+ (defects c H side z).card+ Sᶜ.card at properA
  change n/6≤B.card+ (defects c H side w).card+ Sᶜ.card at properB
  have countA:a≤A.card:=by
    have hD: (defects c H side z).card≤D:=host.good ⟨z,by simp⟩
    have e: ((n/6: ℕ):ℝ)≤(A.card:ℝ)+(D:ℝ):=by
      have eq:Sᶜ.card=0:=by simp [S]
      exact_mod_cast (show n/6≤A.card+D by omega)
    linarith only [large,e]
  have countB:a≤B.card:=by
    have hD: (defects c H side w).card≤D:=host.good ⟨w,by simp⟩
    have e: ((n/6: ℕ):ℝ)≤(B.card:ℝ)+(D:ℝ):=by
      have eq:Sᶜ.card=0:=by simp [S]
      exact_mod_cast (show n/6≤B.card+D by omega)
    linarith only [large,e]
  have ends (x:S) (hx:x∈A) (y:S) (hy:y∈B):side y=(side x ^^ !crossing):=by
    rw [((mem_shoreNeighbors S c side w j _ y).mp hy).2.2,
      ((mem_shoreNeighbors S c side z i _ x).mp hx).2.2]
    change ¬ (k∈H↔ side w ≠ side z) at defect
    cases hw:side w <;> cases hz:side z <;> by_cases h:k∈H <;>
      simp_all [crossing]
  obtain ⟨x,hx,y,hy,hBlock,u,hu,v,hv,huX,hvX,huY,hvY,huv,p,q,r,hpq,hpr,hqr,hp,hq,hr,e₁,e₂,e₃⟩ :=
    core_rainbow_path S host.balanced H host.hH side (!crossing) host.good host.sideSize
      A B ends host.positive countA countB host.sparse host.loss
      (fun y=>marked S y y) (fun _=>marked S w z) 2 2
      (fun _ _=>marked_card _ _ _) (fun _ _=>marked_card _ _ _) host.long
  obtain ⟨hxz,hxi,_⟩ :=(mem_shoreNeighbors S c side z i _ x).mp hx
  obtain ⟨hyw,hyj,_⟩ :=(mem_shoreNeighbors S c side w j _ y).mp hy
  have hxw: (x:Fin n) ≠ w:=by
    intro h
    apply hik
    rw [h,Sym2.eq_swap] at hxi
    exact hxi.symm
  have hyz: (y:Fin n) ≠ z:=by
    intro h
    apply hjk
    rwa [h,eq_comm] at hyj
  simp only [mem_marked,not_or] at hBlock hu hv
  have subtype_ne_value {a b:S} (h:a ≠ b): (a:Fin n) ≠ b:=fun he=>h (Subtype.ext he)
  have distinct: ([(y:Fin n),w,z,(x:Fin n),(u:Fin n),(v:Fin n)]:List (Fin n)).Nodup:=by
    have a₁:=subtype_ne_value huX
    have a₂:=subtype_ne_value hvX
    have a₃:=subtype_ne_value huY
    have a₄:=subtype_ne_value hvY
    have a₅:=subtype_ne_value huv
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    grind
  have flip:c s((y:Fin n),w)=j:=by rwa [Sym2.eq_swap]
  exact join distinct hj hk hi ((otherPalette _).1 hp) ((otherPalette _).1 hq)
    ((otherPalette _).1 hr) hjk hij.symm hik.symm hpq hpr hqr flip rfl hxi e₁ e₂ e₃
end Erdos811CloseCycles
end
section
namespace Erdos811CloseNumbers
lemma long_enough {a d s: ℝ} (hd: (10:ℝ)^44≤d)
    (hs: 0≤ s) (size:s≤7*d) (low:d/(10:ℝ)^11≤a) (high:a≤d) :
    a*(12*((2:ℝ)+2)*s)+(2:ℝ)*(6*s^2)< a*(a^2/200000):=by
  have dpos: 0< d:=lt_of_lt_of_le (by positivity) hd
  have bpos: 0< d/(10:ℝ)^11:=by positivity
  have apos: 0< a:=bpos.trans_le low
  have left₁:a*s≤a*(7*d):=mul_le_mul_of_nonneg_left size apos.le
  have left₂:a*(7*d)≤d*(7*d):=mul_le_mul_of_nonneg_right high (by positivity)
  have left₃:s^2≤(7*d)^2:=pow_le_pow_left₀ hs size 2
  have right: (d/(10:ℝ)^11)^3≤a^3:=pow_le_pow_left₀ bpos.le low 3
  have coeff: (200000*925*(10:ℝ)^33)< d:=lt_of_lt_of_le (by norm_num) hd
  have strong:=mul_lt_mul_of_pos_right coeff (show 0< d^2 by positivity)
  norm_num at right strong
  nlinarith only [left₁,left₂,left₃,right,strong]
lemma loss_enough {d s D shore a M B: ℝ} (d0: 0≤d) (s0: 0≤ s)
    (size:s≤7*d) (_hD: 0≤D) (M0: 0< M) (B0: 0< B)
    (defect:D+1≤d/M) (shores: 3*d-shore≤d/M)
    (low:d/B≤a) (budget: 27/M≤1/(10000*B^2)) :
    9*d^2-shore^2+3*(D+1)*s≤a^2/10000:=by
  have e₁:=mul_le_mul_of_nonneg_left shores (show 0≤6*d by positivity)
  have e₂:=mul_le_mul_of_nonneg_right defect s0
  have e₃:=mul_le_mul_of_nonneg_left size (show 0≤d/M by positivity)
  have est: 9*d^2-shore^2+3*(D+1)*s≤27*d^2/M:=by
    have hsquare: 0≤(3*d-shore)^2:=sq_nonneg _
    rw [show 27*d^2/M=27*d*(d/M) by ring]
    nlinarith only [e₁,e₂,e₃,hsquare]
  have coeff:=mul_le_mul_of_nonneg_right budget (sq_nonneg d)
  have e₄:=pow_le_pow_left₀ (show 0≤d/B by positivity) low 2
  have r₁: (27/M)*d^2=27*d^2/M:=by ring
  have r₂: (1/(10000*B^2))*d^2=(d/B)^2/10000:=by ring
  rw [r₁,r₂] at coeff
  linarith only [est,coeff,e₄]
lemma core_not_too_small {n D C: ℕ} (hd: 0< n/6)
    (Ddef:D=(n/6)/10^32) (nSize:n≤7*(n/6))
    (total: ((D+1:ℕ):ℝ)*(C:ℝ)≤(1/(10:ℝ)^68)*(n:ℝ)^2):C≤D:=by
  by_contra! large
  let d:=n/6
  have dpos: (0:ℝ)< d:=by exact_mod_cast hd
  have nBound: (n:ℝ)≤7*(d:ℝ):=by exact_mod_cast nSize
  have nSquare:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) nBound 2
  have DBound: (d:ℝ)< (10:ℝ)^32*((D:ℝ)+1):=by
    have natBound:d< (10:ℕ)^32*(D+1):=by omega
    exact_mod_cast natBound
  have DR: (d:ℝ)/(10:ℝ)^32< (D:ℝ)+1:=(div_lt_iff₀ (by positivity)).2 (by simpa [mul_comm] using DBound)
  have e:=pow_lt_pow_left₀ DR (show 0≤(d:ℝ)/(10:ℝ)^32 by positivity) (by decide: 2 ≠ 0)
  have cr: (D:ℝ)+1≤C:=by exact_mod_cast large
  have lower:=mul_le_mul_of_nonneg_left cr (show 0≤(D:ℝ)+1 by positivity)
  push_cast at total
  norm_num at e total
  nlinarith only [e,lower,total,nSquare,sq_nonneg (d:ℝ)]
end Erdos811CloseNumbers
end
section
open Finset Erdos811Core Erdos811CoreMatrices Erdos811CoreShores Erdos811Walks
open P811
namespace Erdos811Relabel
lemma common_side {U:Type*} [DecidableEq U] (P:Finset U) (hP:P.card=3)
    (N:U→Bool→ℕ) (m: ℕ) (enough : ∀ i∈P, ∃ b,m≤N i b)
    (same : ∀ i∈P, ∀ j∈P,i ≠ j→ ∀ b,m≤N i b→m≤N j (!b)→False) :
    ∃ b, ∀ i∈P,m≤N i b∧N i (!b)< m:=by
  classical
  obtain ⟨i,j,k,hij,_,_,rfl⟩ :=card_eq_three.mp hP
  have hi:i∈({i,j,k}:Finset U):=by simp
  have hj:j∈({i,j,k}:Finset U):=by simp
  obtain ⟨b,hb⟩ :=enough i hi
  have agree (l:U) (hl:l∈({i,j,k}:Finset U)) (ne:l ≠ i) :
      m≤N l b∧N l (!b)< m:=by
    have other:N l (!b)< m:=
      lt_of_not_ge (same i hi l hl ne.symm b hb)
    obtain ⟨c,hc⟩ :=enough l hl
    have eq:c=b:=by
      cases b <;> cases c <;> simp_all <;> omega
    exact ⟨eq ▸ hc,other⟩
  have hjb:=(agree j hj hij.symm).1
  refine ⟨b,fun l hl=> ?_⟩
  by_cases h:l=i
  · subst l
    exact ⟨hb,lt_of_not_ge (same j hj i hi hij.symm b hjb)⟩
  · exact agree l hl h
lemma summed_shore {n: ℕ} (S:Finset (Fin n)) (c:Sym2 (Fin n)→Fin 6)
    (side:Fin n→Bool) (u:Fin n) (b:Bool) :
    ∑ i,(shoreNeighbors S c side u i b).card≤sideCount side b:=by
  classical
  let T:=(univ:Finset S).filter (fun w:S=>(w:Fin n) ≠ u∧side w=b)
  let hue (w:S):=c s(u,↑w)
  have eq (i:Fin 6):shoreNeighbors S c side u i b=T.filter (fun w=>hue w=i):=by
    ext w
    simp only [mem_shoreNeighbors,mem_filter,T,mem_univ,true_and,hue]
    tauto
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter T univ hue]
  simp only [mem_univ,filter_true]
  let W:=(univ:Finset (Fin n)).filter (fun w=>side w=b)
  have sub:T ⊆ W.subtype (· ∈S):=by
    intro w hw
    simp [T,W] at hw ⊢
    exact hw.2
  calc
    _≤(W.subtype (· ∈S)).card:=card_le_card sub
    _=(W∩S).card:=subtype_card _ _
    _≤_:=card_le_card inter_subset_left
lemma relabel {n: ℕ} {c:Sym2 (Fin n)→Fin 6} (balanced:Balanced c) (S:Finset (Fin n))
    (H:Finset (Fin 6)) (hH:H.card=3) (side:Fin n→Bool) {D m: ℕ}
    (good : ∀ x:S,(defects c H side x).card≤D)
    (width : ∀ b,sideCount side b≤3*(n/6)+D+1)
    (ample: 2*m+Sᶜ.card≤n/6)
    (coreAmple:m+D+Sᶜ.card≤n/6)
    (split: 3*(n/6)+D+1< 6*(n/6-(Sᶜ.card+m)))
    (same : ∀ (u:Fin n) (e:Bool), ∀ i∈colorsIn H e, ∀ j∈colorsIn H e,
      i ≠ j→ ∀ b,m≤(shoreNeighbors S c side u i b).card→
        m≤(shoreNeighbors S c side u j (!b)).card→False) :
    ∃ side' :Fin n→Bool,(∀ x:S,side' x=side x)∧
      ∀ u,(defects c H side' u).card≤6*m+Sᶜ.card:=by
  classical
  let N (u:Fin n) (i:Fin 6) (b:Bool):=(shoreNeighbors S c side u i b).card
  have any (u:Fin n) (i:Fin 6) : ∃ b,m≤N u i b:=by
    have h:=shoreNeighbor_partition S balanced side u i
    by_contra! no
    have f:=no false
    have t:=no true
    change n/6≤N u i false+ N u i true+ Sᶜ.card at h
    omega
  have sides (u:Fin n) (e:Bool) : ∃ b, ∀ i∈colorsIn H e,m≤N u i b∧N u i (!b)< m:=
    common_side _ (colorsIn_card H hH e) (N u) m (fun i _=>any u i) (same u e)
  choose s hs using sides
  have other (u:Fin n):s u true= !(s u false):=by
    have ne:s u true ≠ s u false:=by
      intro eq
      let b:=s u false
      have wrong (i:Fin 6):N u i (!b)< m:=by
        by_cases hi:i∈H
        · have h:=(hs u true i (by simp [colorsIn,hi])).2
          rwa [eq] at h
        · exact (hs u false i (by simp [colorsIn,hi])).2
      have large (i:Fin 6):n/6-(Sᶜ.card+m)≤N u i b:=by
        have partition:=shoreNeighbor_partition S balanced side u i
        have w:=wrong i
        change n/6≤N u i false+ N u i true+ Sᶜ.card at partition
        cases h:b <;> simp only [h,Bool.not_false,Bool.not_true] at w ⊢ <;> omega
      have mass: 6*(n/6-(Sᶜ.card+m))≤ ∑ i:Fin 6,N u i b:=by
        simpa only [Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] using
          (sum_le_sum (s:=(univ:Finset (Fin 6))) (fun i _=>large i))
      have cap:=summed_shore S c side u b
      have w:=width b
      change (∑ i,N u i b)≤sideCount side b at cap
      omega
    cases h₁:s u false <;> cases h₂:s u true <;> simp_all
  let side' (u:Fin n):=s u false
  have agree (u:S):side' u=side u:=by
    obtain ⟨i,hi⟩ :=card_pos.mp (show 0< (colorsIn H false).card by rw [colorsIn_card _ hH]; decide)
    have proper:side (u:Fin n)=(side u ^^ decide (i∈H)):=by
      have h:i ∉ H:=by simpa [colorsIn] using hi
      simp [h]
    have big:=correct_on_shore S balanced H side u i (side u) proper
    have cap:=good u
    have wrong:=(hs u false i hi).2
    change n/6≤N u i (side u)+ (defects c H side u).card+ Sᶜ.card at big
    change s u false=side u
    cases h₁:s u false <;> cases h₂:side (u:Fin n) <;>
      simp only [h₁,h₂,Bool.not_false,Bool.not_true] at wrong big ⊢ <;> omega
  refine ⟨side',agree,?_⟩
  intro u
  let unwanted (i:Fin 6):=
    (shoreNeighbors S c side u i (!(s u (decide (i∈H))))).map (Function.Embedding.subtype (· ∈S))
  have wrong (i:Fin 6): (unwanted i).card≤ m:=by
    have reports:i∈colorsIn H (decide (i∈H)):=by
      by_cases hi:i∈H <;> simp [colorsIn,hi]
    simpa only [unwanted,card_map] using (hs u _ i reports).2.le
  have cover:defects c H side' u ⊆ Sᶜ ∪ (univ.biUnion unwanted):=by
    intro v hv
    by_cases inS:v∈S
    · let i:=c s(u,v)
      have sideEq:=agree ⟨v,inS⟩
      obtain ⟨ne,notFit⟩ :=(mem_filter.mp hv).2
      have notOld:side v= !(s u (decide (i∈H))):=by
        change ¬ (i∈H↔ side' v ≠ side' u) at notFit
        change side' v=side v at sideEq
        rw [sideEq] at notFit
        by_cases hi:i∈H
        · cases a:s u false <;> cases b:side v <;>
            simp_all [side',hi,other u]
        · cases a:s u false <;> cases b:side v <;>
            simp_all [side',hi]
      have mem: (⟨v,inS⟩ :S)∈shoreNeighbors S c side u i (!(s u (decide (i∈H)))):=
        (mem_shoreNeighbors S c side u i _ _).2 ⟨ne,rfl,notOld⟩
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨_,mem,rfl⟩⟩))
    · exact mem_union.mpr (Or.inl (mem_compl.mpr inS))
  have sums: (univ.biUnion unwanted).card≤6*m:=by
    refine card_biUnion_le.trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] using
      (sum_le_sum (s:=(univ:Finset (Fin 6))) (fun i _=>wrong i))
  have bound:=(card_le_card cover).trans (card_union_le _ _)
  omega
end Erdos811Relabel
end
section
open P811 Erdos811LawSystem
namespace Erdos811Assembly
def RobustClosing:Prop:=
  ∃ δ: ℝ,0< δ∧ ∃ N: ℕ, ∀ n≥N,n % 6=1→
    ∀ c:Sym2 (Fin n)→Fin 6,Balanced c→(∀ f, ¬ RainbowC6 c f)→farFromCuts δ c
end Erdos811Assembly
end
section
open Finset Erdos811Core Erdos811CoreShores Erdos811CloseCycles Erdos811CloseHost
open Erdos811CloseNumbers Erdos811Walks Erdos811LawSystem Erdos811Relabel
open Erdos811ParityApprox Erdos811Mixed Erdos811Moments P811
namespace Erdos811RobustClosing
noncomputable def tolerance: ℝ:=1/(10:ℝ)^68
lemma cut_forces_rainbow {n: ℕ} (largeN: 6*10^44+1≤n) (adm:n % 6=1)
    {c:Sym2 (Fin n)→Fin 6} (balanced:Balanced c) (H:Finset (Fin 6))
    (hH:H.card=3) (side:Fin n→Bool)
    (close:error (fun x y=>palette H (c s(x,y))) side side≤tolerance) :
    ∃ f,RainbowC6 c f:=by
  classical
  by_contra! free
  let d:=n/6
  let D:=d/10^32
  let m:=d/10^10
  let S:=core c H side D
  let C:=Sᶜ.card
  let shore:=3*d-(D+C)
  let a: ℝ:=(m:ℝ)/2
  have big: 10^44≤d:=by dsimp [d]; omega
  have bigR: (10:ℝ)^44≤d:=by exact_mod_cast big
  have pos: 0< n/6:=by change 0< d; omega
  have nSize:n≤7*d:=by dsimp [d]; omega
  have size (T:Finset (Fin n)):T.card≤7*d:=
    (by simpa using card_le_card (subset_univ T):T.card≤n).trans nSize
  have sizeR (T:Finset (Fin n)): (T.card:ℝ)≤7*(d:ℝ):=by exact_mod_cast size T
  have total: ((D+1:ℕ):ℝ)*(C:ℝ)≤tolerance*(n:ℝ)^2:=by
    have cardSum:=core_discard_bound c H side D
    have e: ((D+1:ℕ):ℝ)*(C:ℝ)≤ ∑ x,((defects c H side x).card:ℝ):=by exact_mod_cast cardSum
    have count:=defect_total_bound (show 0< n by omega) c H side
    exact e.trans (count.trans (mul_le_mul_of_nonneg_right close (sq_nonneg _)))
  have cSmall:C≤D:=core_not_too_small pos rfl nSize total
  have natD: 10^30*(D+1)≤d:=by dsimp [D]; omega
  have natC: 10^30*(D+C)≤d:=by dsimp [D] at cSmall ⊢; omega
  have dSmall: (D:ℝ)+1≤(d:ℝ)/(10:ℝ)^30:=by
    have h: (10:ℝ)^30*((D:ℝ)+1)≤d:=by exact_mod_cast natD
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
  have sumSmall: ((D:ℝ)+C)≤(d:ℝ)/(10:ℝ)^30:=by
    have h: (10:ℝ)^30*((D:ℝ)+C)≤d:=by exact_mod_cast natC
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
  have lowA: (d:ℝ)/(10:ℝ)^11≤a:=by
    have h:d≤50000000000*m:=by dsimp [m]; omega
    have h' : (d:ℝ)≤50000000000*(m:ℝ):=by exact_mod_cast h
    norm_num [a]
    linarith only [h']
  have highA:a≤(d:ℝ):=by
    have h: (m:ℝ)≤d:=by exact_mod_cast (show m≤d by dsimp [m]; omega)
    dsimp [a]
    linarith only [h,Nat.cast_nonneg (α:=ℝ) m]
  have dpos: (0:ℝ)< d:=by exact_mod_cast pos
  have aPos: 0< a:=(show 0< (d:ℝ)/(10:ℝ)^11 by positivity).trans_le lowA
  have hMin: 4≤ m:=by dsimp [m]; omega
  have enough:S.Nonempty:=by
    by_contra! h
    have eq:C=n:=by simp [C,h]
    dsimp [d,D] at cSmall
    omega
  obtain ⟨x,hx⟩ :=enough
  have good (y:S): (defects c H side y).card≤D:=(mem_filter.mp y.property).2
  have bounded (b:Bool):=shore_bounds balanced adm H hH side x (good ⟨x,hx⟩) b
  have lower (b:Bool):shore≤sideCount (fun v:S=>side v) b:=by
    have one:=(bounded b).1
    have two:=sideCount_subtype S side b
    change 3*d≤sideCount side b+D at one
    change sideCount side b≤sideCount (fun v:S=>side v) b+C at two
    dsimp [shore]
    omega
  have lowerR: 3*(d:ℝ)-(shore:ℝ)≤(d:ℝ)/(10:ℝ)^30:=by
    have b:shore+(D+C)=3*d:=Nat.sub_add_cancel (by omega)
    have br: (shore:ℝ)+((D:ℝ)+C)=3*(d:ℝ):=by exact_mod_cast b
    linarith only [sumSmall,br]
  have sparse: 2*((D:ℝ)+1)≤a:=by
    norm_num at dSmall lowA
    linarith only [dSmall,lowA,dpos]
  have host:Bounds S c H side D shore a:=
    ⟨balanced,hH,good,lower,aPos,sparse,
      loss_enough dpos.le (Nat.cast_nonneg _) (sizeR S) (Nat.cast_nonneg _)
        (M:=(10:ℝ)^30) (B:=(10:ℝ)^11) (by positivity) (by positivity)
        dSmall lowerR lowA (by norm_num),
      long_enough bigR (Nat.cast_nonneg _) (sizeR S) lowA highA⟩
  have ample: 4*(D+C)≤d:=by omega
  have common: 2*m+C≤d:=by dsimp [m]; omega
  have coreCommon:m+D+C≤d:=by dsimp [m]; omega
  have split: 3*d+D+1< 6*(d-(C+m)):=by dsimp [m]; omega
  obtain ⟨side',keep,tiny⟩ :=
    relabel balanced S H hH side good (fun b=>(bounded b).2)
      common coreCommon split
      (fun u e i hi j hj hij b ha hb=>noOpposite H side S host pos ample hMin free u b e hi hj hij ha hb)
  let D' :=6*m+C
  let shore' :=3*d-D'
  let a' :=(d:ℝ)/2
  have uniform (v: (univ:Finset (Fin n))): (defects c H side' v).card≤D' :=tiny v
  have width' (b:Bool):shore' ≤sideCount (fun v: (univ:Finset (Fin n))=>side' v) b:=by
    have one:=(shore_bounds balanced adm H hH side' x (tiny x) b).1
    have two:=sideCount_subtype (univ:Finset (Fin n)) side' b
    simp only [compl_univ,card_empty,add_zero] at two
    change 3*d≤sideCount side' b+D' at one
    dsimp [shore']
    omega
  have nD' : 10^8*(D'+1)≤d:=by dsimp [D',m]; omega
  have D'R: (D':ℝ)+1≤(d:ℝ)/(10:ℝ)^8:=by
    have h: (10:ℝ)^8*((D':ℝ)+1)≤d:=by exact_mod_cast nD'
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
  have shore'R: 3*(d:ℝ)-(shore':ℝ)≤(d:ℝ)/(10:ℝ)^8:=by
    have eq:shore'+D' = 3*d:=Nat.sub_add_cancel (by omega)
    have cEq: (shore':ℝ)+(D':ℝ)=3*(d:ℝ):=by exact_mod_cast eq
    linarith only [D'R,cEq]
  have a'low: (d:ℝ)/(10:ℝ)^11≤a' :=by norm_num [a']; linarith only [dpos]
  have a'high:a' ≤d:=by dsimp [a']; linarith only [dpos]
  have a'sparse: 2*((D':ℝ)+1)≤a' :=by norm_num at D'R; dsimp [a']; linarith only [D'R,dpos]
  have host' :Bounds (univ:Finset (Fin n)) c H side' D' shore' a' :=
    ⟨balanced,hH,uniform,width',by dsimp [a']; positivity,a'sparse,
      loss_enough dpos.le (Nat.cast_nonneg _) (sizeR _) (Nat.cast_nonneg _)
        (M:=(10:ℝ)^8) (B:=2) (by positivity) (by positivity)
        D'R shore'R (le_refl a') (by norm_num),
      long_enough bigR (Nat.cast_nonneg _) (sizeR _) a'low a'high⟩
  have largeFinal:a'+(D':ℝ)≤((n/6:ℕ):ℝ):=by
    change a'+(D':ℝ)≤(d:ℝ)
    norm_num at D'R
    dsimp [a']
    linarith only [D'R,dpos]
  obtain ⟨u,v,huv,defect⟩ :=Erdos811Finite.exists_defect (show 7≤n by omega) adm balanced H hH side'
  obtain ⟨f,hf⟩ :=rainbow_from_defect H side' host' largeFinal huv (by simpa [ne_comm] using defect)
  exact free f hf
lemma robust_closing:Erdos811Assembly.RobustClosing:=by
  refine ⟨tolerance,by unfold tolerance; positivity,6*10^44+1,?_⟩
  intro n hn adm c balanced free H hH side sign
  have complement: (Hᶜ:Finset (Fin 6)).card=3:=by simp [Finset.card_compl,hH]
  by_contra! close
  cases sign
  · simp only [Bool.xor_false] at close
    obtain ⟨f,hf⟩ :=cut_forces_rainbow hn adm balanced H hH side close.le
    exact free f hf
  · have point (x y:Fin n) :
        bit (palette Hᶜ (c s(x,y)) != (side x ^^ side y)) =
          bit (palette H (c s(x,y)) != (side x ^^ side y ^^ true)):=by
      by_cases mem:c s(x,y)∈H <;> cases a:side x <;> cases b:side y <;>
        simp [palette,mem]
    have near:error (fun x y=>palette Hᶜ (c s(x,y))) side side≤tolerance:=by
      unfold error
      simp only [point]
      exact close.le
    obtain ⟨f,hf⟩ :=cut_forces_rainbow hn adm balanced Hᶜ complement side near
    exact free f hf
end Erdos811RobustClosing
end

end P811
end
end
