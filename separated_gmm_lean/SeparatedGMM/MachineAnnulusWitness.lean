import SeparatedGMM.MachineAnnulusScan

/-! The empty-annulus witness decision uses only a distance row, the node's
membership mask, two candidate members and the public weight parameter. -/
namespace SeparatedGMM.MachineAnnulusWitness
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open scoped BigOperators

inductive Compare where | le | lt
structure Test where
  op : Compare
  a : ℕ
  b : ℕ

def Test.holds (q : Test) (s : State) : Prop := match q.op with
  | .le => realReg s q.a ≤ realReg s q.b
  | .lt => realReg s q.a < realReg s q.b

def flag (n : ℕ) := Stmt.prim (.iconst 349 n) rfl
def guards : List Test → Stmt
  | [] => flag 1
  | ⟨.le,i,j⟩::l => .branch (.le i j) (guards l) (flag 0)
  | ⟨.lt,i,j⟩::l => .branch (.le j i) (flag 0) (guards l)

theorem guardsExec {d n} (xs : List Bool) (tape : Tape d n) (checks : List Test) (s : State) :
    ∃ v c, Executes xs tape (guards checks) s (setI s 349 v) c ∧ c ≤ 16*checks.length+8 ∧
      (v=1 ↔ ∀ q∈checks, q.holds s) ∧ v≤1 := by
  induction checks with
  | nil => exact ⟨1,8,.prim rfl,by simp,by simp,le_rfl⟩
  | cons q qs ih =>
    obtain ⟨v,c,run,cap,ok,lim⟩ := ih
    obtain ⟨op,i,j⟩ := q
    have no_ : Executes xs tape (flag 0) s (setI s 349 0) 8 := .prim rfl
    cases op with
    | le =>
      by_cases h : realReg s i≤realReg s j
      · exact ⟨v,8+c,.yes (g:=.le i j) (s:=s) h run,by simp; omega,
          by simpa [Test.holds,h] using ok,lim⟩
      · exact ⟨0,24,.no (g:=.le i j) (s:=s) h no_,by simp,by simp [Test.holds,h],by decide⟩
    | lt =>
      by_cases h : realReg s j≤realReg s i
      · exact ⟨0,16,.yes (g:=.le j i) (s:=s) h no_,by simp; omega,
          by simp [Test.holds,not_lt_of_ge h],by decide⟩
      · exact ⟨v,8+c+8,.no (g:=.le j i) (s:=s) h run,by simp; omega,
          by simpa [Test.holds,lt_of_not_ge h] using ok,lim⟩

def tests : List Test := [⟨.lt,350,342⟩,⟨.lt,350,351⟩,⟨.lt,350,352⟩,
  ⟨.le,344,354⟩,⟨.le,344,355⟩,⟨.le,346,345⟩]

def finish := Stmt.seq (.prim (.mul 354 353 345) rfl) (.seq (.prim (.sub 355 344 346) rfl)
  (.seq (.prim (.mul 355 353 355) rfl) (guards tests)))

def witness {m} (D : Fin m → Fin m → ℝ) (s : ℕ) (U : Finset (Fin m)) (x y : Fin m) : Prop :=
  x∈U ∧ y∈U ∧ 0<D x y ∧
    U.card ≤ 3*s*(U.filter (fun z => D x z ≤ D x y)).card ∧
    U.card ≤ 3*s*(U.filter (fun z => 2*D x y < D x z)).card ∧
    ∀ z∈U, D x z ≤ D x y ∨ 2*D x y < D x z

theorem rejected_iff {m} (D : Fin m → Fin m → ℝ) (s : ℕ) (U : Finset (Fin m)) :
    Annulus.rejected D s U ↔ ∃ x y, witness D s U x y := by
  constructor
  · rintro ⟨x,xh,y,yh,rest⟩; exact ⟨x,y,xh,yh,rest⟩
  · rintro ⟨x,y,xh,yh,rest⟩; exact ⟨x,xh,y,yh,rest⟩

noncomputable def mask {m} (U : Finset (Fin m)) (i : Fin m) : ℝ := if i∈U then 1 else 0

theorem maskSum {m} (U : Finset (Fin m)) : ∑ i : Fin m, mask U i = (U.card:ℝ) := by
  simp [mask]

theorem filterSum {m} (U : Finset (Fin m)) (a : Fin m → ℝ) (r : ℝ) :
    ∑ i : Fin m, (if a i ≤ r then mask U i else 0) = ((U.filter (fun i => a i ≤ r)).card:ℝ) := by
  rw [←maskSum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i≤r <;> simp [mask,h]

private theorem cardOutside {m} (U : Finset (Fin m)) (d : Fin m → ℝ) (r : ℝ) :
    ((U.filter (fun i=> r<d i)).card : ℝ) = U.card-((U.filter (fun i=> d i≤r)).card : ℝ) := by
  rw [←maskSum,←maskSum,←maskSum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d i≤r <;> by_cases j : i∈U <;> simp [mask,h,j,lt_of_not_ge,not_lt_of_ge]

private theorem noGap {m} (U : Finset (Fin m)) (d : Fin m → ℝ) (r : ℝ) (hr : 0<r) :
    (U.filter (fun i => d i≤2*r)).card ≤ (U.filter (fun i => d i≤r)).card ↔
      ∀ i∈U, d i≤r ∨ 2*r<d i := by
  have sub : U.filter (fun i=>d i≤r) ⊆ U.filter (fun i=>d i≤2*r) := by
    intro i hi; obtain ⟨a,b⟩ := Finset.mem_filter.mp hi; exact Finset.mem_filter.mpr ⟨a,by linarith⟩
  constructor
  · intro h i hi
    by_cases big : d i≤2*r
    · have mem : i ∈ U.filter (fun z=>d z≤2*r) := Finset.mem_filter.mpr ⟨hi,big⟩
      rw [←Finset.eq_of_subset_of_card_le sub h] at mem
      exact Or.inl (Finset.mem_filter.mp mem).2
    · exact Or.inr (lt_of_not_ge big)
  · intro h
    apply Finset.card_le_card
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,(h i a).resolve_right (not_lt_of_ge b)⟩

private theorem predicate {m} (D : Fin m → Fin m → ℝ) (w : ℕ) (U : Finset (Fin m)) (x y : Fin m) :
    let a := ((U.filter (fun i => D x i ≤ D x y)).card:ℝ)
    let b := ((U.filter (fun i => D x i ≤ 2*D x y)).card:ℝ)
    (0<D x y ∧ 0<mask U x ∧ 0<mask U y ∧
      (U.card:ℝ) ≤ (3*w:ℝ)*a ∧ (U.card:ℝ) ≤ (3*w:ℝ)*((U.card:ℝ)-b) ∧ b ≤ a)
      ↔ witness D w U x y := by
  dsimp only
  rw [←cardOutside, Nat.cast_le]
  have mem (i : Fin m) : 0<mask U i ↔ i∈U := by by_cases h : i∈U <;> simp [mask,h]
  simp only [mem,witness]
  have cr (i : ℕ) : (U.card:ℝ) ≤ (3*w:ℝ)*(i:ℝ) ↔ U.card ≤ 3*w*i := by
    exact_mod_cast (Iff.rfl : U.card ≤ 3*w*i ↔ _)
  simp only [cr]
  constructor
  · rintro ⟨r,hx,hy,a,b,c⟩; exact ⟨hx,hy,r,a,b,(noGap _ _ _ r).mp c⟩
  · rintro ⟨hx,hy,r,a,b,c⟩; exact ⟨r,hx,hy,a,b,(noGap _ _ _ r).mpr c⟩

/-- Registers 351 and 352 point to the two candidate mask values. Real cells 6
and 7 are scratch. Registers 342 and 353 can point into immutable data. -/
structure FinishLayout (s : State) : Prop where
  radius : 8≤s.ints 342
  x : 8≤s.ints 351
  y : 8≤s.ints 352
  scale : 8≤s.ints 353
  a : s.ints 344=0
  b : s.ints 345=1
  c : s.ints 346=2
  zero : s.ints 350=4
  left : s.ints 354=6
  right : s.ints 355=7

theorem finishExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (D : Fin m → Fin m → ℝ)
    (w : ℕ) (U : Finset (Fin m)) (x y : Fin m) (h : FinishLayout s)
    (radius : realReg s 342=D x y) (xx : realReg s 351=mask U x) (yy : realReg s 352=mask U y)
    (sf : realReg s 353=3*(w:ℝ)) (zero : s.reals 4=0) (total : s.reals 0=U.card)
    (sm : s.reals 1=(U.filter (fun i=>D x i≤D x y)).card)
    (lg : s.reals 2=(U.filter (fun i=>D x i≤2*D x y)).card) :
    ∃ t cost, Executes xs tape finish s t cost ∧ cost≤128 ∧ (t.ints 349=1 ↔ witness D w U x y)
      ∧ (∀ j, j≠349 → t.ints j=s.ints j) ∧ (∀ j, j≠6 → j≠7 → t.reals j=s.reals j) ∧ MachineAnnulusScan.IO s t ∧ t.ints 349≤1 := by
  let a := setR s 354 (realReg s 353*realReg s 345)
  let b := setR a 355 (realReg a 344-realReg a 346)
  let c := setR b 355 (realReg b 353*realReg b 355)
  have ha : Executes xs tape (.prim (.mul 354 353 345) rfl) s a 8 := .prim rfl
  have hb : Executes xs tape (.prim (.sub 355 344 346) rfl) a b 8 := .prim rfl
  have hc : Executes xs tape (.prim (.mul 355 353 355) rfl) b c 8 := .prim rfl
  obtain ⟨v,fuel,run,cap,ok,lim⟩ := guardsExec xs tape tests c
  change fuel≤16*6+8 at cap
  let t := setI c 349 v
  have kept (j : ℕ) (h6 : j≠6) (h7 : j≠7) : t.reals j=s.reals j := by
    simp [t,c,b,a,setI,setR,write,h.left,h.right,h6,h7]
  have cat (r : ℕ) (big : 8 ≤ s.ints r) : realReg c r=realReg s r := by
    change t.reals (s.ints r)=_
    rw [kept _ (by omega) (by omega)]; rfl
  have cc4 : realReg c 350=0 := by change t.reals (s.ints 350)=_; rw [h.zero,kept _ (by decide) (by decide),zero]
  have c0 : realReg c 344=U.card := by change t.reals (s.ints 344)=_; rw [h.a,kept _ (by decide) (by decide),total]
  have c1 : realReg c 345=(U.filter (fun i=>D x i≤D x y)).card := by
    change t.reals (s.ints 345)=_; rw [h.b,kept _ (by decide) (by decide),sm]
  have c2 : realReg c 346=(U.filter (fun i=>D x i≤2*D x y)).card := by
    change t.reals (s.ints 346)=_; rw [h.c,kept _ (by decide) (by decide),lg]
  have c6 : realReg c 354=(3*w:ℝ)*((U.filter (fun i=>D x i≤D x y)).card:ℝ) := by
    simp [c,b,a,realReg,setR,write,h.left,h.right,h.b,sm,show s.reals (s.ints 353)=3*(w:ℝ) from sf]
  have c7 : realReg c 355=(3*w:ℝ)*((U.card:ℝ)-((U.filter (fun i=>D x i≤2*D x y)).card:ℝ)) := by
    have hs := h.scale
    simp [c,b,a,realReg,setR,write,h.left,h.right,h.a,h.c,total,lg,show s.ints 353≠6 by omega,
      show s.ints 353≠7 by omega,show s.reals (s.ints 353)=3*(w:ℝ) from sf]
  refine ⟨t,8+(8+(8+fuel)),ha.seq (hb.seq (hc.seq run)),by omega,?_,?_,kept,⟨rfl,rfl,rfl,rfl⟩,lim⟩
  · change v=1 ↔ _
    apply ok.trans
    refine Iff.trans ?_ (predicate D w U x y)
    simp [tests,Test.holds,cc4,c0,c1,c2,c6,c7,cat 342 h.radius,cat 351 h.x,cat 352 h.y,radius,xx,yy]
  · intro j hj; simp [t,setI,write,hj,c,b,a,setR]

end SeparatedGMM.MachineAnnulusWitness
