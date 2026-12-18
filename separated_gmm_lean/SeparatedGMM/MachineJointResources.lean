import SeparatedGMM.MachinePublicTape

/-! Algebra of common monomial bounds for fixed public integer programs.
The domain can include promises or a branch test. Coefficients and exponents
are independent of the input and of all mixture parameters. -/
namespace SeparatedGMM.MachineJointResources
open MachineSchedule

structure Gauge (ι : Type*) where
  size : ι → ℕ
  pos : ∀ x,0<size x

def Bounded {ι : Type*} (g : Gauge ι) (f : ι → ℕ) : Prop :=
  ∃ B e : ℕ,∀ x,f x≤B*(g.size x)^e

namespace Bounded
variable {ι : Type*} {g : Gauge ι} {f h : ι → ℕ}

theorem of_le (b : Bounded g h) (le : ∀ x,f x≤h x) : Bounded g f := by
  obtain ⟨B,e,ok⟩:=b;exact ⟨B,e,fun x=>(le x).trans (ok x)⟩

theorem numeral (c : ℕ) : Bounded g (fun _=>c) := ⟨c,0,by simp⟩
theorem base (g : Gauge ι) : Bounded g g.size := ⟨1,1,by simp⟩
theorem input (h : ∀ x,f x≤g.size x) : Bounded g f := (base _).of_le h

theorem addition (bf : Bounded g f) (bh : Bounded g h) : Bounded g (fun x=>f x+h x) := by
  obtain ⟨B,e,b⟩:=bf;obtain ⟨C,r,c⟩:=bh
  refine ⟨B+C,e+r,fun x=>?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((b x).trans <| Nat.mul_le_mul_left B (Nat.pow_le_pow_right (g.pos x) (by omega)))
    ((c x).trans <| Nat.mul_le_mul_left C (Nat.pow_le_pow_right (g.pos x) (by omega)))

theorem multiplication (bf : Bounded g f) (bh : Bounded g h) : Bounded g (fun x=>f x*h x) := by
  obtain ⟨B,e,b⟩:=bf;obtain ⟨C,r,c⟩:=bh
  exact ⟨B*C,e+r,fun x=>by simpa only [Nat.pow_add,Nat.mul_mul_mul_comm] using Nat.mul_le_mul (b x) (c x)⟩

theorem power (bf : Bounded g f) (r : ℕ) : Bounded g (fun x=>f x^r) := by
  induction r with
  | zero => simpa using (numeral (g:=g) 1)
  | succ r ih => simpa only [Nat.pow_succ] using ih.multiplication bf

theorem scaledPower (bf : Bounded g f) (B e : ℕ) : Bounded g (fun x=>B*f x^e) :=
  (numeral B).multiplication (bf.power e)

theorem finiteSum {I : Type*} [DecidableEq I] (S : Finset I) (v : I → ι → ℕ)
    (hs : ∀ i∈S,Bounded g (v i)) : Bounded g (fun x=>∑ i∈S,v i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (numeral (g:=g) 0)
  | @insert a S ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hs a (Finset.mem_insert_self _ _)).addition (ih (fun i hi=>hs i (Finset.mem_insert_of_mem hi)))

/-- Apply one fixed polynomial size or cost expression to an arbitrary fixed
list of quantities already proved polynomial in the original public input. -/
theorem expression {v : ℕ} (e : Expr v) (args : ι → Fin v → ℕ)
    (hs : ∀ i,Bounded g (fun x=>args x i)) : Bounded g (fun x=>e.eval (args x)) := by
  let M (x : ι) := (∑ i,args x i)+1
  have bm : Bounded g M := (finiteSum Finset.univ (fun i x=>args x i) (fun i _=>hs i)).addition (numeral 1)
  obtain ⟨B,a,ok⟩:=polynomialBound e
  apply (bm.scaledPower B a).of_le
  intro x
  apply ok (M x) (args x) (by dsimp [M];omega)
  intro i
  exact (Finset.single_le_sum (f:=args x) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)).trans (by dsimp [M];omega)

theorem restrict {κ : Type*} (bf : Bounded g f) (h : κ → ι) :
    Bounded ⟨g.size ∘ h,fun x=>g.pos (h x)⟩ (f ∘ h) := by
  obtain ⟨B,e,b⟩:=bf;exact ⟨_,_,fun x=>b (h x)⟩

/-- Take one common bound over two possible all-history executions. -/
theorem branches {p : ι → Prop} [DecidablePred p] (yes : (x : ι) → p x → ℕ) (no : (x : ι) → ¬p x → ℕ)
    (a : Bounded ⟨fun x : Subtype p=>g.size x.val,fun x=>g.pos x.val⟩ (fun x=>yes x x.property))
    (b : Bounded ⟨fun x : Subtype (fun z=>¬p z)=>g.size x.val,fun x=>g.pos x.val⟩ (fun x=>no x x.property)) :
    Bounded g (fun x=>if h:p x then yes x h else no x h) := by
  obtain ⟨B,e,u⟩:=a;obtain ⟨C,r,v⟩:=b
  refine ⟨B+C,e+r,fun x=>?_⟩
  dsimp only
  split
  · rename_i hx
    have le:=u ⟨x,hx⟩
    exact le.trans <| Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (g.pos x) (by omega))
  · rename_i hx
    have le:=v ⟨x,hx⟩
    exact le.trans <| Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (g.pos x) (by omega))

end Bounded
end SeparatedGMM.MachineJointResources
