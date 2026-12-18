import SeparatedGMM.MachinePublicNat
import SeparatedGMM.MachineUpperFrame

/-! Straight-line integer register calculations for recursive training. Integer
multiplication, addition and truncated subtraction are lowered to counted
unary loops. The execution cost depends only on the named operands. -/
namespace SeparatedGMM.MachineLayerVars
open Machine MachineCompiler MachineInput MachineNatural MachinePublicNat

inductive Op where
  | const (dst n : ℕ) | mov (dst src : ℕ) | inc (dst : ℕ) | dec (dst : ℕ)
  | add (dst src : ℕ) | sub (dst x y : ℕ) | mul (dst x y : ℕ)

def Op.dst : Op → ℕ
  | .const d _ | .mov d _ | .inc d | .dec d | .add d _ | .sub d _ _ | .mul d _ _ => d

def Op.ok : Op → Bool
  | .const d _ | .inc d | .dec d => decide (d<1698)
  | .mov d x | .add d x => decide (d<1698 ∧ x<1698)
  | .sub d x y => decide (d<1698 ∧ x<1698 ∧ y<1698)
  | .mul d x y => decide (d<1698 ∧ x<1698 ∧ y<1698 ∧ d≠y)

def Op.value (f : ℕ → ℕ) : Op → ℕ
  | .const _ n => n | .mov _ x => f x | .inc d => f d+1 | .dec d => f d-1
  | .add d x => f d+f x | .sub _ x y => f x-f y | .mul _ x y => f x*f y

def Op.act (f : ℕ → ℕ) (o : Op) := write f o.dst (o.value f)

def Op.cmd : Op → Stmt
  | .const d n => .prim (.iconst d n) rfl | .mov d x => copyI d x
  | .inc d => .prim (.inc d) rfl | .dec d => .prim (.dec d) rfl
  | .add d x => MachineNatural.add d x 1698 | .sub d x y => MachinePublicNat.sub d x y 1698
  | .mul d x y => MachineNatural.mul d x y 1699 1698

def Op.cost (f : ℕ → ℕ) : Op → ℕ
  | .add _ x => 32*f x+16 | .sub _ _ y => 32*f y+24
  | .mul _ x y => (40+32*f y)*f x+24 | _ => 8

def cmd : List Op → Stmt | [] => .skip | a::l => .seq a.cmd (cmd l)
def values (f : ℕ → ℕ) (l : List Op) := l.foldl (fun v o=>o.act v) f
def cost (f : ℕ → ℕ) : List Op → ℕ | [] => 0 | a::l => a.cost f+cost (a.act f) l

private theorem opExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (o : Op) (hv : o.ok) :
    ∃ t, Executes xs tape o.cmd s t (o.cost s.ints) ∧ (∀ i,i<1698 → t.ints i=o.act s.ints i) ∧ SameData s t := by
  cases o with
  | const dst n | mov dst n | inc dst | dec dst => exact ⟨_,.prim rfl,fun _ _=>rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  | add dst x =>
    simp [Op.ok] at hv
    obtain ⟨t,ex,val,keep,frame⟩ := addExec xs tape dst x 1698 s (by omega)
    refine ⟨t,ex,?_,frame⟩; intro i hi
    by_cases he : i=dst <;> simp_all [Op.act,Op.dst,Op.value,write]
    apply keep <;> omega
  | sub dst x y =>
    simp [Op.ok] at hv
    obtain ⟨t,ex,val,keep,frame⟩ := subExec xs tape dst x y 1698 (by omega) (by omega) s
    refine ⟨t,ex,?_,frame⟩; intro i hi
    by_cases he : i=dst <;> simp_all [Op.act,Op.dst,Op.value,write]
    apply keep <;> omega
  | mul dst x y =>
    simp [Op.ok] at hv
    obtain ⟨t,ex,val,keep,frame⟩ := mulExec xs tape dst x y 1699 1698 s (by omega) (by decide) (by omega) (by omega) (by omega) (by omega)
    refine ⟨t,ex,?_,frame⟩; intro i hi
    by_cases he : i=dst <;> simp_all [Op.act,Op.dst,Op.value,write]
    apply keep <;> omega

private theorem valueEq (o : Op) (ok : o.ok) {f g : ℕ → ℕ} (eq : ∀ i,i<1698→f i=g i) :
    o.value f=o.value g ∧ o.cost f=o.cost g := by
  cases o <;> simp [Op.ok] at ok <;> simp [Op.value,Op.cost,eq,ok]

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (l : List Op) (ok : l.all Op.ok)
    (s : State) (f : ℕ → ℕ) (eq : ∀ i,i<1698→s.ints i=f i) :
    ∃ t, Executes xs tape (cmd l) s t (cost f l) ∧ (∀ i,i<1698→t.ints i=values f l i) ∧ SameData s t := by
  induction l generalizing s f with
  | nil => exact ⟨s,.skip _,eq,.refl _⟩
  | cons a l ih =>
    obtain ⟨hok,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,ex,v,data_⟩ := opExec xs tape s a hok
    obtain ⟨ev,ec⟩ := valueEq a hok eq
    have eu (i : ℕ) (hi : i<1698) : u.ints i=a.act f i := by
      rw [v i hi]; simp only [Op.act,ev,write]; split <;> simp_all
    obtain ⟨t,tail,w,frame⟩ := ih rest u (a.act f) eu
    rw [ec] at ex
    exact ⟨t,ex.seq tail,w,data_.trans frame⟩
end SeparatedGMM.MachineLayerVars
