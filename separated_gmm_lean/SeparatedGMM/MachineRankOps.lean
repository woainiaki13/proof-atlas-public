import SeparatedGMM.MachinePublicNat

/-! Straight-line public integer calculations for the training schedule. -/
namespace SeparatedGMM.MachineRankOps
open Machine MachineCompiler MachineNatural MachineInput MachineOutput MachinePublicNat

inductive Op where
  | lit (d num : ℕ) | cp (d a : ℕ) | inc (d : ℕ) | dec (d : ℕ)
  | plus (d a : ℕ) | times (d a b : ℕ) | quot (d a b : ℕ)
  deriving DecidableEq

abbrev safe (j : ℕ) := j<817 ∨ 828<j
def Op.dst : Op → ℕ
  | .lit d _ | .cp d _ | .inc d | .dec d | .plus d _ | .times d _ _ | .quot d _ _ => d

def Op.val (v : ℕ → ℕ) : Op → ℕ
  | .lit _ n => n | .cp _ a => v a | .inc d => v d+1 | .dec d => v d-1
  | .plus d a => v d+v a | .times _ a b => v a*v b | .quot _ a b => v a/v b

def Op.assign (v : ℕ → ℕ) (op : Op) := write v op.dst (op.val v)
def Op.valid : Op → Prop
  | .lit d _ | .inc d | .dec d => safe d
  | .cp d a | .plus d a => safe d ∧ safe a
  | .quot d a b => safe d ∧ safe a ∧ safe b
  | .times d a b => safe d ∧ safe a ∧ safe b ∧ d≠b

instance (op : Op) : Decidable op.valid := by cases op <;> unfold Op.valid <;> infer_instance

def Op.cost (v : ℕ → ℕ) : Op → ℕ
  | .plus _ a => 32*v a+16
  | .times _ a b => (40+32*v b)*v a+24
  | .quot _ a b => (32*(v b+v a)+120)*(v a+1)+80
  | _ => 8

def Op.code : Op → Stmt
  | .lit d a => .prim (.iconst d a) rfl | .cp d a => copyI d a | .inc d => MachineInput.inc d | .dec d => .prim (.dec d) rfl
  | .plus d a => add d a 817 | .times d a b => mul d a b 817 818
  | .quot d a b => .seq (copyI 824 b) (.seq (divide a 824) (copyI d 827))

def Rep (s : State) (v : ℕ → ℕ) := ∀ j,safe j → s.ints j=v j

private theorem one {d n} (xs : List Bool) (tape : Tape d n) (s : State) (v : ℕ → ℕ)
    (r : Rep s v) (op : Op) (h : op.valid) :
    ∃ t c, Executes xs tape op.code s t c ∧ c≤op.cost v ∧ Rep t (op.assign v) ∧ SameData s t := by
  have set (i val : ℕ) : Rep (setI s i val) (write v i val) := by intro j hj;simp [setI,write,r j hj]
  have out {i val : ℕ} {t : State} (eq : t.ints i=val) (ki : ∀ j,safe j → j≠i → t.ints j=s.ints j) :
      Rep t (write v i val) := by
    intro j hj;by_cases e : j=i
    · subst j; simpa [write] using eq
    · simpa [write,e] using (ki j hj e).trans (r j hj)
  cases op with
  | lit i a => exact ⟨_,8,.prim rfl,le_rfl,set i a,.refl _⟩
  | cp i a =>
    refine ⟨setI s i (s.ints a),8,.prim rfl,le_rfl,?_,.refl _⟩
    simpa only [Op.assign,Op.dst,Op.val,r a h.2] using set i (s.ints a)
  | inc i =>
    refine ⟨setI s i (s.ints i+1),8,.prim rfl,le_rfl,?_,.refl _⟩
    simpa only [Op.assign,Op.dst,Op.val,r i h] using set i (s.ints i+1)
  | dec i =>
    refine ⟨setI s i (s.ints i-1),8,.prim rfl,le_rfl,?_,.refl _⟩
    simpa only [Op.assign,Op.dst,Op.val,r i h] using set i (s.ints i-1)
  | plus i a =>
    obtain ⟨is_,as_⟩ := h
    obtain ⟨t,ex,eq,ki,dat⟩ := addExec xs tape i a 817 s (by rcases is_ with g|g <;> omega)
    rw [r a as_] at ex eq;rw [r i is_] at eq
    exact ⟨t,_,ex,le_rfl,out eq (fun j hj hn => ki j (by rcases hj with h|h <;> omega) hn),dat⟩
  | times i a b =>
    obtain ⟨hs,ha,hb,ne⟩ := h
    obtain ⟨t,ex,eq,ki,dat⟩ := mulExec xs tape i a b 817 818 s
      (by rcases hs with h|h <;> omega) (by decide) (by rcases hb with h|h <;> omega)
      (by rcases hb with h|h <;> omega) ne.symm (by rcases hs with h|h <;> omega)
    simp only [r a ha,r b hb] at ex eq
    exact ⟨t,_,ex,le_rfl,out eq (fun j hj hn => ki j hn (by rcases hj with h|h <;> omega) (by rcases hj with h|h <;> omega)),dat⟩
  | quot i a b =>
    obtain ⟨hi,ha,hb⟩ := h
    let w := setI s 824 (s.ints b)
    have ew : Executes xs tape (copyI 824 b) s w 8 := .prim rfl
    obtain ⟨z,c,ez,cap,q,_,keep,dat⟩ := divExec xs tape a 824 (by decide) w
    have wa : w.ints a=v a := by simpa [w,setI,write,show a≠824 by rcases ha with g|g <;> omega] using r a ha
    have wb : w.ints 824=v b := by simpa [w,setI,write] using r b hb
    rw [wa,wb] at q cap
    let t := setI z i (z.ints 827)
    have et : Executes xs tape (copyI i 827) z t 8 := .prim rfl
    refine ⟨t,_,ew.seq (ez.seq et),?_,out (i:=i) (val:=v a/v b) (by simpa [t,setI,write] using q) ?_,dat⟩
    · change 8+(c+8)≤(32*(v b+v a)+120)*(v a+1)+80;omega
    · intro j hj hn; have h : j<817 ∨ 828<j := hj
      simpa [w,t,setI,write,hn,show j≠824 by omega] using keep j (by omega) (by omega) (by omega) (by omega)

def code : List Op → Stmt
  | [] => .skip | o::os => .seq o.code (code os)
def val (v : ℕ → ℕ) : List Op → ℕ → ℕ
  | [] => v | o::os => val (o.assign v) os
def cost (v : ℕ → ℕ) : List Op → ℕ
  | [] => 0 | o::os => o.cost v+cost (o.assign v) os

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (L : List Op) (h : ∀ op∈L,op.valid) :
    ∃ t c, Executes xs tape (code L) s t c ∧ c≤cost s.ints L ∧ Rep t (val s.ints L) ∧ SameData s t := by
  suffices gen : ∀ (v : ℕ → ℕ) (s : State), Rep s v → ∃ t c, Executes xs tape (code L) s t c ∧ c≤cost v L ∧ Rep t (val v L) ∧ SameData s t by
    exact gen s.ints s (fun _ _ => rfl)
  induction L with
  | nil => intro v s r;exact ⟨s,0,.skip _,le_rfl,r,.refl _⟩
  | cons o os ih =>
    intro v s r
    obtain ⟨a,c,e,cc,r',d'⟩ := one xs tape s v r o (h o (.head _))
    obtain ⟨t,k,ek,bc,tr,td⟩ := ih (fun p hp => h p (.tail _ hp)) _ a r'
    exact ⟨t,_,e.seq ek,Nat.add_le_add cc bc,tr,d'.trans td⟩

end SeparatedGMM.MachineRankOps
