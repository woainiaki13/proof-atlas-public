import SeparatedGMM.MachineArithmetic
import SeparatedGMM.JacobiLoop

/-! Compute the complex Jacobi pivot block by the same scalar formulas as
JacobiLoop, guarding the zero pivot and every division and square root. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineJacobiBlock
open Machine MachineCompiler MachineInput MachineSigns MachineArithmetic MachineGaussianBatch

def normOps : List Op := [.mul 4 2 2,.mul 5 3 3,.add 4 4 5,.sqrt 4 4,.lit 11 0]
def nullOps : List Op := [.lit 12 1,.lit 13 0,.lit 14 1,.lit 15 0]
def rotateOps : List Op := [
  .sub 5 1 0,.mul 6 5 5,.mul 7 4 4,.lit 9 4,.mul 7 9 7,.add 6 6 7,.sqrt 6 6,
  .add 6 5 6,.lit 10 2,.mul 10 10 4,.div 6 6 10,.mul 7 6 6,.lit 8 1,.add 7 8 7,.sqrt 7 7,
  .div 14 8 7,.div 15 6 7,.div 12 2 4,.sub 13 11 3,.div 13 13 4]

def route : List Assignment := [.const 70 4,.const 71 11]
def code := Stmt.seq (MachineArithmetic.compile normOps) (.seq (assignments route)
  (.branch (.le 70 71) (MachineArithmetic.compile nullOps) (MachineArithmetic.compile rotateOps)))

def slope (a b h : ℝ) := ((b-a)+Real.sqrt ((b-a)^2+4*h^2))/(2*h)
def denom (v : ℝ) := Real.sqrt (1+v^2)

private theorem normCalc (u : ℕ → ℝ) (z : ℂ) (ur : u 2=z.re) (ui : u 3=z.im) :
    valid u normOps ∧ eval u normOps 4=‖z‖ ∧ eval u normOps 11=0 ∧
      (∀ j, j≠4 → j≠5 → j≠11 → eval u normOps j=u j) := by
  have h : 0≤z.re*z.re+z.im*z.im := by nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  have norm : Real.sqrt (z.re*z.re+z.im*z.im)=‖z‖ := rfl
  simp [normOps,valid,eval,Op.valid,Op.update,Op.value,Op.dst,write,ur,ui,h,norm]
  intro j a b c; simp [a,b,c]

private theorem rotationCalc (u : ℕ → ℝ) (a b : ℝ) (z : ℂ) (sr : u 0=a) (tr : u 1=b)
    (ur : u 2=z.re) (ui : u 3=z.im) (un : u 4=‖z‖) (zero : u 11=0) (nz : z≠0) :
    let v := slope a b ‖z‖
    let r := eval u rotateOps
    valid u rotateOps ∧ r 12=z.re/‖z‖ ∧ r 13=(-z.im)/‖z‖ ∧ r 14=1/denom v ∧ r 15=v/denom v ∧
      ∀ j, 16≤j → r j=u j := by
  intro v r
  have zn : 0<‖z‖ := norm_pos_iff.mpr nz
  have nn : 0≤(b-a)*(b-a)+4*(‖z‖*‖z‖) := by nlinarith [sq_nonneg (b-a),sq_nonneg ‖z‖]
  have dpos : 0<1+v*v := by nlinarith [sq_nonneg v]
  have vEq : (b-a+Real.sqrt ((b-a)*(b-a)+4*(‖z‖*‖z‖)))/(2*‖z‖)=v := by simp [v,slope,pow_two]
  have hden : Real.sqrt (1+v*v)≠0 := (Real.sqrt_pos.mpr dpos).ne'
  have hdiv : (2:ℝ)*‖z‖≠0 := mul_ne_zero (by norm_num) zn.ne'
  have bound (j : ℕ) (hj : 16≤j) (i : ℕ) (hi : i<16) : j≠i := by omega
  constructor
  · simp [rotateOps,valid,Op.valid,Op.update,Op.value,Op.dst,write,sr,tr,un,nn,vEq,hdiv,hden,zn.ne',le_of_lt dpos]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try {simp [r,rotateOps,eval,Op.update,Op.value,Op.dst,write,sr,tr,ur,ui,un,zero,vEq,denom,pow_two]}
  intro j hj
  simp [r,rotateOps,eval,Op.update,Op.dst,write,bound j hj _ (by decide : 15<16),bound j hj 14 (by decide),
    bound j hj 13 (by decide),bound j hj 12 (by decide),bound j hj 10 (by decide),bound j hj 9 (by decide),
    bound j hj 8 (by decide),bound j hj 7 (by decide),bound j hj 6 (by decide),bound j hj 5 (by decide)]

def block (v : ℕ → ℝ) := Jacobi.jacobiMatrix (v 14) (v 15) (⟨v 12,v 13⟩:ℂ)

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (a b : ℝ) (z : ℂ) (sa : s.reals 0=a)
    (sb : s.reals 1=b) (sr : s.reals 2=z.re) (si : s.reals 3=z.im) :
    ∃ t cost, Executes xs tape code s t cost ∧ cost≤832 ∧
      block t.reals=(if z=0 then 1 else JacobiLoop.blockRotation a b z) ∧
      (∀ j, j<70 → t.ints j=s.ints j) ∧ (∀ j, 16≤j → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  obtain ⟨hv,nv,nz,preserve⟩ := normCalc s.reals z sr si
  obtain ⟨u,hu,ru,fu⟩ := MachineArithmetic.execute xs tape normOps s hv
  let q := assigned u route
  have hr := assignmentsExec xs tape route u
  have qr : q.reals=eval s.reals normOps := ru
  have qi (j : ℕ) (hj : j<70) : q.ints j=s.ints j := by
    simp [q,route,assigned,Assignment.act,setI,write,show j≠70 by omega,show j≠71 by omega,fu.regs j (by omega)]
  have lo (j : ℕ) (hj : 16≤j) : q.reals j=s.reals j := (congrFun qr _).trans (preserve _ (by omega) (by omega) (by omega))
  have gate : (Guard.le 70 71).holds q ↔ z=0 := by
    change q.reals 4≤q.reals 11 ↔ _
    rw [qr,nv,nz]; simp
  by_cases eq : z=0
  · obtain ⟨t,run,rt,ft⟩ := MachineArithmetic.execute xs tape nullOps q (by trivial)
    refine ⟨t,_,hu.seq (hr.seq (.yes (gate.mpr eq) run)),by decide,?_,fun j hj=>(ft.regs j (by omega)).trans (qi j hj),
      ?_,ft.samples.trans fu.samples,ft.coins.trans fu.coins,ft.output.trans fu.output⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [eq,block,Jacobi.jacobiMatrix,rt,nullOps,eval,Op.update,Op.value,Op.dst,write]
      rfl
    · intro j hj
      rw [rt]; simp [nullOps,eval,Op.update,Op.dst,write,show j≠12 by omega,show j≠13 by omega,
        show j≠14 by omega,show j≠15 by omega,lo j hj]
  · have keep (j : ℕ) (hj : j<4) : q.reals j=s.reals j := (congrFun qr _).trans (preserve _ (by omega) (by omega) (by omega))
    obtain ⟨hv,h12,h13,h14,h15,other⟩ := rotationCalc q.reals a b z ((keep 0 (by decide)).trans sa)
      ((keep 1 (by decide)).trans sb) ((keep 2 (by decide)).trans sr) ((keep 3 (by decide)).trans si)
      ((congrFun qr 4).trans nv) ((congrFun qr 11).trans nz) eq
    obtain ⟨t,run,rt,ft⟩ := MachineArithmetic.execute xs tape rotateOps q hv
    refine ⟨t,_,hu.seq (hr.seq (.no (gate.not.mpr eq) run)),by decide,?_,fun j hj=>(ft.regs j (by omega)).trans (qi j hj),
      fun j hj=>(congrFun rt j).trans ((other j hj).trans (lo j hj)),ft.samples.trans fu.samples,ft.coins.trans fu.coins,ft.output.trans fu.output⟩
    simp only [eq,if_false,block,rt,h12,h13,h14,h15,JacobiLoop.blockRotation,slope,denom,one_div]
    congr 1
    apply Complex.ext <;> simp [Complex.div_ofReal_re,Complex.div_ofReal_im]

end SeparatedGMM.MachineJacobiBlock
