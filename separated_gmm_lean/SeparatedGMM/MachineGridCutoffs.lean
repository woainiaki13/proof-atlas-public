import SeparatedGMM.MachineGeometric
import SeparatedGMM.MachineGridTest

/-! Produce the entire threshold table read by the fresh dyadic-grid score
loop, using two public-exponent powers and a geometric array fill. -/
noncomputable section
namespace SeparatedGMM.MachineGridCutoffs
open Machine MachineInput MachineCompiler MachineSigns MachineGaussianBatch MachineArithmetic

def pre : List Op := [.lit 0 (1/4),.lit 1 1,.mul 2 4 4,.mul 2 2 0,.lit 3 4]
def initial := Stmt.seq (.prim (.iconst 50 4) rfl) (.prim (.copy 50 17) rfl)
def setup : List Assignment := [.const 50 0,.const 51 1,.copy 55 39,.copy 56 18]
def code := Stmt.seq initial (.seq (MachineArithmetic.compile pre) (.seq (MachineRealPower.power 0 2 46)
  (.seq (MachineRealPower.power 1 3 46) (.seq (assignments setup) MachineGeometric.code))))

private theorem geometricCut (base : ℝ) (n j : ℕ) :
    (1/4)*(base*base*(1/4))^n*(4^n)^j=MachineGridTest.cutoff n (base*2^j) := by
  unfold MachineGridTest.cutoff
  rw [mul_pow,mul_pow,mul_pow,mul_pow,pow_two,pow_two]
  have swap : ((4:ℝ)^n)^j=((2:ℝ)^j)^n*((2:ℝ)^j)^n := by
    rw [←sq,←pow_mul,←pow_mul,←pow_mul,show (4:ℝ)=2^2 by norm_num,←pow_mul]
    congr 1; ring
  rw [swap]
  ring

theorem execute {d obs n J} (xs : List Bool) (tape : Tape d obs) (s : Machine.State) (T : ℕ) (base : ℝ)
    (bp : realReg s 17=base) (dp : s.ints 39=T) (lo : 30≤T) (nr : s.ints 46=n) (count : s.ints 18=J+1) :
    ∃ t, Executes xs tape code s t (64*n+48*(J+1)+280) ∧
      (∀ i : Fin (J+1),t.reals (T+i)=MachineGridTest.cutoff n (PhysicalEdge.grid base i)) ∧
      (∀ j, 30≤j → (j<T ∨ T+(J+1)≤j) → t.reals j=s.reals j) ∧
      (∀ j, j<50 → t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := setI s 50 4
  let b := setR a 50 base
  have addr : Executes xs tape (.prim (.iconst 50 4) rfl) s a 8 := .prim rfl
  have read : Executes xs tape (.prim (.copy 50 17) rfl) a b 8 := by apply Executes.prim; simp [Machine.step,place,b,a,setI,setR,write,←bp,realReg]
  have b4 : b.reals 4=base := by simp [b,a,setI,setR,write]
  have bi (j : ℕ) (hj : j<50) : b.ints j=s.ints j := by simp [b,a,setR,setI,write,show j≠50 by omega]
  have br (j : ℕ) (hj : 30≤j) : b.reals j=s.reals j := by simp [b,a,setR,setI,write,show j≠4 by omega]
  obtain ⟨c,hc,cr,fc⟩ := MachineArithmetic.execute xs tape pre b (by trivial)
  have ci (j : ℕ) (hj : j<50) : c.ints j=s.ints j := (fc.regs j (by omega)).trans (bi j hj)
  have cl (j : ℕ) (hj : 30≤j) : c.reals j=s.reals j := by
    rw [cr]; simp [pre,eval,Op.update,Op.dst,write,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega,br j hj]
  have cvals : c.reals 0=1/4 ∧ c.reals 1=1 ∧ c.reals 2=base*base*(1/4) ∧ c.reals 3=4 := by
    rw [cr]; norm_num [pre,eval,Op.update,Op.dst,Op.value,write,b4]
  obtain ⟨v,hv,vr,voj,vi,vs,vc,vo⟩ := MachineRealPower.powerAt xs tape c 0 2 46 n (1/4) (base*base*(1/4)) (by decide)
    ((ci _ (by decide)).trans nr) (by decide) cvals.1 cvals.2.2.1
  obtain ⟨u,hu,ur,uoj,ui,us,uc,uo⟩ := MachineRealPower.powerAt xs tape v 1 3 46 n 1 4 (by decide)
    ((vi _ (by decide)).trans ((ci _ (by decide)).trans nr)) (by decide) ((voj _ (by decide)).trans cvals.2.1)
    ((voj _ (by decide)).trans cvals.2.2.2)
  let q := assigned u setup
  have qi (j : ℕ) (hj : j<50) : q.ints j=s.ints j := by
    simp [q,setup,assigned,Assignment.act,setI,write,show j≠50 by omega,show j≠51 by omega,show j≠55 by omega,
      show j≠56 by omega,ui j hj,vi j hj,ci j hj]
  have eq38 : u.ints 18=J+1 := (ui 18 (by decide)).trans ((vi 18 (by decide)).trans ((ci 18 (by decide)).trans count))
  have eq39 : u.ints 39=T := (ui 39 (by decide)).trans ((vi 39 (by decide)).trans ((ci 39 (by decide)).trans dp))
  obtain ⟨t,run,out,tr,ti,ts,tc,to_⟩ := MachineGeometric.execute xs tape (J+1) q T _ (4^n) eq38 eq39 rfl rfl (by omega)
    ((uoj _ (by decide : 0≠1)).trans vr) (by simpa [q,setup,assigned,Assignment.act,setI] using ur)
  refine ⟨t,?_,fun i=>(out i).trans (geometricCut base n i),fun j hj esc=>(tr j (by omega) esc).trans
    ((uoj j (by omega)).trans ((voj j (by omega)).trans (cl j hj))),fun j hj=>(ti j (by omega) (by omega)).trans (qi j hj),
    ts.trans (us.trans (vs.trans fc.samples)),tc.trans (uc.trans (vc.trans fc.coins)),to_.trans (uo.trans (vo.trans fc.output))⟩
  convert (addr.seq read).seq (hc.seq (hv.seq (hu.seq ((assignmentsExec xs tape setup u).seq run)))) using 1
  change _=(8+8)+(32*5+(_+(_+(8*4+_)))); omega

end SeparatedGMM.MachineGridCutoffs
