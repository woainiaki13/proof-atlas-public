import SeparatedGMM.MachineAffineGramStep
import SeparatedGMM.MachineAffineGramFormula

/-! Totalized normalization of an entire residual vector. A comparison guards
the reciprocal, including on exactly rank-deficient input. -/
namespace SeparatedGMM.MachineAffineGramNorm
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineAffinePower
open MachineGaussianBatch MachineAffineGramMap MachineAffineGramStep MachineAffineGramFormula
open scoped Matrix

private def zero := Stmt.prim (.literal 268 0) rfl
private def positive := Stmt.prim (.div 268 270 268) rfl
def transfer := Stmt.branch (.le 268 269) (.seq zero zero) positive
def normSetup : List Assignment := [.const 268 0,.const 269 7,.const 270 8]
def inverseNorm := Stmt.seq (assignments normSetup) (.seq (.prim (.sqrt 268 268) rfl)
  (.seq (.prim (.literal 269 0) rfl) (.seq (.prim (.literal 270 1) rfl) transfer)))

structure NormFrame (s t : State) : Prop where
  regs : ∀ j, j<268 ∨ 270<j → t.ints j=s.ints j
  data_ : ∀ j, 9≤j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem inverseExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (a : ℝ) (ha : 0≤a)
    (val : s.reals 0=a) :
    ∃ t, Executes xs tape inverseNorm s t 72 ∧ t.reals 0=(Real.sqrt a)⁻¹ ∧ NormFrame s t := by
  let p := assigned s normSetup
  let q := setR p 268 (Real.sqrt a)
  let r := setR q 269 0
  let w := setR r 270 1
  have sp : Executes xs tape (.prim (.sqrt 268 268) rfl) p q 8 := by
    apply Executes.prim
    have p0 : p.reals (p.ints 268)=a := val
    simp [step,place,q,setR,p0,not_lt.mpr ha]
  have zr : Executes xs tape (.prim (.literal 269 0) rfl) q r 8 := by apply Executes.prim; simp [step,place,r,setR]
  have un : Executes xs tape (.prim (.literal 270 1) rfl) r w 8 := by apply Executes.prim; simp [step,place,w,setR]
  have root : realReg w 268=Real.sqrt a := by
    change write (write (write s.reals 0 (Real.sqrt a)) 7 0) 8 1 0 = _
    simp [write]
  have zer : realReg w 269=0 := by simp [w,r,q,p,assigned,normSetup,Assignment.act,setI,setR,write,realReg]
  have one : realReg w 270=1 := by simp [w,r,q,p,assigned,normSetup,Assignment.act,setI,setR,write,realReg]
  have guard : (Guard.le 268 269).holds w ↔ Real.sqrt a≤0 := by change realReg w 268≤realReg w 269 ↔ _; rw [root,zer]
  have base : NormFrame s w := by
    refine ⟨?_,?_,rfl,rfl,rfl⟩
    · intro j sep; simp [w,r,q,p,assigned,normSetup,Assignment.act,setR,setI,write,
        show j≠268 by omega,show j≠269 by omega,show j≠270 by omega]
    · intro j hj; simp [w,r,q,p,assigned,normSetup,Assignment.act,setR,setI,write,
        show j≠0 by omega,show j≠7 by omega,show j≠8 by omega]
  obtain ⟨t,branch,v,ti,tm,sc,co,ou⟩ : ∃ t, Executes xs tape transfer w t 24 ∧ t.reals 0=(Real.sqrt a)⁻¹ ∧
    t.ints=w.ints ∧ (∀ j, 9≤j → t.reals j=w.reals j) ∧ t.samples=w.samples ∧ t.coins=w.coins ∧
      t.outputRev=w.outputRev := by
    by_cases z : Real.sqrt a=0
    · let b := setR w 268 0
      let t := setR b 268 0
      have hb : Executes xs tape zero w b 8 := by apply Executes.prim; simp [step,place,b,setR]
      have ht : Executes xs tape zero b t 8 := by apply Executes.prim; simp [step,place,t,setR]
      exact ⟨t,.yes (guard.mpr z.le) (hb.seq ht),by simp [t,b,setR,write,z,
        show w.ints 268=0 by rfl],rfl,fun j hj=>by simp [t,b,setR,write,show w.ints 268=0 by rfl,
        show j≠0 by omega],rfl,rfl,rfl⟩
    · let t := setR w 268 ((realReg w 270)/(realReg w 268))
      have nz : w.reals (w.ints 268)≠0 := root.trans_ne z
      have ex : Executes xs tape positive w t 8 := by apply Executes.prim; simp [step,place,t,setR,realReg,nz]
      have gt := lt_of_le_of_ne (Real.sqrt_nonneg a) (Ne.symm z)
      exact ⟨t,.no (fun h=>(not_le_of_gt gt) (guard.mp h)) ex,by simp [t,setR,write,root,one,
        show w.ints 268=0 by rfl],rfl,fun j hj=>by simp [t,setR,write,show w.ints 268=0 by rfl,
        show j≠0 by omega],rfl,rfl,rfl⟩
  exact ⟨t,(assignmentsExec xs tape normSetup s).seq (sp.seq (zr.seq (un.seq branch))),v,
    ⟨fun j h=> (congrFun ti j).trans (base.regs j h),fun j hj=>(tm j hj).trans (base.data_ j hj),
      sc.trans base.samples,co.trans base.coins,ou.trans base.output⟩⟩

def normalizeRow := Stmt.seq (dot 260 260) (.seq inverseNorm (vector .scale 260 260))
def normalizeCost (D : ℕ) := dotCost D+(72+vecCost .scale D)

theorem normalizeExec {d n D} (xs : List Bool) (tape : Tape d n) (s : State)
    (w : Point D) (dim : s.ints 240=D) (ww : 9≤s.ints 260) (hw : inVec s (s.ints 260) w) :
    ∃ t, Executes xs tape normalizeRow s t (normalizeCost D) ∧ inVec t (s.ints 260) (normalize w) ∧
      (∀ j, j<268 → (j<250 ∨ 254<j) → t.ints j=s.ints j) ∧
      (∀ j, 9≤j → (j<s.ints 260 ∨ s.ints 260+D≤j) → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  obtain ⟨a,ha,val,fa⟩ := dotExec xs tape s 260 260 (by decide) (by decide) w w dim ww ww hw hw
  have nonneg : 0≤w ⬝ᵥ w := Finset.sum_nonneg fun i _=>mul_self_nonneg _
  obtain ⟨b,hb,inv,fb⟩ := inverseExec xs tape a _ nonneg val
  have br (j : ℕ) (hj : j<268) : b.ints j=s.ints j := (fb.regs j (Or.inl hj)).trans (fa.regs j (by omega))
  have bw : inVec b (b.ints 260) w := by
    intro i
    rw [br 260 (by decide),fb.data_ _ (by omega),fa.data_ _ (by omega)]
    exact hw i
  obtain ⟨t,ht,rv,_,ft⟩ := vectorExec xs tape b .scale 260 260 (Or.inr (by decide)) (Or.inr (by decide))
    w w ((br 240 (by decide)).trans dim) (by rwa [br 260 (by decide)]) (by rwa [br 260 (by decide)])
    bw bw (Or.inl rfl)
  refine ⟨t,ha.seq (hb.seq ht),?_,fun j hj h'=>(ft.regs j h').trans (br j hj),?_,
    ft.samples.trans (fb.samples.trans fa.samples),ft.coins.trans (fb.coins.trans fa.coins),
    ft.output.trans (fb.output.trans fa.output)⟩
  · simpa [Op.eval,MachineAffineGramFormula.normalize,magnitude,inv,br 260 (by decide)] using rv
  · intro j hj far
    exact (ft.data_ j (by omega) (by rwa [br 260 (by decide)])).trans ((fb.data_ j hj).trans (fa.data_ j hj))

end SeparatedGMM.MachineAffineGramNorm
