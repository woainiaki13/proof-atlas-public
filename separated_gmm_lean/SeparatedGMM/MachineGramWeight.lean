import SeparatedGMM.MachineClipGain

/-! Combine both radial clip gains with the batch normalization at the point
where a symmetric cross term is added to the real/complex covariance array. -/
noncomputable section
namespace SeparatedGMM.MachineGramWeight
open Machine MachineInput MachineCompiler MachineSigns

def code := Stmt.seq (.prim (.mul 16 14 15) rfl) (.seq (.prim (.mul 16 16 17) rfl)
  (.seq (.prim (.iconst 50 0) rfl) (.seq (.prim (.literal 50 (1/2)) rfl) (.prim (.mul 16 16 50) rfl))))

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (G : ℕ) (a b invN : ℝ)
    (gp : s.ints 16=G) (lo : 30≤G) (_invLo : 30≤s.ints 17) (neq : s.ints 17≠G)
    (va : realReg s 14=a) (vb : realReg s 15=b) (den : realReg s 17=invN) :
    ∃ t, Executes xs tape code s t 40 ∧ t.reals G=(1/2)*a*b*invN ∧
      (∀ j,j<50 → t.ints j=s.ints j) ∧ (∀ j,30≤j → j≠G → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a1 := setR s 16 (a*b)
  let a2 := setR a1 16 (a*b*invN)
  let a3 := setI a2 50 0
  let a4 := setR a3 50 (1/2)
  let t := setR a4 16 ((a*b*invN)*(1/2))
  have s1 : Executes xs tape (.prim (.mul 16 14 15) rfl) s a1 8 := by apply Executes.prim; simp [Machine.step,place,a1,setR,←va,←vb,realReg]
  have s2 : Executes xs tape (.prim (.mul 16 16 17) rfl) a1 a2 8 := by
    apply Executes.prim; simp [Machine.step,place,a2,a1,setR,write,gp,neq,←den,realReg]
  have s3 : Executes xs tape (.prim (.iconst 50 0) rfl) a2 a3 8 := .prim rfl
  have s4 : Executes xs tape (.prim (.literal 50 (1/2)) rfl) a3 a4 8 := by apply Executes.prim; norm_num [Machine.step,place,a4,setR]
  have s5 : Executes xs tape (.prim (.mul 16 16 50) rfl) a4 t 8 := by
    apply Executes.prim; norm_num [Machine.step,place,t,a4,a3,a2,a1,setR,setI,write,gp,show G≠0 by omega]
  refine ⟨t,s1.seq (s2.seq (s3.seq (s4.seq s5))),?_,?_,?_,rfl,rfl,rfl⟩
  · simp [t,a4,a3,a2,a1,setR,setI,write,gp]; ring
  · intro j hj; simp [t,a4,a3,a2,a1,setR,setI,write,show j≠50 by omega]
  · intro j hj ne; simp [t,a4,a3,a2,a1,setR,setI,write,gp,ne,show j≠0 by omega]

end SeparatedGMM.MachineGramWeight
