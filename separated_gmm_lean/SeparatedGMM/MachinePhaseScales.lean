import SeparatedGMM.MachineHighScalars

/-! At each phase bind the absolute grid and perturbation scales without
performing division by an observed zero. Keep the raw product for the
semantic zero-band case and retain the current band itself. -/
noncomputable section
namespace SeparatedGMM.MachinePhaseScales
open Machine MachineCompiler MachineInput MachineSigns MachineBasin MachineHighScalarLayout

def products : List RealOp := [.mul 1085 1070 1079,.mul 1084 1070 1080]
def select := Stmt.branch (.le 1085 1078) (.prim (.literal 1083 1) rfl) (.prim (.copy 1083 1085) rfl)
def code := Stmt.seq (ops products) select
def guarded (x : ℝ) := if x≤0 then 1 else x

theorem positive (x : ℝ) : 0<guarded x := by unfold guarded;split_ifs <;> linarith

theorem atNonnegative {x : ℝ} (h : 0≤x) : guarded x=if x=0 then 1 else x := by
  by_cases z : x=0
  · simp [z,guarded]
  · simp [guarded,z,not_le.mpr (lt_of_le_of_ne h (Ne.symm z))]

theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (base raw : ℕ) (b S g : ℝ)
    (lo : layout s base raw) (band : s.reals base=b) (baseMultiplier : s.reals (base+9)=S)
    (noiseMultiplier : s.reals (base+10)=g) (zero : s.reals (base+8)=0) :
    ∃ t c, Executes xs tape code s t c ∧ c≤40 ∧ t.reals (base+13)=guarded (b*S) ∧
      t.reals (base+14)=b*g ∧ t.reals (base+15)=b*S ∧ t.ints=s.ints ∧
      (∀ i, i<base+13 ∨ base+16 ≤ i → t.reals i=s.reals i) ∧ Stable s t := by
  let u := evalOps s products
  have eu := opsExec xs tape products s (by trivial)
  have p (j : ℕ) (lb : 1070 ≤ j) (hi : j≤1085) (ne : j≠1073) : s.ints j=base+(j-1070) := by
    simpa only [Nat.add_sub_of_le lb,if_neg (show j-1070≠3 by omega)] using lo (j-1070) (by omega)
  have iu : u.ints=s.ints := (opsFrame products s).1
  have su : Stable s u := (opsFrame products s).2.1
  have read : realReg u 1085=b*S := by
    simp (disch := decide) [u,products,evalOps,RealOp.eval,setR,realReg,write,p,band,baseMultiplier]
  have noise : u.reals (base+14)=b*g := by
    simp (disch := decide) [u,products,evalOps,RealOp.eval,setR,realReg,write,p,band,noiseMultiplier]
  have same (i : ℕ) (h : i<base+14 ∨ base+16 ≤ i) : u.reals i=s.reals i := by
    simp (disch := decide) [u,products,evalOps,RealOp.eval,setR,write,p,show i≠base+14 by omega,show i≠base+15 by omega]
  have z : realReg u 1078=0 := by unfold realReg;rw [iu,p 1078 (by decide) (by decide) (by decide)];exact (same _ (by omega)).trans zero
  have rawV : u.reals (base+15)=b*S := by simpa only [realReg,iu,p 1085 (by decide) (by decide) (by decide)] using read
  let t := setR u 1083 (guarded (b*S))
  have dst : u.ints 1083=base+13 := by rw [iu];exact p 1083 (by decide) (by decide) (by decide)
  obtain ⟨ct,et,bound⟩ : ∃ ct,Executes xs tape select u t ct ∧ ct≤24 := by
    by_cases neg : b*S≤0
    · have h : (Guard.le 1085 1078).holds u := by change realReg u 1085≤realReg u 1078;rw [read,z];exact neg
      have ex : Executes xs tape (.prim (.literal 1083 1) rfl) u t 8 := by
        apply Executes.prim;simp [t,guarded,neg,step,place,setR]
      exact ⟨_,.yes h ex,by decide⟩
    · have h : ¬(Guard.le 1085 1078).holds u := by change ¬realReg u 1085≤realReg u 1078;rw [read,z];exact neg
      have ex : Executes xs tape (.prim (.copy 1083 1085) rfl) u t 8 := by
        apply Executes.prim
        have v : u.reals (u.ints 1085)=b*S := read
        simp [t,guarded,neg,step,place,setR,v]
      exact ⟨_,.no h ex,by decide⟩
  have other (i : ℕ) (diff : i≠base+13) : t.reals i=u.reals i := by simp [t,setR,write,dst,diff]
  refine ⟨t,_,eu.seq et,?_,by simp [t,setR,write,dst],(other _ (by omega)).trans noise,(other _ (by omega)).trans rawV,iu,
    fun i h => (other i (by omega)).trans (same i (by omega)),su.samples,su.coins,su.output,su.input⟩
  change 8*2+ct≤40;omega

end SeparatedGMM.MachinePhaseScales
