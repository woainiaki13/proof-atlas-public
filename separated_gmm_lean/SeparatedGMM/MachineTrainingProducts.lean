import SeparatedGMM.MachineBilinearPlane
import SeparatedGMM.TrainingArray

/-! The checked bilinear plane kernel, specialized to the lifted feature and
to the accumulated symmetric empirical covariance. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineTrainingProducts
open Machine MachineCompiler MachineTensorNetwork MachineTensorRow MachineBilinearCell MachineBilinearPlane
open TrainingArray Training

theorem productExec {d n r h} (xs : List Bool) (tape : Tape d n) (s : State) (W F O G : ℕ) (w : Fin r → ℂ) (f : Fin h → ℂ)
    (bank : Bank s W W F F O G h) (safe : Safe W W F F O G r h) (count : s.ints 76=r) (vw : Vector s W w) (vf : Vector s F f) :
    ∃ t, Executes xs tape (MachineBilinearPlane.code tensor) s t ((per tensor h+24)*r+8) ∧
      Vector t O (flattenFeature w f) ∧ Moved s t W W F F O G r h := by
  let old (i : Fin r) (j : Fin h) := cell s O (i.val*h+j.val)
  obtain ⟨t,run,prod,moved⟩ := MachineBilinearPlane.execute xs tape s W W F F O G tensor tensorFit bank safe count w w f f old
    (s.reals G) vw vw vf vf (fun _ _=>rfl) rfl
  refine ⟨t,run,?_,moved⟩
  intro k
  let i := (finProdFinEquiv.symm k).1
  let j := (finProdFinEquiv.symm k).2
  have eq : (i:ℕ)*h+j=k := by
    have ps := congrArg Fin.val (finProdFinEquiv.apply_symm_apply k)
    change j.val+h*i.val=k.val at ps
    simpa [Nat.mul_comm,Nat.add_comm] using ps
  have q := prod i j
  rw [eq] at q
  exact q.trans (tensorSpec _)

theorem gramExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State) (X Y O G : ℕ) (x y : Fin m → ℂ)
    (z : Fin m → Fin m → ℂ) (gain : ℝ) (bank : Bank s X Y X Y O G m) (safe : Safe X Y X Y O G m m)
    (count : s.ints 76=m) (vx : Vector s X x) (vy : Vector s Y y) (vz : plane s O z) (g : s.reals G=gain) :
    ∃ t, Executes xs tape (MachineBilinearPlane.code gram) s t ((per gram m+24)*m+8) ∧
      plane t O (fun i j=>z i j+gramValue (x i) (y i) (x j) (y j) gain) ∧ Moved s t X Y X Y O G m m := by
  obtain ⟨t,run,result,moved⟩ := MachineBilinearPlane.execute xs tape s X Y X Y O G gram gramFit bank safe count x y x y z gain vx vy vx vy vz g
  exact ⟨t,run,fun i j=>(result i j).trans (gramSpec _),moved⟩

end SeparatedGMM.MachineTrainingProducts
