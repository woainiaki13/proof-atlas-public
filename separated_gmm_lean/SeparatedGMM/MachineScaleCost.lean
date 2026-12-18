import SeparatedGMM.MachineScaleTraining
import SeparatedGMM.MachineTrainingRowsResources
import SeparatedGMM.MachineStageCost
import SeparatedGMM.MachineJointResources

/-! A single monomial bounds all layers of every scale, independently of the
observations, normal words, masks, realized active ranks and retained columns. -/
namespace SeparatedGMM.MachineScaleTraining
open MachineScaleControl MachineJointResources MachineTrainingRowsPorts MachineTrainingStage RecursiveTraining

structure CostInput where
  p : ℕ
  r : ℕ
  m : ℕ
  H : ℕ
  N : ℕ
  n : ℕ
  L : Arena p r m H N
  z : Layout
  c : Schedule
  banks : Banks L z n (c.width+1)

def size (x : CostInput) := x.r+(x.c.width+1)+x.n+x.N+x.c.width+x.c.sweeps+x.z.A+x.z.U+1+x.p+x.m+x.H+x.L.minus
private def g : Gauge CostInput := ⟨size,by intro x; unfold size; omega⟩
private abbrev B := Bounded g

private theorem scalar {f : CostInput → ℕ} (h : ∀ x,f x≤size x) : B f := Bounded.input h

private theorem geometryBound {p r m H N} (L : Arena p r m H N) (Z : ℕ) (hp : p≤Z)
    (hr : r≤Z) (hm : m≤Z) (hh : H≤Z) (hn : N≤Z) (ht : L.minus≤Z) (j : Fin 15) : geometry L j≤Z := by
  have t := L.tagEnd; have w := L.plusEnd
  have xa := L.rotEnd; have ga := L.noiseEnd; have gi := L.gainEnd; have iv := L.invEnd
  have ce := L.centerEnd; have ra := L.radiusEnd; have li := L.limitEnd
  fin_cases j <;> simp [geometry] <;> omega

private theorem rowBound : B (fun x => Finset.univ.sup fun i : Fin x.n => MachineTrainingRows.cap (x.banks.atLevel i)) := by
  obtain ⟨b,e,ok⟩ := MachineTrainingRowsResources.polynomial
  refine ⟨b,e,fun x => Finset.sup_le fun i _ => ok _ (g.pos x) (fun a => ?_)⟩
  apply geometryBound _ (size x) <;> change _≤size x <;> unfold size <;> first | omega | change x.L.minus≤_; omega

private theorem stageBound : B (fun x => (Finset.range x.n).sup fun j => (Finset.range (x.c.width+2)).sup
    fun h => cap x.z x.r h j x.N x.c.width x.c.sweeps) := by
  obtain ⟨b,e,ok⟩ := capPolynomial
  refine ⟨b,e,fun x => Finset.sup_le fun j hj => Finset.sup_le fun h hh => (ok ..).trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left ?_ e))⟩
  rw [Finset.mem_range] at hj hh
  change _≤size x
  unfold size; omega

theorem costPolynomial : ∃ b e : ℕ, ∀ x : CostInput, cost x.c x.banks≤b*(size x)^e := by
  change B (fun x => cost x.c x.banks)
  have p : B CostInput.p := scalar (fun x => by unfold size; omega)
  have r : B CostInput.r := scalar (fun x => by unfold size; omega)
  have n : B CostInput.n := scalar (fun x => by unfold size; omega)
  have N : B CostInput.N := scalar (fun x => by unfold size; omega)
  have K : B (fun x => x.c.width+1) := scalar (fun x => by unfold size; omega)
  have words : B (fun x => MachinePackedLayer.words x.r (x.c.width+1)) :=
    K.multiplication ((Bounded.numeral 2).multiplication (r.multiplication K))
  let a (i : ℕ) := Bounded.numeral (g:=g) i
  have pre : B (fun x => startCost x.p x.r x.N) :=
    (((((a 160).addition ((a 32).multiplication p)).addition ((a 32).multiplication r)).addition
      (((a 40).addition ((a 32).multiplication N)).multiplication (p.addition p))).addition
      (((a 40).addition ((a 32).multiplication N)).multiplication (r.addition r)))
  have post : B (fun x => nextCost x.p x.r x.N (MachinePackedLayer.words x.r (x.c.width+1))) :=
    ((((a 64).addition ((a 32).multiplication (N.multiplication (p.addition p)))).addition
      ((a 32).multiplication (N.multiplication (r.addition r)))).addition ((a 32).multiplication words))
  exact (pre.addition (((((rowBound.addition stageBound).addition post).addition (a 24))).multiplication n)).addition (a 8)

end SeparatedGMM.MachineScaleTraining
