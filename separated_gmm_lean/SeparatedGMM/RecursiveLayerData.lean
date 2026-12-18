import SeparatedGMM.MachineSelectedArray

/-! Paper recursion and the machine's materialized next coefficient layer,
including empty, undersized, and rank-overflow branches. -/
noncomputable section
namespace SeparatedGMM.RecursiveLayerData
open RecursiveTraining TensorProgram TensorPacked Training Capture JacobiLoop

def nextMatrix {r j N} (c : Schedule) (s : RecursiveTraining.State r j) (t : Batch r N) :
    Coeff r (c.width+1) (c.width+1) :=
  if hd : 2≤r*s.1 then
    let R := solve s.2 hd c t
    let chosen := selected R.2 c.threshold
    if chosen.card≤c.width then dense (c.width+1) (jacobiCoeff hd R.1 chosen) else fun _ _ _=>0
  else fun _ _ _=>0

theorem denseZero {r h K} : dense K (zeroCoeff (r:=r) (h:=h))=(fun _ _ _=>0) := by funext b i j; simp [dense]
private theorem castData {r j M} {s t : RecursiveTraining.State r j} (eq : s=t) (p : Stored s M=Stored t M) (x : Stored s M) :
    data (M+1) ((cast p x).layers)=data (M+1) x.layers := by subst t; rfl

theorem split {r j N} (c : Schedule) (t : Fin (j+1) → Batch r N) :
    trained c t=trained c (fun i : Fin j=>t i.castSucc)++
      [nextMatrix c (RecursiveTraining.run c j (fun i=>t i.castSucc)) (t (Fin.last j))] := by
  let old := (fun i : Fin j=>t i.castSucc)
  let s := RecursiveTraining.run c j old
  let b := t (Fin.last j)
  change data (c.width+1) (storeStep c s (stored c j old) b).layers= _ ++ [nextMatrix c s b]
  change data (c.width+1) (storeStep c s (stored c j old) b).layers =
    data (c.width+1) (stored c j old).layers ++ [nextMatrix c s b]
  classical
  cases dh : Nat.decLe 2 (r*s.1) with
  | isFalse hn =>
    simp [storeStep,dh,nextMatrix,hn]
    rw [castData]
    · simp [data,denseZero]
    · simp [step,hn]
  | isTrue hd =>
    cases dc : Nat.decLe (selected (solve s.2 hd c b).2 c.threshold).card c.width with
    | isFalse hn =>
      simp [storeStep,dh,dc,nextMatrix,hd,hn]
      rw [castData]
      · simp [data,denseZero]
      · simp [step,assemble,hd,hn]
    | isTrue hc =>
      simp [storeStep,dh,dc,nextMatrix,hd,hc]
      rw [castData]
      · rfl
      · simp [step,assemble,hd,hc]

theorem width {r j N} (c : Schedule) (t : Fin j → Batch r N) : (RecursiveTraining.run c j t).1≤c.width+1 :=
  Layers.lastWidth (stored c j t).width

theorem afterWidth {r j N} (c : Schedule) (s : RecursiveTraining.State r j) (t : Batch r N) :
    (step c s t).1=if hd : 2≤r*s.1 then
      let R := solve s.2 hd c t
      if (selected R.2 c.threshold).card≤c.width then (selected R.2 c.threshold).card else 0
    else 0 := by
  unfold step assemble
  split <;> simp_all only [dite_true,dite_false]
  split <;> simp_all

end SeparatedGMM.RecursiveLayerData
