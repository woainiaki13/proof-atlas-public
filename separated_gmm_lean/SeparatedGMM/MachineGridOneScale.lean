import SeparatedGMM.MachineGridSavedScale

/-! One certified grid cell, instantiated with the full recursive trainer.
The public arena varies only through the current inverse and coefficient
pointers, and the fit consumes the same raw row at each scale. -/
noncomputable section
namespace SeparatedGMM.MachineGridOneScale
open Machine MachineCompiler MachineInput MachineGaussianBatch MachineTrainingRowsPorts MachineTrainingRowsData
open MachineTrainingStage MachineScaleControl MachineGridBankLoop MachineTensorNetwork TensorPacked RecursiveTraining
open PhysicalSplit MachineAffineTranspose MachineGridSingleFrame

variable {p r m H k J n N : ℕ}

def model (Q : Rotation p) (shape : r+r+m≤p) (mask : PhysicalMask.Mask m H) (base : ℝ) (hp : 0<base)
    (c : Schedule) (rows : GridTraining.Tape (PhysicalViews.Row k p r) n N) (J : ℕ) : MachineGroupGraph.Model p (PhysicalViews.Row k p r) :=
  ⟨r,m,H,J,n,N,c,PhysicalGrid.atScale mask Q shape base,Q,shape,mask,base,hp,rows⟩

structure Family (p r m H n N J : ℕ) (c : Schedule) (coeff inverse : ℕ) where
  row : Fin (J+1)→Arena p r m H N
  stage : Fin (J+1)→Layout
  banks : ∀ a,Banks (row a) (stage a) n (c.width+1)
  memory : ∀ a,∀ i : Fin n,∀ h≤c.width+1, Memory (stage a) r h (c.width+1) i.val N
  guard : ℕ
  first : ∀ a,(stage a).G1=guard
  lookup : ∀ a,(row a).inv=inverse+a.val
  dest : ∀ a,(stage a).C=coeff+a.val*MachineScoreGrid.stride (c.width+1) r n
  before : inverse+(J+1)≤guard
  scratch : ∀ a,(stage a).G<coeff
  apart : ∀ a,(stage a).C≤(row a).tags ∨ (row a).minus+N*(2*r)≤coeff
  top : ∀ a,(stage a).C≤(stage a).P
  scalars : ∀ a,30≤(stage a).H ∧ (stage a).H<guard ∧ 30≤(stage a).I ∧ (stage a).I<guard ∧
    30≤(stage a).θ ∧ (stage a).θ<guard

structure Ready {c coeff inverse} (F : Family p r m H n N J c coeff inverse) (Q : Rotation p)
    (mask : PhysicalMask.Mask m H) (base : ℝ) (rows : GridTraining.Tape (PhysicalViews.Row k p r) n N) (s : Machine.State) : Prop where
  row : ∀ a,rowStatic (F.row a) s
  stage : ∀ a,stageStatic (F.stage a) r N c.width c.sweeps s
  rx : ∀ a,s.ints 1800=(F.row a).rotated
  rg : ∀ a,s.ints 1801=(F.row a).noise
  nreg : s.ints 1030=n
  inputs : ∀ a,∀ i : Fin n,Inputs s ((F.banks a).atLevel i) mask Q base a (rows i)
  clip : ∀ a,s.reals (F.stage a).H=c.clip
  invN : ∀ a,s.reals (F.stage a).I=(N:ℝ)⁻¹
  threshold : ∀ a,s.reals (F.stage a).θ=c.threshold

theorem Ready.carry {c coeff inverse Q mask base rows s t} {F : Family p r m H n N J c coeff inverse}
    (h : Ready (k:=k) F Q mask base rows s)
    (ri : ∀ z,1000≤z → z<1900 → Persistent z → t.ints z=s.ints z)
    (rm : ∀ z,30≤z → z<F.guard → t.reals z=s.reals z) : Ready F Q mask base rows t := by
  refine ⟨?_,?_,?_,?_,(ri 1030 (by decide) (by decide) (by unfold Persistent; omega)).trans h.nreg,
    fun a i=>carryInputs (F.banks a) i (h.inputs a i) (fun z zl zh=>rm z zl ((F.first a) ▸ zh)),
    fun a=>(rm _ (F.scalars a).1 (F.scalars a).2.1).trans (h.clip a),
    fun a=>(rm _ (F.scalars a).2.2.1 (F.scalars a).2.2.2.1).trans (h.invN a),
    fun a=>(rm _ (F.scalars a).2.2.2.2.1 (F.scalars a).2.2.2.2.2).trans (h.threshold a)⟩
  · intro a i n5 n6 n8; refine (ri _ (by omega) (by omega) (by unfold Persistent; omega)).trans (h.row a i n5 n6 n8)
  · intro a i l u n1 n4 n9 n24; refine (ri _ (by omega) (by omega) (by unfold Persistent; omega)).trans (h.stage a i l u n1 n4 n9 n24)
  · intro a; exact (ri 1800 (by decide) (by decide) (by unfold Persistent; omega)).trans (h.rx a)
  · intro a; exact (ri 1801 (by decide) (by decide) (by unfold Persistent; omega)).trans (h.rg a)

theorem stable {c coeff inverse Q mask base rows} (F : Family p r m H n N J c coeff inverse) :
    MachineGridBankLoop.Stable (Ready (k:=k) F Q mask base rows) :=
  fun {_ _} rm ri h=>h.carry (fun j lo hi _=>ri j (Or.inl (by omega))) (fun j _ _=>congrFun rm j)

def cap {c coeff inverse} (F : Family p r m H n N J c coeff inverse) :=
  128+Finset.univ.sup fun a : Fin (J+1)=>MachineScaleTraining.cost c (F.banks a)

theorem capBound {c coeff inverse U} (F : Family p r m H n N J c coeff inverse)
    (h : ∀ a : Fin (J+1),MachineScaleTraining.cost c (F.banks a)≤U) : cap F≤128+U :=
  Nat.add_le_add_left (Finset.sup_le (fun a _=>h a)) 128

theorem single {d obs c coeff inverse} (xs : List Bool) (tape : Tape d obs) (F : Family p r m H n N J c coeff inverse)
    (Q : Rotation p) (shape : r+r+m≤p) (mask : PhysicalMask.Mask m H) (base : ℝ) (hp : 0<base)
    (rows : GridTraining.Tape (PhysicalViews.Row k p r) n N) (clip : 0≤c.clip) :
    MachineGridBankLoop.Single (xs:=xs) tape (model Q shape mask base hp c rows J) (Ready F Q mask base rows)
      MachineGridSavedScale.code (cap F) coeff inverse := by
  intro a s ok setup idx cp ip
  let u := assigned s MachineGridSavedScale.save
  have ready : Ready F Q mask base rows u := ok.carry
    (fun z _ hi _=>MachineGridSavedScale.saveInt s (Or.inl (by omega))) (fun _ _ _=>rfl)
  have pc : u.ints 2005=(F.stage a).C := (MachineGridSavedScale.saveInt s (Or.inr (by decide))).trans (cp.trans (F.dest a).symm)
  have pi : u.ints 2006=(F.row a).inv := (MachineGridSavedScale.saveInt s (Or.inr (by decide))).trans (ip.trans (F.lookup a).symm)
  obtain ⟨v,f,hv,bound,mat,_,fr⟩ := MachineScaleTraining.execute xs tape u (F.row a) (F.stage a) c (F.banks a)
    mask Q shape base a rows (ready.row a) (ready.stage a) (ready.rx a) (ready.rg a) pi pc ready.nreg
    (F.memory a) (ready.inputs a) (ready.clip a) (ready.invN a) (ready.threshold a) clip
  let t := assigned v MachineGridSavedScale.restore
  have tr : t.reals=v.reals := (assignedData MachineGridSavedScale.restore v).1
  have persistent (z : ℕ) (pz : Persistent z) (avoid : z<1950 ∨ 1957<z) : t.ints z=s.ints z :=
    (MachineGridSavedScale.restoreInt _ (by unfold Persistent at pz; omega)).trans
      ((fr.reg z pz).trans (MachineGridSavedScale.saveInt s avoid))
  have equiv (j : ℕ) (lo : 30≤j) (hi : j<F.guard) : t.reals j=s.reals j :=
    (congrFun tr j).trans (fr.real j ((F.banks a).low lo (by rwa [F.first a])))
  have res := ok.carry (fun z _ hi pr=>persistent z pr (Or.inl (by omega))) equiv
  have total := (assignmentsExec xs tape MachineGridSavedScale.save s).seq (hv.seq (assignmentsExec xs tape MachineGridSavedScale.restore v))
  refine ⟨t,_,total,?_,res,?_,?_,?_,⟨fr.samples,fr.coins,fr.output,fr.inputPos⟩⟩
  · have b : MachineScaleTraining.cost c (F.banks a)≤Finset.univ.sup fun i : Fin (J+1)=>MachineScaleTraining.cost c (F.banks i) :=
      Finset.le_sup (f:=fun i : Fin (J+1)=>MachineScaleTraining.cost c (F.banks i)) (Finset.mem_univ a)
    change 64+(f+64)≤_; unfold cap; omega
  · change Matrices t (coeff+a.val*MachineScoreGrid.stride (c.width+1) r n) (trained c _)
    rw [←F.dest a]; exact MachineTrainingBatch.matAt (fun j _ _=>congrFun tr j) mat
  · intro j lo safe
    have protect := MachineGridSingleFrame.guardedCell (F.banks a) coeff (inverse+(J+1))
      (by rw [F.first]; exact F.before) (F.scratch a) (F.apart a) (F.top a) lo
    apply (congrFun tr j).trans (fr.real j (protect ?_))
    simpa only [F.dest a] using safe
  · intro j h
    by_cases low : j<7 ∨ j=379
    · exact MachineGridSavedScale.restoreLow s v (fun z lo hi=>fr.reg z (by unfold Persistent; omega)) low
    have zz : (1024≤j ∧ j<1250) ∨ 2000≤j := by unfold fixed outside at h; omega
    exact persistent j (by unfold Persistent; omega) (by omega)

end SeparatedGMM.MachineGridOneScale
