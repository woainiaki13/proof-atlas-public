import SeparatedGMM.MachineJointResources
import SeparatedGMM.MachineHighResources
import SeparatedGMM.MachineOuterSource
import SeparatedGMM.InitializerResources

/-! A uniform operation and sample budget in the five public parameters for
the actual fixed outer regulator, optional high-dimensional setup, normal
simulation and prefix observation load. -/
noncomputable section
namespace SeparatedGMM.MachineOuterResources
open MachineJointResources MachineSchedule MachinePublicTape ProjectedCoarse

structure Input where
  d : ℕ
  k : ℕ
  s : ℕ
  R : ℕ
  t : ℕ
  hk : 3≤k
  ks : k≤s
  hr : 1≤R
  ht : 3≤t

def size (x : Input) := x.d+x.k+x.s+x.R+x.t
def gauge : Gauge Input := ⟨size,fun x=>by have:=x.hk;unfold size;omega⟩
abbrev Poly := Bounded gauge
def p (x : Input) := min x.d x.k
def z (x : Input) := ProjectedCoarse.z x.s x.R
def last (x : Input) :=
  if h : ProjectedCoarse.high (p x) x.s x.R then (ProjectedCoarse.design x.hk x.ks x.hr h).L-1 else 0
def highCost (x : Input) :=
  if h : ProjectedCoarse.high (p x) x.s x.R then
    let a := ProjectedCoarse.design x.hk x.ks x.hr h
    MachineHighSchedule.cost x.d x.k x.s x.R (p x) (z x) (a.L-1) a.J else 0

theorem dims : Poly Input.d ∧ Poly Input.k ∧ Poly Input.s ∧ Poly Input.R ∧ Poly Input.t ∧ Poly p := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Bounded.input <;> intro x <;> change _≤size x <;>
    unfold size <;> first | omega | exact (Nat.min_le_left ..).trans (by omega)

theorem prodPoly : Poly (fun x=>x.s*x.R) := dims.2.2.1.multiplication dims.2.2.2.1
theorem zPoly : Poly z := prodPoly.of_le fun x =>
  (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.lt_two_pow_self.le)

private theorem sum4 (x : Input) : x.k+x.d+x.s+x.R+1≤gauge.size x := by
  change _≤size x;unfold size;have:=x.ht;omega

theorem lastCost : Poly last ∧ Poly highCost := by
  obtain ⟨B,e,all⟩:=MachineHighResources.scheduled
  have maxle (x : Input) : max (highCost x) (last x)≤B*(gauge.size x)^e := by
    by_cases h : ProjectedCoarse.high (p x) x.s x.R
    · exact (by
        simpa only [highCost,last,dif_pos h] using
          (all x.k x.d x.s x.R x.hk x.ks x.hr h).trans (Nat.mul_le_mul_left B <| Nat.pow_le_pow_left (sum4 x) e))
    · simp [highCost,last,h]
  exact ⟨⟨B,e,fun x=>(le_max_right ..).trans (maxle x)⟩,⟨B,e,fun x=>(le_max_left ..).trans (maxle x)⟩⟩

theorem batchPoly : Poly (fun x=>PhaseBudget.batch (z x)) := by
  obtain ⟨B,e,b⟩:=MachineHighResources.batchBound
  refine ⟨B,e,fun x=>(b x.s x.R (by have:=x.hk;have:=x.ks;omega) x.hr).trans
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_left ?_ e))⟩
  exact (show x.s+x.R+1≤x.k+x.d+x.s+x.R+1 by omega).trans (sum4 x)

theorem affinePoly : Poly (fun x=>AffineSampling.sampleSize x.k x.d x.s x.R) :=
  ⟨48000000000000000,10,fun x=>(AffineSampling.sampleSizeBound ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sum4 x) 10))⟩

theorem lowPoly : Poly (fun x=>LowInitializer.sampleCount x.k (p x) x.s) := by
  refine ⟨LowInitializer.sampleConstant,32,fun x=>(LowInitializer.sampleCountBound ..).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 32))⟩
  exact (show x.k+p x+x.s+1≤x.k+x.d+x.s+x.R+1 by have q:=Nat.min_le_left x.d x.k;unfold p;omega).trans (sum4 x)

theorem depthPoly : Poly (fun x=>PhaseBudget.depth (z x)) := (Bounded.numeral 1024).multiplication zPoly
theorem panelPoly : Poly (fun x=>PhaseBudget.panel x.s (p x) (z x)) :=
  ((Bounded.numeral 8).multiplication dims.2.2.1).multiplication (dims.2.2.2.2.2.addition depthPoly)

theorem pilotPoly : Poly (fun x=>BasinInitialization.pilotSize x.k x.s (p x)) :=
  ((Bounded.numeral 2).multiplication dims.2.2.1).multiplication (((Bounded.numeral 1000000).multiplication dims.2.1).multiplication
    ((dims.2.2.2.2.2.addition dims.2.2.1).addition (Bounded.numeral 1)))

theorem headerPoly : Poly (fun x=>MachineOuterSchedule.headerCost x.k x.s x.R (p x) (z x)) := by
  obtain ⟨_,k,s,R,_,p⟩:=dims
  let B (c : ℕ) := Bounded.numeral (g:=gauge) c
  exact (((((B 32).multiplication k).addition (B 48)).addition
    ((((B 40).addition ((B 32).multiplication R)).multiplication s).addition (B 24))).addition
    ((((B 32).multiplication prodPoly).addition (B 104)).addition ((B 32).multiplication zPoly))).addition
    (((((B 40).addition ((B 32).multiplication zPoly)).multiplication (B MachineDimensionDispatch.cutoffFactor)).addition
      ((B 32).multiplication p)).addition (B 80))

theorem rawCost : Poly (fun x=>(costList MachineOuterSizes.expressions).eval
    (MachineOuterSizes.vars x.d x.k x.s x.R (p x) (z x))) := by
  apply Bounded.expression
  intro i;fin_cases i
  exacts [dims.1,dims.2.1,dims.2.2.1,dims.2.2.2.1,dims.2.2.2.2.2,zPoly]

theorem commitCost (h : Bool) : Poly (fun x=>(costList (MachineOuterCounts.counts h)).eval
    (MachineOuterCounts.highs x.k x.d x.s x.R (p x) (z x) (last x))) := by
  apply Bounded.expression
  intro i;fin_cases i
  exacts [depthPoly,panelPoly,affinePoly,lowPoly,dims.1.multiplication dims.2.2.2.2.2,
    dims.2.2.2.2.2.multiplication dims.2.2.2.2.2,(Bounded.numeral 6800).multiplication dims.2.1,batchPoly,
    dims.2.2.2.2.2.of_le (fun x=>Nat.div_le_self (p x) 4),lastCost.1]

attribute [local irreducible] ProjectedCoarse.design MachineOuterCounts.highs MachineOuterCounts.counts
  MachineHighSchedule.cost MachineOuterSizes.expressions MachineOuterSchedule.headerCost
theorem scheduled : Poly (fun x=>MachineOuterSchedule.cost x.k x.d x.s x.R x.hk x.ks x.hr) := by
  apply ((((((headerPoly.addition rawCost).addition (Bounded.numeral 16)).addition lastCost.2).addition
    (commitCost true)).addition (commitCost false)).addition (Bounded.numeral 16)).of_le
  intro x
  by_cases h : ProjectedCoarse.high (p x) x.s x.R
  · simp only [MachineOuterSchedule.cost,show min x.d x.k=p x from rfl,show ProjectedCoarse.z x.s x.R=z x from rfl,
      last,highCost,dif_pos h];omega
  · simp only [MachineOuterSchedule.cost,show min x.d x.k=p x from rfl,show ProjectedCoarse.z x.s x.R=z x from rfl,
      last,highCost,dif_neg h];omega

def prefixRaw (x : Input) := (FullInitialization.prefixLayout x.k x.d x.s x.R (stage x.k (p x) x.s x.R x.hk x.ks x.hr)).raw
def prefixScalars (x : Input) := (FullInitialization.prefixLayout x.k x.d x.s x.R (stage x.k (p x) x.s x.R x.hk x.ks x.hr)).scalars

theorem prefixCounts : Poly prefixRaw ∧ Poly prefixScalars := by
  constructor
  · refine ⟨InitializerResources.rawCoefficient,InitializerResources.deg,fun x=>?_⟩
    obtain ⟨a,_⟩ := InitializerResources.layoutBound x.k x.d x.s x.R x.hk x.ks x.hr
    change prefixRaw x+BasinInitialization.pilotSize x.k x.s (p x)≤_ at a
    exact (Nat.le_add_right ..).trans (a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sum4 x) _)))
  · refine ⟨InitializerResources.scalarCoefficient,InitializerResources.deg,fun x=>?_⟩
    obtain ⟨_,b⟩ := InitializerResources.layoutBound x.k x.d x.s x.R x.hk x.ks x.hr
    change prefixScalars x+0≤_ at b
    exact (Nat.le_add_right ..).trans (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sum4 x) _)))

theorem tape (A : ℕ) : Poly (fun x=>FullInitialization.budget A x.k x.d x.s x.R x.hk x.ks x.hr) := by
  obtain ⟨C,e,_,_,ok⟩ := InitializerResources.budgetBound A
  exact ⟨C,e,fun x=>(ok x.k x.d x.s x.R x.hk x.ks x.hr).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (sum4 x) e))⟩

theorem source (A : ℕ) : Poly (fun x=>MachineOuterSource.cost A x.k x.d x.s x.R x.t x.hk x.ks x.hr) := by
  have cp : Poly (fun x=>(costList (MachineOuterSource.shortPad A)).eval
    (MachineOuterSource.padArgs x.k x.d x.s x.R x.t (prefixRaw x) (prefixScalars x)
      (BasinInitialization.pilotSize x.k x.s (p x)))) := by
    apply Bounded.expression;intro i;fin_cases i
    exacts [dims.1,dims.2.1,dims.2.2.1,dims.2.2.2.1,dims.2.2.2.2.1,prefixCounts.1,prefixCounts.2,pilotPoly]
  have nc : Poly (fun x=>(MachineNormalGenerator.budget A).eval (MachineOuterSource.rawArgs x.k x.d x.s x.R x.t (prefixRaw x) (prefixScalars x))) := by
    apply Bounded.expression;intro i;fin_cases i
    exacts [dims.1,dims.2.1,dims.2.2.1,dims.2.2.2.1,dims.2.2.2.2.1,prefixCounts.1,prefixCounts.2]
  exact scheduled.addition (cp.addition ((nc.addition (Bounded.numeral 1000)).addition
    ((((Bounded.numeral 48).addition ((Bounded.numeral 36).multiplication dims.1)).multiplication prefixCounts.1).addition (Bounded.numeral 8))))

/-- Both the finite random-history capacity and all charged instructions of
the outer program admit the same bound in the five problem-card parameters. -/
theorem outerBound (A : ℕ) : ∃ B e : ℕ,1≤B ∧ 1≤e ∧ ∀ k d s R t (hk : 3≤k) (ks : k≤s) (hr : 1≤R), 3≤t →
    max (FullInitialization.budget A k d s R hk ks hr) (MachineOuterSource.cost A k d s R t hk ks hr) ≤ B*(d+k+s+R+t)^e := by
  obtain ⟨B,e,ok⟩ := (tape A).addition (source A)
  refine ⟨B+1,e+1,by omega,by omega,fun k d s R t hk ks hr ht=>?_⟩
  let x : Input:=⟨d,k,s,R,t,hk,ks,hr,ht⟩
  have h := ok x
  exact (show max (FullInitialization.budget A k d s R hk ks hr) (MachineOuterSource.cost A k d s R t hk ks hr) ≤
    FullInitialization.budget A k d s R hk ks hr+MachineOuterSource.cost A k d s R t hk ks hr by omega).trans
    (h.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (gauge.pos x) (by omega))))


/-- The resource estimate applies to the literal interpreter on each tape,
without conditioning on an event of large probability. -/
theorem sourceRuns (A : ℕ) (hA : 0<A) :
    ∃ B e : ℕ,1≤B ∧ 1≤e ∧ ∀ (x : Input),0<x.d → ∀ (xs : List Bool)
      (tape : Machine.Tape x.d (FullInitialization.budget A x.k x.d x.s x.R x.hk x.ks x.hr)) (s : Machine.State),
      s.ints 0=x.d → s.ints 1=x.k → s.ints 2=x.s → s.ints 3=x.R → s.ints 4=x.t → s.samples=0 → s.coins=0 →
      ∃ t c,MachineCompiler.Executes xs tape (MachineOuterSource.program A) s t c ∧
        max (FullInitialization.budget A x.k x.d x.s x.R x.hk x.ks x.hr) c≤B*(size x)^e := by
  obtain ⟨B,e,hB,he,b⟩ := outerBound A
  refine ⟨B,e,hB,he,fun x hd xs tape s rd rk rs rr rt sm cn=>?_⟩
  obtain ⟨t,c,ex,cap,_⟩ := MachineOuterSource.execute A x.hk hd x.ks x.hr hA xs tape s rd rk rs rr sm cn
  rw [rt] at cap
  exact ⟨t,c,ex,(max_le_max_left _ cap).trans (b x.k x.d x.s x.R x.t x.hk x.ks x.hr x.ht)⟩

end SeparatedGMM.MachineOuterResources
