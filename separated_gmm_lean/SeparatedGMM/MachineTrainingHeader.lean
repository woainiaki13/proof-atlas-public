import SeparatedGMM.MachineTrainingCost
import SeparatedGMM.MachineOuterResources
import SeparatedGMM.MachineTrainingGuard

/-! Complete public prelude for the high-dimensional training branch from
the four parsed integer parameters. The low-dimensional branch skips the
training constants. -/
noncomputable section
namespace SeparatedGMM.MachineTrainingHeader
open Machine MachineCompiler MachineJointResources

def program := Stmt.seq MachineOuterSchedule.program (.branch (.zero 1028) .skip MachineTrainingConstants.code)
def work (d k S R : ℕ) (hk : 3≤k) (ks : k≤S) (hr : 1≤R) :=
  MachineOuterSchedule.cost k d S R hk ks hr +
    (if ProjectedCoarse.high (min d k) S R then MachineTrainingConstants.cap (min d k) k (ProjectedCoarse.z S R) else 0)+16

theorem schedule_eq {p k S R} (hk : 3≤k) (ks : k≤S) (hr : 1≤R) (h : ProjectedCoarse.high p S R) :
    (ProjectedCoarse.design hk ks hr h).C.c=MachineTrainingConstants.schedule p k (ProjectedCoarse.z S R) := rfl

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (k S R : ℕ)
    (hk : 3≤k) (hd : 0<d) (ks : k≤S) (hr : 1≤R) (rd : s.ints 0=d) (rk : s.ints 1=k)
    (rs : s.ints 2=S) (rR : s.ints 3=R) :
    let p := min d k
    let z := ProjectedCoarse.z S R
    let L := FullInitialization.prefixLayout k d S R (ProjectedCoarse.stage k p S R hk ks hr)
    ∃ t c, Executes xs tape program s t c ∧ c≤work d k S R hk ks hr ∧
      t.ints 5=L.raw ∧ t.ints 6=L.scalars ∧ t.ints 1024=p ∧ t.ints 1026=z ∧
      t.ints 1028=(if ProjectedCoarse.high p S R then 1 else 0) ∧
      (∀ j<5, t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev ∧
      MachineOuterSchedule.BandTable t k p S R hk ks hr ∧
      (ProjectedCoarse.high p S R → MachineTrainingConstants.Data t p k S z) := by
  intro p z L
  obtain ⟨v,c,ex,cap,raw,scalars,vp,vz,flag,inp,sam,coins,out,P,bt⟩ :=
    MachineOuterSchedule.execute xs tape s k S R hk hd ks hr rd rk rs rR
  by_cases big : ProjectedCoarse.high p S R
  · have large : ¬(Guard.zero 1028).holds v := by change v.ints 1028≠0;rw [flag,if_pos big];decide
    have prod : 2≤S*R := (show 2≤S by omega).trans (Nat.le_mul_of_pos_right S hr)
    have hz : 0<z := Nat.clog_pos (by decide) (by omega)
    obtain ⟨t,ct,et,bc,data,fr⟩ := MachineTrainingConstants.execute xs tape v hz vp ((inp 1 (by decide)).trans rk) vz
      P.n P.an (bt.r big) (bt.N big) P.T
    have keep (j : ℕ) (lo : j<7 ∨ 1024≤j ∧ j≤1044) : t.ints j=v.ints j :=
      fr.regs j (by unfold MachineRankSchedule.clean;omega) (by omega)
    refine ⟨t,_,ex.seq (.no large et),?_,(keep _ (by omega)).trans raw,(keep _ (by omega)).trans scalars,
      (keep _ (by omega)).trans vp,(keep _ (by omega)).trans vz,(keep _ (by omega)).trans flag,
      fun j hj => (keep _ (by omega)).trans (inp _ hj),fr.samples.trans sam,fr.coins.trans coins,fr.output.trans out,
      ⟨fun h => (keep _ (by omega)).trans (bt.N h),fun h => (keep _ (by omega)).trans (bt.r h),
       fun h => (keep _ (by omega)).trans (bt.last h),fun h => (keep _ (by omega)).trans (bt.grid h)⟩,fun _ => data⟩
    · unfold work;rw [if_pos big];dsimp only [z] at bc;omega
  · have zero : (Guard.zero 1028).holds v := by change v.ints 1028=0;rw [flag,if_neg big]
    refine ⟨v,_,ex.seq (.yes zero (.skip _)),?_,raw,scalars,vp,vz,flag,inp,sam,coins,out,bt,fun h => (big h).elim⟩
    unfold work;rw [if_neg big];omega

theorem polynomial : MachineOuterResources.Poly (fun x => work x.d x.k x.s x.R x.hk x.ks x.hr) := by
  obtain ⟨C,e,h⟩ := MachineTrainingCost.polynomial
  let mid (x : MachineOuterResources.Input) := if ProjectedCoarse.high (min x.d x.k) x.s x.R
    then MachineTrainingConstants.cap (min x.d x.k) x.k (ProjectedCoarse.z x.s x.R) else 0
  have prod := (Bounded.numeral (g:=MachineOuterResources.gauge) 2).multiplication MachineOuterResources.prodPoly
  have bd : MachineOuterResources.Poly mid := ((Bounded.numeral C).multiplication (prod.power e)).of_le (by
    intro x;dsimp only [mid];split
    · rename_i hi;exact h (min x.d x.k) x.k x.s x.R x.hk (Nat.min_le_right _ _) x.ks x.hr hi
    · exact Nat.zero_le _)
  exact (MachineOuterResources.scheduled.addition bd).addition (Bounded.numeral 16)

end SeparatedGMM.MachineTrainingHeader
