import SeparatedGMM.MachineFloorLog
import SeparatedGMM.MachineRankOps
import SeparatedGMM.PhaseBudget

/-! Compile the public degree, exact rank cap and Jacobi sweep count. -/
namespace SeparatedGMM.MachineRankSchedule
open Machine MachineCompiler MachineInput MachineNatural MachinePublicNat MachineRankOps
open MachineBasinNearest (Atom block runBlock blockExec)

def degrees : List Op := [.lit 1220 (TrainingSchedule.degreeConstant 1),.times 1220 1220 1030,
  .plus 1220 1219,.dec 1220,.quot 1222 1220 1219,.cp 1223 1042,.plus 1223 1042]
def finish : List Op := [.lit 1225 2,.times 1230 1 1,.times 1230 1230 1224,
  .times 1230 1230 1225,.inc 1230,.inc 1230,.lit 1225 (TrainingSchedule.sweepExponent PhaseBudget.aspect 1),
  .times 1231 1030 1225]

def code := Stmt.seq (copyI 824 1031) (.seq (divide 1024 824) (.seq MachineFloorLog.code
  (.seq (MachineRankOps.code degrees) (.seq MachineRankBinomial.code (.seq (copyI 1224 819) (MachineRankOps.code finish))))))

def clean (i : ℕ) := (i<810 ∨ 828 < i) ∧ (i<1219 ∨ 1231 < i)

def inputCost (p den : ℕ) := (32*(den+p)+120)*(p+1)+64

def degreeValue (n l : ℕ) := RankCost.degree (TrainingSchedule.degreeConstant 1) n l
def sweepValue (n : ℕ) := TrainingSchedule.sweepExponent PhaseBudget.aspect 1*n

def degreeCost (n r h : ℕ) := MachineRankOps.cost
  (fun j => if j=1030 then n else if j=1042 then r else if j=1219 then h else 0) degrees
def finishCost (n k F : ℕ) := MachineRankOps.cost
  (fun j => if j=1030 then n else if j=1 then k else if j=1224 then F else 0) finish

def cap (p k n den r : ℕ) :=
  let h := Nat.log 2 (p/den)
  let l := degreeValue n h
  let D := r+r
  let F := MachineRankBinomial.value D l
  16 + inputCost p den + MachineFloorLog.cap (p/den) + degreeCost n r h + MachineRankBinomial.cap D l + finishCost n k F

theorem execute {d l} (xs : List Bool) (tape : Tape d l) (s : State) (p k n den r : ℕ)
    (dim : s.ints 1024=p) (nk : s.ints 1=k) (depth : s.ints 1030=n) (denom : s.ints 1031=den) (rr : s.ints 1042=r) :
    let h := Nat.log 2 (p/den)
    ∃ t c, Executes xs tape code s t c ∧ c≤cap p k n den r ∧
      t.ints 1230=TrainingSchedule.width n h r k 1 ∧ t.ints 1231=sweepValue n ∧
      t.ints 1219=h ∧ t.ints 1222=degreeValue n h ∧ (∀ j,clean j → t.ints j=s.ints j) ∧ SameData s t := by
  intro h
  let v := setI s 824 (s.ints 1031)
  have ev : Executes xs tape (copyI 824 1031) s v 8 := .prim rfl
  obtain ⟨a,ca,ea,ac,aq,_,ai,ad⟩ := divExec xs tape 1024 824 (by decide) v
  have va : v.ints 1024=p := dim
  have vb : v.ints 824=den := denom
  rw [va,vb] at aq ac
  obtain ⟨b,cb,eb,bc,bh,bi,bd⟩ := MachineFloorLog.execute xs tape a (p/den) aq
  have bs (j : ℕ) (rg : j<810 ∨ 828<j) (ne : j≠1219) : b.ints j=s.ints j := by
    simpa [v,setI,write,show j≠824 by omega] using
      (bi j rg ne).trans (ai j (by omega) (by omega) (by omega) (by omega))
  have n₁ := (bs 1030 (by omega) (by omega)).trans depth
  have r₁ := (bs 1042 (by omega) (by omega)).trans rr
  have bH : b.ints 1219=h := bh
  obtain ⟨g,cg,eg,gc,gv,gd⟩ := MachineRankOps.execute xs tape b degrees (by decide)
  have ge : g.ints 1222=degreeValue n h := by
    simpa [degreeValue,RankCost.degree,degrees,val,Op.assign,Op.dst,Op.val,write,n₁,bH] using gv 1222 (by decide)
  have gD : g.ints 1223=r+r := by simpa [degrees,val,Op.assign,Op.dst,Op.val,write,r₁] using gv 1223 (by decide)
  have gb : cg≤degreeCost n r h := by
    simpa [degreeCost,degrees,cost,Op.assign,Op.dst,Op.val,Op.cost,write,n₁,r₁,bH] using gc
  have gK (j : ℕ) (hj : j<810 ∨ 828<j) (h0 : j≠1220) (h2 : j≠1222) (h3 : j≠1223) : g.ints j=b.ints j := by
    simpa [degrees,val,Op.assign,Op.dst,write,h0,h2,h3] using gv j (by unfold safe;omega)
  let L := degreeValue n h
  let D := r+r
  let F := MachineRankBinomial.value D L
  obtain ⟨w,cw,ew,wc,wf⟩ := MachineRankBinomial.execute xs tape g ge gD
  let y := setI w 1224 (w.ints 819)
  have ey : Executes xs tape (copyI 1224 819) w y 8 := .prim rfl
  have yF : y.ints 1224=F := wf.bin
  have yK (j : ℕ) (hj : j<810 ∨ 828<j) (h0 : j≠1220) (h2 : j≠1222) (h3 : j≠1223) (h4 : j≠1224) :
      y.ints j=b.ints j := by
    simpa [y,setI,write,h4] using (wf.stable j (by omega)).trans (gK j hj h0 h2 h3)
  have y1 := (yK 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    ((bs 1 (by omega) (by omega)).trans nk)
  have yN := (yK 1030 (by omega) (by omega) (by omega) (by omega) (by omega)).trans n₁
  obtain ⟨t,ct,et,tc,tv,td⟩ := MachineRankOps.execute xs tape y finish (by decide)
  have tK (j : ℕ) (hj : j<810 ∨ 828<j) (h1 : j≠1225) (h2 : j≠1230) (h3 : j≠1231) : t.ints j=y.ints j := by
    simpa [finish,val,Op.assign,Op.dst,write,h1,h2,h3] using tv j (by unfold safe;omega)
  have tb : ct≤finishCost n k F := by
    simpa [finishCost,finish,cost,Op.cost,Op.assign,Op.dst,Op.val,write,y1,yN,yF] using tc
  refine ⟨t,_,ev.seq (ea.seq (eb.seq (eg.seq (ew.seq (ey.seq et))))),?_,?_,?_,?_,?_,?_,ad.trans (bd.trans (gd.trans (wf.data.trans td)))⟩
  · dsimp only [cap,inputCost];dsimp only [F,D,L,h] at *;omega
  · simpa [finish,val,Op.assign,Op.dst,Op.val,write,y1,yF,F,D,L,degreeValue,TrainingSchedule.width,
      RankCost.rankCap,MachineRankBinomial.value,pow_two,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using tv 1230 (by decide)
  · simpa [finish,val,Op.assign,Op.dst,Op.val,write,yN,sweepValue,Nat.mul_comm] using tv 1231 (by decide)
  · exact (tK _ (by omega) (by omega) (by omega) (by omega)).trans
      ((yK _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans bH)
  · exact (tK _ (by omega) (by omega) (by omega) (by omega)).trans ((wf.stable 1222 (by omega)).trans ge)
  · intro j hj;obtain ⟨rg,other⟩ := hj
    exact (tK j rg (by omega) (by omega) (by omega)).trans
      ((yK j rg (by omega) (by omega) (by omega) (by omega)).trans (bs j rg (by omega)))

end SeparatedGMM.MachineRankSchedule
