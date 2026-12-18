import SeparatedGMM.MachinePhysicalAlign
import SeparatedGMM.MachinePilotAssembly
import SeparatedGMM.MachineUpperFrame

/-! Reserve the two public suffix lengths, then consume the padding after the
pilot, writing strictly beyond its parameter array. -/
noncomputable section
namespace SeparatedGMM.MachinePostPilot
open Machine MachineCompiler MachineInput MachineSchedule MachineNatural MachinePublicTape MachinePhysicalAlign MachineGaussianBatch

def ports : Fin 7 → Fin 1036 := ![0,1,2,3,4,5,6]
def padding (A : ℕ) : List (Expr 1036) :=
  let q : Expr 7 := .var 6
  let rt := reindex inputReg (MachineSchedule.rootCount A)
  let L := reindex inputReg MachineSchedule.rejectCount
  let bits := .times q (rt.power 2)
  let obs := .plus (.var 5) (.plus (.times (.nat 68000) (.var 1)) (.times q (.plus L L)))
  [reindex ports bits,.plus (reindex ports obs) (.var 1035)]

def reserve (A : ℕ) := compileList 1064 (padding A)

theorem reserveExec {d n} (xs : List Bool) (tape : Tape d n) (A : ℕ) (s : State) :
    let R := s.ints 3
    let k := s.ints 1
    let raw := s.ints 5
    let q := s.ints 6
    let N := s.ints 1035
    ∃ t, Executes xs tape (reserve A) s t ((costList (padding A)).eval (fun i => s.ints i)) ∧
      t.ints 1064=MachineStagedInput.B A k R q ∧ t.ints 1065=MachineStagedInput.O k q+raw+N ∧
      (∀ j<1064,t.ints j=s.ints j) ∧ SameData s t := by
  intro R k raw q N
  obtain ⟨t,ex,vals,low,data_⟩ := compileListExec xs tape (padding A) 1064 (by decide) (fun i => s.ints i) s (fun _ => rfl)
  refine ⟨t,ex,?_,?_,low,data_⟩
  · have h := vals (show Fin (padding A).length from (0 : Fin 2))
    simpa [padding,Expr.eval,ports,MachineStagedInput.B,TapeLayout.nBits,inputReg,k,R,q] using h
  · have h := vals (show Fin (padding A).length from (1 : Fin 2))
    simp [padding,Expr.eval,ports,inputReg] at h
    rw [h]; dsimp only [MachineStagedInput.O,TapeLayout.nObs,k,raw,q,N]; ring

def args : List Assignment := [.copy 801 1064,.copy 802 1065,.copy 803 9]
def program := Stmt.seq (assignments args) (.seq (add 803 8 805) (.seq dummySamples dummyBits))

def cost (d bits other words : ℕ) := 24+((32*words+16)+(((32+4*d)*bits+8)+(32*other+8)))

theorem run {d n} (xs : List Bool) (tape : Tape d n) (s : State) (k : ℕ) (q : Parameters k d)
    (value : MachineBasinFit.Result s (s.ints 9) q) (len : s.ints 8=k*(d+2))
    (sc : s.samples+s.ints 1064≤n) (bc : s.coins+s.ints 1065≤n) :
    ∃ t, Executes xs tape program s t (cost d (s.ints 1064) (s.ints 1065) (s.ints 8)) ∧
      MachineBasinFit.Result t (t.ints 9) q ∧ (∀ j<801,t.ints j=s.ints j) ∧
      t.samples=s.samples+s.ints 1064 ∧ t.coins=s.coins+s.ints 1065 ∧
      t.outputRev=s.outputRev ∧ t.inputPos=s.inputPos := by
  let u := assigned s args
  have eu := assignmentsExec xs tape args s
  have u8 : u.ints 8=s.ints 8 := rfl
  have ua : u.ints 803=s.ints 9 := rfl
  have ub : u.ints 801=s.ints 1064 := rfl
  have uc : u.ints 802=s.ints 1065 := rfl
  obtain ⟨v,ev,ptr,vi,vd⟩ := addExec xs tape 803 8 805 u (by decide)
  rw [ua,u8] at ptr
  have vs : v.samples=s.samples := vd.2.2.1
  have vc : v.coins=s.coins := vd.2.2.2.1
  obtain ⟨w,ew,wr,wi,ws,wc,wo,wp⟩ := skipSamples xs tape (s.ints 1064) v
    ((vi _ (by decide) (by decide)).trans ub) (by omega)
  obtain ⟨t,et,tr,ti,ts,tc,to_,tp⟩ := skipCoins xs tape (s.ints 1065) w
    ((wi _ (by decide)).trans ((vi _ (by decide) (by decide)).trans uc)) (by omega)
  have below (j : ℕ) (h : j<801) : t.ints j=s.ints j := by
    rw [ti j (by omega) (by omega),wi j (by omega),vi j (by omega) (by omega)]
    simp [u,args,assigned,Assignment.act,setI,write,show j≠801 by omega,show j≠802 by omega,show j≠803 by omega]
  have cell (j) (h : j<s.ints 9+s.ints 8) : t.reals j=s.reals j := by
    rw [tr,wr j (ptr ▸ h),vd.1]; rfl
  have atIdx (i : Fin k) (j : ℕ) (le : j<d+2) : s.ints 9+i.val*(d+2)+j<s.ints 9+s.ints 8 := by
    have b := Nat.mul_le_mul_right (d+2) i.isLt
    rw [Nat.succ_mul] at b; rw [len]; omega
  refine ⟨t,eu.seq (ev.seq (ew.seq et)),?_,below,by omega,by omega,to_.trans (wo.trans vd.2.2.2.2),tp.trans (wp.trans vd.2.1)⟩
  rw [below 9 (by decide)]
  constructor
  · intro i; rw [cell _ (by simpa using atIdx i 0 (by omega))]; exact value.weight i
  · intro i j; rw [cell _ (by simpa only [Nat.add_assoc] using atIdx i (1+j.val) (by omega))]; exact value.center i j
  · intro i; rw [cell _ (by simpa only [Nat.add_assoc] using atIdx i (1+d) (by omega))]; exact value.scale i

theorem reserveSurvivesPilot {d n : ℕ} {xs : List Bool} {tape : Tape d n} {s t : State} {c : ℕ}
    (h : Executes xs tape MachineBasinPilot.program s t c) : t.ints 1064=s.ints 1064 ∧ t.ints 1065=s.ints 1065 := by
  have test : MachineUpperFrame.privateBelow 1024 MachineBasinPilot.program := by decide
  exact ⟨MachineUpperFrame.keep h test (by decide), MachineUpperFrame.keep h test (by decide)⟩

end SeparatedGMM.MachinePostPilot
