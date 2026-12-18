import SeparatedGMM.MachineTensorColumn
import SeparatedGMM.TensorPacked
import SeparatedGMM.MachineTapeLayout

/-! Write all coordinates of a Jacobi layer into consecutive real/imaginary
slots. Coefficient, signal and previous-level arrays are read-only. -/
noncomputable section
namespace SeparatedGMM.MachineTensorLayer
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorCell MachineTensorRow

def load : List Assignment := [.copy 52 83,.copy 53 83,.inc 53,.copy 57 82]
def advance : List Assignment := [.inc 62,.inc 62,.inc 63,.inc 63]
def init := Stmt.seq (assignments load) (.seq (.prim (.literal 60 0) rfl) (.prim (.literal 61 0) rfl))
def store := Stmt.seq (.prim (.copy 62 60) rfl) (.seq (.prim (.copy 63 61) rfl) (assignments advance))
def body := Stmt.seq init (.seq MachineTensorColumn.column store)
def layer := countdown 58 body

structure Layout (s : State) (K r W P C O : ℕ) : Prop where
  accR : s.ints 60=0
  accI : s.ints 61=1
  Kreg : s.ints 80=K
  prev : s.ints 81=P
  signalCount : s.ints 82=r
  signal : s.ints 83=W
  coeff : s.ints 50=C
  coeffI : s.ints 51=C+1
  dst : s.ints 62=O
  dstI : s.ints 63=O+1

structure Frame (s t : State) (O count : ℕ) : Prop where
  regs : ∀ j, j<100 → (j<50 ∨ 58<j) → j≠62 → j≠63 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → (j<O ∨ O+2*count≤j) → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem Frame.atCell {s t : State} {O m} (fr : Frame s t O m) (j : ℕ) (lo : 30≤j)
    (out : j+1<O ∨ O+2*m≤j) : atCell t j=atCell s j := by
  simp [MachineTensorRow.atCell,fr.reals j lo (by omega),fr.reals (j+1) (by omega) (by omega)]

def entry (s : State) (K r W P C b : ℕ) := ∑ i : Fin r, ∑ j : Fin K,
  cell s C ((b*r+i)*K+j)*(cell s W i*cell s P j)

def colCost (K r : ℕ) := ((cost+88)*K+96)*r+104

theorem runOne {d n} (xs : List Bool) (tape : Tape d n) (s : State) (K r W P C O : ℕ)
    (lay : Layout s K r W P C O) (wLo : 30≤W) (pLo : 30≤P) (cLo : 30≤C) (oLo : 30≤O) :
    ∃ t, Executes xs tape body s t (colCost K r) ∧ Layout t K r W P (C+2*(r*K)) (O+2) ∧
      Frame s t O 1 ∧ t.ints 58=s.ints 58 ∧ atCell t O=entry s K r W P C 0 := by
  let a := assigned s load
  let b := setR a 60 0
  let v := setR b 61 0
  have all (j : ℕ) (h : j≠52) (i : j≠53) (k : j≠57) : v.ints j=s.ints j := by
    simp [v,b,a,setR,assigned,load,Assignment.act,setI,write,h,i,k]
  have v52 : v.ints 52=W := lay.signal
  have v57 : v.ints 57=r := lay.signalCount
  have v60 := (all 60 (by decide) (by decide) (by decide)).trans lay.accR
  have v61 := (all 61 (by decide) (by decide) (by decide)).trans lay.accI
  have ac : a.ints 60=0 := v60
  have ac' : a.ints 61=1 := v61
  have hz : Executes xs tape (.prim (.literal 60 0) rfl) a b 8 := by apply Executes.prim; simp [b,Machine.step,place,setR]
  have hz' : Executes xs tape (.prim (.literal 61 0) rfl) b v 8 := by apply Executes.prim; simp [v,Machine.step,place,setR]
  have vc : MachineTensorColumn.Layout v K := by
    refine ⟨v60,v61,(all 80 (by decide) (by decide) (by decide)).trans lay.Kreg,?_,?_,?_,?_,?_⟩
    · simpa [all,lay.prev] using pLo
    · simpa [all,lay.coeff] using cLo
    · rwa [v52]
    · simp [all,lay.coeffI,lay.coeff]
    · rfl
  obtain ⟨u,run,uc,moved,_,sum⟩ := MachineTensorColumn.runColumn xs tape K r v vc v57
  have stable (j : ℕ) (hi : j<100) (out : j<50 ∨ 57<j) : u.ints j=s.ints j :=
    (moved.regs j hi out).trans (all j (by omega) (by omega) (by omega))
  have u62 := (stable 62 (by decide) (by decide)).trans lay.dst
  have u63 := (stable 63 (by decide) (by decide)).trans lay.dstI
  let x := setR u 62 (realReg u 60)
  let y := setR x 63 (realReg x 61)
  let t := assigned y advance
  have hw : Executes xs tape (.prim (.copy 62 60) rfl) u x 8 := .prim rfl
  have hw' : Executes xs tape (.prim (.copy 63 61) rfl) x y 8 := .prim rfl
  have ti (j : ℕ) (h : j≠62) (h' : j≠63) : t.ints j=u.ints j := by
    simp [t,y,x,assigned,advance,Assignment.act,setI,setR,write,h,h']
  have ti' (j : ℕ) (hi : j<100) (out : j<50 ∨ 57<j) (h : j≠62) (h' : j≠63) :=
    (ti j h h').trans (stable j hi out)
  have t50 : t.ints 50=C+2*(r*K) := by rw [ti 50 (by decide) (by decide),moved.coefficients,all _ (by decide) (by decide) (by decide),lay.coeff]
  have tptr : Layout t K r W P (C+2*(r*K)) (O+2) := by
    refine ⟨(ti' _ (by decide) (by decide) (by decide) (by decide)).trans lay.accR,
      (ti' _ (by decide) (by decide) (by decide) (by decide)).trans lay.accI,
      (ti' _ (by decide) (by decide) (by decide) (by decide)).trans lay.Kreg,
      (ti' _ (by decide) (by decide) (by decide) (by decide)).trans lay.prev,
      (ti' _ (by decide) (by decide) (by decide) (by decide)).trans lay.signalCount,
      (ti' _ (by decide) (by decide) (by decide) (by decide)).trans lay.signal,t50,?_,?_,?_⟩
    · rw [ti 51 (by decide) (by decide),uc.coeffI,←ti 50 (by decide) (by decide),t50]
    · simp [t,y,x,setR,assigned,advance,Assignment.act,setI,write,u62]
    · simp [t,y,x,setR,assigned,advance,Assignment.act,setI,write,u63]
  have backing (j : ℕ) (hj : 30≤j) : v.reals j=s.reals j := by
    change write b.reals (a.ints 61) _ j=_
    simp [b,setR,write,ac,ac',show j≠0 by omega,show j≠1 by omega]; rfl
  have readCell (j : ℕ) (hj : 30≤j) : atCell v j=atCell s j := by
    simp [atCell,backing _ hj,backing _ (by omega : 30≤j+1)]
  have tr (j : ℕ) (hj : 30≤j) (outside : j<O ∨ O+2≤j) : t.reals j=s.reals j := by
    change write x.reals (u.ints 63) _ j=_
    simp [x,setR,write,u62,u63,show j≠O by omega,show j≠O+1 by omega,moved.reals j hj,backing j hj]
  have zero : atCell v 0=0 := by simp [atCell,v,b,setR,write,ac,ac']; rfl
  have written : atCell t O=atCell u 0 := by
    apply Complex.ext
    · change write x.reals (u.ints 63) _ O=_
      simp [x,setR,realReg,write,u62,u63,uc.accR,atCell]
    · change write x.reals (u.ints 63) _ (O+1)=_
      simp [x,setR,realReg,write,u62,u63,uc.accI,atCell,show 1≠O by omega]
  refine ⟨t,?_,tptr,⟨fun j hi out h h'=>ti' j hi (by omega) h h',tr,moved.samples,moved.coins,moved.output⟩,
    ti' 58 (by decide) (by decide) (by decide) (by decide),?_⟩
  · convert ((assignmentsExec xs tape load s).seq (hz.seq hz')).seq (run.seq (hw.seq (hw'.seq (assignmentsExec xs tape advance y)))) using 1
    unfold colCost; change _=8*4+(8+8)+(_+(8+(8+8*4))); omega
  · rw [written,sum,zero,zero_add]
    unfold entry MachineTensorColumn.term cell
    simp only [Nat.zero_mul,Nat.zero_add,all 50 (by decide) (by decide) (by decide),lay.coeff,v52,
      all 81 (by decide) (by decide) (by decide),lay.prev]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [readCell _ (by omega),readCell _ (by omega),readCell _ (by omega)]

private theorem linIdx {m r K : ℕ} (b : Fin m) (i : Fin r) (j : Fin K) : ((b:ℕ)*r+i)*K+j<m*r*K :=
  MachineTapeLayout.indexBound (⟨_,MachineTapeLayout.indexBound b i⟩ : Fin (m*r)) j

theorem runLayer {d n} (xs : List Bool) (tape : Tape d n) (K r W P : ℕ)
    (wLo : 30≤W) (pLo : 30≤P) (m C O : ℕ) (s : State) (lay : Layout s K r W P C O)
    (cnt : s.ints 58=m) (cLo : 30≤C) (oLo : 30≤O)
    (safeW : W+2*r≤O) (safeP : P+2*K≤O) (safeC : C+2*(m*r*K)≤O) :
    ∃ t, Executes xs tape layer s t ((colCost K r+24)*m+8) ∧
      Layout t K r W P (C+2*(m*r*K)) (O+2*m) ∧ Frame s t O m ∧ t.ints 58=0 ∧
      (∀ b : Fin m, cell t O b=entry s K r W P C b) := by
  induction m generalizing C O s with
  | zero => exact ⟨s,.untilDone (g:=.zero 58) (s:=s) cnt,by simpa using lay,
      ⟨fun _ _ _ _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩,cnt,fun i=>Fin.elim0 i⟩
  | succ m ih =>
    let a := setI s 58 m
    have ai (j : ℕ) (h : j≠58) : a.ints j=s.ints j := by simp [a,setI,write,h]
    have ap : Layout a K r W P C O := by cases lay; constructor <;> simpa [ai]
    have dec_ : Executes xs tape (.prim (.dec 58) rfl) s a 8 := by apply Executes.prim; simp [a,Machine.step,place,setI,cnt]
    obtain ⟨b,step,bp,bfr,b58,bout⟩ := runOne xs tape a K r W P C O ap wLo pLo cLo oLo
    have idx : C+2*(r*K)+2*(m*r*K)=C+2*((m+1)*r*K) := by ring
    obtain ⟨t,tail,tp,tf,t58,values⟩ := ih (C+2*(r*K)) (O+2) b bp
      (by simpa [a,setI,write] using b58) (by omega) (by omega) (by omega) (by omega) (by omega)
    have nz : ¬(Guard.zero 58).holds s := by change s.ints 58≠0; omega
    refine ⟨t,?_,?_,⟨?_,?_,tf.samples.trans bfr.samples,tf.coins.trans bfr.coins,tf.output.trans bfr.output⟩,t58,?_⟩
    · convert Executes.untilIter nz (dec_.seq step) tail using 1; ring
    · simpa +arith [idx] using tp
    · intro j hi range_ h62 h63
      exact (tf.regs j hi range_ h62 h63).trans ((bfr.regs j hi range_ h62 h63).trans (ai j (by omega)))
    · intro j hj out
      exact (tf.reals j hj (by omega)).trans (bfr.reals j hj (by omega))
    · intro out
      refine Fin.cases ?_ (fun u => ?_) out
      · change atCell t O=_
        rw [tf.atCell O oLo (by omega),bout]
        rfl
      · have shifted (i : Fin r) (j : Fin K) :
            C+2*(r*K)+2*(((u:ℕ)*r+i)*K+j)=C+2*(((u.succ:ℕ)*r+i)*K+j) := by
          simp only [Fin.val_succ]; ring
        have cu := values u
        have source : entry b K r W P (C+2*(r*K)) u=entry s K r W P C u.succ := by
          unfold entry cell
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          have ci := linIdx u.succ i j
          rw [shifted,bfr.atCell _ (by omega) (Or.inl (by omega)),
            bfr.atCell _ (by omega) (Or.inl (by omega)),bfr.atCell _ (by omega) (Or.inl (by omega))]
          rfl
        simpa +arith [cell] using cu.trans source

end SeparatedGMM.MachineTensorLayer
