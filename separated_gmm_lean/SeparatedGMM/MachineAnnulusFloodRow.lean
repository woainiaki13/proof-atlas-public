import SeparatedGMM.MachineAnnulusNode
import SeparatedGMM.LowInitializer

/-! One row of a synchronous graph reachability update, sharing the closed-ball
scan with the rejection test. An independent output buffer preserves the old
mask until all vertices have been processed. -/
namespace SeparatedGMM.MachineAnnulusFloodRow
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineAnnulusScan
open MachineAnnulusWitness
open scoped BigOperators

noncomputable def grow {m} (D : Fin m → Fin m → ℝ) (r : ℝ) (U : Finset (Fin m)) :=
  U ∪ Finset.univ.filter (fun i => ∃ j∈U, D i j≤r)

theorem grow_flood {m E} [PseudoMetricSpace E] (X : Fin m → E) (r : ℝ) (x : Fin m) (j : ℕ) :
    let D := fun i k=>dist (X i) (X k)
    grow D r (PhaseRecovery.flood (LowInitializer.graph X r) x j) =
    PhaseRecovery.flood (LowInitializer.graph X r) x (j+1) := by
  ext i
  simp only [grow,PhaseRecovery.flood,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (h|⟨k,hk,near⟩)
    · exact Or.inl h
    · by_cases eq : i=k
      · exact Or.inl (eq ▸ hk)
      · exact Or.inr ⟨k,hk,eq,near⟩
  · rintro (h|⟨k,hk,_,near⟩); exacts [Or.inl h,Or.inr ⟨k,hk,near⟩]

def prep : List Assignment := [.copy 341 367,.copy 343 342,.copy 347 356]
def setMember := Stmt.branch (.le 345 350) (.prim (.copy 371 370) rfl) (.prim (.literal 371 1) rfl)
def advance : List Assignment := [.inc 370,.inc 371]
def block := Stmt.seq (assignments prep) (.seq (.prim (.literal 345 0) rfl)
  (.seq scan (.seq setMember (assignments advance))))

structure Data {m} (s : State) (r : ℝ) (U : Finset (Fin m)) : Prop where
  count : s.ints 356=m
  old : 8≤s.ints 367
  threshold : 8≤s.ints 342
  z : s.ints 350=4
  a : s.ints 344=0
  b : s.ints 345=1
  c : s.ints 346=2
  radius : realReg s 342=r
  zero : s.reals 4=0
  mask : ∀ i : Fin m, s.reals (s.ints 367+i)=MachineAnnulusWitness.mask U i

structure Frame (s t : State) (m : ℕ) : Prop extends MachineAnnulusScan.IO s t where
  row : t.ints 340=s.ints 340+m
  old : t.ints 370=s.ints 370+1
  dest : t.ints 371=s.ints 371+1
  integers : ∀ j, j∉([340,341,343,347,370,371]:List ℕ) → t.ints j=s.ints j
  memory : ∀ j, 3≤j → j≠s.ints 371 → t.reals j=s.reals j

private theorem setMemberExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) :
    ∃ c, Executes xs tape setMember s (setR s 371 (if realReg s 345≤realReg s 350 then realReg s 370 else 1)) c ∧ c≤24 := by
  by_cases h : realReg s 345≤realReg s 350
  · rw [if_pos h]; exact ⟨16,.yes (g:=.le 345 350) (s:=s) h (.prim rfl),by decide⟩
  · rw [if_neg h]
    have one : Executes xs tape (.prim (.literal 371 1) rfl) s (setR s 371 1) 8 := by
      apply Executes.prim; simp [step,place,setR]
    exact ⟨24,.no (g:=.le 345 350) (s:=s) h one,by decide⟩

theorem blockExec {d n m} (xs : List Bool) (tape : Tape d n) (s : State)
    (D : Fin m → Fin m → ℝ) (r : ℝ) (U : Finset (Fin m)) (i : Fin m) (h : Data s r U)
    (rp : 8≤s.ints 340) (op : 8≤s.ints 370) (_np : 8≤s.ints 371)
    (row : ∀ j : Fin m, s.reals (s.ints 340+j)=D i j) (mem : realReg s 370=mask U i) :
    ∃ t c, Executes xs tape block s t c ∧ c≤80*m+80 ∧
      t.reals (s.ints 371)=mask (grow D r U) i ∧ Frame s t m := by
  let a := assigned s prep
  let b := setR a 345 0
  have hb : Executes xs tape (.prim (.literal 345 0) rfl) a b 8 := by
    apply Executes.prim; simp [b,step,place,setR]
  have bi (j : ℕ) (hj : j∉([341,343,347]:List ℕ)) : b.ints j=s.ints j := by
    simp at hj; obtain ⟨p,q,rr⟩ := hj
    simp [b,a,prep,assigned,Assignment.act,setR,setI,write,p,q,rr]
  have b1 : b.reals 1=0 := by change write s.reals (s.ints 345) 0 1=_; simp [write,h.b]
  have keep (j : ℕ) (hj : 3≤j) : b.reals j=s.reals j := by
    change write s.reals (s.ints 345) 0 j=_; simp [write,h.b,show j≠1 by omega]
  have l : Layout b := ⟨by exact (by decide : 3≤8).trans rp, (by decide : 3≤8).trans h.old,
    (by decide : 3≤8).trans h.threshold,(by decide : 3≤8).trans h.threshold,h.a,h.b,h.c⟩
  obtain ⟨e,run,fe,_,_,ballCount,_⟩ := scanExec xs tape m b l h.count
  have ptr (j : ℕ) (hj : j∉([340,341,343,347]:List ℕ)) : e.ints j=s.ints j := by
    simp at hj
    exact (fe.ints _ hj.1 hj.2.1 hj.2.2.2).trans (bi j (by simp [hj]))
  have er (j : ℕ) (hj : 3≤j) := (fe.memory j hj).trans (keep j hj)
  have bt (j : Fin m) : term b j =mask U j := by
    change b.reals (s.ints 367+j)=_
    rw [keep _ ((by decide : 3≤8).trans (h.old.trans (Nat.le_add_right ..))),h.mask]
  have bd (j : Fin m) : b.reals (b.ints 340+j)=D i j := by
    rw [bi _ (by decide),keep _ ((by decide : 3≤8).trans (rp.trans (Nat.le_add_right ..))),row]
  have br : realReg b 342=r := by
    simp [realReg,bi 342 (by decide),keep _ ((by decide : 3≤8).trans h.threshold),←h.radius]
  have e1 : realReg e 345=((U.filter (fun j=>D i j≤r)).card:ℝ) := by
    change e.reals (e.ints 345)=_
    rw [ptr 345 (by decide),h.b]; simpa [b1,ball,bd,br,bt,filterSum] using ballCount
  have e4 : realReg e 350=0 := by simp [realReg,ptr 350 (by decide),h.z,er _ (by decide : 3≤4),h.zero]
  have e370 : realReg e 370=mask U i := by simpa [realReg,ptr 370 (by decide),er _ ((by decide : 3≤8).trans op)] using mem
  let f := setR e 371 (if realReg e 345≤realReg e 350 then realReg e 370 else 1)
  obtain ⟨c,put,cap⟩ := setMemberExec xs tape e
  let t := assigned f advance
  have flag : t.reals (s.ints 371)=mask (grow D r U) i := by
    change write e.reals (e.ints 371) _ (s.ints 371)=_
    rw [ptr _ (by decide),e1,e4,e370]
    by_cases ex : ∃ j∈U, D i j≤r
    · have pos : 0<(U.filter (fun j=>D i j≤r)).card := Finset.card_pos.mpr (by
        obtain ⟨j,mj,dj⟩ := ex; exact ⟨j,Finset.mem_filter.mpr ⟨mj,dj⟩⟩)
      have p : 0<((U.filter (fun j=>D i j≤r)).card:ℝ) := by exact_mod_cast pos
      simp [write,not_le_of_gt p,mask,grow,ex]
    · have emp : U.filter (fun j=>D i j≤r)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro j hj
        exact ex ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
      simp [write,emp,mask,grow,ex]
  have ie (j : ℕ) (hj : j≠370) (hk : j≠371) : t.ints j=e.ints j := by
    simp [t,advance,assigned,Assignment.act,setI,write,f,setR,hj,hk]
  have ex := (assignmentsExec xs tape prep s).seq (hb.seq (run.seq (put.seq (assignmentsExec xs tape advance f))))
  refine ⟨t,24+(8+((80*m+8)+(c+16))),ex,by omega,flag,⟨⟨fe.samples,fe.coins,fe.inputPos,fe.output⟩,?_,?_,?_,?_,?_⟩⟩
  · rw [ie 340 (by decide) (by decide),fe.row,bi _ (by decide)]
  · change e.ints 370+1=s.ints 370+1; rw [ptr 370 (by decide)]
  · change e.ints 371+1=s.ints 371+1; rw [ptr 371 (by decide)]
  · intro j hj; simp at hj; rw [ie j (by tauto) (by tauto),ptr j (by simp; tauto)]
  · intro j hj ne; change write e.reals (e.ints 371) _ j=_
    simp [write,ptr 371 (by decide),ne,er j hj]

end SeparatedGMM.MachineAnnulusFloodRow
