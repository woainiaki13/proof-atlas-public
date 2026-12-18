import SeparatedGMM.MachineAffineBatch
import SeparatedGMM.MachineSigns

/-! A rectangular transpose on runtime shapes. The input can be an affine batch
read directly from the observation tape. Both loops are fixed finite code. -/
namespace SeparatedGMM.MachineAffineTranspose
open Machine MachineCompiler MachineInput MachineOutput MachineNatural MachineSigns MachineAffineBatch

structure Streams (s t : State) : Prop where
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev
  inputPos : t.inputPos=s.inputPos

def gather := countdown 284 (.seq (.prim (.copy 286 285) rfl)
  (.seq (inc 286) (add 285 287 288)))

theorem gatherExec {d n} (xs : List Bool) (tape : Tape d n) (m stride : ℕ) (s : State)
    (cnt : s.ints 284=m) (st : s.ints 287=stride)
    (apart : ∀ i : Fin m, s.ints 285+i.val*stride<s.ints 286) :
    ∃ t, Executes xs tape gather s t ((56+32*stride)*m+8) ∧
      (∀ i : Fin m, t.reals (s.ints 286+i)=s.reals (s.ints 285+i.val*stride)) ∧
      (∀ j, j<s.ints 286 ∨ s.ints 286+m≤j → t.reals j=s.reals j) ∧
      t.ints 286=s.ints 286+m ∧
      (∀ j, j≠284 → j≠285 → j≠286 → j≠288 → t.ints j=s.ints j) ∧ Streams s t := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 284) cnt,fun i=>Fin.elim0 i,fun _ _=>rfl,rfl,
    fun _ _ _ _ _ => rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  | succ m ih =>
    let a := setI s 284 m
    let b := setR a 286 (realReg a 285)
    let c := setI b 286 (b.ints 286+1)
    have dec_ : Executes xs tape (.prim (.dec 284) rfl) s a 8 := by
      apply Executes.prim; simp [a,setI,place,step,cnt]
    have cp : Executes xs tape (.prim (.copy 286 285) rfl) a b 8 := .prim rfl
    have step_ : Executes xs tape (inc 286) b c 8 := .prim rfl
    obtain ⟨u,add_,u285,ui,ud⟩ := addExec xs tape 285 287 288 c (by decide)
    have cst : c.ints 287=stride := by simpa [c,b,a,setI,setR,write] using st
    rw [cst] at add_ u285
    have ptrS : u.ints 285=s.ints 285+stride := by simpa [c,b,a,setR,setI,write] using u285
    have ptrD : u.ints 286=s.ints 286+1 := by simp [ui 286 (by decide) (by decide),c,b,a,setR,setI,write]
    have cnt' : u.ints 284=m := by simp [ui 284 (by decide) (by decide),c,b,a,setR,setI,write]
    have udata (j : ℕ) : u.reals j=write s.reals (s.ints 286) (s.reals (s.ints 285)) j := by
      rw [ud.1]; rfl
    have sep' (i : Fin m) : u.ints 285+i.val*stride<u.ints 286 := by
      have prev := apart i.succ
      simp only [Fin.val_succ,Nat.succ_mul] at prev
      rw [ptrS,ptrD]; omega
    obtain ⟨t,tail,val,other,end_,keep,streams⟩ := ih u cnt' ((ui 287 (by decide) (by decide)).trans cst) sep'
    have nz : ¬(Guard.zero 284).holds s := by change s.ints 284≠0; omega
    refine ⟨t,?_,?_,?_,by rw [end_,ptrD]; omega,?_,⟨streams.samples.trans ud.2.2.1,
      streams.coins.trans ud.2.2.2.1,streams.output.trans ud.2.2.2.2,streams.inputPos.trans ud.2.1⟩⟩
    · convert Executes.untilIter nz (dec_.seq (cp.seq (step_.seq add_))) tail using 1; ring
    · intro i
      refine Fin.cases ?_ (fun q=>?_) i
      · simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero]
        rw [other _ (Or.inl (by omega)),udata]; simp [write]
      · have orig := apart q.succ
        simp only [Fin.val_succ,Nat.succ_mul] at orig ⊢
        have v := val q
        rw [ptrD,ptrS,udata] at v
        simpa +arith [write,show s.ints 285+stride+q.val*stride≠s.ints 286 by omega] using v
    · intro j hj
      rw [other _ (by rw [ptrD]; omega),udata]
      simp [write,show j≠s.ints 286 by omega]
    · intro j h₁ h₂ h₃ h₄
      simp [keep j h₁ h₂ h₃ h₄,ui j h₄ h₂,c,b,a,setR,setI,write,h₁,h₃]

def block := Stmt.seq (.prim (.icopy 284 290) rfl) (.seq (.prim (.icopy 285 291) rfl)
  (.seq gather (inc 291)))
def transpose := countdown 289 block

theorem transposeExec {d n} (xs : List Bool) (tape : Tape d n) (m stride q : ℕ) (s : State)
    (cnt : s.ints 289=q) (rows : s.ints 290=m) (width : s.ints 287=stride)
    (apart : s.ints 291+(m-1)*stride+q≤s.ints 286) :
    ∃ t, Executes xs tape transpose s t (((56+32*stride)*m+56)*q+8) ∧
      (∀ j : Fin q, ∀ i : Fin m, t.reals (s.ints 286+j.val*m+i.val) =
        s.reals (s.ints 291+i.val*stride+j.val)) ∧
      (∀ j, j<s.ints 286 ∨ s.ints 286+q*m≤j → t.reals j=s.reals j) ∧
      t.ints 286=s.ints 286+q*m ∧
      (∀ j, j≠284 → j≠285 → j≠286 → j≠288 → j≠289 → j≠291 → t.ints j=s.ints j) ∧ Streams s t := by
  induction q generalizing s with
  | zero => exact ⟨s,.untilDone (s:=s) (g:=.zero 289) cnt,fun j=>Fin.elim0 j,fun _ _=>rfl,
    by simp,fun _ _ _ _ _ _ _ =>rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  | succ q ih =>
    let a := setI s 289 q
    let b := setI a 284 (a.ints 290)
    let c := setI b 285 (b.ints 291)
    have ha : Executes xs tape (.prim (.dec 289) rfl) s a 8 := by
      apply Executes.prim; simp [a,setI,place,step,cnt]
    have hb : Executes xs tape (.prim (.icopy 284 290) rfl) a b 8 := .prim rfl
    have hc : Executes xs tape (.prim (.icopy 285 291) rfl) b c 8 := .prim rfl
    have cp : c.ints 285=s.ints 291 := rfl
    have cw : c.ints 287=stride := width
    have cd : c.ints 286=s.ints 286 := rfl
    have bound (i : Fin m) : i.val*stride ≤ (m-1)*stride := Nat.mul_le_mul_right _ (by omega)
    have sep (i : Fin m) : c.ints 285+i.val*stride<c.ints 286 := by rw [cp,cd]; have := bound i; omega
    obtain ⟨u,hu,arr,rest,up,ui,ud⟩ := gatherExec xs tape m stride c rows cw sep
    let v := setI u 291 (u.ints 291+1)
    have hv : Executes xs tape (inc 291) u v 8 := .prim rfl
    have vs : v.ints 291=s.ints 291+1 := by simp [v,setI,write,ui 291 (by decide) (by decide) (by decide) (by decide),c,b,a,setI,write]
    have vd : v.ints 286=s.ints 286+m := by simpa [v,setI,write,cd] using up
    have fixed (j : ℕ) (h₁ : j≠284) (h₂ : j≠285) (h₃ : j≠286) (h₄ : j≠288)
        (h₅ : j≠291) : v.ints j=a.ints j := by
      simp [v,setI,write,h₅,ui j h₁ h₂ h₃ h₄,c,b,setI,write,h₁,h₂]
    have vq : v.ints 289=q := by rw [fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a,setI,write]
    have vm : v.ints 290=m := (fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows
    have vst : v.ints 287=stride := (fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans width
    obtain ⟨t,tail,ti,to_,tend,tint,tr⟩ := ih v vq vm vst (by rw [vs,vd]; omega)
    have nz : ¬(Guard.zero 289).holds s := by change s.ints 289≠0; omega
    refine ⟨t,?_,?_,?_,by rw [tend,vd,Nat.succ_mul]; omega,?_,⟨tr.samples.trans ud.samples,
      tr.coins.trans ud.coins,tr.output.trans ud.output,tr.inputPos.trans ud.inputPos⟩⟩
    · convert Executes.untilIter nz (ha.seq (hb.seq (hc.seq (hu.seq hv)))) tail using 1; ring
    · intro j
      refine Fin.cases ?_ (fun l=>?_) j
      · intro i
        simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero]
        rw [to_ _ (Or.inl (by rw [vd]; have := i.isLt; omega))]
        exact arr i
      · intro i
        have sourceRow := ti l i
        rw [vd,vs] at sourceRow
        change _=u.reals _ at sourceRow
        rw [rest _ (Or.inl (by rw [cd]; have := bound i; have := l.isLt; omega))] at sourceRow
        simpa +arith [Nat.add_mul,c,b,a,setI] using sourceRow
    · intro j hj
      rw [to_ _ (by rw [vd]; simp only [Nat.succ_mul] at hj; omega)]
      exact rest j (by rw [cd]; simp only [Nat.succ_mul] at hj; omega)
    · intro j h₁ h₂ h₃ h₄ h₅ h₆
      rw [tint j h₁ h₂ h₃ h₄ h₅ h₆,fixed j h₁ h₂ h₃ h₄ h₆]
      simp [a,setI,write,h₅]

end SeparatedGMM.MachineAffineTranspose
