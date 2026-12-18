import SeparatedGMM.MachineEMArith
import SeparatedGMM.ObservedEM

/-! Register equality for a normalized score and the update of a component's
centered moments. The score uses the physical precision and dimension counters. -/
namespace SeparatedGMM.MachineEMScore
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineEMLoops MachineEMArith

/-- Apply the fixed scale ratio once per coordinate, starting at the component
weight. The loop uses the public dimension, even if the real ratio is very small. -/
theorem timesExec {d n} (xs : List Bool) (tape : Tape d n) (ctr dst ratio m : ℕ)
    (s : State) (hc : s.ints ctr=m) (dc : dst≠ctr) (rc : ratio≠ctr)
    (dr : s.ints ratio≠s.ints dst) :
    ∃ t, Executes xs tape (countdown ctr (.prim (.mul dst dst ratio) rfl)) s t (32*m+8) ∧
      realReg t dst=realReg s dst*(realReg s ratio)^m ∧
      MachineEMKernel.Frame s t ctr dst ∧ t.ints ctr=0 := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero ctr) hc,by simp,⟨by simp,by simp,rfl,rfl,rfl,rfl⟩,hc⟩
  | succ m ih =>
    let a := setI s ctr m
    let b := setR a dst (realReg a dst*realReg a ratio)
    have dec : Executes xs tape (.prim (.dec ctr) rfl) s a 8 := by
      apply Executes.prim; simp [step,place,a,setI,hc]
    have ex : Executes xs tape (.prim (.mul dst dst ratio) rfl) a b 8 := .prim rfl
    have ib (j : ℕ) (hj : j≠ctr) : b.ints j=s.ints j := by simp [b,a,setR,setI,write,hj]
    have di : b.ints ratio≠b.ints dst := by rwa [ib ratio rc,ib dst dc]
    have dx : realReg b dst=realReg s dst*realReg s ratio := by
      simp [b,a,realReg,setR,setI,write,dc,rc]
    have rx : realReg b ratio=realReg s ratio := by
      simp [b,a,realReg,setR,setI,write,dc,rc,dr]
    have hc' : b.ints ctr=m := by simp [b,a,setR,setI,write]
    obtain ⟨t,tail,val,fr,zz⟩ := ih b hc' di
    have nz : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    refine ⟨t,?_,?_,?_,zz⟩
    · convert Executes.untilIter nz (dec.seq ex) tail using 1; omega
    · rw [val,rx,dx,pow_succ]; ring
    · refine ⟨fun j h => (fr.ints j h).trans (ib j h),?_,fr.samples,fr.coins,fr.inputPos,fr.output⟩
      intro j hj
      rw [fr.reals j (by rwa [ib dst dc])]
      simp [b,a,setI,setR,write,dc,hj]

def prefixOps : List Scalar := [.div 14 4 12,.cp 13 45]
def scoreOps : List Scalar := [.mul 50 13 8,.plus 5 5 50]
def finishScore : Block := .seq (command prefixOps)
  (.seq (.bounded .dim (.op (.times 13 13 14))) (command scoreOps))

/-- Multiply the rational kernel by the prefactor, store it in the score
panel, and add that same entry to the denominator. -/
theorem finishScoreExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (dep : ℕ)
    (f : Fixed s) (z : readR s 0=0) (sp : 0<readR s 12) (hd : s.ints 0=d)
    (row : 22<s.ints (ptr 45)) (score : 22<s.ints (ptr 50)) :
    ∃ t c, Executes xs tape (finishScore.compile dep) s t c ∧ c≤32*d+160 ∧
      let q := readR s 45*(readR s 4/readR s 12)^d*readR s 8
      readR t 50=q ∧ readR t 5=readR s 5+q ∧
      (∀ j,j≠counter dep → t.ints j=s.ints j) ∧
      (∀ j,j≠5 → j≠13 → j≠14 → j≠s.ints (ptr 50) → t.reals j=s.reals j) := by
  let a := MachineEMArith.run s prefixOps
  have valid : Valid s prefixOps := by simp [prefixOps, Valid,Scalar.valid,z,sp]
  obtain ⟨c,ex,bc⟩ := runExec xs tape prefixOps s dep valid
  have ai : a.ints=s.ints := sameInts s _
  have neq (j : ℕ) (hj : j≤22) : s.ints (ptr 45)≠j := by omega
  have va : readR a 13=readR s 45 := by
    simp [a,prefixOps,MachineEMArith.run,Scalar.run,f 14 (by decide),neq 14 (by decide)]
  have ra : readR a 14=readR s 4/readR s 12 := by
    simp [a,prefixOps,MachineEMArith.run,Scalar.run,f 14 (by decide),f 13 (by decide)]
  have asave (i : ℕ) (h : i≤22) (h13 : i≠13) (h14 : i≠14) : readR a i=readR s i := by
    simp [a,prefixOps,MachineEMArith.run,Scalar.run,f i h,f 13 (by decide),f 14 (by decide),h13,h14]
  let ctr := counter dep
  let b := setI a ctr d
  have cp : Executes xs tape (.prim (.icopy ctr Bound.dim.reg) rfl) a b 8 := by
    have vv : a.ints Bound.dim.reg=d := (congrFun ai _).trans hd
    apply Executes.prim; simp [step,place,b,setI,vv]
  have dc (j : ℕ) : ptr j≠ctr := by unfold ptr ctr counter; omega
  have bi (j : ℕ) : b.ints (ptr j)=s.ints (ptr j) := by simp [b,setI,write,dc j,ai]
  have bv (j : ℕ) : readR b j=readR a j := by simp [b,setI,write,readR,realReg,dc j]
  obtain ⟨u,ue,uv,fr,_⟩ := timesExec xs tape ctr (ptr 13) (ptr 14) d b
    (by simp [b,setI,write]) (dc 13) (dc 14) (by rw [bi,bi,f 13 (by decide),f 14 (by decide)]; decide)
  have ui (j : ℕ) : u.ints (ptr j)=s.ints (ptr j) := (fr.ints _ (dc j)).trans (bi j)
  have us (j : ℕ) (hj : j≤22) (h13 : j≠13) (h14 : j≠14) : readR u j=readR s j := by
    change u.reals (u.ints (ptr j))=_
    rw [fr.ints _ (dc j),fr.reals _ (by rw [bi,bi,f j hj,f 13 (by decide)]; exact h13)]
    exact (bv j).trans (asave j hj h13 h14)
  change readR u 13=readR b 13*(readR b 14)^d at uv
  rw [bv,bv,va,ra] at uv
  have ok : Valid u scoreOps := by simp [scoreOps,Valid,Scalar.valid]
  obtain ⟨e,ee,be⟩ := runExec xs tape scoreOps u dep ok
  have diff : s.ints (ptr 50)≠5 := by omega
  have dv : (5:ℕ)≠s.ints (ptr 50) := by omega
  have vals : readR (MachineEMArith.run u scoreOps) 50=readR s 45*(readR s 4/readR s 12)^d*readR s 8 ∧
      readR (MachineEMArith.run u scoreOps) 5=readR s 5+readR s 45*(readR s 4/readR s 12)^d*readR s 8 := by
    simp [scoreOps,MachineEMArith.run,Scalar.run,ui,f 5 (by decide),diff,dv,uv,us 8 (by decide) (by decide) (by decide),
      us 5 (by decide) (by decide) (by decide)]
  refine ⟨_,_,ex.seq ((cp.seq ue).seq ee),?_,vals.1,vals.2,?_,?_⟩
  · change c≤32*2 at bc; change e≤32*2 at be; omega
  · intro j hj
    rw [sameInts,fr.ints j hj]
    simp [b,setI,write,ctr,hj,ai]
  · intro j h5 h13 h14 h50
    rw [runKeeps _ _ _ (by intro o ho; simp [scoreOps] at ho; rcases ho with rfl|rfl <;>
      simp [Scalar.dst,ui,f 5 (by decide),h5,h50])]
    rw [fr.reals j (by rw [bi,f 13 (by decide)]; exact h13)]
    change a.reals j=_
    apply runKeeps
    intro o ho; simp [prefixOps] at ho; rcases ho with rfl|rfl <;>
      simp [Scalar.dst,f 13 (by decide),f 14 (by decide),h13,h14]

/-- For physical component inputs and the physical squared radius supplied in
real cell 7, the actual radial and prefactor code stores the exact finite-sample
score. Its accumulated denominator uses that very value. -/
theorem observedScoreExec {d k n} (xs : List Bool) (tape : Tape d n) (s : State)
    (dep H : ℕ) (q : Parameters k d) (hmin : ℝ) (i : Fin k) (x : Point d)
    (f : Fixed s) (z : readR s 0=0) (hd : s.ints 0=d) (prec : s.ints 172=H)
    (r : s.reals 7=ObservedEM.radiusSq q i x/2)
    (w : readR s 45=q.weight i) (hi : readR s 12=q.scale i) (hm : readR s 4=hmin)
    (row : 22<s.ints (ptr 45)) (score : 22<s.ints (ptr 50)) :
    ∃ t c, Executes xs tape ((Block.seq (.op .kernel) finishScore).compile dep) s t c ∧
      c≤64*H+32*d+288 ∧ readR t 50=ObservedEM.score H q hmin i x ∧
      readR t 5=readR s 5+ObservedEM.score H q hmin i x ∧
      (∀ j,j≠counter dep → j≠ptr 120 → t.ints j=s.ints j) ∧
      (∀ j,j≠1 → j≠5 → j≠8 → j≠13 → j≠14 → j≠s.ints (ptr 50) → t.reals j=s.reals j) := by
  obtain ⟨a,c,ex,bc,kv,_,_,fr,mem,idx,h7,h8,h1⟩ := kernelRun xs tape dep s
  have hpos : 0≤s.reals 7 := by rw [r]; exact div_nonneg (ObservedEM.radius_nonneg ..) (by norm_num)
  have ki := (kv hpos).1
  have hkerI : ∀ v ∈ ([1,7,8]:List ℕ), a.ints (ptr v)=v := by
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl
    · exact h1
    · exact h7
    · exact h8
  have ai (v : ℕ) (h : v≠120) : a.ints (ptr v)=s.ints (ptr v) := by
    by_cases hmem : v ∈ ([1,7,8]:List ℕ)
    · have low : v≤22 := by simp at hmem; omega
      exact (hkerI v hmem).trans (f v low).symm
    · simp at hmem
      exact idx _ (by unfold ptr; omega) (by unfold ptr; omega) (by unfold ptr; omega)
        (by unfold ptr; omega) (by unfold ptr; omega)
  have af : Fixed a := fun v h => (ai v (by omega)).trans (f v h)
  have keep (v : ℕ) (h120 : v≠120) (h1 : s.ints (ptr v)≠1) (h8 : s.ints (ptr v)≠8) :
      readR a v=readR s v := by unfold readR realReg; rw [ai v h120,mem _ h1 h8]
  have ks (v : ℕ) (h : v≤22) (h1 : v≠1) (h8 : v≠8) := keep v (by omega) (by rw [f v h]; exact h1) (by rw [f v h]; exact h8)
  have av : readR a 8=ObservedEM.kernel H (ObservedEM.radiusSq q i x/2) := by
    change a.reals (a.ints (ptr 8))=_
    rw [af 8 (by decide),ki,show s.ints Bound.precision.reg=H from prec,r]
    rfl
  have ww := keep 45 (by decide) (by omega) (by omega)
  obtain ⟨t,e,ee,be,vv,ss,ti,tr⟩ := finishScoreExec xs tape a dep af ((ks 0 (by decide) (by decide) (by decide)).trans z)
    (by rw [ks 12 (by decide) (by decide) (by decide),hi]; exact q.positive i)
    ((fr.low 0 (by decide) (by decide)).trans hd) (by rwa [ai 45 (by decide)]) (by rwa [ai 50 (by decide)])
  change c≤64*s.ints 172+128 at bc
  rw [prec] at bc
  simp only [ObservedEM.score,ObservedEM.prefactor,ww,ks 4 (by decide) (by decide) (by decide),
    ks 12 (by decide) (by decide) (by decide),ks 5 (by decide) (by decide) (by decide),av,w,hi,hm] at vv ss
  refine ⟨_,_,ex.seq ee,by omega,vv,ss,?_,?_⟩
  · intro j jc jr
    rw [ti j jc]
    by_cases j7 : j=ptr 7
    · subst j; exact (ai 7 (by decide))
    by_cases j8 : j=ptr 8
    · subst j; exact (ai 8 (by decide))
    by_cases j1 : j=ptr 1
    · subst j; exact (ai 1 (by decide))
    by_cases jf : j=10
    · subst j; exact (kv hpos).2
    exact idx j j7 j8 j1 jr jf
  · intro j j1 j5 j8 j13 j14 j50
    exact (tr j j5 j13 j14 (by rwa [ai 50 (by decide)])).trans (mem j j1 j8)

end SeparatedGMM.MachineEMScore
