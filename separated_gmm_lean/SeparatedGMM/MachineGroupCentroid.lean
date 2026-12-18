import SeparatedGMM.MachineGroupKey
import SeparatedGMM.MachineNatural
import SeparatedGMM.MachineLoop

/-! Compute each saved center in the graph scan by a masked dot product over
each column of the observed panel. The output block can be freshly allocated
after the component mask and the panel. -/
noncomputable section
namespace SeparatedGMM.MachineGroupCentroid
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachinePairStats MachineRealFold
open MachineGroupKey PhaseRecovery
open scoped BigOperators

def command := Stmt.seq (reduce 21 22 18 dot) (.seq (.prim (.div 24 60 27) rfl)
  (.seq (MachineNatural.add 22 18 49) (inc 24)))
def price (m : ℕ) := MachinePairStats.cost dot m+8+(32*m+16)+8

theorem meanCoord {m d : ℕ} (X : Fin m → Vec d) (U : Finset (Fin m)) (j : Fin d) :
    (∑ i, bit U i * X i j) / U.card = groupMean X U j := by
  classical
  have coord := map_sum (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d => ℝ) j) X U
  change (∑ i ∈ U, X i) j = ∑ i ∈ U,X i j at coord
  simp only [groupMean,PiLp.smul_apply, smul_eq_mul,coord]
  have f (i : Fin m) : bit U i * X i j = if i ∈ U then X i j else 0 := by
    by_cases h : i∈U <;> simp [bit,h]
  simp_rw [f]
  rw [←Finset.sum_filter]
  simp [div_eq_inv_mul]

structure Cell (s t : State) (m : ℕ) (v : ℝ) : Prop where
  value : t.reals (s.ints 24)=v
  nextCol : t.ints 22=s.ints 22+m
  nextDest : t.ints 24=s.ints 24+1
  ints : ∀ j, j<49 → j≠22 → j≠24 → t.ints j=s.ints j
  reals : ∀ j, 30≤j → j≠s.ints 24 → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev

theorem one {d n m q} (xs : List Bool) (tape : Tape d n) (s : State)
    (X : Fin m → Vec q) (U : Finset (Fin m)) (j : Fin q) (hu : U.Nonempty)
    (len : s.ints 18=m) (maskCol : 30≤s.ints 21) (obsCol : 30≤s.ints 22)
    (divisor : 30≤s.ints 27) (count : realReg s 27=U.card)
    (mask : reads s (s.ints 21) (bit U)) (values : reads s (s.ints 22) (fun i=>X i j)) :
    ∃ t, Executes xs tape command s t (price m) ∧ Cell s t m (groupMean X U j) := by
  obtain ⟨a,ea,sum_,zero,ai,ar,as_,ac,ao⟩ := reduceExec xs tape dot (by decide) 21 22 18 s
    (bit U) (fun i=>X i j) (by decide) (by decide) (by decide) len maskCol obsCol mask values
  simp only [dotVal] at sum_
  have v : realReg a 27=(U.card:ℝ) := by
    unfold realReg;rw [ai 27 (by decide),ar _ divisor];exact count
  have nz : realReg a 27≠0 := by rw [v]; exact_mod_cast (Finset.card_pos.mpr hu).ne'
  let b := setR a 24 (realReg a 60 / realReg a 27)
  have div_ : Executes xs tape (.prim (.div 24 60 27) rfl) a b 8 := by
    apply Executes.prim
    simpa [Machine.step,place,b,setR,realReg] using (show a.reals (a.ints 27)≠0 from nz)
  obtain ⟨c,ec,ccol,ci,fr⟩ := MachineNatural.addExec xs tape 22 18 49 b (by decide)
  let t := setI c 24 (c.ints 24+1)
  have inc_ : Executes xs tape (inc 24) c t 8 := .prim rfl
  have bi (l : ℕ) (hl : l<50) : b.ints l=s.ints l := ai l hl
  rw [bi 18 (by decide),len] at ec ccol
  have val : b.reals (s.ints 24)=groupMean X U j := by
    change write a.reals (a.ints 24) _ (s.ints 24)=_
    rw [ai 24 (by decide)]
    simp only [write,if_true,realReg,zero,sum_]
    exact (congrArg (fun z : ℝ => (∑ i, bit U i * X i j) / z) v).trans (meanCoord X U j)
  refine ⟨t,?_,?_⟩
  · convert ea.seq (div_.seq (ec.seq inc_)) using 1; unfold price; omega
  · refine ⟨(congrFun fr.1 _).trans val,?_,?_,?_,?_,fr.2.2.1.trans as_,fr.2.2.2.1.trans ac,fr.2.2.2.2.trans ao⟩
    · simp [t,setI,write,ccol,bi 22 (by decide)]
    · simp [t,setI,write,ci 24 (by decide) (by decide),bi 24 (by decide)]
    · intro l hl h₁ h₂
      simp [t,setI,write,h₂,ci l (by omega) h₁,bi l (by omega)]
    · intro l hl ne
      change c.reals l=_
      rw [fr.1]
      simp [b,setR,write,ai 24 (by decide),ne,ar _ hl]

def allColumns := countdown 23 command

/-- The two input blocks and the positive count precede the newly allocated
output block. After the scan every coordinate agrees with the empirical center. -/
theorem columns {d n m q} (xs : List Bool) (tape : Tape d n) (s : State)
    (X : Fin m → Vec q) (U : Finset (Fin m)) (hu : U.Nonempty)
    (len : s.ints 18=m) (cols : s.ints 23=q)
    (lo : 30≤s.ints 21) (obs : 30≤s.ints 22) (divisor : 30≤s.ints 27)
    (maskEnd : s.ints 21+m≤s.ints 24)
    (obsEnd : s.ints 22+q*m≤s.ints 24) (countEnd : s.ints 27<s.ints 24)
    (count : realReg s 27=U.card) (mask : reads s (s.ints 21) (bit U))
    (values : ∀ j : Fin q, reads s (s.ints 22+j.val*m) (fun i=>X i j)) :
    ∃ t, Executes xs tape allColumns s t ((price m+24)*q+8) ∧
      reads t (s.ints 24) (fun j=>groupMean X U j) ∧ t.ints 24=s.ints 24+q ∧
      (∀ j,j<49 → j≠22 → j≠23 → j≠24 → t.ints j=s.ints j) ∧
      (∀ j,30≤j → (j<s.ints 24 ∨ s.ints 24+q≤j) → t.reals j=s.reals j) ∧
      t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let inv := fun (a : ℕ) (u : State) =>
    u.ints 22=s.ints 22+a*m ∧ u.ints 24=s.ints 24+a ∧
    (∀ j : ℕ,j<49 → j≠22 → j≠23 → j≠24 → u.ints j=s.ints j) ∧
    (∀ j : Fin q,j.val<a → u.reals (s.ints 24+j)=groupMean X U j) ∧
    (∀ j,30≤j → (j<s.ints 24 ∨ s.ints 24+a≤j) → u.reals j=s.reals j) ∧
    u.samples=s.samples ∧ u.coins=s.coins ∧ u.outputRev=s.outputRev
  have init : inv 0 s := ⟨by simp,by simp,fun _ _ _ _ _=>rfl,fun _ h=>by omega,fun _ _ _=>rfl,rfl,rfl,rfl⟩
  have step : ∀ a<q, ∀ u,inv a u → u.ints 23=q-a → ∃ t,
      Executes xs tape command (setI u 23 (q-(a+1))) t (price m) ∧ inv (a+1) t ∧ t.ints 23=q-(a+1) := by
    intro a ha u h _
    obtain ⟨pcol,pout,pi,old,pr,ps,pc,po⟩ := h
    let v := setI u 23 (q-(a+1))
    let i : Fin q := ⟨a,ha⟩
    have vi (j : ℕ) (hj : j≠23) : v.ints j=u.ints j := by simp [v,setI,write,hj]
    have vi' (j : ℕ) (hj : j<49) (h1 : j≠22) (h2 : j≠23) (h3 : j≠24) :
        v.ints j=s.ints j := (vi j h2).trans (pi j hj h1 h2 h3)
    have vc : v.ints 22=s.ints 22+a*m := (vi 22 (by decide)).trans pcol
    have vd : v.ints 24=s.ints 24+a := (vi 24 (by decide)).trans pout
    have ve : s.ints 22+(a+1)*m≤s.ints 24 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right m (show a+1≤q by omega)) _).trans obsEnd
    rw [Nat.add_mul,one_mul] at ve
    have mc : reads v (v.ints 21) (bit U) := by
      intro b;rw [vi' 21 (by decide) (by decide) (by decide) (by decide)]
      change u.reals _=_
      rw [pr _ (by omega) (Or.inl (by have := b.isLt;omega))];exact mask b
    have obsI : reads v (v.ints 22) (fun b=>X b i) := by
      intro b;rw [vc];change u.reals _=_
      rw [pr _ (by omega) (Or.inl (by have := b.isLt;omega))];exact values i b
    have ci := vi' 27 (by decide) (by decide) (by decide) (by decide)
    have cv : realReg v 27=U.card := by unfold realReg;rw [ci];change u.reals _=_;rw [pr _ divisor (Or.inl countEnd)];exact count
    obtain ⟨t,run,c⟩ := one xs tape v X U i hu
      ((vi' 18 (by decide) (by decide) (by decide) (by decide)).trans len)
      (by rw [vi' 21 (by decide) (by decide) (by decide) (by decide)];exact lo)
      (by rw [vc];omega) (by rw [ci];exact divisor) cv mc obsI
    refine ⟨t,run,⟨?_,?_,?_,?_,?_,c.samples.trans ps,c.coins.trans pc,c.output.trans po⟩,?_⟩
    · rw [c.nextCol,vc,Nat.add_mul,one_mul];omega
    · rw [c.nextDest,vd];omega
    · intro j hj h1 h2 h3;exact (c.ints j hj h1 h3).trans (vi' j hj h1 h2 h3)
    · intro b hb
      by_cases eq : b.val=a
      · have same : b=i := Fin.ext eq
        subst b; change t.reals (s.ints 24+a)=groupMean X U i; exact vd ▸ c.value
      · rw [c.reals _ (by omega) (by rw [vd];omega)];exact old b (by omega)
    · intro j hj hj'
      rw [c.reals j hj (by rw [vd];omega)];exact pr j hj (by omega)
    · exact (c.ints 23 (by decide) (by decide) (by decide)).trans (by simp [v,setI,write])
  obtain ⟨t,run,res,_⟩ := MachineLoop.invariant xs tape command 23 q (price m) inv step 0 (Nat.zero_le _) s init (by simpa using cols)
  obtain ⟨_,dst,ii,cent,rr,ss,cc,oo⟩ := res
  exact ⟨t,by simpa only [Nat.sub_zero] using run,fun j=>cent j j.isLt,dst,ii,rr,ss,cc,oo⟩

end SeparatedGMM.MachineGroupCentroid
