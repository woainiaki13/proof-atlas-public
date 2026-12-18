import SeparatedGMM.MachineSigns
import SeparatedGMM.PhysicalEdge
import SeparatedGMM.GlobalBands

/-! A single finite machine loop computing the public first geometric crossing.
It implements both Nat.find grid lengths and the ceiling logarithm. All bounds
apply on every physical history because the compared values are public. -/
noncomputable section
namespace SeparatedGMM.MachineGeometricScan
open Machine MachineCompiler MachineInput MachineSigns

def code (threshold current factor counter : ℕ) :=
  Stmt.until_ (.le threshold current) (.seq (.prim (.mul current current factor) rfl) (inc counter))

structure Frame (s t : State) (ctr ptr : ℕ) : Prop where
  ints (j) : j≠ctr → t.ints j=s.ints j
  reals (j) : j≠ptr → t.reals j=s.reals j
  input : t.inputPos=s.inputPos
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  out : t.outputRev=s.outputRev

theorem exec {d n : ℕ} (xs : List Bool) (tape : Tape d n) (threshold current factor counter : ℕ)
    (tC : threshold≠counter) (vC : current≠counter) (fC : factor≠counter)
    (a b target : ℝ) (K : ℕ) (atK : target≤a*b^K) (least : ∀ j<K, a*b^j<target) :
    ∀ j≤K, ∀ s : State, s.ints threshold≠s.ints current → s.ints factor≠s.ints current →
      realReg s threshold=target → realReg s current=a*b^j → realReg s factor=b → s.ints counter=j →
      ∃ t, Executes xs tape (code threshold current factor counter) s t (32*(K-j)+8) ∧
        t.ints counter=K ∧ realReg t current=a*b^K ∧ Frame s t counter (s.ints current) := by
  suffices H : ∀ q j, j+q=K → ∀ s : State, s.ints threshold≠s.ints current → s.ints factor≠s.ints current →
      realReg s threshold=target → realReg s current=a*b^j → realReg s factor=b → s.ints counter=j →
      ∃ t, Executes xs tape (code threshold current factor counter) s t (32*q+8) ∧
        t.ints counter=K ∧ realReg t current=a*b^K ∧ Frame s t counter (s.ints current) by
    intro j hj; exact H (K-j) j (by omega)
  intro q
  induction q with
  | zero =>
    intro j eq s _ _ th val _ co
    have eq' : j=K := by omega
    have test : (Guard.le threshold current).holds s := by change realReg s threshold≤realReg s current; rw [th,val,eq']; exact atK
    exact ⟨s,.untilDone test,co.trans eq',by simpa only [eq'] using val,⟨fun _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl,rfl⟩⟩
  | succ q ih =>
    intro j eq s tp fp th val fac co
    let u := setR s current (realReg s current*realReg s factor)
    let v := setI u counter (u.ints counter+1)
    have uex : Executes xs tape (.prim (.mul current current factor) rfl) s u 8 := .prim rfl
    have vex : Executes xs tape (inc counter) u v 8 := .prim rfl
    have iv (i) (hi : i≠counter) : v.ints i=s.ints i := by simp [v,setI,u,setR,write,hi]
    have rv (i) (hi : i≠s.ints current) : v.reals i=s.reals i := by simp [v,setI,u,setR,write,hi]
    have vco : v.ints counter=j+1 := by simp [v,u,setI,setR,write,co]
    have vv : realReg v current=a*b^(j+1) := by
      change v.reals (v.ints current)=_
      rw [iv _ vC]
      simp [v,u,setI,setR,write,val,fac,pow_succ,mul_assoc]
    have vr (i) (h1 : i≠counter) (h2 : s.ints i≠s.ints current) : realReg v i=realReg s i := by
      unfold realReg; rw [iv i h1,rv _ h2]
    obtain ⟨t,te,tc,tv,fr⟩ := ih (j+1) (by omega) v (by rwa [iv _ tC,iv _ vC])
      (by rwa [iv _ fC,iv _ vC]) ((vr _ tC tp).trans th) vv ((vr _ fC fp).trans fac) vco
    have bad : ¬(Guard.le threshold current).holds s := by
      change ¬realReg s threshold≤realReg s current; rw [th,val]; exact not_le.mpr (least j (by omega))
    refine ⟨t,?_,tc,tv,⟨fun i hi => (fr.ints i hi).trans (iv i hi),fun i hi =>
      (fr.reals i (by rw [iv _ vC]; exact hi)).trans (rv i hi),fr.input,fr.samples,fr.coins,fr.out⟩⟩
    convert Executes.untilIter bad (uex.seq vex) te using 1; omega

theorem clogSpec (x : ℕ) :
    (x:ℝ)≤1*(2:ℝ)^(Nat.clog 2 x) ∧ ∀ j<Nat.clog 2 x, 1*(2:ℝ)^j < x := by
  simp only [one_mul]; constructor
  · exact_mod_cast Nat.le_pow_clog (by decide : 1<2) x
  · intro j hj; exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp hj

theorem bandSpec (k d R : ℕ) (e : ℝ) (he : 0≤e) (hw : 1≤Real.sqrt d*e) :
    let K := GlobalBands.lastPhase k d R e he hw
    GlobalBands.ratio k d R ≤ (1+e)*(1+e)^K ∧ ∀ j<K, (1+e)*(1+e)^j<GlobalBands.ratio k d R := by
  intro K
  have h := GlobalBands.scheduleSpec k d R e he hw
  constructor
  · simpa only [pow_succ,mul_comm] using h.2
  · intro j hj
    have cap : j≤GlobalBands.cap k d R := hj.le.trans h.1
    have hn := Nat.find_min (GlobalBands.scheduleExists k d R e he hw) hj
    exact lt_of_not_ge (fun le => hn ⟨cap,by simpa only [pow_succ,mul_comm] using le⟩)

theorem scaleSpec (d n : ℕ) (b : ℝ) (hb : 1≤b) (hn : 0<n) :
    let K := PhysicalEdge.gridLast d n b hb hn
    32*(Real.sqrt d+Real.sqrt n)≤(b*Real.sqrt n)*2^K ∧ ∀ j<K,(b*Real.sqrt n)*2^j<32*(Real.sqrt d+Real.sqrt n) := by
  have h := PhysicalEdge.gridLastSpec d n b hb hn (b:=1) (by norm_num)
  simpa only [mul_one] using And.intro h.1 h.2.1

end SeparatedGMM.MachineGeometricScan
