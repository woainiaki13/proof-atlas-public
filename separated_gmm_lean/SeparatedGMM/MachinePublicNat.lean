import SeparatedGMM.MachineGeometricScan
import SeparatedGMM.MachineNatural
import SeparatedGMM.MachineLoop

/-! Unary constant-register subtraction, comparison and exact floor division
of public schedule values. All addresses here are integer registers. -/
namespace SeparatedGMM.MachinePublicNat
open Machine MachineCompiler MachineInput MachineOutput MachineNatural

def copyI (a b : ℕ) := Stmt.prim (.icopy a b) rfl
def consume (left ctr : ℕ) := countdown ctr (.prim (.dec left) rfl)
theorem consumeExec {d n} (xs : List Bool) (tape : Tape d n) (left ctr : ℕ) (sep : left≠ctr) (m : ℕ)
    (s : State) (cap : s.ints ctr=m) :
    ∃ t, Executes xs tape (consume left ctr) s t (32*m+8) ∧ t.ints left=s.ints left-m ∧ t.ints ctr=0 ∧
      (∀ j,j≠left→j≠ctr→t.ints j=s.ints j) ∧ SameData s t := by
  induction m generalizing s with
  | zero => exact ⟨s,.untilDone (g:=.zero ctr) cap,by simp,cap,fun _ _ _=>rfl,.refl _⟩
  | succ m ih =>
    let u := setI s ctr m
    let v := setI u left (u.ints left-1)
    have eu : Executes xs tape (.prim (.dec ctr) rfl) s u 8 := by apply Executes.prim; simp [step,place,u,setI,cap]
    have ev : Executes xs tape (.prim (.dec left) rfl) u v 8 := .prim rfl
    have cc : v.ints ctr=m := by simp [v,u,setI,write,Ne.symm sep]
    obtain ⟨t,et,tl,tc,fr,data_⟩ := ih v cc
    have nn : ¬(Guard.zero ctr).holds s := by change s.ints ctr≠0; omega
    refine ⟨t,?_,?_,tc,?_,data_⟩
    · convert Executes.untilIter nn (eu.seq ev) et using 1; omega
    · rw [tl]; simp [v,u,setI,write,sep,Nat.sub_sub,add_comm]
    · intro j jl jc; rw [fr j jl jc]; simp [v,u,setI,write,jl,jc]

def sub (dst a b temp : ℕ) := Stmt.seq (copyI temp b) (.seq (copyI dst a) (consume dst temp))

theorem subExec {d n} (xs : List Bool) (tape : Tape d n) (dst a b temp : ℕ)
    (dt : dst≠temp) (at_ : a≠temp) (s : State) :
    ∃ t, Executes xs tape (sub dst a b temp) s t (32*s.ints b+24) ∧ t.ints dst=s.ints a-s.ints b ∧
      (∀ j,j≠dst→j≠temp→t.ints j=s.ints j) ∧ SameData s t := by
  let u := setI s temp (s.ints b)
  let v := setI u dst (u.ints a)
  have eu : Executes xs tape (copyI temp b) s u 8 := .prim rfl
  have ev : Executes xs tape (copyI dst a) u v 8 := .prim rfl
  have vt : v.ints temp=s.ints b := by simp [v,u,setI,write,Ne.symm dt]
  obtain ⟨t,et,vd,_,fr,data_⟩ := consumeExec xs tape dst temp dt (s.ints b) v vt
  refine ⟨t,?_,?_,?_,data_⟩
  · convert eu.seq (ev.seq et) using 1; omega
  · simpa [v,u,setI,write,at_] using vd
  · intro j jd jt; rw [fr j jd jt]; simp [v,u,setI,write,jd,jt]

/-- A comparison chooses the first branch iff a≤b. Registers 824–825 are
the comparator's entire private workspace, including in-place tie handling. -/
def leBranch (a b : ℕ) (yes no : Stmt) := Stmt.seq (sub 824 a b 825) (.branch (.zero 824) yes no)
def minCmd (dst a b : ℕ) := leBranch a b (copyI dst a) (copyI dst b)

theorem minExec {d n} (xs : List Bool) (tape : Tape d n) (dst a b : ℕ) (ha : a<824) (hb : b<824) (s : State) :
    ∃ t c, Executes xs tape (minCmd dst a b) s t c ∧ c≤32*s.ints b+48 ∧ t.ints dst=min (s.ints a) (s.ints b) ∧
      (∀ j,j≠dst→j≠824→j≠825→t.ints j=s.ints j) ∧ SameData s t := by
  obtain ⟨u,eu,uc,fr,ud⟩ := subExec xs tape 824 a b 825 (by decide) (by omega) s
  have ua := fr a (by omega) (by omega)
  have ub := fr b (by omega) (by omega)
  by_cases le : s.ints a≤s.ints b
  · let v := setI u dst (u.ints a)
    have ex : Executes xs tape (copyI dst a) u v 8 := .prim rfl
    have nz : (Guard.zero 824).holds u := by change u.ints 824=0; omega
    refine ⟨v,_,eu.seq (.yes nz ex),by omega,?_,?_,ud⟩
    · simp [v,setI,write,ua,Nat.min_eq_left le]
    · intro j jd j4 j5; simp [v,setI,write,jd,fr j j4 j5]
  · let v := setI u dst (u.ints b)
    have ex : Executes xs tape (copyI dst b) u v 8 := .prim rfl
    have nz : ¬(Guard.zero 824).holds u := by change u.ints 824≠0; omega
    refine ⟨v,_,eu.seq (.no nz ex),by omega,?_,?_,ud⟩
    · simp [v,setI,write,ub,Nat.min_eq_right (by omega : s.ints b≤s.ints a)]
    · intro j jd j4 j5; simp [v,setI,write,jd,fr j j4 j5]

/-- Integer division with a positive divisor. It uses three work registers:
826=remainder, 827=quotient, 828=positive test; 825 is scratch for the
subtractions. The zero divisor is guarded by a separate constant-time branch. -/
def divStep (b : ℕ) := Stmt.seq (sub 826 826 b 825) (.seq (inc 827) (sub 828 b 826 825))
def divide (a b : ℕ) := Stmt.seq (copyI 826 a) (.seq (clear 827)
  (.branch (.zero b) .skip (.seq (sub 828 b 826 825) (.loop (.zero 828) (divStep b)))))

theorem divIter {d n} (xs : List Bool) (tape : Tape d n) (b : ℕ) (hb : b<825) (B : ℕ) (pos : 0<B)
    (r : ℕ) (s : State) (den : s.ints b=B) (rem : s.ints 826=r) (test : s.ints 828=B-r) :
    ∃ t c, Executes xs tape (.loop (.zero 828) (divStep b)) s t c ∧ c≤(32*(B+r)+96)*(r/B)+16 ∧
      t.ints 826=r%B ∧ t.ints 827=s.ints 827+r/B ∧
      (∀ j,j≠825→j≠826→j≠827→j≠828→t.ints j=s.ints j) ∧ SameData s t := by
  induction r using Nat.strong_induction_on generalizing s with
  | h r ih =>
    by_cases le : B≤r
    · obtain ⟨u,eu,ur,ui,ud⟩ := subExec xs tape 826 826 b 825 (by decide) (by decide) s
      have udn := (ui b (by omega) (by omega)).trans den
      let v := setI u 827 (u.ints 827+1)
      have ev : Executes xs tape (inc 827) u v 8 := .prim rfl
      have vr : v.ints 826=r-B := by simpa [v,setI,write,rem,den] using ur
      have vd : v.ints b=B := by simp [v,setI,write,show b≠827 by omega,udn]
      obtain ⟨w,ew,wt,wi,wd⟩ := subExec xs tape 828 b 826 825 (by decide) (by omega) v
      have wr := (wi 826 (by decide) (by decide)).trans vr
      have wb := (wi b (by omega) (by omega)).trans vd
      have wq : w.ints 827=s.ints 827+1 := by rw [wi 827 (by decide) (by decide)]; simp [v,setI,write,ui 827 (by decide) (by decide)]
      obtain ⟨t,c,et,ct,rf,qf,keep,data_⟩ := ih (r-B) (by omega) w wb wr (by simpa [vd,vr] using wt)
      have eq : r/B=(r-B)/B+1 := Nat.div_eq_sub_div pos le
      have mod : (r-B)%B=r%B := (Nat.mod_eq_sub_mod le).symm
      have g : (Guard.zero 828).holds s := by change s.ints 828=0; omega
      refine ⟨t,_,.iter g (eu.seq (ev.seq ew)) et,?_,rf.trans mod,by omega,?_,ud.trans (wd.trans data_)⟩
      · rw [den,vr,eq]
        have bigger := Nat.mul_le_mul_right ((r-B)/B) (show 32*(B+(r-B))+96≤32*(B+r)+96 by omega)
        nlinarith only [bigger,ct,show r-B≤r from Nat.sub_le ..]
      · intro j a1 a2 a3 a4
        rw [keep j a1 a2 a3 a4,wi j a4 a1]; simp [v,setI,write,a3,ui j a2 a1]
    · have g : ¬(Guard.zero 828).holds s := by change s.ints 828≠0; omega
      exact ⟨s,_,.stop g,by simp [Nat.div_eq_of_lt (by omega : r<B)],rem.trans (Nat.mod_eq_of_lt (by omega : r<B)).symm,
        by simp [Nat.div_eq_of_lt (by omega : r<B)],fun _ _ _ _ _=>rfl,.refl _⟩

theorem divExec {d n} (xs : List Bool) (tape : Tape d n) (a b : ℕ) (hb : b<825) (s : State) :
    ∃ t c, Executes xs tape (divide a b) s t c ∧ c≤(32*(s.ints b+s.ints a)+120)*(s.ints a+1)+64 ∧
      t.ints 827=s.ints a/s.ints b ∧ t.ints 826=s.ints a%s.ints b ∧
      (∀ j,j≠825→j≠826→j≠827→j≠828→t.ints j=s.ints j) ∧ SameData s t := by
  let u := setI s 826 (s.ints a)
  let v := setI u 827 0
  have eu : Executes xs tape (copyI 826 a) s u 8 := .prim rfl
  have ev : Executes xs tape (clear 827) u v 8 := .prim rfl
  have vb : v.ints b=s.ints b := by simp [v,u,setI,write,show b≠827 by omega,show b≠826 by omega]
  have vr : v.ints 826=s.ints a := by simp [v,u,setI,write]
  have vq : v.ints 827=0 := by simp [v,u,setI,write]
  have vk (j) (j6 : j≠826) (j7 : j≠827) : v.ints j=s.ints j := by simp [v,u,setI,write,j6,j7]
  by_cases bz : s.ints b=0
  · have g : (Guard.zero b).holds v := vb.trans bz
    refine ⟨v,_,eu.seq (ev.seq (.yes g (.skip v))),by omega,by rw [bz,vq,Nat.div_zero],by rw [bz,vr,Nat.mod_zero],
      fun i _ i6 i7 _ => vk i i6 i7,.refl _⟩
  · have g : ¬(Guard.zero b).holds v := by change v.ints b≠0; rwa [vb]
    obtain ⟨w,ew,threshold,wi,wd⟩ := subExec xs tape 828 b 826 825 (by decide) (by omega) v
    obtain ⟨t,c,et,bd,rt,qt,ki,dt⟩ := divIter xs tape b hb (s.ints b) (by omega) (s.ints a) w
      ((wi b (by omega) (by omega)).trans vb) ((wi 826 (by decide) (by decide)).trans vr) (by rwa [vr,vb] at threshold)
    refine ⟨t,_,eu.seq (ev.seq (.no g (ew.seq et))),?_,?_,rt,?_,wd.trans dt⟩
    · rw [vr]
      have h := Nat.mul_le_mul_right (32*(s.ints b+s.ints a)+96) (Nat.div_le_self (s.ints a) (s.ints b))
      nlinarith only [bd,h,Nat.zero_le (s.ints a),Nat.zero_le (s.ints b)]
    · simpa [wi 827 (by decide) (by decide),vq] using qt
    · intro j i5 i6 i7 i8; rw [ki j i5 i6 i7 i8,wi j i8 i5,vk j i6 i7]

end SeparatedGMM.MachinePublicNat
