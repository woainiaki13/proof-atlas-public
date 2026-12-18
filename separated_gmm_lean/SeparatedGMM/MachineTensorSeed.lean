import SeparatedGMM.MachineTensorNorm

/-! Initialize the public-width padded order-zero tensor as (1,0,...,0),
overwriting every real and imaginary coordinate in its buffer. -/
noncomputable section
namespace SeparatedGMM.MachineTensorSeed
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineTensorRow

def body := Stmt.seq (.prim (.literal 64 0) rfl) (.prim (.inc 64) rfl)
def zeroWords := countdown 65 body

theorem zeroExec {d n} (xs : List Bool) (tape : Tape d n) (m P : ℕ) (s : State)
    (count : s.ints 65=m) (dest : s.ints 64=P) :
    ∃ t, Executes xs tape zeroWords s t (40*m+8) ∧
      (∀ j, P≤j → j<P+m → t.reals j=0) ∧ (∀ j, j<P ∨ P+m≤j → t.reals j=s.reals j) ∧
      (∀ j, j≠64 → j≠65 → t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  induction m generalizing P s with
  | zero => exact ⟨s,.untilDone (g:=.zero 65) (s:=s) count,by intros; omega,fun _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    let a := setI s 65 m
    let b := setR a 64 0
    let c := setI b 64 (b.ints 64+1)
    have dec_ : Executes xs tape (.prim (.dec 65) rfl) s a 8 := by apply Executes.prim; simp [a,Machine.step,place,setI,count]
    have lit : Executes xs tape (.prim (.literal 64 0) rfl) a b 8 := by apply Executes.prim; simp [b,Machine.step,place,setR]
    have inc_ : Executes xs tape (.prim (.inc 64) rfl) b c 8 := .prim rfl
    have p : a.ints 64=P := by simp [a,setI,write,dest]
    obtain ⟨t,tail,zero,out,ti,ts,tc,to_⟩ := ih (P+1) c (by simp [c,b,a,setI,setR,write]) (by simp [c,b,setI,setR,write,p])
    have nz : ¬(Guard.zero 65).holds s := by change s.ints 65≠0; omega
    refine ⟨t,?_,?_,?_,?_,ts,tc,to_⟩
    · convert Executes.untilIter nz (dec_.seq (lit.seq inc_)) tail using 1; ring
    · intro j hj lt
      by_cases eq : j=P
      · subst j
        rw [out _ (Or.inl (by omega))]
        simp [c,b,setI,setR,write,p]
      · exact zero _ (by omega) (by omega)
    · intro j h
      rw [out j (by omega)]
      simp [c,b,a,setI,setR,write,dest,show j≠P by omega]
    · intro j h h'
      simpa [c,b,a,setI,setR,write,h,h'] using ti j h h'

def init : List Assignment := [.copy 64 81,.copy 65 80]
def code := Stmt.seq (assignments init) (.seq (MachineNatural.add 65 80 66) (.seq zeroWords
  (.seq (.prim (.icopy 64 81) rfl) (.prim (.literal 64 1) rfl))))

theorem seedExec {d n} (xs : List Bool) (tape : Tape d n) (K P : ℕ) (s : State)
    (width : s.ints 80=K) (dest : s.ints 81=P) (pos : 0<K) :
    ∃ t, Executes xs tape code s t (112*K+56) ∧ MachineTensorNetwork.Vector t P (TensorPacked.seed K) ∧
      (∀ j, j<P ∨ P+2*K≤j → t.reals j=s.reals j) ∧
      (∀ j, j≠64 → j≠65 → j≠66 → t.ints j=s.ints j) ∧ t.samples=s.samples ∧ t.coins=s.coins ∧ t.outputRev=s.outputRev := by
  let a := assigned s init
  have ai (j : ℕ) (h : j≠64) (h' : j≠65) : a.ints j=s.ints j := by simp [a,assigned,init,Assignment.act,setI,write,h,h']
  obtain ⟨b,add_,val,bi,bd⟩ := MachineNatural.addExec xs tape 65 80 66 a (by decide)
  have av : a.ints 80=K := (ai 80 (by decide) (by decide)).trans width
  have av' : a.ints 65=K := width
  rw [av] at add_ val
  have bv : b.ints 65=2*K := by rw [val,av']; omega
  have bp : b.ints 64=P := (bi 64 (by decide) (by decide)).trans dest
  obtain ⟨u,zu,zero,fr,ui,us,uc,uo⟩ := zeroExec xs tape (2*K) P b bv bp
  have u81 : u.ints 81=P := (ui 81 (by decide) (by decide)).trans
    ((bi 81 (by decide) (by decide)).trans ((ai 81 (by decide) (by decide)).trans dest))
  let v := setI u 64 (u.ints 81)
  let t := setR v 64 1
  have cp : Executes xs tape (.prim (.icopy 64 81) rfl) u v 8 := .prim rfl
  have one : Executes xs tape (.prim (.literal 64 1) rfl) v t 8 := by apply Executes.prim; simp [Machine.step,place,t,setR]
  have real (j : ℕ) : t.reals j=if j=P then 1 else u.reals j := by simp [t,v,setR,setI,write,u81]
  refine ⟨t,?_,?_,?_,?_,us.trans bd.2.2.1,uc.trans bd.2.2.2.1,uo.trans bd.2.2.2.2⟩
  · convert (assignmentsExec xs tape init s).seq (add_.seq (zu.seq (cp.seq one))) using 1
    change _=8*2+(_+(_+(8+8))); ring
  · intro i
    by_cases h : i.val=0
    · apply Complex.ext <;> simp [cell,atCell,TensorPacked.seed,TensorPacked.pad,h,real,zero (P+1) (by omega) (by omega)]
    · have large : ¬i.val<1 := by omega
      have hi : i.val<K := i.isLt
      apply Complex.ext <;> simp [cell,atCell,TensorPacked.seed,TensorPacked.pad,large,h,real,
        show P+2*i+1≠P by omega,zero (P+2*i) (by omega) (by omega),
        zero (P+2*i+1) (by omega) (by omega)]
  · intro j h
    rw [real,if_neg (show j≠P by omega),fr _ h,bd.1]
    rfl
  · intro j h64 h65 h66
    simp [t,v,setR,setI,write,h64,ui j h64 h65,bi j h66 h65,ai j h64 h65]

end SeparatedGMM.MachineTensorSeed
