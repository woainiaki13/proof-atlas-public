import SeparatedGMM.MachineSavedMaskRecord
import SeparatedGMM.MachineAffineGram

/-! Unpack the saved history into contiguous coordinate rows and construct its
deletion-radius array, including the case of an empty history. -/
namespace SeparatedGMM.MachineSavedMaskRows
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineGroupRecords PhaseRecovery MachineBasinNearest MachineSavedMaskRecord

def init : List Assignment := [.copy 1150 1069,.copy 1151 1863,.copy 1864 1207,.copy 1865 1068]
def code := Stmt.seq (assignments init) (countdown 1865 one)
def cost (p H : ℕ) := (48*p+88)*H+40
abbrev fixed (j : ℕ) := kept j ∧ j≠1865

structure Prefix {p} (s t : State) (F : List (Estimate (Vec p))) (src co ra : ℕ) (cut factor : ℝ) (i : ℕ) : Prop extends IO s t where
  reader : t.ints 1150=src+i*(p+1)
  writer : t.ints 1151=co+i*p
  radius : t.ints 1864=ra+i
  regs : ∀ z,fixed z → t.ints z=s.ints z
  mem : ∀ z,(z<co ∨ co+i*p≤z) → (z<ra ∨ ra+i≤z) → t.reals z=s.reals z
  points : ∀ j : Fin F.length,j.val< i → ∀ u : Fin p,t.reals (co+j.val*p+u.val)=(F.get j).center u
  values : ∀ j : Fin F.length,j.val< i → t.reals (ra+j)=adjusted (F.get j).scale cut factor

theorem execute {D n p} (xs : List Bool) (tape : Tape D n) (s : State) (F : List (Estimate (Vec p)))
    (src co ra : ℕ) (dim : s.ints 1024=p) (count : s.ints 1068=F.length) (read : s.ints 1069=src)
    (dst : s.ints 1863=co) (rad : s.ints 1207=ra) (lo : src+F.length*(p+1)≤co)
    (hi : co+F.length*p≤ra) (act : s.ints 1860<co) (factor : s.ints 1861<co) (stored : stores s.reals src (words F)) :
    ∃ t c,Executes xs tape code s t c ∧ c≤cost p F.length ∧
      Prefix s t F src co ra (realReg s 1860) (realReg s 1861) F.length := by
  let H:=F.length
  let cfg i t:=Prefix s t F src co ra (realReg s 1860) (realReg s 1861) i
  let a:=assigned s init
  have st : cfg 0 a := by
    refine ⟨⟨rfl,rfl,rfl,rfl⟩,by simpa using read,by simpa using dst,by simpa using rad,?_,fun _ _ _=>rfl,by simp,by simp⟩
    intro z h; rcases h with ⟨⟨sr,ow,_,rv⟩,ct⟩; simp [a,init,assigned,Assignment.act,setI,write,sr,ow,rv,ct]
  have each (i : ℕ) (small : i<H) (u : State) (iv : cfg i u) (_ : u.ints 1865=H-i) :
      ∃ t c,Executes xs tape one (setI u 1865 (H-(i+1))) t c ∧ c≤48*p+64 ∧ cfg (i+1) t ∧ t.ints 1865=H-(i+1) := by
    let v := setI u 1865 (H-(i+1))
    let j : Fin F.length := ⟨i,small⟩
    have vi (z : ℕ) (ne : z≠1865) : v.ints z=u.ints z := by simp [v,setI,write,ne]
    have hold (z : ℕ) (hz : fixed z) : v.ints z=s.ints z := (vi z hz.2).trans (iv.regs z hz)
    have si : v.ints 1150=src+i*(p+1) := (vi _ (by decide)).trans iv.reader
    have di : v.ints 1151=co+i*p := (vi _ (by decide)).trans iv.writer
    have ri : v.ints 1864=ra+i := (vi _ (by decide)).trans iv.radius
    have rb := Nat.mul_le_mul_right (p+1) small; rw [Nat.succ_mul] at rb
    have cb := Nat.mul_le_mul_right p small; rw [Nat.succ_mul] at cb
    change src+H*(p+1)≤co at lo; change co+H*p≤ra at hi
    obtain ⟨t,c,ex,bt,fr⟩ := oneExec xs tape v ((hold _ (by decide)).trans dim)
      (by rw [si,di];omega) (by rw [di,ri];omega)
      (by rw [hold _ (by decide),di];omega) (by rw [hold _ (by decide),di];omega)
    have raw (z : ℕ) (h : z<co) : v.reals z=s.reals z := iv.mem z (Or.inl h) (Or.inl (by omega))
    have ij := atPack F s.reals stored j
    have pass (z : ℕ) (o : z<co+i*p ∨ co+(i+1)*p≤z) (or_ : z≠ra+i) : t.reals z=v.reals z :=
      fr.cells _ (by rw [di];rw [Nat.succ_mul] at o;omega) (by rwa [ri])
    refine ⟨t,c,ex,bt,⟨⟨fr.samples.trans iv.samples,fr.coins.trans iv.coins,fr.output.trans iv.output,
      fr.inputPos.trans iv.inputPos⟩,?_,?_,?_,fun z hf=>(fr.regs _ hf.1).trans (hold z hf),?_,?_,?_⟩,?_⟩
    · rw [fr.src,si,Nat.succ_mul];omega
    · rw [fr.dst,di,Nat.succ_mul];omega
    · rw [fr.rad,ri];omega
    · intro z h0 h1; rw [Nat.succ_mul] at h0
      exact (pass _ (by rw [Nat.succ_mul];omega) (by omega)).trans (iv.mem _ (by omega) (by omega))
    · intro x xh y
      by_cases eq : x.val=i
      · have same : x=j := Fin.ext eq; subst x
        have val:=fr.coords y y.isLt; rw [si,di,raw _ (by have := y.isLt;omega)] at val
        exact val.trans (ij.1 y)
      · have xend := Nat.mul_le_mul_right p (show x.val+1≤ i by omega); rw [Nat.succ_mul] at xend
        exact (pass _ (Or.inl (by have := y.isLt;omega)) (by have := y.isLt;omega)).trans (iv.points x (by omega) y)
    · intro x xh
      by_cases eq : x.val=i
      · have same : x=j := Fin.ext eq; subst x
        have val := fr.value
        rw [si,ri,raw _ (by omega)] at val
        have cc : realReg v 1860=realReg s 1860 := by unfold realReg;rw [hold _ (by decide),raw _ act]
        have fc : realReg v 1861=realReg s 1861 := by unfold realReg;rw [hold _ (by decide),raw _ factor]
        rw [cc,fc] at val
        exact val.trans (congrArg (fun q=>adjusted q _ _) ij.2)
      · exact (pass _ (Or.inr (by rw [Nat.succ_mul];omega)) (by omega)).trans (iv.values x (by omega))
    · rw [fr.regs _ (by decide)]; simp [v,setI,write]
  have len : a.ints 1865=H := count
  obtain ⟨t,c,ex,bnd,f,_⟩ := MachineAffineGram.boundedCountdown xs tape one 1865 H (48*p+64) cfg each 0 (by omega) a st (by simpa using len)
  refine ⟨t,_,(assignmentsExec xs tape init s).seq ex,?_,f⟩
  change 32+c≤(48*p+88)*H+40
  simp only [Nat.sub_zero,show 48*p+64+24=48*p+88 by omega] at bnd; omega

end SeparatedGMM.MachineSavedMaskRows
