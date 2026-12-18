import SeparatedGMM.MachineReject

/-! Compiled scalar Gaussian simulator. Each positive-pilot call consumes one
block of sample differences and one block of fair bits at their actual tape offsets. -/
namespace SeparatedGMM.MachineGaussian
open Machine MachineCompiler MachineInput MachineSigns MachineSamples MachinePilot

def positive := Stmt.seq (readFirst 16 17) (.seq (.prim (.literal 23 0) rfl)
  (.seq MachineReject.scan (.seq normalized (.prim (.add 13 13 23) rfl))))

def discard := Stmt.seq (readFirst 16 17) (.seq normalized (.prim (.literal 13 0) rfl))

def code := Stmt.branch (.le 29 28) discard positive

/-- Registers 11, 16, 17, 20, 21 and 24 contain counts and addresses.
The array starts above the scalar scratch addresses 2 through 10. -/
structure Layout (s : State) (base root L : ℕ) : Prop where
  reserved : 10<base
  signCount : s.ints 11=root^2
  sum : s.ints 13=8
  one : s.ints 14=9
  denom : s.ints 15=10
  readCount : s.ints 16=L+L
  readPtr : s.ints 17=base
  left : s.ints 20=base+(L-1)
  right : s.ints 21=base+L+(L-1)
  temp : s.ints 22=2
  jitter : s.ints 23=3
  scanCount : s.ints 24=L
  square : s.ints 25=5
  fac : s.ints 26=6
  cutoff : s.ints 27=7

def block {d n} (tape : Tape d n) (s : State) (root L : ℕ)
    (ho : s.samples+(L+L)≤n) (hb : s.coins+root^2≤n) : GaussianTape.Block d root L :=
  (bits tape s.coins (root^2) hb,observations tape s.samples (L+L) ho)

def cost (d root L : ℕ) := (40+4*d)*(L+L)+80*L+56*root^2+64

def keptInt (j : ℕ) := j≠11 ∧ j≠12 ∧ j≠16 ∧ j≠17 ∧ j≠20 ∧ j≠21 ∧ j≠24
def keptReal (j : ℕ) := j≠2 ∧ j≠3 ∧ j≠5 ∧ j≠8 ∧ j≠9

structure Frame (s t : State) (base : ℕ) : Prop where
  ints : ∀ j, keptInt j → t.ints j=s.ints j
  reals : ∀ j, j<base → keptReal j → t.reals j=s.reals j

theorem positiveExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (base root L k R : ℕ)
    (η ell : ℝ) (hd : 0<d) (hr : 0<root) (he : 0≤η) (hp : 0<ell)
    (ho : s.samples+(L+L)≤n) (hb : s.coins+root^2≤n) (layout : Layout s base root L)
    (norm : s.reals 10=root) (fac : s.reals 6 = η/(800000000*k*R*ell)) (cutoff : s.reals 7=η^2) :
    ∃ u, Executes xs tape positive s u (cost d root L) ∧
      realReg u 13 = GaussianTape.reader ⟨0,hd⟩ k R root L η ell (block tape s root L ho hb) ∧
      u.samples=s.samples+(L+L) ∧ u.coins=s.coins+root^2 ∧ u.outputRev=s.outputRev ∧ Frame s u base := by
  obtain ⟨a,load,read,mem,_,_,ai,as_,ac,ao⟩ := readFirstExec xs tape 16 17 (L+L) s
    (by decide) hd layout.readCount ho
  let b := setR a 23 0
  have zero : Executes xs tape (.prim (.literal 23 0) rfl) a b 8 := by apply Executes.prim; simp [b,setR,step,place]
  have addr (j : ℕ) (h₁ : j≠17) (h₂ : j≠16) : b.ints j=s.ints j := ai j h₁ h₂
  have small (j : ℕ) (h : j≤10) (nz : j≠3) : b.reals j=s.reals j := by
    have e := mem j (Or.inl (show j<s.ints 17 by rw [layout.readPtr]; exact lt_of_le_of_lt h layout.reserved))
    simp [b,setR,write,ai 23 (by decide) (by decide),layout.jitter,nz,e]
  have ptr : 0<L → b.ints 20=base+(L-1) ∧ b.ints 21=base+L+(L-1) := by
    intro _; simp [addr,layout.left,layout.right]
  have safe : MachineReject.Safe b := by
    constructor <;> simp [MachineReject.clean,addr,layout.fac,layout.cutoff,layout.temp,layout.jitter,layout.square]
  have protected_ (i : Fin L) :
      MachineReject.clean b (base+i) ∧ MachineReject.clean b (base+L+i) := by
    simp only [MachineReject.clean,addr 22 (by decide) (by decide),addr 23 (by decide) (by decide),
      addr 25 (by decide) (by decide),layout.temp,layout.jitter,layout.square]
    have := layout.reserved
    omega
  let z := observations tape s.samples (L+L) ho
  let v (i : Fin L) := s.reals 6*((ScalePilot.makePairs z i).1 ⟨0,hd⟩-(ScalePilot.makePairs z i).2 ⟨0,hd⟩)
  have cb : realReg b 27=η^2 := by simp [realReg,addr,layout.cutoff,small 7 (by decide) (by decide),cutoff]
  have value (i : Fin L) : realReg b 26*(b.reals (base+i)-b.reals (base+L+i))=v i := by
    have r1 := read (Fin.castAdd L i)
    have r2 := read (Fin.natAdd L i)
    have phase : realReg b 26=s.reals 6 := by simp [realReg,addr,layout.fac,small 6 (by decide) (by decide)]
    rw [phase]
    unfold v
    congr 1
    have dj : a.ints 23=3 := (ai 23 (by decide) (by decide)).trans layout.jitter
    have big := layout.reserved
    simp [b,setR,write,dj,show base+(i:ℕ)≠3 by omega,show base+L+(i:ℕ)≠3 by omega]
    simpa +arith [z,observations,ScalePilot.makePairs,layout.readPtr] using congrArg₂ (·-·) r1 r2
  obtain ⟨c,hc,jit,cr,ci,cs,cc,co⟩ := MachineReject.scanExec xs tape L base (base+L) v η he b
    (by simp [addr,layout.scanCount]) ptr safe cb protected_ value
  have c13 : c.ints 13=8 := by simp [ci,addr,layout.sum]
  have c14 : c.ints 14=9 := by simp [ci,addr,layout.one]
  have c15 : c.ints 15=10 := by simp [ci,addr,layout.denom]
  have c23 : c.ints 23=3 := by simp [ci,addr,layout.jitter]
  have cn : realReg c 15=root := by
    change c.reals (c.ints 15)=_
    rw [c15,cr 10 (by simp [MachineReject.clean,addr,layout.temp,layout.jitter,layout.square]),
      small 10 (by decide) (by decide),norm]
  have capc : c.coins+root^2≤n := by simpa [cc,b,setR,ac] using hb
  obtain ⟨t,hs,sum,ti,tr,tc,ts,to_⟩ := normalizedExec xs tape root c hr
    (by simp [ci,addr,layout.signCount]) cn (by omega) (by omega) (by omega) capc
  have tj : realReg t 23=realReg c 23 := by
    change t.reals (t.ints 23)=_
    rw [ti 23 (by decide) (by decide),tr _ (by omega) (by omega)]
    rfl
  let u := setR t 13 (realReg t 13+realReg t 23)
  have add : Executes xs tape (.prim (.add 13 13 23) rfl) t u 8 := .prim rfl
  refine ⟨u,?_,?_,ts.trans (cs.trans as_),?_,to_.trans (co.trans ao),?_⟩
  · convert load.seq (zero.seq (hc.seq (hs.seq add))) using 1; unfold cost; ring
  · have output : realReg u 13=realReg t 13+realReg t 23 := by simp [u,setR,realReg,write]
    rw [output,sum,tj,jit,ScalarSimulator.signs_eq _ (pow_pos hr 2)]
    have seed : realReg b 23=0 := by simp [b,setR,realReg,write]
    rw [seed]
    have coins : c.coins=s.coins := cc.trans ac
    simp only [GaussianTape.reader,if_pos hp]
    change (∑ i, ScalarSimulator.sign (bits tape c.coins (root^2) capc i)) / Real.sqrt ((root^2:ℕ):ℝ) +
      Sampling.firstHit _ 0 L v = (∑ i, ScalarSimulator.sign (bits tape s.coins (root^2) hb i)) / (root:ℝ) +
      Sampling.firstHit _ 0 L _
    simp [v,z,block,fac,coins]
    rfl
  · simpa [cc,b,setR,ac] using tc
  · constructor
    · intro j h
      obtain ⟨h11,h12,h16,h17,h20,h21,h24⟩ := h
      exact (ti j h11 h12).trans ((ci j h20 h21 h24).trans (addr j h17 h16))
    · intro j hj h
      obtain ⟨h2,h3,h5,h8,h9⟩ := h
      have ht13 : t.ints 13=8 := (ti 13 (by decide) (by decide)).trans c13
      have clean : MachineReject.clean b j := by simp [MachineReject.clean,addr,layout.temp,layout.jitter,layout.square,h2,h3,h5]
      change write t.reals (t.ints 13) _ j = _
      rw [ht13,write,if_neg h8,tr j (by rwa [c13]) (by rwa [c14]),cr j clean]
      have below := mem j (Or.inl (show j<s.ints 17 by rwa [layout.readPtr]))
      simp [b,setR,write,ai 23 (by decide) (by decide),layout.jitter,h3,below]

/-- The nonpositive-pilot path returns zero and consumes exactly the same number
of input samples and fair bits. The next stage starts at deterministic offsets. -/
theorem readerExec {d n} (xs : List Bool) (tape : Tape d n) (s : State) (base root L k R : ℕ)
    (η ell : ℝ) (hd : 0<d) (hr : 0<root) (he : 0≤η)
    (ho : s.samples+(L+L)≤n) (hb : s.coins+root^2≤n) (layout : Layout s base root L)
    (norm : s.reals 10=root) (fac : 0<ell → s.reals 6 = η/(800000000*k*R*ell))
    (cutoff : s.reals 7=η^2) (pilot : realReg s 29=ell) (zero : realReg s 28=0) :
    ∃ u credits, Executes xs tape code s u credits ∧ credits≤cost d root L+16 ∧
      realReg u 13=GaussianTape.reader ⟨0,hd⟩ k R root L η ell (block tape s root L ho hb) ∧
      u.samples=s.samples+(L+L) ∧ u.coins=s.coins+root^2 ∧
      u.outputRev=s.outputRev ∧ Frame s u base := by
  by_cases pos : 0<ell
  · obtain ⟨u,exec,val,samples,coins,out,frame⟩ := positiveExec xs tape s base root L k R η ell hd hr he pos
      ho hb layout norm (fac pos) cutoff
    have branch : ¬(Guard.le 29 28).holds s := by change ¬realReg s 29≤realReg s 28; rw [pilot,zero]; exact not_le_of_gt pos
    refine ⟨u,_,Executes.no branch exec,by omega,val,samples,coins,out,frame⟩
  · have branch : (Guard.le 29 28).holds s := by change realReg s 29≤realReg s 28; rw [pilot,zero]; exact le_of_not_gt pos
    obtain ⟨a,load,_,mem,_,_,ai,as_,ac,ao⟩ := readFirstExec xs tape 16 17 (L+L) s (by decide) hd layout.readCount ho
    have low (j : ℕ) (h : j<base) := mem j (Or.inl (show j<s.ints 17 by rwa [layout.readPtr]))
    have a13 : a.ints 13=8 := (ai _ (by decide) (by decide)).trans layout.sum
    have a14 : a.ints 14=9 := (ai _ (by decide) (by decide)).trans layout.one
    have a15 : a.ints 15=10 := (ai _ (by decide) (by decide)).trans layout.denom
    have av : realReg a 15=root := by simpa [realReg,a15,low 10 layout.reserved] using norm
    obtain ⟨b,signs,_,bi,br,bc,bs,bo⟩ := normalizedExec xs tape root a hr
      ((ai _ (by decide) (by decide)).trans layout.signCount) av (by omega) (by omega) (by omega) (by rwa [ac])
    let u := setR b 13 0
    have lit : Executes xs tape (.prim (.literal 13 0) rfl) b u 8 := by apply Executes.prim; simp [u,setR,place,step]
    have b13 := (bi 13 (by decide) (by decide)).trans a13
    refine ⟨u,_,Executes.yes branch (load.seq (signs.seq lit)),?_,?_,bs.trans as_,by simpa [ac] using bc,bo.trans ao,?_,?_⟩
    · unfold cost; omega
    · simp [GaussianTape.reader,pos,realReg,u,setR,write]
    · intro j h
      exact (bi j h.1 h.2.1).trans (ai j h.2.2.2.1 h.2.2.1)
    · intro j hj h
      change write b.reals (b.ints 13) _ j=_
      rw [b13,write,if_neg h.2.2.2.1,br j (by rw [a13]; exact h.2.2.2.1) (by rw [a14]; exact h.2.2.2.2)]
      exact low j hj

end SeparatedGMM.MachineGaussian
