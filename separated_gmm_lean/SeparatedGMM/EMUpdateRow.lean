import SeparatedGMM.EMUpdateMeans
import SeparatedGMM.EMUpdatePrepare

/-! One full in-place component update for observed, unnormalised responsibility
sums, with its two cursors advanced to the next row. -/
namespace SeparatedGMM.EMUpdateRow
open Machine MachineCompiler MachineInput MachineSigns MachineEMLoops MachineEMArith EMUpdateControl ObservedEM
variable {d k n : ℕ}

def tailOps : List Block := [EMUpdateMeans.code,command finalizeScaleOps,.op (.bump 45),.op (.bump 46)]
def code := many (EMUpdatePrepare.ops++tailOps)
def Clean (j : ℕ) := j≠12 ∧ j≠15 ∧ j≠17 ∧ j≠18 ∧ j≠19 ∧ j≠20
theorem clean_high {j : ℕ} (h : 22<j) : Clean j := by unfold Clean; omega

structure Output (s t : State) (dep p m : ℕ) (q : Parameters k d) (i : Fin k) : Prop where
  ints : IntFrame dep s t
  pc : t.ints (ptr 45)=p+1+d+1
  mc : t.ints (ptr 46)=m+1+d+1
  weight : t.reals p=(q.weight i:ℝ)
  center : ∀ j : Fin d,t.reals (p+1+j)=q.center i j
  scale : t.reals (p+1+d)=(q.scale i:ℝ)
  mem : ∀ j, Clean j → (j<p ∨ p+1+d<j) → t.reals j=s.reals j

theorem execute {budget : ℕ} (xs : List Bool) (tape : Tape d budget) (dep : ℕ) (s : State) {p m : ℕ}
    (pc : s.ints (ptr 45)=p) (mc : s.ints (ptr 46)=m) (hp : 22<p) (hm : 22<m)
    (apart : p+1+d<m ∨ m+1+d<p) (f : Fixed s) (hz : readR s 0=0) (N : readR s 2=n) (D : readR s 3=d)
    (hdi : s.ints 0=d) (hd : 0<d) (hk : 0<k) (hn : 0<n) (H : ℕ) (q : Parameters k d) {hmin : ℝ}
    (hminp : 0<hmin) (batch : Fin n→Point d) (i : Fin k)
    (center : ∀ j : Fin d,s.reals (p+1+j)=q.center i j) (scale : s.reals (p+1+d)=q.scale i)
    (mass : s.reals m=∑ b,resp H q hmin i (batch b))
    (first : ∀ j : Fin d,s.reals (m+1+j)=∑ b,resp H q hmin i (batch b)*z q i (batch b) j)
    (second : s.reals (m+1+d)=∑ b,resp H q hmin i (batch b)*radiusSq q i (batch b))
    (ok : Accepted q (moments (resp H q hmin) q batch)) :
    ∃ t, Runs xs tape code dep s t ∧ Output s t dep p m (update hk hn H q hmin hminp batch) i := by
  let M := moments (resp H q hmin) q batch
  let out := update hk hn H q hmin hminp batch
  have mm : s.reals m/readR s 2=M.mass i := by rw [mass,N]; rfl
  have np : 0<readR s 2 := by rw [N]; exact_mod_cast hn
  obtain ⟨a,ea,ha⟩ := EMUpdatePrepare.prepare xs tape dep s pc mc hp hm f hz np (by rw [mm]; exact ok.1 i) hdi
  have af := ha.ints.fixed f
  have areg (j : ℕ) (hj : j≤22) (h12 : j≠12) (h17 : j≠17) (h19 : j≠19) : readR a j=readR s j := by
    change a.reals (a.ints (ptr j))=s.reals (s.ints (ptr j))
    rw [af j hj,f j hj,ha.memory j h12 h17 h19 (by omega)]
  have a0 := (areg 0 (by decide) (by decide) (by decide) (by decide)).trans hz
  have a2 := (areg 2 (by decide) (by decide) (by decide) (by decide)).trans N
  have a3 := (areg 3 (by decide) (by decide) (by decide) (by decide)).trans D
  have a12 := ha.scale.trans scale
  have a19 := ha.mass.trans mm
  have raw (j : ℕ) (hj : m≤j) (hi : j≤m+1+d) : a.reals j=s.reals j :=
    ha.memory j (by omega) (by omega) (by omega) (by omega)
  have sh (j : Fin d) : EMUpdateMeans.shift a (m+1) j=M.first i j/M.mass i := by
    unfold EMUpdateMeans.shift; rw [a19,a2,raw _ (by omega) (by omega),first j]; rfl
  obtain ⟨b,eb,hb⟩ := EMUpdateMeans.scan xs tape dep a ha.pc ha.mc (by omega) (by omega) (by omega)
    af a0 (by rw [a2]; exact_mod_cast hn) (by rw [a19]; exact ok.1 i) ((ha.ints _ (protected_low (by decide))).trans hdi)
  have bf := hb.ints.fixed af
  have breg (j : ℕ) (hj : j≤22) (h15 : j≠15) (h17 : j≠17) (h20 : j≠20) : readR b j=readR a j := by
    change b.reals (b.ints (ptr j))=a.reals (a.ints (ptr j))
    rw [af j hj,bf j hj,hb.mem j h15 h17 h20 (by omega)]
  have b0 := (breg 0 (by decide) (by decide) (by decide) (by decide)).trans a0
  have b2 := (breg 2 (by decide) (by decide) (by decide) (by decide)).trans a2
  have b3 := (breg 3 (by decide) (by decide) (by decide) (by decide)).trans a3
  have b12 := (breg 12 (by decide) (by decide) (by decide) (by decide)).trans a12
  have b19 := (breg 19 (by decide) (by decide) (by decide) (by decide)).trans a19
  have b46 : readR b 46=∑ l,resp H q hmin i (batch l)*radiusSq q i (batch l) := by
    change b.reals (b.ints (ptr 46))=_
    rw [hb.mcur,hb.mem _ (by omega) (by omega) (by omega) (by omega),raw _ (by omega) (by omega),second]
  have b17 : readR b 17=∑ j,(M.first i j/M.mass i)^2 := by
    rw [hb.accum,ha.sum,zero_add,←Fin.sum_univ_eq_sum_range]; simp_rw [sh]
  have var : (readR b 12)^2/readR b 3*((readR b 46/readR b 2)/readR b 19-readR b 17)=variance q M i := by
    rw [b12,b3,b46,b2,b19,b17]; rfl
  obtain ⟨pass,val⟩ := scaleSpec b bf b0 (by rw [b2]; exact_mod_cast hn)
    (by rw [b19]; exact ok.1 i) (by rw [b3]; exact_mod_cast hd) (by rw [var]; exact ok.2 i)
  obtain ⟨wd,md,sd⟩ := accepted_fields hk hn H q hminp batch ok i
  have S : readR (MachineEMArith.run b finalizeScaleOps) 45=out.scale i := by
    rw [val,var,←sd,Real.sqrt_sq (NNReal.coe_nonneg _)]
  let c := MachineEMArith.run b finalizeScaleOps
  let u := bump c 45
  let t := bump u 46
  have ci : c.ints=b.ints := sameInts ..
  have rows : c.ints (ptr 45)=p+1+d := (congrFun ci _).trans hb.pcur
  have cmem (j : ℕ) (h15 : j≠15) (h18 : j≠18) (hs : j≠p+1+d) : t.reals j=b.reals j := by
    change c.reals j=_; apply runKeeps
    intro op hh; simp [finalizeScaleOps] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Scalar.dst,bf 15 (by decide),bf 18 (by decide),hb.pcur,h15,h18,hs]
  obtain ⟨e,ee,_⟩ := runExec xs tape finalizeScaleOps b dep pass
  have rest : Runs xs tape (many tailOps) dep a t := eb.seq ((show Runs xs tape _ dep b c from ⟨_,ee⟩).seq
    ((runsBump c 45 dep).seq ((runsBump u 46 dep).seq (Runs.done t dep))))
  refine ⟨t,ea.manyAppend rest,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j h; calc
      t.ints j = b.ints j := by simp [t,u,bump,setI,write,h.1,h.2.1,ci]
      _ = s.ints j := (hb.ints j h).trans (ha.ints j h)
  · simp [t,u,bump,setI,write,show ptr 45≠ptr 46 by decide,ci,hb.pcur]
  · simp [t,u,bump,setI,write,show ptr 46≠ptr 45 by decide,ci,hb.mcur]
  · rw [cmem _ (by omega) (by omega) (by omega),hb.mem _ (by omega) (by omega) (by omega) (by omega),ha.weight,mm,wd]
  · intro j
    rw [cmem _ (by omega) (by omega) (by omega),hb.updated j j.isLt,sh j,ha.memory _ (by omega) (by omega) (by omega) (by omega),center j,a12,md]; rfl
  · change c.reals (p+1+d)=_; change c.reals (c.ints (ptr 45))=_ at S; rwa [rows] at S
  · intro j h outR; rcases h with ⟨h12,h15,h17,h18,h19,h20⟩
    rw [cmem _ h15 h18 (by omega),hb.mem _ h15 h17 h20 (by omega),ha.memory _ h12 h17 h19 (by omega)]
end SeparatedGMM.EMUpdateRow
