import SeparatedGMM.MachineNearestRow
/-! From unlabelled observations and provisional centers in row-major order,
produce a contiguous real array of zero-based nearest-center labels. -/
namespace SeparatedGMM.MachineBasinNearest
open Machine MachineCompiler MachineInput MachineOutput MachineSigns

def layoutOps : List Atom := [.num 482 0,.num 483 1,.num 484 2,.num 485 3,.num 486 4,.num 487 5,.lit 485 1]
def storeOps : List Atom := [.copy 475 487,.inc 475,.mov 473 480]
def rowBody := Stmt.seq classify (block storeOps)
def program := Stmt.seq (block layoutOps) (countdown 470 rowBody)
def cost (N k d : ℕ) := 56+(rowCost k d+24+24)*N+8

/-- Integer inputs 470 through 475 are N, k, d, observation base, center
base and label base. On return both streaming pointers are one past their
respective arrays; the real scratch segment is 0 to 5. -/
structure Frame (s t : State) (i d : ℕ) : Prop extends IO s t where
  observation : t.ints 473=s.ints 473+i*d
  labels : t.ints 475=s.ints 475+i
  ints : ∀ j,j≠470 → j≠473 → j≠475 → (j<476 ∨ 487<j) → t.ints j=s.ints j
  cells : ∀ j,6≤j → (j<s.ints 475 ∨ s.ints 475+i≤j) → t.reals j=s.reals j

private structure StateAt {N k d : ℕ} (s t : State) (X : Fin N → Point d) (c : Fin k → Point d)
    (hk : 0<k) (i : ℕ) : Prop extends Frame s t i d where
  ready : Ready t
  saved : ∀ j : Fin N, j.val < i → t.reals (s.ints 475+j.val)=((BasinNearest.nearest hk c (X j)).val:ℝ)

/-- The same finite command handles every batch size and dimension. Its
integer-valued real labels agree with the mathematical minimum on every
input, including arbitrarily many exact distance ties. -/
theorem execute {D n N k d : ℕ} (xs : List Bool) (tape : Tape D n) (s : State) (hk : 0<k)
    (X : Fin N → Point d) (c : Fin k → Point d)
    (count : s.ints 470=N) (width : s.ints 471=k) (dim : s.ints 472=d)
    (safeX : 6≤s.ints 473) (safeC : 6≤s.ints 474) (safeL : 6≤s.ints 475)
    (apartX : s.ints 473+N*d≤s.ints 475) (apartC : s.ints 474+k*d≤s.ints 475)
    (observed : ∀ i : Fin N,∀ j : Fin d,s.reals (s.ints 473+i.val*d+j.val)=X i j)
    (centers : ∀ i : Fin k,∀ j : Fin d,s.reals (s.ints 474+i.val*d+j.val)=c i j) :
    ∃ t, Executes xs tape program s t (cost N k d) ∧ Frame s t N d ∧ t.ints 470=0 ∧
      ∀ i : Fin N, t.reals (s.ints 475+i.val)=((BasinNearest.nearest hk c (X i)).val:ℝ) := by
  let a := runBlock layoutOps s
  have ai (j : ℕ) (hj : j<482 ∨ 487<j) : a.ints j=s.ints j := by
    have n₀ : j≠482 := by omega
    have n₁ : j≠483 := by omega
    have n₂ : j≠484 := by omega
    have n₃ : j≠485 := by omega
    have n₄ : j≠486 := by omega
    have n₅ : j≠487 := by omega
    simp [a,runBlock,layoutOps,Atom.act,setI,setR,write,n₀,n₁,n₂,n₃,n₄,n₅]
  have apt (j : Fin 6) : a.ints (482+j.val)=j.val := by
    fin_cases j <;> rfl
  have start : StateAt s a X c hk 0 :=
    ⟨⟨runIO _ _,by simpa using ai 473 (by decide),by simpa using ai 475 (by decide),
       fun j _ _ _ h => ai j (by omega),
       fun j hj _ => by simp [a,layoutOps,runBlock,Atom.act,setI,setR,write,show j≠3 by omega]⟩,
      ⟨apt,by simp [a,layoutOps,runBlock,Atom.act,setI,setR,write]⟩,fun j hj => by omega⟩
  have initCnt : a.ints 470=N-0 := by rw [ai _ (by decide),count,Nat.sub_zero]
  have one (i : ℕ) (hi : i<N) (u : State) (h : StateAt s u X c hk i) (_ : u.ints 470=N-i) :
      ∃ t, Executes xs tape rowBody (setI u 470 (N-(i+1))) t (rowCost k d+24) ∧
        StateAt s t X c hk (i+1) ∧ t.ints 470=N-(i+1) := by
    let v := setI u 470 (N-(i+1))
    have vi (j : ℕ) (ne : j≠470) : v.ints j=u.ints j := by simp [v,setI,write,ne]
    have unchanged (j : ℕ) (hn₀ : j≠470) (hn₁ : j≠473) (hn₂ : j≠475) (rg : j<476 ∨ 487<j) :=
      (vi _ hn₀).trans (h.ints _ hn₀ hn₁ hn₂ rg)
    have vx : v.ints 473=s.ints 473+i*d := (vi _ (by decide)).trans h.observation
    have vc : v.ints 474=s.ints 474 := unchanged _ (by decide) (by decide) (by decide) (by decide)
    have vl : v.ints 475=s.ints 475+i := (vi _ (by decide)).trans h.labels
    have vr : Ready v := ⟨fun j => (vi _ (by omega)).trans (h.ready.ptr j),h.ready.unit⟩
    have xr (j : Fin d) : v.reals (v.ints 473+j.val)=X ⟨i,hi⟩ j := by
      rw [vx]; change u.reals _=_
      have high := Nat.mul_le_mul_right d (show i+1≤N by omega)
      rw [Nat.add_mul,one_mul] at high
      exact (h.cells _ (by omega) (Or.inl (by have := j.isLt; omega))).trans (observed ⟨i,hi⟩ j)
    have cr (q : Fin k) (j : Fin d) : v.reals (v.ints 474+q.val*d+j.val)=c q j := by
      rw [vc]; change u.reals _=_
      have high := Nat.mul_le_mul_right d (show q.val+1≤k from q.isLt)
      rw [Nat.add_mul,one_mul] at high
      exact (h.cells _ (by omega) (Or.inl (by have := j.isLt; omega))).trans (centers q j)
    obtain ⟨w,ex,wf,wend,wl⟩ := classifyExec xs tape v hk (X ⟨i,hi⟩) c vr
      ((unchanged _ (by decide) (by decide) (by decide) (by decide)).trans dim)
      ((unchanged _ (by decide) (by decide) (by decide) (by decide)).trans width)
      (by rw [vx]; omega) (by rw [vc]; exact safeC) xr cr
    let t := runBlock storeOps w
    have wt : w.ints 475=s.ints 475+i := (wf.ints _ (by decide) (by decide) (by decide) (by decide)).trans vl
    have wp (j : Fin 6) := (wf.ints (482+j.val) (by omega) (by omega) (by omega) (by omega)).trans (vr.ptr j)
    have w5 : w.ints 487=5 := wp ⟨5,by decide⟩
    have ti (q : ℕ) (h₁ : q≠473) (h₂ : q≠475) : t.ints q=w.ints q := by
      simp [t,storeOps,runBlock,Atom.act,setI,setR,write,h₁,h₂]
    have cell (q : ℕ) (ne : q≠s.ints 475+i) : t.reals q=w.reals q := by
      simp [t,storeOps,runBlock,Atom.act,setI,setR,write,wt,ne]
    have obsNext : t.ints 473=s.ints 473+(i+1)*d := by
      simp [t,storeOps,runBlock,Atom.act,setI,setR,write,wend,vx,Nat.add_mul,Nat.add_assoc]
    have labNext : t.ints 475=s.ints 475+(i+1) := by
      simp [t,storeOps,runBlock,Atom.act,setI,setR,write,wt,Nat.add_assoc]
    have keepI (q : ℕ) (h₀ : q≠470) (h₁ : q≠473) (h₂ : q≠475) (rg : q<476 ∨ 487<q) :
        t.ints q=s.ints q :=
      (ti q h₁ h₂).trans ((wf.ints q (by omega) (by omega) (by omega) (by omega)).trans (unchanged q h₀ h₁ h₂ rg))
    have keepR (q : ℕ) (lo : 6≤q) (out : q<s.ints 475 ∨ s.ints 475+(i+1)≤q) :
        t.reals q=s.reals q :=
      (cell q (by omega)).trans ((wf.cells q (Or.inr lo)).trans (h.cells q lo (by omega)))
    have streams : IO s t := h.toFrame.toIO.trans ((show IO u v from ⟨rfl,rfl,rfl,rfl⟩).trans
      (wf.toIO.trans (runIO storeOps w)))
    have rd : Ready t := ⟨fun j => (ti _ (by omega) (by omega)).trans (wp j),
      (cell _ (by omega)).trans ((wf.cells 3 (Or.inl rfl)).trans vr.unit)⟩
    refine ⟨t,ex.seq (blockExec xs tape storeOps w),⟨⟨streams,obsNext,labNext,keepI,keepR⟩,rd,?_⟩,?_⟩
    · intro q hq
      rcases Nat.lt_or_ge q.val i with old|new_
      · exact (cell _ (by omega)).trans ((wf.cells _ (Or.inr (by omega))).trans (h.saved q old))
      · have eq : q=⟨i,hi⟩ := Fin.ext (show q.val=i by omega)
        subst q
        simp [t,storeOps,runBlock,Atom.act,setI,setR,realReg,write,wt,w5,wl]
    · rw [ti _ (by decide) (by decide),wf.ints _ (by decide) (by decide) (by decide) (by decide)]
      simp [v,setI,write]
  obtain ⟨t,ex,done_,tc⟩ := MachineLoop.invariant xs tape rowBody 470 N (rowCost k d+24)
    (fun i t => StateAt s t X c hk i) one 0 (by omega) a start initCnt
  refine ⟨t,?_,done_.toFrame,tc,fun i => done_.saved i i.isLt⟩
  exact (blockExec xs tape layoutOps s).seq ex

/-- Joint arithmetic cost, including the materialized real label table. -/
theorem costBound (N k d : ℕ) : cost N k d ≤ 512*(N+k+d+1)^3 := by
  let S := N+k+d+1
  have nS : N≤S := by dsimp [S]; omega
  have kS : k-1≤S := by dsimp [S]; omega
  have dS : d≤S := by dsimp [S]; omega
  have one : 1≤S := by dsimp [S]; omega
  have sq : S≤S^2 := le_self_pow one (by decide)
  have cu : S≤S^3 := le_self_pow one (by decide)
  have ds : distCost d≤96*S := by unfold distCost; omega
  have step : (8+distCost d+32+24)*(k-1) ≤ 160*S^2 := by
    calc
      _ ≤ (160*S)*S := Nat.mul_le_mul (by omega) kS
      _ = _ := by ring
  have row : rowCost k d+24+24≤400*S^2 := by unfold rowCost; omega
  have loop_ : (rowCost k d+24+24)*N≤400*S^3 := by
    calc
      _ ≤ (400*S^2)*S := Nat.mul_le_mul row nS
      _ = _ := by ring
  change 56+_+8≤512*S^3
  omega

end SeparatedGMM.MachineBasinNearest
