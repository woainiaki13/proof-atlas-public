import SeparatedGMM.MachineHighScalars
import SeparatedGMM.MachineSavedMask

/-! Construct the exact activation, deletion, pair, norm and training thresholds
for the current band. All five scalar outputs occupy adjacent durable cells. -/
noncomputable section
namespace SeparatedGMM.MachineSavedMaskScalars
open Machine MachineCompiler MachineInput MachineSigns MachineGaussianBatch MachineBasin MachinePublicConversions

def casts : List (ℕ×ℕ) := [(1024,2),(1030,3),(1204,4)]
def ptrs : List Assignment := (List.range 18).map (fun j => .const (1870+j) j)
def arithmetic : List RealOp := [
  .cp 1875 1070,.cp 1876 1081,.lit 1877 1,.lit 1878 2,.root 1879 1878,
  .root 1872 1872,.mul 1873 1878 1873,.root 1873 1873,.root 1874 1874,
  .lit 1880 69,.mul 1880 1880 1876,.sub 1880 1877 1880,.mul 1880 1875 1880,
  .lit 1881 68,.mul 1881 1881 1876,.add 1881 1877 1881,.mul 1881 1874 1881,
  .lit 1882 3,.mul 1882 1882 1876,.add 1882 1877 1882,.mul 1883 1879 1875,.mul 1883 1883 1874,.mul 1882 1883 1882,
  .lit 1883 4,.mul 1883 1883 1875,.add 1884 1872 1873,.mul 1883 1883 1884,
  .lit 1884 85,.mul 1884 1884 1876,.sub 1884 1877 1884,.mul 1884 1884 1884,
  .mul 1885 1875 1875,.mul 1885 1878 1885,.mul 1884 1885 1884,.root 1884 1884]
def output : List RealOp := [.cp 1860 1880,.cp 1861 1881,.cp 1208 1882,.cp 1209 1883,.cp 1862 1884]
def code := Stmt.seq (convertList casts) (.seq (assignments ptrs) (.seq (ops arithmetic) (ops output)))
def charge (p n m : ℕ) := 32*p+48+(32*n+48)+(32*m+48)+8*ptrs.length+8*arithmetic.length+8*output.length

structure Outputs (s : State) (a : ℕ) (p n m : ℕ) (b e : ℝ) : Prop where
  active : s.reals a=b*(1-Screen.activeSlack 16*e)
  factor : s.reals (a+1)=Real.sqrt m*(1+Screen.radiusSlack 16*e)
  pair : s.reals (a+2)=Real.sqrt 2*b*Real.sqrt m*(1+3*e)
  norm : s.reals (a+3)=PhysicalEdge.normCut b p n
  gain : s.reals (a+4)=Real.sqrt (2*b^2*(1-Screen.lowerSlack 16*e)^2)

structure Ports (s : State) (a : ℕ) : Prop where
  active : s.ints 1860=a
  factor : s.ints 1861=a+1
  pair : s.ints 1208=a+2
  norm : s.ints 1209=a+3
  gain : s.ints 1862=a+4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2800000 in
theorem execute {D obs} (xs : List Bool) (tape : Tape D obs) (s : State) (a p n m : ℕ) (b e : ℝ)
    (pp : s.ints 1024=p) (nn : s.ints 1030=n) (mm : s.ints 1204=m)
    (pb : 30≤s.ints 1070) (pe : 30≤s.ints 1081) (bv : realReg s 1070=b) (ee : realReg s 1081=e)
    (low : 30≤a) (ports : Ports s a) :
    ∃ t,Executes xs tape code s t (charge p n m) ∧ Outputs t a p n m b e ∧
      (∀ z,30≤z → (z<a ∨ a+5≤z) → t.reals z=s.reals z) ∧
      (∀ j,(j<49 ∨ 52≤j) → (j<1870 ∨ 1888≤j) → t.ints j=s.ints j) ∧ Stable s t := by
  obtain ⟨v,ev,val,vi,vr,vs,vc,vo⟩ := calcExec xs tape casts (by simp [casts]) (by simp [casts]) (by decide) s
  let u := assigned v ptrs
  have init := assignmentsExec xs tape ptrs v
  have vp (i : ℕ) (h : i<1870 ∨ 1888≤ i) : u.ints i=v.ints i := by
    rcases h with small|large
    · exact MachineFrame.intsKeep init (lo:=1870) (by decide) small
    · exact MachineUpperFrame.keep init (bound:=1888) (by decide) large
  have data (i : ℕ) (h : 30≤ i) : u.reals i=s.reals i := vr i (by omega) (by simp [casts]; omega)
  have u2 : u.reals 2=(p:ℝ) := (val (1024,2) (by decide)).trans (by rw [pp])
  have u3 : u.reals 3=(n:ℝ) := (val (1030,3) (by decide)).trans (by rw [nn])
  have u4 : u.reals 4=(m:ℝ) := (val (1204,4) (by decide)).trans (by rw [mm])
  have ureg (i : ℕ) (h : 52≤ i) (up : i<1870) : u.ints i=s.ints i := (vp _ (by omega)).trans (vi _ (by omega))
  have local_ (i : ℕ) (l : 1870≤ i) (h : i<1888) : u.ints i=i-1870 := by interval_cases i <;> rfl
  have ube : u.reals (s.ints 1070)=b := (data _ pb).trans bv
  have uee : u.reals (s.ints 1081)=e := (data _ pe).trans ee
  have neE (i : ℕ) (h : i≤17) : s.ints 1081≠i := by omega
  have good : validOps u arithmetic := by
    simp (disch := decide) [arithmetic,validOps,RealOp.ok,RealOp.eval,setR,realReg,write,local_,ureg,neE,ube,uee,u2,u3,u4]
    exact ⟨by positivity,mul_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg b)) (mul_self_nonneg _)⟩
  let w := evalOps u arithmetic
  have ec := opsExec xs tape arithmetic u good
  obtain ⟨wi,ws,wm⟩ := opsFrame arithmetic u
  have rts : Ports w a := by
    obtain ⟨ac,f,pa,no,g⟩:=ports
    constructor <;> (rw [wi,ureg _ (by decide) (by decide)]; assumption)
  let t := evalOps w output
  have eo := opsExec xs tape output w (by trivial)
  obtain ⟨ti,ts,tm⟩ := opsFrame output w
  have vals : Outputs w 10 p n m b e := by
    constructor <;> simp (disch := decide) [w,arithmetic,evalOps,RealOp.eval,setR,realReg,write,local_,ureg,neE,
      ube,uee,u2,u3,u4,Screen.lowerSlack,Screen.radiusSlack,Screen.activeSlack,PhysicalEdge.normCut,pow_two] <;> norm_num
  have ptr (i : ℕ) (l : 1870≤ i) (h : i<1888) : w.ints i=i-1870 := (congrFun wi i).trans (local_ i l h)
  have neq (j i : ℕ) (h : j≤17) : j≠a+i := by omega
  have ne0 (j : ℕ) (h : j≤17) : j≠a := by omega
  have wo : Outputs t a p n m b e := by
    obtain ⟨act,fac,pair_,norm_,gain_⟩ := vals
    constructor <;> simp (disch := decide) [t,output,evalOps,RealOp.eval,setR,realReg,write,
      rts.active,rts.factor,rts.pair,rts.norm,rts.gain,ptr,neq,ne0,act,fac,pair_,norm_,gain_]
  have fee : cost s casts=32*p+48+(32*n+48)+(32*m+48) := by simp [cost,casts,pp,nn,mm,Nat.add_assoc]
  rw [fee] at ev
  have ex : Executes xs tape code s t (charge p n m) := by
    convert ev.seq (init.seq (ec.seq eo)) using 1
  refine ⟨t,ex,wo,?_,fun j h st=>(congrFun ti j).trans ((congrFun wi j).trans ((vp _ st).trans (vi _ h))),
    ⟨ts.samples.trans (ws.samples.trans vs),ts.coins.trans (ws.coins.trans vc),ts.output.trans (ws.output.trans vo),
      MachineAffineFrame.inputPos ex (by decide)⟩⟩
  intro j lo outside
  apply (tm j ?_).trans ((wm j ?_).trans (data j lo))
  · intro x hx
    simp only [output,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp only [RealOp.dest,rts.active,rts.factor,rts.pair,rts.norm,rts.gain] <;> omega
  · intro x hx
    have ran : ∀ z∈arithmetic,1870≤z.dest ∧ z.dest<1888 := by decide
    rw [local_ _ (ran _ hx).1 (ran _ hx).2]
    have := (ran _ hx).2; omega

end SeparatedGMM.MachineSavedMaskScalars
