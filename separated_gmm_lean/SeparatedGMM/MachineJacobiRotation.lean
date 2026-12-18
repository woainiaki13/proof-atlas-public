import SeparatedGMM.MachineEMArith
import SeparatedGMM.JacobiLoop

/-! Fixed arithmetic program for the complex Hermitian Jacobi pivot block.
Inputs 1,2 hold real diagonal entries and 3,4 the two parts of the pivot.
Outputs 7,8 are the real rotation coefficients; outputs 9,10 hold the phase. -/
noncomputable section
open scoped ComplexConjugate
namespace SeparatedGMM.MachineJacobiRotation
open Machine (State Tape)
open MachineCompiler MachineEMLoops MachineEMArith

def normOps : List Scalar := [.mul 5 3 3,.mul 6 4 4,.plus 5 5 6]
def phaseOps : List Scalar := [.sqrt 6 5,.div 9 3 6,.sub 10 0 4,.div 10 10 6,.sub 11 2 1]
def slopeOps : List Scalar := [.mul 12 11 11,.lit 16 4,.mul 13 16 5,.plus 12 12 13,
  .sqrt 12 12,.plus 12 11 12,.plus 13 6 6,.div 12 12 13]
def angleOps : List Scalar := [.mul 13 12 12,.lit 14 1,.plus 13 14 13,.sqrt 13 13,.div 7 14 13,.div 8 12 13]
def identityOps : List Scalar := [.lit 7 1,.lit 8 0,.lit 9 1,.lit 10 0]

def code := Stmt.seq ((command normOps).compile 0) (.branch (.le (ptr 5) (ptr 0))
  ((command identityOps).compile 0)
  (.seq ((command phaseOps).compile 0) (.seq ((command slopeOps).compile 0) ((command angleOps).compile 0))))

def pivot (s : State) : ℂ := ⟨readR s 3,readR s 4⟩
def matrix (s : State) := Jacobi.jacobiMatrix (readR s 7) (readR s 8) ⟨readR s 9,readR s 10⟩

private def dst : Scalar → ℕ
  | .lit v _ | .cp v _ | .plus v _ _ | .sub v _ _ | .mul v _ _ | .div v _ _ | .sqrt v _ => v

private theorem frame (s : State) (l : List Scalar) (f : Fixed s) (bd : ∀ a ∈ l, dst a ≤ 22) :
    Fixed (run s l) ∧ (∀ j, 22 < j → (run s l).reals j=s.reals j) ∧
      (run s l).coins=s.coins ∧ (run s l).outputRev=s.outputRev := by
  induction l generalizing s with
  | nil => exact ⟨f,fun _ _ => rfl,rfl,rfl⟩
  | cons a l ih =>
    have cap := bd a (.head _)
    have same : (a.run s).ints=s.ints := by cases a <;> rfl
    obtain ⟨ft,rt,ct,ot⟩ := ih (a.run s) (fun v hv => by rw [same]; exact f v hv)
      (fun e he => bd e (.tail _ he))
    refine ⟨ft,fun j hj => (rt j hj).trans ?_,ct.trans ?_,ot.trans ?_⟩
    · cases a <;> simp only [dst] at cap <;> simp [Scalar.run,storeR,MachineSigns.setR,Machine.write,
        f _ cap] <;> omega
    all_goals cases a <;> rfl

theorem normSpec (s : State) (f : Fixed s) :
    Valid s normOps ∧ readR (run s normOps) 5 = (readR s 3)^2+(readR s 4)^2 ∧
    ∀ j≤4, readR (run s normOps) j = readR s j := by
  simp only [normOps,Valid,run,Scalar.valid,Scalar.run,true_and,read_store,ints_store]
  have fixed (j : ℕ) (h : j≤22) := f j h
  simp [fixed 4 (by decide),fixed 5 (by decide),fixed 6 (by decide),sq]
  intro j hj
  simp [fixed j (by omega),show j≠5 by omega,show j≠6 by omega]

theorem phaseSpec (s : State) (f : Fixed s) (z : readR s 0=0) (pos : 0<readR s 5) :
    let u := run s phaseOps
    Valid s phaseOps ∧ readR u 6=Real.sqrt (readR s 5) ∧
    readR u 9=readR s 3/Real.sqrt (readR s 5) ∧ readR u 10= -readR s 4/Real.sqrt (readR s 5) ∧
    readR u 11=readR s 2-readR s 1 ∧ readR u 5=readR s 5 ∧ readR u 0=0 := by
  intro u; dsimp [u]; simp [phaseOps,Valid,run,Scalar.run,Scalar.valid,
    f 0 (by decide), f 1 (by decide), f 2 (by decide), f 3 (by decide), f 4 (by decide), f 5 (by decide), f 6 (by decide), f 9 (by decide), f 10 (by decide), f 11 (by decide),
    z,pos,Real.sqrt_pos.mpr pos]

theorem slopeSpec (s : State) (f : Fixed s) (z : readR s 0=0) (pos : 0<readR s 5)
    (q : 0<readR s 6) :
    let u := run s slopeOps
    Valid s slopeOps ∧ readR u 12=(readR s 11+Real.sqrt ((readR s 11)^2+4*readR s 5))/(2*readR s 6) ∧
    readR u 0=0 ∧ readR u 9=readR s 9 ∧ readR u 10=readR s 10 := by
  intro u; dsimp [u]
  have pp : 0<readR s 11*readR s 11+4*readR s 5 := by nlinarith [sq_nonneg (readR s 11)]
  have qq : 0<readR s 6+readR s 6 := by linarith
  simp [slopeOps,Valid,run,Scalar.run,Scalar.valid,
    f 0 (by decide), f 5 (by decide), f 6 (by decide), f 9 (by decide), f 10 (by decide), f 11 (by decide), f 12 (by decide), f 13 (by decide), f 16 (by decide),
    z,pp,qq]; simp [sq,two_mul]

theorem angleSpec (s : State) (f : Fixed s) (z : readR s 0=0) :
    let u := run s angleOps
    Valid s angleOps ∧ readR u 7=1/Real.sqrt (1+(readR s 12)^2) ∧
    readR u 8=readR s 12/Real.sqrt (1+(readR s 12)^2) ∧
    readR u 9=readR s 9 ∧ readR u 10=readR s 10 := by
  intro u; dsimp [u]
  have pp : 0<1+readR s 12*readR s 12 := by nlinarith [sq_nonneg (readR s 12)]
  simp [angleOps,Valid,run,Scalar.run,Scalar.valid,
    f 0 (by decide), f 7 (by decide), f 8 (by decide), f 9 (by decide), f 10 (by decide), f 12 (by decide), f 13 (by decide), f 14 (by decide),
    z,pp,Real.sqrt_pos.mpr pp]; simp [sq]

structure Frame (s t : State) : Prop where
  ints : t.ints=s.ints
  cells : ∀ j,22<j → t.reals j=s.reals j
  samples : t.samples=s.samples
  coins : t.coins=s.coins
  output : t.outputRev=s.outputRev
  inputPos : t.inputPos=s.inputPos

theorem Frame.trans {s t u : State} (first : Frame s t) (second : Frame t u) : Frame s u :=
  ⟨second.ints.trans first.ints, fun j hj => (second.cells j hj).trans (first.cells j hj),
    second.samples.trans first.samples,second.coins.trans first.coins,second.output.trans first.output,
    second.inputPos.trans first.inputPos⟩

private theorem framed (s : State) (l : List Scalar) (f : Fixed s) (bd : ∀ a ∈ l, dst a ≤ 22) :
    Frame s (run s l) := by
  obtain ⟨_,r,c,o⟩ := frame s l f bd
  refine ⟨sameInts ..,r,noSamples ..,c,o,?_⟩
  suffices ∀ (j : List Scalar) (a : State), (run a j).inputPos=a.inputPos from this l s
  intro j; induction j with
  | nil => intro; rfl
  | cons a l ih => intro s; rw [run,ih]; cases a <;> rfl

private theorem Frame.layout {s t : State} (h : Frame s t) (f : Fixed s) : Fixed t :=
  fun v hv => (congrFun h.ints _).trans (f v hv)

private theorem identitySpec (s : State) (f : Fixed s) : Valid s identityOps ∧ matrix (run s identityOps)=1 := by
  constructor
  · trivial
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix,Jacobi.jacobiMatrix,identityOps,run,Scalar.run,f 7 (by decide),
        f 8 (by decide),f 9 (by decide),f 10 (by decide)]; rfl

set_option maxHeartbeats 1500000 in
/-- For every input pivot, the literal register routine terminates within 800 scalar
charges and returns exactly the block used in the deterministic Jacobi loop.
The zero pivot takes the identity branch without any division or square root. -/
theorem execute {d n} (xs : List Bool) (tape : Tape d n) (s : State) (f : Fixed s)
    (zero : readR s 0=0) : ∃ t c, Executes xs tape code s t c ∧ c≤800 ∧ Frame s t ∧
    matrix t = if pivot s=0 then 1 else JacobiLoop.blockRotation (readR s 1) (readR s 2) (pivot s) := by
  let a := run s normOps
  obtain ⟨ok,sq,keep⟩ := normSpec s f
  obtain ⟨ca,exa,boundA⟩ := runExec xs tape normOps s 0 ok
  have fa : Frame s a := framed s normOps f (by decide)
  have af := fa.layout f
  have zeroA : readR a 0=0 := (keep 0 (by decide)).trans zero
  have sqA : readR a 5=‖pivot s‖^2 := sq.trans (by rw [Complex.sq_norm,Complex.normSq_apply]; simp [pivot,pow_two])
  have costA : ca≤96 := boundA
  by_cases zp : pivot s=0
  · have guard : (Guard.le (ptr 5) (ptr 0)).holds a := by
      change readR a 5≤readR a 0; simp [sqA,zp,zeroA]
    obtain ⟨okI,mat⟩ := identitySpec a af
    obtain ⟨cu,exu,bu⟩ := runExec xs tape identityOps a 0 okI
    have cu' : cu≤128 := bu
    exact ⟨_,_,exa.seq (.yes guard exu),by omega,fa.trans (framed a _ af (by decide)),by simpa [zp] using mat⟩
  · have nonzero := norm_pos_iff.mpr zp
    have sqpos : 0 < readR a 5 := by rw [sqA]; positivity
    have guard : ¬(Guard.le (ptr 5) (ptr 0)).holds a := by change ¬readR a 5≤readR a 0; linarith
    let b := run a phaseOps
    obtain ⟨okB,b6,b9,b10,b11,b5,b0⟩ := phaseSpec a af zeroA sqpos
    obtain ⟨cb,exb,bb⟩ := runExec xs tape phaseOps a 0 okB
    have fb : Frame a b := framed a phaseOps af (by decide)
    have bf := fb.layout af
    have b6' : readR b 6=‖pivot s‖ := b6.trans (by rw [sqA,Real.sqrt_sq nonzero.le])
    let u := run b slopeOps
    obtain ⟨okU,tan,u0,u9,u10⟩ := slopeSpec b bf b0 (by rw [b5];exact sqpos) (b6' ▸ nonzero)
    obtain ⟨cu,exu,bu⟩ := runExec xs tape slopeOps b 0 okU
    have fu : Frame b u := framed b slopeOps bf (by decide)
    have uf := fu.layout bf
    obtain ⟨okT,t7,t8,t9,t10⟩ := angleSpec u uf u0
    obtain ⟨ct,extt,bt⟩ := runExec xs tape angleOps u 0 okT
    have ft := framed u angleOps uf (by decide)
    have cb' : cb≤160 := bb
    have cu' : cu≤256 := bu
    have ct' : ct≤192 := bt
    refine ⟨_,_,exa.seq (.no guard (exb.seq (exu.seq extt))),by omega,fa.trans (fb.trans (fu.trans ft)),?_⟩
    rw [if_neg zp]
    have t' : readR u 12 = (readR s 2-readR s 1+Real.sqrt ((readR s 2-readR s 1)^2+4*‖pivot s‖^2))/(2*‖pivot s‖) := by
      rw [tan,b11,b5,b6',sqA,keep 2 (by decide),keep 1 (by decide)]
    have ph : (⟨readR b 9, readR b 10⟩ : ℂ) = conj (pivot s)/(‖pivot s‖ : ℂ) := by
      apply Complex.ext
      · change readR b 9 = _
        rw [b9,sqA,Real.sqrt_sq nonzero.le,keep 3 (by decide),Complex.div_ofReal_re]; rfl
      · change readR b 10 = _
        rw [b10,sqA,Real.sqrt_sq nonzero.le,keep 4 (by decide),Complex.div_ofReal_im]; rfl
    unfold matrix JacobiLoop.blockRotation
    rw [t7,t8,t9,t10,u9,u10,ph,t']

end SeparatedGMM.MachineJacobiRotation
