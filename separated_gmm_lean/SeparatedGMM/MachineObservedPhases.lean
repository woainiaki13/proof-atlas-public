import SeparatedGMM.MachineInitialScale
import SeparatedGMM.MachineGroupRecords
import SeparatedGMM.SeededPhysical

/-! The outer adaptive loop is a fixed countdown. Its changing fields are
the phase index, its band center, and the packed, observed history. -/
noncomputable section
namespace SeparatedGMM.MachineObservedPhases
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch MachineBasin
open PhaseRecovery MachineGroupRecords

def start : List Assignment := [.const 1066 0,.copy 1067 1043,.const 1068 0]
def begin_ := Stmt.seq (assignments start) (inc 1067)
def advance := Stmt.seq (.prim (.mul 1070 1070 1071) rfl) (inc 1066)
def loop (step : Stmt) := countdown 1067 (.seq step advance)
def program (step : Stmt) := Stmt.seq begin_ (loop step)

structure Addresses where
  data_ : ℕ
  band : ℕ
  ratio : ℕ

def Fixed (A : Addresses) (s : State) := s.ints 1069=A.data_ ∧ s.ints 1070=A.band ∧ s.ints 1071=A.ratio

structure At {p : ℕ} (A : Addresses) (f e : ℝ) (j : ℕ) (F : List (Estimate (Vec p))) (s : State) : Prop where
  ports : Fixed A s
  phase : s.ints 1066=j
  count : s.ints 1068=F.length
  current : s.reals A.band=SavedPhase.band f e j
  multiplier : s.reals A.ratio=1+e
  saved : stores s.reals A.data_ (words F)

theorem advanceExec {d n p} (xs : List Bool) (tape : Tape d n) (A : Addresses) (s : State)
    (f e : ℝ) (j : ℕ) (F : List (Estimate (Vec p))) (input : At A f e j F s)
    (ratioSafe : A.ratio≠A.band) (stable : A.band<A.data_ ∨ A.data_+(words F).length≤A.band) :
    ∃ t, Executes xs tape advance s t 16 ∧ At A f e (j+1) F t ∧
      (∀ i,i≠1066 → t.ints i=s.ints i) ∧ (∀ i,i≠A.band → t.reals i=s.reals i) ∧ Stable s t ∧
      t=setI (setR s 1070 (realReg s 1070*realReg s 1071)) 1066 (s.ints 1066+1) := by
  let b := setR s 1070 (realReg s 1070*realReg s 1071)
  let t := setI b 1066 (b.ints 1066+1)
  have eb : Executes xs tape (.prim (.mul 1070 1070 1071) rfl) s b 8 := .prim rfl
  have et : Executes xs tape (inc 1066) b t 8 := .prim rfl
  have regs (i : ℕ) (ne : i≠1066) : t.ints i=s.ints i := by simp [t,b,setI,setR,write,ne]
  have data_ (i : ℕ) (ne : i≠A.band) : t.reals i=s.reals i := by simp [t,b,setI,setR,write,input.ports.2.1,ne]
  refine ⟨t,eb.seq et,⟨⟨(regs 1069 (by decide)).trans input.ports.1,(regs 1070 (by decide)).trans input.ports.2.1,
    (regs 1071 (by decide)).trans input.ports.2.2⟩,?_,(regs 1068 (by decide)).trans input.count,?_,
    (data_ _ ratioSafe).trans input.multiplier,?_⟩,regs,data_,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  · simp [t,b,setI,setR,write,input.phase]
  · simp [t,b,setR,setI,realReg,write,input.ports.2.1,input.ports.2.2,input.current,input.multiplier,SavedPhase.band,pow_succ,mul_assoc]
  · intro i hi; rw [data_ _ (by omega)]; exact input.saved i hi

def next {p m} (readPanel : ℕ → List (Estimate (Vec p)) → Panel (Vec p) m) (rad : ℝ) (h : ℕ)
    (j : ℕ) (F : List (Estimate (Vec p))) := F++entries (readPanel j F) rad h

/-- A single phase appends its actual panel entries on the fixed raw packet,
charges a bound independent of the saved record values, and keeps the two
scalar addresses intact for the outer multiplication. -/
def Step {d n p m} (xs : List Bool) (tape : Tape d n) (A : Addresses) (f e rad : ℝ)
    (h L : ℕ) (readPanel : ℕ → List (Estimate (Vec p)) → Panel (Vec p) m)
    (env : State → Prop) (step : Stmt) (bound : ℕ) :=
  ∀ j<L, ∀ s, let F := history readPanel rad h j
    At A f e j F s → env s → ∃ t c, Executes xs tape step s t c ∧ c≤bound ∧
      At A f e j (next readPanel rad h j F) t ∧ env t ∧ t.ints 1067=s.ints 1067 ∧ Stable s t

/-- Sufficient restrictions on the persistent part of the machine state.
The external per-phase host only needs these three local modifications. -/
structure Env (A : Addresses) (env : State → Prop) : Prop where
  index : ∀ s j v,env s → (j=1066 ∨ j=1067 ∨ j=1068) → env (setI s j v)
  band : ∀ s v,env s → Fixed A s → env (setR s 1070 v)

private theorem tail {d n p m} (xs : List Bool) (tape : Tape d n) (A : Addresses) (f e rad : ℝ) (h L : ℕ)
    (readPanel : ℕ → List (Estimate (Vec p)) → Panel (Vec p) m) (env : State → Prop) (step : Stmt) (bound : ℕ)
    (doPhase : Step xs tape A f e rad h L readPanel env step bound) (localEnv : Env A env)
    (ratioSafe : A.ratio≠A.band) (safe : A.band<A.data_ ∨ A.data_+(L*m)*(p+1)≤A.band)
    (todo j : ℕ) (hj : j+todo=L) (s : State) (ctr : s.ints 1067=todo)
    (ready : At A f e j (history readPanel rad h j) s) (base : env s) :
    ∃ t c, Executes xs tape (loop step) s t c ∧ c≤(bound+40)*todo+8 ∧
      At A f e L (history readPanel rad h L) t ∧ env t ∧ Stable s t := by
  induction todo generalizing j s with
  | zero =>
    have eq : j=L := by omega
    exact ⟨s,8,.untilDone (g:=.zero 1067) ctr,by omega,eq ▸ ready,base,Stable.refl _⟩
  | succ todo ih =>
    let a := setI s 1067 todo
    have ea : Executes xs tape (.prim (.dec 1067) rfl) s a 8 := by apply Executes.prim; simp [Machine.step,place,a,setI,ctr]
    have early : j<L := by omega
    let F := history readPanel rad h j
    let G := history readPanel rad h (j+1)
    have ar : At A f e j F a := by
      obtain ⟨⟨d,b,r⟩,i,k,c,u,v⟩ := ready
      exact ⟨⟨by simpa [a,setI,write] using d,by simpa [a,setI,write] using b,by simpa [a,setI,write] using r⟩,
        by simpa [a,setI,write] using i,by simpa [a,setI,write] using k,c,u,v⟩
    obtain ⟨b,cb,eb,be,atB,bEnv,bc,bio⟩ := doPhase j early a ar (localEnv.index s 1067 todo base (by simp))
    have arB : At A f e j G b := atB
    have listCap : (words G).length≤(L*m)*(p+1) :=
      (wordsLength G).le.trans (Nat.mul_le_mul_right _ ((SeededPhysical.historyCount readPanel rad h (j+1)).trans
        (Nat.mul_le_mul_right _ early)))
    obtain ⟨v,ev,nextAt,vi,_,vio,snap⟩ := advanceExec xs tape A b f e j G arB ratioSafe (by omega)
    have vEnv : env v := by
      rw [snap]
      exact localEnv.index _ 1066 _ (localEnv.band _ _ bEnv arB.ports) (by simp)
    have count : v.ints 1067=todo := by rw [vi _ (by decide),bc];simp [a,setI,write]
    obtain ⟨t,c,et,bt,endAt,last,io⟩ := ih (j+1) (by omega) v count nextAt vEnv
    have nz : ¬(Guard.zero 1067).holds s := by change s.ints 1067≠0;omega
    refine ⟨t,_,.untilIter nz (ea.seq (eb.seq ev)) et,?_,endAt,last,?_,?_,?_,?_⟩
    · rw [Nat.mul_succ];omega
    · exact io.samples.trans (vio.samples.trans bio.samples)
    · exact io.coins.trans (vio.coins.trans bio.coins)
    · exact io.output.trans (vio.output.trans bio.output)
    · exact io.input.trans (vio.input.trans bio.input)

theorem run {d n p m} (xs : List Bool) (tape : Tape d n) (A : Addresses) (f e rad : ℝ) (h L : ℕ)
    (readPanel : ℕ → List (Estimate (Vec p)) → Panel (Vec p) m) (env : State → Prop) (step : Stmt) (bound : ℕ)
    (doPhase : Step xs tape A f e rad h (L+1) readPanel env step bound) (localEnv : Env A env)
    (ratioSafe : A.ratio≠A.band) (safe : A.band<A.data_ ∨ A.data_+((L+1)*m)*(p+1)≤A.band)
    (s : State) (ports : Fixed A s) (ph : s.ints 1043=L) (band0 : s.reals A.band=f) (fac : s.reals A.ratio=1+e) (base : env s) :
    ∃ t c, Executes xs tape (program step) s t c ∧ c≤32+((bound+40)*(L+1)+8) ∧
      At A f e (L+1) (history readPanel rad h (L+1)) t ∧ env t ∧ Stable s t := by
  let a := assigned s start
  let b := setI a 1067 (a.ints 1067+1)
  have ei : Executes xs tape (inc 1067) a b 8 := .prim rfl
  have eb : Executes xs tape begin_ s b 32 := (assignmentsExec xs tape start s).seq ei
  have count : b.ints 1067=L+1 := by simp [b,a,start,assigned,Assignment.act,setI,write,ph]
  have bEnv : env b := by
    apply localEnv.index _ _ _ _ (by simp)
    apply localEnv.index _ _ _ _ (by simp)
    apply localEnv.index _ _ _ _ (by simp)
    exact localEnv.index _ _ _ base (by simp)
  have here : At A f e 0 (history readPanel rad h 0) b := by
    refine ⟨?_,by simp [b,a,start,assigned,Assignment.act,setI,write],by simp [b,a,start,assigned,Assignment.act,setI,write,history],
      by simpa [b,a,start,assigned,Assignment.act,setI,SavedPhase.band] using band0,fac,?_⟩
    · exact ports
    · intro i hi; simp [history,words] at hi
  obtain ⟨t,c,et,bc,v,last,stable⟩ := tail xs tape A f e rad h (L+1) readPanel env step bound doPhase localEnv ratioSafe safe
    (L+1) 0 (by omega) b count here bEnv
  exact ⟨t,_,eb.seq et,by omega,v,last,(show Stable s b from ⟨rfl,rfl,rfl,rfl⟩).trans stable⟩

end SeparatedGMM.MachineObservedPhases
