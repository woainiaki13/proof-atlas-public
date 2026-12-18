import SeparatedGMM.MachineGroupMergeGatherVector
import SeparatedGMM.MachineNatural

/-! Bounded-capacity stream compaction of one flagged representative row. -/
namespace SeparatedGMM.MachineGroupMergeGather
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest

def skipRow := MachineNatural.add 1150 1101 1156
def copyRow := Stmt.seq (.prim (.icopy 1155 1101) rfl) (.seq (vector true) (.prim (.dec 1153) rfl))
def choose := Stmt.branch (.zero 1153) skipRow (.branch (.le 1152 1157) skipRow copyRow)
def bump : List Atom := [.inc 1150,.inc 1152]
def record := Stmt.seq choose (block bump)
def recordBound (d : ℕ) := 48*d+72
abbrev keepRecord (z : ℕ) := z≠1150 ∧ z≠1151 ∧ z≠1152 ∧ z≠1153 ∧ z≠1155 ∧ z≠1156

structure Piece (s t : State) (d : ℕ) (emit : Bool) : Prop extends IO s t where
  src : t.ints 1150=s.ints 1150+d
  dst : t.ints 1151=s.ints 1151+(if emit then d else 0)
  room : t.ints 1153=s.ints 1153-(if emit then 1 else 0)
  ints : ∀ z,z≠1150 → z≠1151 → z≠1153 → z≠1155 → z≠1156 → t.ints z=s.ints z
  mem : ∀ z,z<s.ints 1151 ∨ s.ints 1151+(if emit then d else 0)≤z → t.reals z=s.reals z
  copied : emit=true → ∀ j<d,t.reals (s.ints 1151+j)=s.reals (s.ints 1150+j)

private theorem skipped {D n d} (xs : List Bool) (tape : Tape D n) (s : State) (dim : s.ints 1101=d) :
    ∃ t,Executes xs tape skipRow s t (32*d+16) ∧ Piece s t d false := by
  obtain ⟨t,ex,ptr,keep,dat⟩:=MachineNatural.addExec xs tape 1150 1101 1156 s (by decide)
  rw [dim] at ptr ex
  exact ⟨t,ex,⟨⟨dat.2.2.1,dat.2.2.2.1,dat.2.2.2.2,dat.2.1⟩,ptr,by simpa using keep 1151 (by decide) (by decide),
    by simpa using keep 1153 (by decide) (by decide),fun z h₀ _ _ _ h₆=>keep z h₆ h₀,
    fun z _=>congrFun dat.1 z,by simp⟩⟩

private theorem copied {D n d} (xs : List Bool) (tape : Tape D n) (s : State) (dim : s.ints 1101=d)
    (sep : s.ints 1150+d≤s.ints 1151) :
    ∃ t,Executes xs tape copyRow s t (8+(48*d+8+8)) ∧ Piece s t d true := by
  let a := setI s 1155 (s.ints 1101)
  have ea : Executes xs tape (.prim (.icopy 1155 1101) rfl) s a 8 := .prim rfl
  have ai (z : ℕ) (ne : z≠1155) : a.ints z=s.ints z := by simp [a,setI,write,ne]
  obtain ⟨b,eb,f,val⟩:=vectorExec xs tape a true (by simpa [a,setI,write] using dim)
    (fun _=> by simpa [ai 1150 (by decide),ai 1151 (by decide)] using sep)
  let t := setI b 1153 (b.ints 1153-1)
  have et : Executes xs tape (.prim (.dec 1153) rfl) b t 8 := .prim rfl
  have ti (z : ℕ) (ne : z≠1153) : t.ints z=b.ints z := by simp [t,setI,write,ne]
  have base : a.ints 1151=s.ints 1151 := ai _ (by decide)
  refine ⟨t,ea.seq (eb.seq et),⟨⟨f.samples,f.coins,f.output,f.inputPos⟩,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [ti _ (by decide),f.src,ai _ (by decide)]
  · simp [ti 1151 (by decide),f.out,base]
  · simp [t,setI,write,f.ints 1153 (by decide) (by decide) (by decide),ai 1153 (by decide)]
  · intro z h₀ h₁ h₃ h₅ _;exact (ti _ h₃).trans ((f.ints z h₀ h₁ h₅).trans (ai _ h₅))
  · intro z hz;exact f.cells z (by simpa [base] using hz)
  · intro _ j hj;simpa [base,ai 1150 (by decide)] using val j hj

def take (selected : Bool) (room : ℕ) : Bool := decide (0<room) && selected

private theorem chosen {D n d} (xs : List Bool) (tape : Tape D n) (s : State) (selected : Bool)
    (dim : s.ints 1101=d) (flag : realReg s 1152=(if selected then 1 else 0))
    (zero : realReg s 1157=0) (sep : s.ints 1150+d≤s.ints 1151) :
    ∃ t c,Executes xs tape choose s t c ∧ c≤48*d+56 ∧ Piece s t d (take selected (s.ints 1153)) := by
  by_cases empty : s.ints 1153=0
  · obtain ⟨t,ex,f⟩ := skipped xs tape s dim
    exact ⟨t,_,Executes.yes (b:=.branch (.le 1152 1157) skipRow copyRow) (g:=.zero 1153) empty ex,by omega,by simpa [take,empty] using f⟩
  · have nz : ¬(Guard.zero 1153).holds s := empty
    have pos : 0<s.ints 1153 := by omega
    cases selected with
    | false =>
      obtain ⟨t,ex,f⟩ := skipped xs tape s dim
      have h : (Guard.le 1152 1157).holds s := by change realReg s 1152≤realReg s 1157;simp [flag,zero]
      exact ⟨t,_,Executes.no (a:=skipRow) nz (Executes.yes (b:=copyRow) h ex),by omega,by simpa [take] using f⟩
    | true =>
      obtain ⟨t,ex,f⟩ := copied xs tape s dim sep
      have h : ¬(Guard.le 1152 1157).holds s := by change ¬realReg s 1152≤realReg s 1157;simp [flag,zero]
      exact ⟨t,_,Executes.no (a:=skipRow) nz (Executes.no (a:=skipRow) h ex),by omega,by simpa [take,pos] using f⟩

structure RecordFrame (s t : State) (d : ℕ) (emit : Bool) : Prop extends IO s t where
  src : t.ints 1150=s.ints 1150+(d+1)
  dst : t.ints 1151=s.ints 1151+(if emit then d else 0)
  room : t.ints 1153=s.ints 1153-(if emit then 1 else 0)
  flags : t.ints 1152=s.ints 1152+1
  ints : ∀ z, keepRecord z → t.ints z=s.ints z
  mem : ∀ z,z<s.ints 1151 ∨ s.ints 1151+(if emit then d else 0)≤z → t.reals z=s.reals z
  copied : emit=true → ∀ j<d,t.reals (s.ints 1151+j)=s.reals (s.ints 1150+j)

theorem recordExec {D n d} (xs : List Bool) (tape : Tape D n) (s : State) (selected : Bool)
    (dim : s.ints 1101=d) (flag : realReg s 1152=(if selected then 1 else 0))
    (zero : realReg s 1157=0) (sep : s.ints 1150+d≤s.ints 1151) :
    ∃ t c,Executes xs tape record s t c ∧ c≤recordBound d ∧ RecordFrame s t d (take selected (s.ints 1153)) := by
  obtain ⟨a,cost,ex,bc,f⟩:=chosen xs tape s selected dim flag zero sep
  let t := runBlock bump a
  have ti (z : ℕ) (h₀ : z≠1150) (h₂ : z≠1152) : t.ints z=a.ints z := by
    simp [t,bump,runBlock,Atom.act,setI,write,h₀,h₂]
  refine ⟨t,_,ex.seq (blockExec xs tape bump a),?_,⟨f.toIO.trans (runIO _ _),?_,
    (ti _ (by decide) (by decide)).trans f.dst,(ti _ (by decide) (by decide)).trans f.room,
    ?_,fun z ⟨h₀,h₁,h₂,h₃,h₅,h₆⟩=> (ti z h₀ h₂).trans (f.ints z h₀ h₁ h₃ h₅ h₆),f.mem,f.copied⟩⟩
  · change cost+8*2≤_;unfold recordBound;omega
  · simp +arith [t,bump,runBlock,Atom.act,setI,write,f.src]
  · simp [t,bump,runBlock,Atom.act,setI,write,f.ints 1152 (by decide) (by decide) (by decide) (by decide) (by decide)]

end SeparatedGMM.MachineGroupMergeGather
