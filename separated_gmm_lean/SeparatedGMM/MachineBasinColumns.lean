import SeparatedGMM.MachineBasinMoments

/-! A fixed program scans an entire observed group, emitting all empirical
coordinate means and accumulating original-space centered sum of squares. -/
noncomputable section
open scoped BigOperators
namespace SeparatedGMM.MachineBasin
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch AffineSampling

def zeroStats : RBlock := .ops [.lit 524 0,.lit 525 0,.lit 526 0]
def divideMean : RBlock := .le 524 529 (.ops [.lit 532 0]) (.ops [.div 532 525 524])
def endColumn : RBlock := .seq divideMean (.ops [.mul 530 525 532,.sub 530 526 530,.add 531 531 530])
def prepareColumn : List Assignment := [.copy 520 534,.copy 522 533]
def oneColumn := Stmt.seq (assignments prepareColumn) (.seq zeroStats.compile
  (.seq accumulate (.seq endColumn.compile (assignments [.inc 532]))))
def allColumns := countdown 536 oneColumn

structure ColPointers (s : State) extends Fixed s where
  zero : s.ints 529=16
  tmp2 : s.ints 530=17
  energy : s.ints 531=19

theorem colPointersOf {s t : State} (h : ColPointers s)
    (f : ∀ j : ℕ, 523 ≤ j → j ≤ 531 → t.ints j=s.ints j) : ColPointers t := by
  obtain ⟨⟨a,b,c,d,e,g⟩,k,l,m⟩ := h
  exact ⟨⟨(f _ (by decide) (by decide)).trans a,(f _ (by decide) (by decide)).trans b,
    (f _ (by decide) (by decide)).trans c,(f _ (by decide) (by decide)).trans d,
    (f _ (by decide) (by decide)).trans e,(f _ (by decide) (by decide)).trans g⟩,
    (f _ (by decide) (by decide)).trans k,(f _ (by decide) (by decide)).trans l,
    (f _ (by decide) (by decide)).trans m⟩

private theorem endColumnSpec (s : State) (h : ColPointers s) (zero : s.reals 16=0) (w : 32≤s.ints 532)
    (hc : 0≤s.reals 11) :
    endColumn.valid s ∧
    (endColumn.run s).reals (s.ints 532)=s.reals 12/s.reals 11 ∧
    (endColumn.run s).reals 19=s.reals 19+(s.reals 13-s.reals 12*(s.reals 12/s.reals 11)) := by
  obtain ⟨⟨_,hc',hs,hq,_,_⟩,hz,ht,he⟩:=h
  have ne (j : ℕ) (hj : j<32) : j≠s.ints 532 := by omega
  have ne' (j : ℕ) (hj : j<32) : s.ints 532≠j := by omega
  rcases hc.eq_or_lt with z|pos
  · simp [endColumn,divideMean,RBlock.run,RBlock.valid,evalOps,validOps,RealOp.ok,
      RealOp.eval,setR,realReg,write,hc',hs,hq,hz,ht,he,zero,←z,ne,ne']
  · simp [endColumn,divideMean,RBlock.run,RBlock.valid,evalOps,validOps,RealOp.ok,
      RealOp.eval,setR,realReg,write,hc',hs,hq,hz,ht,he,zero,not_le.mpr pos,pos.ne',ne,ne']

structure ColumnResult (s t : State) (N : ℕ) (c S T : ℝ) : Prop where
  mean : t.reals (s.ints 532)=S/c
  count : t.reals 11=c
  energy : t.reals 19=s.reals 19+(T-S*(S/c))
  obs : t.ints 521=s.ints 521+N
  dst : t.ints 532=s.ints 532+1
  ints : ∀ j : ℕ, j≠520 → j≠521 → j≠522 → j≠532 → t.ints j=s.ints j
  other : ∀ j : ℕ, (j<11 ∨ 14<j) → j≠17 → j≠19 → j≠s.ints 532 → t.reals j=s.reals j
  stable : Stable s t

theorem oneColumnExec {d n k N} (xs : List Bool) (tape : Tape d n)
    (s : State) (h : ColPointers s) (l : Fin N → Fin k) (i : Fin k) (X : Fin N → ℝ)
    (zero : s.reals 16=0) (unit : s.reals 15=1) (cnt : s.ints 533=N)
    (target : s.reals 10=(i.val:ℝ)) (lab : 32≤s.ints 534) (col : 32≤s.ints 521) (dst : 32≤s.ints 532)
    (labels : ∀ j : Fin N,s.reals (s.ints 534+j.val)=((l j).val:ℝ))
    (data : ∀ j : Fin N,s.reals (s.ints 521+j.val)=X j) :
    ∃ t c, Executes xs tape oneColumn s t c ∧ c≤112*N+128 ∧
      ColumnResult s t N ((fiber l i).card:ℝ) (∑ j ∈ fiber l i,X j) (∑ j ∈ fiber l i,(X j)^2) := by
  let a := assigned s prepareColumn
  let b := zeroStats.run a
  have ai (j : ℕ) (ha : j≠520) (hb : j≠522) : a.ints j=s.ints j := by
    simp [a,prepareColumn,assigned,Assignment.act,setI,write,ha,hb]
  have a520 : a.ints 520=s.ints 534 := rfl
  have a522 : a.ints 522=N := by simpa [a,prepareColumn,assigned,Assignment.act,setI,write] using cnt
  have fixedA := colPointersOf h (fun j lo hi => ai j (by omega) (by omega))
  have bf := zeroStats.frame a
  have bi (j : ℕ) : b.ints j=a.ints j := congrFun bf.1 j
  have fixedB := colPointersOf fixedA (fun j _ _ => bi j)
  have zeroV : zeroStats.valid a := by simp [zeroStats,RBlock.valid,validOps,RealOp.ok]
  have bzero (v : Fin 3) : b.reals (11+v.val)=0 := by
    fin_cases v <;> simp [b,zeroStats,RBlock.run,evalOps,RealOp.eval,setR,write,fixedA.count,fixedA.sum,fixedA.squareSum]
  have keepB (j : ℕ) (hj : j<11 ∨ 13<j) : b.reals j=s.reals j := by
    apply bf.2.2
    intro p hp
    simp [zeroStats,RBlock.writes,RealOp.dest] at hp
    rcases hp with rfl|rfl|rfl <;> first | rw [fixedA.count];omega | rw [fixedA.sum];omega | rw [fixedA.squareSum];omega
  obtain ⟨cz,ez,bz⟩ := zeroStats.exec xs tape a zeroV
  obtain ⟨m,cm,em,bm,fr⟩ := accumulateExec xs tape N b fixedB.toFixed
    ((keepB _ (by decide)).trans unit) (by rw [bi,a520];exact lab)
    (by rw [bi,ai _ (by decide) (by decide)];exact col) (by rw [bi,a522])
  have mi (j : ℕ) (lo : j<520 ∨ 522<j) : m.ints j=s.ints j :=
    (fr.ints _ lo).trans ((bi j).trans (ai j (by omega) (by omega)))
  have mr (j : ℕ) (lo : j<11 ∨ 14<j) : m.reals j=s.reals j :=
    (fr.other j lo).trans (keepB j (by omega))
  have fixedM := colPointersOf h (fun j lo hi => mi j (Or.inr (by omega)))
  have obs : m.ints 521=s.ints 521+N := by rw [fr.column,bi,ai _ (by decide) (by decide)]
  have m532 := mi 532 (by decide)
  have sums (v : Fin 3) : m.reals (11+v.val)=
      ![((fiber l i).card:ℝ),(∑ j ∈ fiber l i,X j),(∑ j ∈ fiber l i,(X j)^2)] v := by
    rw [fr.sums,bzero,zero_add]
    have lab' (j : Fin N) : b.reals (b.ints 520+j.val)=((l j).val:ℝ) := by
      rw [bi,a520,keepB _ (Or.inr (by omega)),labels]
    have obs' (j : Fin N) : b.reals (b.ints 521+j.val)=X j := by
      rw [bi,ai _ (by decide) (by decide),keepB _ (Or.inr (by omega)),data]
    simp_rw [lab',obs',keepB 10 (by decide),target]
    exact scanValues l i (fun j (_ : Fin 1) => X j) 0 v
  have mc : m.reals 11=((fiber l i).card:ℝ) := sums 0
  have ms : m.reals 12=∑ j ∈ fiber l i,X j := sums 1
  have mq : m.reals 13=∑ j ∈ fiber l i,(X j)^2 := sums 2
  have ef := endColumnSpec m fixedM ((mr _ (by decide)).trans zero) (by omega) (mc ▸ Nat.cast_nonneg _)
  obtain ⟨ce,ee,be⟩ := endColumn.exec xs tape m ef.1
  let e := endColumn.run m
  let t := assigned e [.inc 532]
  have frame := endColumn.frame m
  have ei (j) : e.ints j=m.ints j := congrFun frame.1 j
  have ti (j : ℕ) (ne : j≠532) : t.ints j=m.ints j := by simp [t,assigned,Assignment.act,setI,write,ne,ei]
  have keepE (j : ℕ) (h17 : j≠17) (h19 : j≠19) (h532 : j≠s.ints 532) : t.reals j=m.reals j := by
    apply frame.2.2; intro p hp
    simp [endColumn,divideMean,RBlock.writes,RealOp.dest] at hp
    rcases hp with rfl|rfl|rfl <;> first | simpa only [m532] using h532 | simpa only [fixedM.tmp2] using h17 | simpa only [fixedM.energy] using h19
  have stab : Stable s m := (show Stable s b from ⟨bf.2.1.samples,bf.2.1.coins,bf.2.1.output,bf.2.1.input⟩).trans fr.unchanged
  refine ⟨t,_,(assignmentsExec xs tape prepareColumn s).seq (ez.seq (em.seq (ee.seq (assignmentsExec xs tape [.inc 532] e)))),?_,?_⟩
  · change 8*2+(cz+(cm+(ce+8*1)))≤_
    have capZ : zeroStats.cap=24 := by decide
    have capE : endColumn.cap=48 := by decide
    omega
  · refine ⟨?_,(keepE _ (by decide) (by decide) (by omega)).trans mc,?_,(ti _ (by decide)).trans obs,?_,
      fun j a' b' c' d' => (ti j d').trans (mi j (by omega)),
      fun j hj h17 h19 h532 => (keepE j h17 h19 h532).trans (mr j hj),
      stab.trans ⟨frame.2.1.samples,frame.2.1.coins,frame.2.1.output,frame.2.1.input⟩⟩
    · simpa only [m532,ms,mc] using ef.2.1
    · simpa only [mr 19 (by decide),mq,ms,mc] using ef.2.2
    · simp [t,assigned,Assignment.act,setI,write,ei,m532]

end SeparatedGMM.MachineBasin
