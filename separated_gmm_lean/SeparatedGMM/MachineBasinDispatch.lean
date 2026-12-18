import SeparatedGMM.MachineBasinDispatchSetup
import SeparatedGMM.MachineAffineTranspose
import SeparatedGMM.BasinInitialization

/-! Load the original-space pilot from the physical sample stream, materialize
both memory orders, and classify those same observations. -/
namespace SeparatedGMM.MachineBasinDispatch
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineBasinNearest
open MachineAffineBatch
abbrev Outside := fun q b m : ℕ => q<b ∨ b+m≤q

structure Ordered (L : Layout) (k d p N : ℕ) : Prop where
  coarseLo : 128≤L.coarse
  originLo : 128≤L.origin
  matrixLo : 128≤L.matrix
  rowsLo : 128≤L.rows
  coarseEnd : L.coarse+k*d≤L.rows
  originEnd : L.origin+d≤L.rows
  matrixEnd : L.matrix+p*d≤L.rows
  rowsEnd : L.rows+N*d≤L.transposed
  transEnd : L.transposed+d*N≤L.labels
  labelsEnd : L.labels+N≤L.mean
  meanEnd : L.mean+d≤L.result

theorem Ordered.rowsMean {L k d p N} (h : Ordered L k d p N) : L.rows≤L.mean := by
  have := h.rowsEnd; have := h.transEnd; have := h.labelsEnd; omega

theorem Ordered.originMean {L k d p N} (h : Ordered L k d p N) : L.origin+d≤L.mean :=
  h.originEnd.trans h.rowsMean

theorem Ordered.matrixMean {L k d p N} (h : Ordered L k d p N) : L.matrix+p*d≤L.mean :=
  h.matrixEnd.trans h.rowsMean

theorem Ordered.transposedMean {L k d p N} (h : Ordered L k d p N) : L.transposed+d*N≤L.mean :=
  h.transEnd.trans (by have := h.labelsEnd; omega)

/-- Optional contiguous placement above a supplied free heap pointer. -/
def contiguous (coarse origin matrix heap d N : ℕ) : Layout :=
  let tr := heap+N*d
  let lab := tr+d*N
  let μ := lab+N
  ⟨coarse,heap,tr,lab,μ,origin,matrix,μ+d⟩

theorem contiguousOrdered (coarse origin matrix heap k d p N : ℕ) (c : 128≤coarse) (o : 128≤origin)
    (u : 128≤matrix) (h : 128≤heap) (ec : coarse+k*d≤heap) (eo_ : origin+d≤heap) (eu : matrix+p*d≤heap) :
    Ordered (contiguous coarse origin matrix heap d N) k d p N :=
  ⟨c,o,u,h,ec,eo_,eu,le_rfl,le_rfl,le_rfl,le_rfl⟩

def readPorts : List Atom := [.mov 280 673,.mov 281 675]
def transposePorts : List Atom := [.mov 289 671,.mov 290 673,.mov 287 671,.mov 291 675,.mov 286 676]
def labelPorts : List Atom := [.mov 470 673,.mov 471 670,.mov 472 671,.mov 473 675,.mov 474 674,.mov 475 677]
def process := Stmt.seq (block readPorts) (.seq readRows (.seq (block transposePorts)
    (.seq MachineAffineTranspose.transpose (.seq (block labelPorts) MachineBasinNearest.program))))
def program := Stmt.seq setup process
def processCost (k d N : ℕ) := 16+((48+36*d)*N+8+(40+(((56+32*d)*N+56)*d+8+(48+MachineBasinNearest.cost N k d))))
def cost (k d N : ℕ) := setupCost k d N+processCost k d N

structure Book (s : State) (L : Layout) (k d p N : ℕ) : Prop where
  toInputs : Inputs s L k d p N
  toPermanent : Permanent s L k d p N
  inputDim : s.ints 0=d

def kept (j : ℕ) := j=0 ∨ j=8 ∨ j=9 ∨ (533≤j ∧ j≤543) ∨ (670≤j ∧ j≤681)

private theorem Book.transfer {s t L k d p N} (b : Book s L k d p N) (h : ∀ j,kept j→t.ints j=s.ints j) :
    Book t L k d p N :=
  ⟨b.toInputs.transfer (fun j lo hi=>h j (by unfold kept; omega)),
    b.toPermanent.transfer (fun j hj=>h j (by unfold kept; omega)),(h 0 (by simp [kept])).trans b.inputDim⟩

structure Tables {d N k : ℕ} (t : State) (L : Layout) (X : Fin N → Point d) (c : Fin k → Point d)
    (hk : 0<k) : Prop where
  raw : rowMajor t L.rows X
  transposed : ∀ j : Fin d,∀ i : Fin N,t.reals (L.transposed+j.val*N+i.val)=X i j
  labels : ∀ i : Fin N,t.reals (L.labels+i.val)=((BasinNearest.nearest hk c (X i)).val:ℝ)

structure Frame (s t : State) (L : Layout) (d N : ℕ) : Prop where
  cells : ∀ j,128≤j → Outside j L.rows (N*d) → Outside j L.transposed (d*N) →
    Outside j L.labels N → t.reals j=s.reals j
  samples : t.samples=s.samples+N
  coins : t.coins=s.coins
  inputPos : t.inputPos=s.inputPos
  output : t.outputRev=s.outputRev

theorem Frame.prefix {s t L d N k p} (h : Frame s t L d N) (safe : Ordered L k d p N)
    {j : ℕ} (lo : 128≤j) (hi : j<L.rows) : t.reals j=s.reals j := by
  have r := safe.rowsEnd; have a := safe.transEnd
  exact h.cells j lo (Or.inl hi) (Or.inl (by omega)) (Or.inl (by omega))

theorem Frame.origin {s t L d N k p} (h : Frame s t L d N) (safe : Ordered L k d p N) (j : Fin d) :
    t.reals (L.origin+j.val)=s.reals (L.origin+j.val) :=
  h.prefix safe (by have := safe.originLo; omega) (by have := safe.originEnd; have := j.isLt; omega)

theorem Frame.matrix {s t L d N k p} (h : Frame s t L d N) (safe : Ordered L k d p N) (i : Fin p) (j : Fin d) :
    t.reals (L.matrix+i.val*d+j.val)=s.reals (L.matrix+i.val*d+j.val) := by
  have q := Nat.mul_le_mul_right d (show i.val+1≤p from i.isLt)
  rw [Nat.add_mul,one_mul] at q
  exact h.prefix safe (by have := safe.matrixLo; omega) (by have := safe.matrixEnd; have := j.isLt; omega)

private theorem processExec {d n k N p : ℕ} (xs : List Bool) (tape : Tape d n) (s : State)
    (L : Layout) (c : Fin k → Point d) (hk : 0<k) (hn : 0<N) (b : Book s L k d p N)
    (safe : Ordered L k d p N) (cap : s.samples+N≤n)
    (cc : rowMajor s L.coarse c) :
    ∃ t, Executes xs tape process s t (processCost k d N) ∧ Book t L k d p N ∧ Frame s t L d N ∧
      Tables t L (rows tape s.samples N cap) c hk ∧ t.reals 18=s.reals 18 ∧ t.reals 20=s.reals 20 := by
  let a := runBlock readPorts s
  have bx : a.ints 281=L.rows := b.toInputs.rows
  have cnt : a.ints 280=N := b.toInputs.N_
  have ca : a.samples+N≤n := cap
  obtain ⟨u,eu,table,unch,_,_,ui,us,uc,uo,up⟩ := readRowsExec xs tape N a b.inputDim cnt ca
  rw [bx] at table unch
  let X := rows tape s.samples N cap
  change rowMajor u L.rows X at table
  have keepRead (j : ℕ) (hj : kept j) : u.ints j=s.ints j := by
    unfold kept at hj
    rw [ui _ (by omega) (by omega) (by omega)]
    simp [a,readPorts,runBlock,Atom.act,setI,write,show j≠280 by omega,show j≠281 by omega]
  have bu := b.transfer keepRead
  let v := runBlock transposePorts u
  have first : v.ints 291=L.rows := bu.toInputs.rows
  have second : v.ints 286=L.transposed := bu.toInputs.transposed
  have between : v.ints 291+(N-1)*d+d≤v.ints 286 := by
    rw [first,second,Nat.add_assoc,show (N-1)*d+d=N*d by rw [←Nat.succ_mul,show (N-1).succ=N by omega]]
    exact safe.rowsEnd
  obtain ⟨w,ew,trans,wrest,_,wi,wio⟩ := MachineAffineTranspose.transposeExec xs tape N d d v
    bu.toInputs.d_ bu.toInputs.N_ bu.toInputs.d_ between
  rw [first,second] at trans
  rw [second] at wrest
  have keepTrans (j : ℕ) (hj : kept j) : w.ints j=u.ints j := by
    unfold kept at hj
    rw [wi _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [v,transposePorts,runBlock,Atom.act,setI,write,show j≠289 by omega,show j≠290 by omega,
      show j≠287 by omega,show j≠291 by omega,show j≠286 by omega]
  have bw := bu.transfer keepTrans
  let y := runBlock labelPorts w
  have yx : y.ints 473=L.rows := bw.toInputs.rows
  have yd : y.ints 474=L.coarse := bw.toInputs.coarse
  have yl : y.ints 475=L.labels := bw.toInputs.labels
  have rawBound (i : Fin N) (j : Fin d) : L.rows+i.val*d+j.val < L.transposed := by
    have q := Nat.mul_le_mul_right d (show i.val+1≤N from i.isLt)
    rw [Nat.add_mul,one_mul] at q
    have := safe.rowsEnd; have := j.isLt; omega
  have coarseBound (i : Fin k) (j : Fin d) : L.coarse+i.val*d+j.val<L.rows := by
    have q := Nat.mul_le_mul_right d (show i.val+1≤k from i.isLt)
    rw [Nat.add_mul,one_mul] at q
    have := safe.coarseEnd; have := j.isLt; omega
  have trBound (j : Fin d) (i : Fin N) : L.transposed+j.val*N+i.val<L.labels := by
    have q := Nat.mul_le_mul_right N (show j.val+1≤d from j.isLt)
    rw [Nat.add_mul,one_mul] at q
    have := safe.transEnd; have := i.isLt; omega
  have rle : L.rows≤L.transposed := by have := safe.rowsEnd; omega
  have tle : L.transposed≤L.labels := by have := safe.transEnd; omega
  have ord₁ (i : Fin N) (j : Fin d) : y.reals (y.ints 473+i.val*d+j.val) = X i j := by
    rw [yx]; change w.reals _=_
    exact (wrest _ (Or.inl (rawBound i j))).trans (table i j)
  have ord₂ (i : Fin k) (j : Fin d) : y.reals (y.ints 474+i.val*d+j.val)=c i j := by
    rw [yd]; change w.reals _=_
    have h := coarseBound i j
    exact (wrest _ (Or.inl (h.trans_le rle))).trans ((unch _ (Or.inl h)).trans (cc i j))
  obtain ⟨t,et,tf,_,labels⟩ := MachineBasinNearest.execute xs tape y hk X c bw.toInputs.N_ bw.toInputs.k_ bw.toInputs.d_
    (by rw [yx]; have := safe.rowsLo; omega) (by rw [yd]; have := safe.coarseLo; omega)
    (by rw [yl]; have := safe.rowsLo; omega) (by rw [yx,yl]; exact safe.rowsEnd.trans tle)
    (by rw [yd,yl]; exact safe.coarseEnd.trans (rle.trans tle)) ord₁ ord₂
  have keptLast (j : ℕ) (hj : kept j) : t.ints j=w.ints j := by
    unfold kept at hj
    rw [tf.ints _ (by omega) (by omega) (by omega) (by omega)]
    simp [y,labelPorts,runBlock,Atom.act,setI,write,show j≠470 by omega,show j≠471 by omega,
      show j≠472 by omega,show j≠473 by omega,show j≠474 by omega,show j≠475 by omega]
  have memory (j : ℕ) (lo : 6≤j) (r : Outside j L.rows (N*d)) (v_ : Outside j L.transposed (d*N))
      (b_ : Outside j L.labels N) : t.reals j=s.reals j := by
    refine (tf.cells _ lo (by rwa [yl])).trans ((wrest _ v_).trans (unch _ r))
  have data_ : Tables t L X c hk :=
    ⟨fun i j => (tf.cells _ (by have := safe.rowsLo; omega) (Or.inl (by rw [yl]; exact (rawBound i j).trans_le tle))).trans
        (by simpa [yx] using ord₁ i j),
      fun j i => (tf.cells _ (by have := safe.rowsLo; omega) (Or.inl (by rw [yl]; exact trBound j i))).trans
        ((trans j i).trans (table i j)),by simpa [yl] using labels⟩
  have lf (j : ℕ) (hj : 6≤j) (hlo : j<128) : t.reals j=s.reals j :=
    memory j hj (Or.inl (hlo.trans_le safe.rowsLo)) (Or.inl (hlo.trans_le (safe.rowsLo.trans rle)))
      (Or.inl (hlo.trans_le (safe.rowsLo.trans (rle.trans tle))))
  refine ⟨t,?_,bw.transfer keptLast,⟨fun j hj => memory j (by omega),
    tf.samples.trans (wio.samples.trans us),tf.coins.trans (wio.coins.trans uc),
    tf.inputPos.trans (wio.inputPos.trans up),tf.output.trans (wio.output.trans uo)⟩,data_,lf _ (by decide) (by decide),lf _ (by decide) (by decide)⟩
  exact (blockExec xs tape readPorts s).seq (eu.seq ((blockExec xs tape transposePorts u).seq
    (ew.seq ((blockExec xs tape labelPorts w).seq et))))

/-- End-to-end physical original-space pilot dispatch for a positive public
batch size. The two table layouts and the assigned labels refer to exactly
the next N observations after the input state's sample counter. -/
theorem execute {d n k N p : ℕ} (xs : List Bool) (tape : Tape d n) (s : State)
    (L : Layout) (c : Fin k → Point d) (hk : 0<k) (hn : 0<N) (cfg : Inputs s L k d p N)
    (safe : Ordered L k d p N) (cap : s.samples+N≤n) (cc : rowMajor s L.coarse c) :
    ∃ t, Executes xs tape program s t (cost k d N) ∧ Book t L k d p N ∧ Frame s t L d N ∧
      Tables t L (rows tape s.samples N cap) c hk ∧ t.reals 18=(d:ℝ) ∧ t.reals 20=(N:ℝ) := by
  obtain ⟨a,ea,af,ai,perm,dim,dr,nr⟩ := setupExec xs tape s L cfg
  have ba : Book a L k d p N := ⟨ai,perm,dim⟩
  have ca : a.samples+N≤n := by rw [af.samples]; exact cap
  have cc' : rowMajor a L.coarse c := fun i j => (af.cells _ (by have := safe.coarseLo; omega)
    (by have := safe.coarseLo; omega) (by have := safe.coarseLo; omega)).trans (cc i j)
  obtain ⟨t,et,tb,tf,tabs,dd,nn⟩ := processExec xs tape a L c hk hn ba safe ca cc'
  refine ⟨t,ea.seq et,tb,⟨fun j hj hr ht hl => (tf.cells j hj hr ht hl).trans (af.cells _ (by omega) (by omega) (by omega)),
    by rw [tf.samples,af.samples],tf.coins.trans af.coins,tf.inputPos.trans af.inputPos,tf.output.trans af.output⟩,?_,dd.trans dr,nn.trans nr⟩
  have eq : rows tape a.samples N ca = rows tape s.samples N cap := by
    funext i; unfold rows; congr 1; exact Fin.ext (by simp [af.samples])
  exact eq ▸ tabs

/-- The public choice of N in the pilot theorem is strictly positive. -/
theorem pilotExec {d n k w p : ℕ} (xs : List Bool) (tape : Tape d n) (s : State)
    (L : Layout) (c : Fin k → Point d) (hk : 0<k) (hw : 0<w)
    (cfg : Inputs s L k d p (BasinInitialization.pilotSize k w p))
    (safe : Ordered L k d p (BasinInitialization.pilotSize k w p))
    (cap : s.samples+BasinInitialization.pilotSize k w p≤n) (cc : rowMajor s L.coarse c) :
    let N := BasinInitialization.pilotSize k w p
    ∃ t, Executes xs tape program s t (cost k d N) ∧ Book t L k d p N ∧ Frame s t L d N ∧
      Tables t L (rows tape s.samples N cap) c hk ∧ t.reals 18=(d:ℝ) ∧ t.reals 20=(N:ℝ) :=
  execute xs tape s L c hk (BasinInitialization.pilotPositive hk hw) cfg safe cap cc

theorem costBound (k d N : ℕ) : cost k d N≤2000*(N+k+d+1)^3 := by
  let S := N+k+d+1
  have nS : N≤S := by dsimp [S]; omega
  have kS : k≤S := by dsimp [S]; omega
  have dS : d≤S := by dsimp [S]; omega
  have one : 1≤S := by dsimp [S]; omega
  have sq : S≤S^2 := le_self_pow one (by decide)
  have cu : S^2≤S^3 := pow_le_pow_right₀ one (by decide)
  have near := MachineBasinNearest.costBound N k d
  change MachineBasinNearest.cost N k d≤512*S^3 at near
  have mm : (40+32*(d+2))*k≤136*S^2 := by
    calc
      _ ≤ (136*S)*S := Nat.mul_le_mul (by omega) kS
      _ = _ := by ring
  have read : (48+36*d)*N≤84*S^2 := by
    calc
      _ ≤ (84*S)*S := Nat.mul_le_mul (by omega) nS
      _ = _ := by ring
  have inner : (56+32*d)*N≤88*S^2 := by
    calc
      _ ≤ (88*S)*S := Nat.mul_le_mul (by omega) nS
      _ = _ := by ring
  have trans : ((56+32*d)*N+56)*d≤144*S^3 := by
    calc
      _ ≤ (144*S^2)*S := Nat.mul_le_mul (by omega) dS
      _ = _ := by ring
  change 8*15+((40+32*(d+2))*k+24+(castCost d+castCost N))+
    (16+((48+36*d)*N+8+(40+(((56+32*d)*N+56)*d+8+(48+MachineBasinNearest.cost N k d))))) ≤ 2000*S^3
  unfold castCost; omega

end SeparatedGMM.MachineBasinDispatch
