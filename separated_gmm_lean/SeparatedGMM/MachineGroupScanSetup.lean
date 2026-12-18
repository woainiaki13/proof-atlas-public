import SeparatedGMM.MachineGroupVisit
import SeparatedGMM.MachineGroupRecords

/-! Persistent pointers for a scan of every root of one observed panel graph.
Each call reloads volatile scratch ports, so the flood orientation may vary.
The current row, current root address and append cursor advance monotonically. -/
noncomputable section
namespace SeparatedGMM.MachineGroupScan
open Machine MachineCompiler MachineInput MachineOutput MachineSigns MachineGaussianBatch
open MachineAnnulusFloodSweep MachineGroupMergeKey PhaseRecovery MachinePairStats

structure Arena (m q : ℕ) where
  flood : Addresses m
  rows : ℕ
  cols : ℕ
  edges : ℕ
  radius : ℕ
  threshold : ℕ
  zero : ℕ
  count : ℕ
  dst : ℕ
  rowLo : 30≤rows
  colLo : 30≤cols
  rowEnd : rows+m*q≤edges
  colEnd : cols+q*m≤edges
  adjLo : 30≤edges
  adjEnd : edges+m*m≤flood.mat
  matEnd : flood.mat+m*m≤flood.rad
  mask1End : flood.old+m≤count
  mask2End : flood.dest+m≤count
  radLo : 30≤radius
  radEnd : radius<edges
  thrLo : 30≤threshold
  thrEnd : threshold<edges
  zeroLo : 30≤zero
  zeroEnd : zero<edges
  space : count<dst

theorem Arena.edge_le_count {m q} (A : Arena m q) : A.edges≤A.count :=
  (Nat.le_add_right _ _).trans (A.adjEnd.trans ((Nat.le_add_right _ _).trans (A.flood.oldMatrix.trans ((Nat.le_add_right _ _).trans A.mask1End))))

theorem Arena.safeAfter {m q} (A : Arena m q) (j : ℕ) (lo : A.count<j) : Safe A.flood j := by
  have o := A.mask1End
  have t := A.mask2End
  have ao := A.flood.oldRad
  have ma := A.flood.oldMatrix
  have lo' := A.adjLo
  have co := A.edge_le_count
  exact ⟨by omega,by omega,Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩

structure Fixed {m q} (s : State) (A : Arena m q) : Prop where
  mReg : s.ints 905=m
  qReg : s.ints 906=q
  colsReg : s.ints 902=A.cols
  matReg : s.ints 907=A.flood.mat
  oldReg : s.ints 908=A.flood.old
  destReg : s.ints 909=A.flood.dest
  radiusReg : s.ints 910=A.flood.rad
  edgesReg : s.ints 911=A.edges
  thresholdReg : s.ints 913=A.threshold
  countReg : s.ints 914=A.count
  zeroReg : s.ints 915=A.zero
  radReg : s.ints 916=A.radius

theorem Fixed.of_frame {m q} {A : Arena m q} {s t : State} (f : Fixed s A)
    (keep : ∀ j : ℕ, 902≤j → j≤916 → j≠903 → j≠904 → j≠912 → t.ints j=s.ints j) : Fixed t A := by
  constructor <;> rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact f.mReg | exact f.qReg | exact f.colsReg | exact f.matReg | exact f.oldReg | exact f.destReg |
    exact f.radiusReg | exact f.edgesReg | exact f.thresholdReg | exact f.countReg | exact f.zeroReg | exact f.radReg

structure Data {m q} (s : State) (A : Arena m q) (P : Panel (Vec q) m) (rad : ℝ) (h : ℕ) : Prop where
  rowData : ∀ i : Fin m, reads s (A.rows+i.val*q) (fun j=>P.sample i j)
  colData : ∀ j : Fin q, reads s (A.cols+j.val*m) (fun i=>P.sample i j)
  edgeData : ∀ i j : Fin m,s.reals (A.edges+i.val*m+j.val)=MachineAnnulusAdjacency.edge P.graph i j
  zero : s.reals A.zero=0
  threshold : s.reals A.threshold=h
  radius : s.reals A.radius=rad

structure Cursors {m q} (s : State) (A : Arena m q) (i count : ℕ) : Prop where
  row : s.ints 901=A.rows+i*q
  seed : s.ints 912=A.flood.old+i
  index : s.ints 917=i
  dst : s.ints 903=A.dst+count*(q+1)
  used : s.ints 904=count

def setup : List Assignment := [.copy 356 905,.copy 366 907,.copy 367 908,.copy 368 909,
  .copy 342 910,.copy 379 911,.copy 369 912,.copy 18 905,.copy 20 917,
  .copy 26 913,.copy 27 914,.copy 29 915,.copy 16 906,.copy 17 901,
  .copy 19 916,.copy 22 902,.copy 24 903]

theorem ready {m q} (s : State) (A : Arena m q) (P : Panel (Vec q) m) (x : Fin m)
    (rad : ℝ) (h used : ℕ) (fixed : Fixed s A) (data_ : Data s A P rad h)
    (cur : Cursors s A x.val used) :
    MachineGroupVisit.PanelIn (assigned s setup) A.flood P x rad h := by
  let a := assigned s setup
  have hh := A.edge_le_count
  have lo := A.adjLo
  have sa := A.space
  have co := A.colLo
  have po := A.rowLo
  have hc := A.thrEnd
  have hz := A.zeroEnd
  have hr := A.radEnd
  have ro := A.rowEnd
  have idx : (x.val+1)*q ≤ m*q := Nat.mul_le_mul_right _ x.isLt
  rw [Nat.add_mul,one_mul] at idx
  refine ⟨⟨fixed.mReg,fixed.matReg,fixed.oldReg,fixed.destReg,fixed.radiusReg,?_,?_,A.matEnd,
    cur.seed,?_,fixed.mReg,cur.index,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,fixed.qReg,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 30≤s.ints 911;rw [fixed.edgesReg];exact lo
  · change s.ints 911+m*m≤_;rw [fixed.edgesReg];exact A.adjEnd
  · intro i j;change s.reals (s.ints 911+i.val*m+j.val)=_;rw [fixed.edgesReg];exact data_.edgeData i j
  · change Safe A.flood (s.ints 913);rw [fixed.thresholdReg];exact below _ _ A.edges A.thrLo hc A.adjEnd A.matEnd
  · change Safe A.flood (s.ints 915);rw [fixed.zeroReg];exact below _ _ A.edges A.zeroLo hz A.adjEnd A.matEnd
  · change 30≤s.ints 914;rw [fixed.countReg];omega
  · change _≤s.ints 914;rw [fixed.countReg];exact A.mask1End
  · change _≤s.ints 914;rw [fixed.countReg];exact A.mask2End
  · change s.ints 913≠s.ints 914;rw [fixed.thresholdReg,fixed.countReg];omega
  · change s.ints 915≠s.ints 914;rw [fixed.zeroReg,fixed.countReg];omega
  · change s.reals (s.ints 913)=_;rw [fixed.thresholdReg];exact data_.threshold
  · change s.reals (s.ints 915)=_;rw [fixed.zeroReg];exact data_.zero
  · change 30≤s.ints 901;rw [cur.row];omega
  · change s.ints 901+q≤s.ints 911;rw [cur.row,fixed.edgesReg];omega
  · change 30≤s.ints 902;rw [fixed.colsReg];exact co
  · change s.ints 902+q*m≤s.ints 911;rw [fixed.colsReg,fixed.edgesReg];exact A.colEnd
  · change Safe A.flood (s.ints 916);rw [fixed.radReg];exact below _ _ A.edges A.radLo hr A.adjEnd A.matEnd
  · change s.ints 916<s.ints 914;rw [fixed.radReg,fixed.countReg];omega
  · change s.reals (s.ints 916)=_;rw [fixed.radReg];exact data_.radius
  · change s.ints 914<s.ints 903;rw [fixed.countReg,cur.dst];omega
  · intro j i;change s.reals (s.ints 902+j.val*m+i.val)=_;rw [fixed.colsReg];exact data_.colData j i
  · intro j;change s.reals (s.ints 901+j.val)=_;rw [cur.row];exact data_.rowData x j

end SeparatedGMM.MachineGroupScan
