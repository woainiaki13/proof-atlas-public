import SeparatedGMM.MachineScaleControl

/-! Shared physical layout of the consecutive training batches at one phase.
The level index determines input offsets, while the work arrays retain fixed addresses. -/
noncomputable section
namespace SeparatedGMM.MachineScaleControl
open Machine MachineTrainingRowsPorts MachineTrainingRowsData MachineTrainingStage MachineTrainingRowsPhysical

structure Banks {p r m H N} (L : Arena p r m H N) (z : Layout) (n K : ℕ) : Prop where
  rotEnd : L.rotated+n*(N*(p+p))≤z.G1
  noiseEnd : L.noise+n*(N*(r+r))≤z.G1
  gainEnd : L.gain<z.G1
  invEnd : L.inv<z.G1
  centersEnd : L.centers+H*m≤z.G1
  radiiEnd : L.radii+H≤z.G1
  limitEnd : L.limit<z.G1
  tag : z.T=L.tags
  pos : z.W=L.plus
  neg : z.V=L.minus
  first : z.G1<z.G2
  second : z.G2<z.G
  beforeTag : z.G<L.tags
  beforeC : z.G<z.C
  beforeP : z.G<z.P
  sep : L.minus+N*(2*r)≤z.C ∨ cursor z n r K≤L.tags

def Banks.atLevel {p r m H N n K} {L : Arena p r m H N} {z : Layout} (q : Banks L z n K) (i : Fin n) :
    Arena p r m H N :=
  { L with
    rotated := L.rotated+i.val*(N*(p+p))
    noise := L.noise+i.val*(N*(r+r))
    rotatedLo := by have := L.rotatedLo; omega
    noiseLo := by have := L.noiseLo; omega
    rotEnd := by have b := Nat.mul_le_mul_right (N*(p+p)) i.isLt; rw [Nat.succ_mul] at b
                 have := q.rotEnd; have := q.first; have := q.second; have := q.beforeTag; omega
    noiseEnd := by have b := Nat.mul_le_mul_right (N*(r+r)) i.isLt; rw [Nat.succ_mul] at b
                   have := q.noiseEnd; have := q.first; have := q.second; have := q.beforeTag; omega }

private theorem each15 (P : Fin 15 → Prop)
  (v0 : P 0) (v1 : P 1) (v2 : P 2) (v3 : P 3) (v4 : P 4) (v5 : P 5) (v6 : P 6) (v7 : P 7) (v8 : P 8) (v9 : P 9) (v10 : P 10) (v11 : P 11) (v12 : P 12) (v13 : P 13) (v14 : P 14) : ∀ i,P i := by
  intro i; fin_cases i <;> assumption

private theorem g0 {p r m H N} (L : Arena p r m H N) : geometry L (0 : Fin 15) = p := by
  change (geometry L) ⟨0,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g1 {p r m H N} (L : Arena p r m H N) : geometry L (1 : Fin 15) = r := by
  change (geometry L) ⟨1,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g2 {p r m H N} (L : Arena p r m H N) : geometry L (2 : Fin 15) = m := by
  change (geometry L) ⟨2,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g3 {p r m H N} (L : Arena p r m H N) : geometry L (3 : Fin 15) = H := by
  change (geometry L) ⟨3,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g4 {p r m H N} (L : Arena p r m H N) : geometry L (4 : Fin 15) = N := by
  change (geometry L) ⟨4,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g5 {p r m H N} (L : Arena p r m H N) : geometry L (5 : Fin 15) = L.rotated := by
  change (geometry L) ⟨5,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g6 {p r m H N} (L : Arena p r m H N) : geometry L (6 : Fin 15) = L.noise := by
  change (geometry L) ⟨6,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g7 {p r m H N} (L : Arena p r m H N) : geometry L (7 : Fin 15) = L.gain := by
  change (geometry L) ⟨7,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g8 {p r m H N} (L : Arena p r m H N) : geometry L (8 : Fin 15) = L.inv := by
  change (geometry L) ⟨8,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g9 {p r m H N} (L : Arena p r m H N) : geometry L (9 : Fin 15) = L.centers := by
  change (geometry L) ⟨9,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g10 {p r m H N} (L : Arena p r m H N) : geometry L (10 : Fin 15) = L.radii := by
  change (geometry L) ⟨10,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g11 {p r m H N} (L : Arena p r m H N) : geometry L (11 : Fin 15) = L.limit := by
  change (geometry L) ⟨11,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g12 {p r m H N} (L : Arena p r m H N) : geometry L (12 : Fin 15) = L.tags := by
  change (geometry L) ⟨12,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g13 {p r m H N} (L : Arena p r m H N) : geometry L (13 : Fin 15) = L.plus := by
  change (geometry L) ⟨13,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

private theorem g14 {p r m H N} (L : Arena p r m H N) : geometry L (14 : Fin 15) = L.minus := by
  change (geometry L) ⟨14,by decide⟩=_
  simp only [geometry,Matrix.cons_val_succ',Matrix.cons_val_zero']

theorem Banks.fixed {p r m H N n M sweeps h} {L : Arena p r m H N} {z : Layout}
    (q : Banks L z n (M+1)) (i : Fin n) {s : State} (a : Live L z M sweeps h i.val L.rotated L.noise s) :
    Fixed (q.atLevel i) s := by
  apply each15
  · rw [g0]
    exact (a.row 0 (by decide) (by decide) (by decide)).trans (g0 L)
  · rw [g1]
    exact (a.row 1 (by decide) (by decide) (by decide)).trans (g1 L)
  · rw [g2]
    exact (a.row 2 (by decide) (by decide) (by decide)).trans (g2 L)
  · rw [g3]
    exact (a.row 3 (by decide) (by decide) (by decide)).trans (g3 L)
  · rw [g4]
    exact (a.row 4 (by decide) (by decide) (by decide)).trans (g4 L)
  · rw [g5]
    exact a.rot
  · rw [g6]
    exact a.noise
  · rw [g7]
    exact (a.row 7 (by decide) (by decide) (by decide)).trans (g7 L)
  · rw [g8]
    exact a.inv
  · rw [g9]
    exact (a.row 9 (by decide) (by decide) (by decide)).trans (g9 L)
  · rw [g10]
    exact (a.row 10 (by decide) (by decide) (by decide)).trans (g10 L)
  · rw [g11]
    exact (a.row 11 (by decide) (by decide) (by decide)).trans (g11 L)
  · rw [g12]
    exact (a.row 12 (by decide) (by decide) (by decide)).trans (g12 L)
  · rw [g13]
    exact (a.row 13 (by decide) (by decide) (by decide)).trans (g13 L)
  · rw [g14]
    exact (a.row 14 (by decide) (by decide) (by decide)).trans (g14 L)

theorem cursorMono (z : Layout) {a b} (r K : ℕ) (h : a≤b) : cursor z a r K≤cursor z b r K := by
  unfold cursor
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K (Nat.mul_le_mul_right r (Nat.mul_le_mul_right K h)))) z.C

theorem cursorSucc (z : Layout) (j r K : ℕ) :
    cursor z (j+1) r K=cursor z j r K+MachinePackedLayer.words r K := by
  unfold cursor MachinePackedLayer.words MachinePackScan.size; ring

theorem Banks.coeffSafe {p r m H N n K} {L : Arena p r m H N} {z : Layout} (q : Banks L z n K)
    (x : ℕ) (lo : z.C≤x) (hi : x<cursor z n r K) : MachineTrainingRows.Outside L N x := by
  have tag := L.tagEnd
  have pos := L.plusEnd
  obtain a|a := q.sep <;> unfold MachineTrainingRows.Outside <;> omega

/-- All cells preserved by an entire scale, including the earlier scale blocks. -/
def Protected {p r m H N} (L : Arena p r m H N) (z : Layout) (n K x : ℕ) :=
  30 ≤ x ∧ MachineTrainingRows.Outside L N x ∧
    ((x<z.P ∧ x≠z.G1 ∧ x≠z.G2 ∧ x≠z.G ∧ (x<z.C ∨ cursor z n r K≤x)) ∨
      z.D+MachinePackedLayer.words r K≤x)

theorem Banks.low {p r m H N n K} {L : Arena p r m H N} {z : Layout} (q : Banks L z n K)
    {x : ℕ} (lo : 30 ≤ x) (hi : x<z.G1) : Protected L z n K x := by
  have a := q.first; have b := q.second; have c := q.beforeP; have d := q.beforeC; have e := q.beforeTag
  have f := L.tagEnd; have g := L.plusEnd
  exact ⟨lo,⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩,
    Or.inl ⟨by omega,by omega,by omega,by omega,Or.inl (by omega)⟩⟩

theorem Banks.carry {p r m H N n K k J} {L : Arena p r m H N} {z : Layout} (q : Banks L z n K)
    (i : Fin n) {s t : State} {screen : PhysicalMask.Mask m H} {Q : PhysicalSplit.Rotation p} {base : ℝ}
    {a : Fin (J+1)} {rows : Fin N → PhysicalViews.Row k p r} (input : Inputs s (q.atLevel i) screen Q base a rows)
    (same : ∀ x,Protected L z n K x → t.reals x=s.reals x) : Inputs t (q.atLevel i) screen Q base a rows := by
  have keep (x : ℕ) (lo : 30 ≤ x) (hi : x<z.G1) := same x (q.low lo hi)
  have xlo := L.rotatedLo; have glo := L.noiseLo
  have xhi := q.rotEnd; have ghi := q.noiseEnd
  have rx := Nat.mul_le_mul_right (N*(p+p)) i.isLt
  have rg := Nat.mul_le_mul_right (N*(r+r)) i.isLt
  rw [Nat.succ_mul] at rx rg
  constructor
  · intro u a
    have e := rowEnd (a:=p+p) u
    exact (keep _ (by dsimp [x, Banks.atLevel]; omega) (by dsimp [x, Banks.atLevel]; omega)).trans (input.left u a)
  · intro u a
    have e := rowEnd (a:=p+p) u
    exact (keep _ (by dsimp [x, Banks.atLevel]; omega) (by dsimp [x, Banks.atLevel]; omega)).trans (input.right u a)
  · intro u a
    have e := rowEnd (a:=r+r) u
    exact (keep _ (by dsimp [g, Banks.atLevel]; omega) (by dsimp [g, Banks.atLevel]; omega)).trans (input.gaussian u a)
  · intro u a; have := rowEnd (a:=m) u; have := L.centersLo; have := q.centersEnd
    exact (keep _ (by dsimp [Banks.atLevel]; omega) (by dsimp [Banks.atLevel]; omega)).trans (input.center u a)
  · intro u; have := L.radiiLo; have := q.radiiEnd
    exact (keep _ (by dsimp [Banks.atLevel]; omega) (by dsimp [Banks.atLevel]; omega)).trans (input.radius u)
  · exact (keep _ L.limitLo q.limitEnd).trans input.threshold
  · exact (keep _ L.invLo q.invEnd).trans input.inverse
  · exact (keep _ L.gainLo q.gainEnd).trans input.jitter

end SeparatedGMM.MachineScaleControl
