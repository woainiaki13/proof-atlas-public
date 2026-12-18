import SeparatedGMM.MachinePhysicalInput
import SeparatedGMM.HighPhysical

/-! Exact row-major offsets of every array used by both initialization
branches. Offsets count points on the observation stream and individual
coordinates on the Gaussian stream. -/
noncomputable section
namespace SeparatedGMM.MachinePhysicalOffsets
open Machine PhysicalLayout
variable {d k : ℕ} {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
def atOffset (a : Layout d Y) (X : ℕ → Point d) (g : ℕ → ℝ) (p q : ℕ) :=
  a.decode (fun i => X (p+i.val), fun i => g (q+i.val))

theorem pairAt (a : Layout d Y) (b : Layout d Z) (X : ℕ → Point d) (g : ℕ → ℝ) (p q : ℕ) :
    atOffset (pair a b) X g p q =
      (atOffset a X g p q,atOffset b X g (p+a.raw) (q+a.scalars)) := by
  unfold atOffset pair TapeLayout.split
  apply Prod.ext
  · rfl
  · apply congrArg b.decode; apply Prod.ext
    · funext i; change X (p+(a.raw+i.val))=X (p+a.raw+i.val); rw [Nat.add_assoc]
    · funext i; change g (q+(a.scalars+i.val))=g (q+a.scalars+i.val); rw [Nat.add_assoc]

theorem arrayAt (a : Layout d Y) (n : ℕ) (X : ℕ → Point d) (g : ℕ → ℝ) (p q : ℕ) (i : Fin n) :
    atOffset (array n a) X g p q i = atOffset a X g (p+i.val*a.raw) (q+i.val*a.scalars) := by
  unfold atOffset array
  apply congrArg a.decode; apply Prod.ext
  · funext j; dsimp only; rw [MachineTapeLayout.blocksApply]; change X (p+(i.val*a.raw+j.val)) = _
    rw [←Nat.add_assoc]
  · funext j; dsimp only; rw [MachineTapeLayout.blocksApply]; change g (q+(i.val*a.scalars+j.val)) = _
    rw [←Nat.add_assoc]

theorem bankAt (a : Layout d Y) (s : State) : MachinePhysicalInput.readBank a s =
    atOffset a (fun i j => s.reals (30+a.scalars+i*d+j.val)) (fun i => s.reals (30+i)) 0 0 := by
  unfold MachinePhysicalInput.readBank atOffset; simp only [zero_add]

abbrev Stage (k d _s _R : ℕ) := ProjectedCoarse.Stage k (min d k)
def highRaw (k L n N T : ℕ) := 6800*k+L*(n*(N*2)+T)
def highNormals (d r L n N : ℕ) := d*d+L*(n*(N*(r+r)))

theorem highCounts (k d r L n N T : ℕ) : (HighPhysical.layout k d r n N T L).raw=highRaw k L n N T ∧
    (HighPhysical.layout k d r n N T L).scalars=highNormals d r L n N := by
  dsimp [HighPhysical.layout,HighPhysical.packet,HighPhysical.row,PhysicalLayout.pair,array,draws,draw,normals,highRaw,highNormals]
  constructor <;> ring

def trainPoint (k n N T l level row side : ℕ) :=
  (3400*k+3400*k)+l*(n*(N*2)+T)+level*(N*2)+row*2+side

def testPoint (k n N T l j : ℕ) := (3400*k+3400*k)+l*(n*(N*2)+T)+n*(N*2)+j
def perturbation (d r n N l level row a : ℕ) := d*d+l*(n*(N*(r+r)))+level*(N*(r+r))+row*(r+r)+a

theorem highBlock (k d r L n N T : ℕ) (X : ℕ → Point d) (g : ℕ → ℝ) :
    atOffset (HighPhysical.layout k d r n N T L) X g 0 0 =
      ((fun i => X i.val,fun i => g i.val),fun l =>
        (fun j u => ((X (trainPoint k n N T l.val j.val u.val 0),X (trainPoint k n N T l.val j.val u.val 1)),
          fun a => g (perturbation d r n N l.val j.val u.val a.val)),fun i => X (testPoint k n N T l.val i.val))) := by
  unfold HighPhysical.layout
  rw [pairAt,pairAt]
  apply Prod.ext
  · apply Prod.ext <;> funext i <;> simp [atOffset,draws,normals]
  · funext l
    dsimp only
    rw [arrayAt]
    unfold HighPhysical.packet
    rw [pairAt]; apply Prod.ext
    · funext level u; dsimp only
      rw [arrayAt,arrayAt]
      unfold HighPhysical.row; rw [pairAt,pairAt]
      apply Prod.ext
      · apply Prod.ext <;> simp [atOffset,draw,draws,normals,pair,array,trainPoint]
      · funext a
        simp [atOffset,draw,draws,normals,pair,array,perturbation]
    · funext i
      simp [atOffset,draw,draws,normals,pair,array,HighPhysical.row,testPoint]

theorem fullCounts (k d s R : ℕ) (A : Stage k d s R) :
    (FullInitialization.layout k d s R A).raw =
        AffineSampling.sampleSize k d s R+A.raw+BasinInitialization.pilotSize k s (min d k) ∧
    (FullInitialization.layout k d s R A).scalars=d*(min d k)+A.scalars := by
  dsimp [FullInitialization.layout,FullInitialization.prefixLayout,IdealPlane.layout,FullInitialization.batch,pair,array,normals,draws]
  simp

theorem fullBlock (k d s R : ℕ) (A : Stage k d s R) (X : ℕ → Point d) (g : ℕ → ℝ) :
    let M := AffineSampling.sampleSize k d s R
    let p := min d k
    atOffset (FullInitialization.layout k d s R A) X g 0 0 =
      (((fun i => X i.val,fun j i => g (j.val*p+i.val)),(fun i => X (M+i.val),fun j => g (d*p+j.val))),
        fun i => X (M+A.raw+i.val)) := by
  intro M p; unfold FullInitialization.layout FullInitialization.prefixLayout IdealPlane.layout FullInitialization.batch
  simp only [pairAt]; apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · funext i; simp [atOffset,draws]
      · funext j i; dsimp only; rw [arrayAt]; simp [atOffset,normals,draws,p]
    · apply Prod.ext <;> funext i <;> simp [atOffset,pair,array,draws,normals,M,p]
  · funext i; simp [atOffset,pair,array,draws,normals,M]

end SeparatedGMM.MachinePhysicalOffsets
