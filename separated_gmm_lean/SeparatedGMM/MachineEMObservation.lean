import SeparatedGMM.MachineEMRadius
import SeparatedGMM.MachineEMScore

/-! One complete score evaluation on observed-coordinate and component-mean
arrays, including the finite-dimensional radius, prefactor and normalization
accumulator. -/
namespace SeparatedGMM.MachineEMObservation
open Machine MachineCompiler MachineEMLoops MachineEMArith ObservedEM

def half : List Scalar := [.div 7 7 16]
def component : Block := .seq MachineEMRadius.code
  (.seq (command half) (.seq (.op .kernel) MachineEMScore.finishScore))

theorem physical {d k n} (xs : List Bool) (tape : Tape d n) (s : State) (dep H : ℕ)
    (q : Parameters k d) (i : Fin k) (x : Point d) (hmin : ℝ)
    (f : Fixed s) (z : readR s 0=0) (hd : s.ints 0=d) (prec : s.ints 172=H)
    (two : readR s 16=2) (hs : readR s 12=q.scale i) (hw : readR s 45=q.weight i)
    (hminReg : readR s 4=hmin) (panel : 22<s.ints (ptr 42)) (row : 22<s.ints (ptr 45))
    (dst : 22<s.ints (ptr 50))
    (sample : ∀ j : Fin d,s.reals (s.ints (ptr 42)+j)=x j)
    (mean : ∀ j : Fin d,s.reals (s.ints (ptr 45)+1+j)=q.center i j) :
    ∃ u c, Executes xs tape (component.compile dep) s u c ∧ c≤200*d+64*H+368 ∧
      readR u 50=score H q hmin i x ∧ readR u 5=readR s 5+score H q hmin i x ∧
      (∀ j,j≠counter dep → j≠ptr 120 → j≠ptr 47 → j≠ptr 48 → u.ints j=s.ints j) ∧
      (∀ j,j∉([1,5,6,7,8,13,14,15]:List ℕ) → j≠s.ints (ptr 50) → u.reals j=s.reals j) := by
  obtain ⟨a,c,ex,bc,r,fr⟩ := MachineEMRadius.physical xs tape s dep f z hd panel row q i x hs sample mean
  have ai (v : ℕ) (h47 : v≠47) (h48 : v≠48) :
      a.ints (ptr v)=s.ints (ptr v) := fr.pointers _
    (by unfold ptr counter; omega) (by unfold ptr; omega) (by unfold ptr; omega)
  have af : Fixed a := fun v hv => (ai v (by omega) (by omega)).trans (f v hv)
  have ar (v : ℕ) (hv : v≤22) (h6 : v≠6) (h7 : v≠7) (h15 : v≠15) : readR a v=readR s v := by
    unfold readR MachineSigns.realReg
    rw [af _ hv,f _ hv,fr.memory _ h6 h7 h15]
  have halfOk : Valid a half := by
    simp [half,Valid,Scalar.valid,ar 0 (by decide) (by decide) (by decide) (by decide),z,
      ar 16 (by decide) (by decide) (by decide) (by decide),two]
  let b := MachineEMArith.run a half
  obtain ⟨e,ee,be⟩ := runExec xs tape half a dep halfOk
  have bi : b.ints=a.ints := sameInts .. 
  have bf : Fixed b := fun v hv => (congrFun bi _).trans (af v hv)
  have brad : b.reals 7=radiusSq q i x/2 := by
    change write a.reals (a.ints (ptr 7)) _ 7=_
    simp [write,af 7 (by decide),r,ar 16 (by decide) (by decide) (by decide) (by decide),two]
  have br (v : ℕ) (hv : v≤22) (h6 : v≠6) (h7 : v≠7) (h15 : v≠15) : readR b v=readR s v := by
    simp [b,half,MachineEMArith.run,Scalar.run,af v hv,af 7 (by decide),h7, ar v hv h6 h7 h15]
  have bw : readR b 45=readR s 45 := by
    change readR (storeR a 7 _) 45=_
    rw [read_store,ai 45 (by decide) (by decide),af 7 (by decide),if_neg (by omega)]
    unfold readR MachineSigns.realReg
    rw [ai 45 (by decide) (by decide),fr.memory _ (by omega) (by omega) (by omega)]
  have small (j : ℕ) (hj : j≤172) : b.ints j=s.ints j := by
    rw [bi]
    exact fr.pointers _ (by unfold counter; omega) (by unfold ptr; omega) (by unfold ptr; omega)
  obtain ⟨u,g,eu,bg,score_,den,intU,realU⟩ := MachineEMScore.observedScoreExec xs tape b dep H q hmin i x bf
    ((br 0 (by decide) (by decide) (by decide) (by decide)).trans z)
    ((small 0 (by decide)).trans hd) ((small 172 (by decide)).trans prec) brad (bw.trans hw)
    ((br 12 (by decide) (by decide) (by decide) (by decide)).trans hs)
    ((br 4 (by decide) (by decide) (by decide) (by decide)).trans hminReg)
    (by rwa [bi,ai _ (by decide) (by decide)]) (by rwa [bi,ai _ (by decide) (by decide)])
  change e≤32*1 at be
  refine ⟨u,_,ex.seq (ee.seq eu),by omega,score_,by rwa [br 5 (by decide) (by decide) (by decide) (by decide)] at den,?_,?_⟩
  · intro j jc jr j47 j48
    rw [intU j jc jr,bi,fr.pointers j jc j47 j48]
  · intro j rest dst
    simp at rest
    rw [realU j (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by rwa [bi,ai 50 (by decide) (by decide)])]
    change write a.reals (a.ints (ptr 7)) _ j=_
    rw [af 7 (by decide),write,if_neg (by tauto),fr.memory j (by tauto) (by tauto) (by tauto)]

end SeparatedGMM.MachineEMObservation
