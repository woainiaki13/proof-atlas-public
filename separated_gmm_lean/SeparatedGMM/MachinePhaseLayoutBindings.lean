import SeparatedGMM.MachinePhaseLayoutGeometry
import SeparatedGMM.MachinePhaseLayoutHeader
import SeparatedGMM.MachineSavedMaskScalars

namespace SeparatedGMM.MachinePhaseLayout
open Machine MachineTrainingStage MachineTrainingRowsPorts MachineGroupGraph MachineScaleControl

private theorem word {a : Sizes ℕ} {s : State} (v : Ports.Bound a s) (i : Fin 64) :
    s.ints ((Ports.wiring a).get i).1=((Ports.wiring a).get i).2 :=
  v _ (List.get_mem _ _)

theorem graphPorts {p X T s} (M : Model p X) (a : Sizes ℕ) (v : Valid a) (e : modelSizes M T a)
    (w : Ports.Bound a s) : Registers (graph M a v e) s := by
  obtain ⟨d,r,m,h,J,_,t,K,n⟩ := e
  constructor
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 0
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 1
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 2
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 3
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 4
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 5
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 6
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 7
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 8
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 9
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 10
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 11
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 12
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 13
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 14
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 15
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 16
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 17
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 18
  · simpa only [←d,←r,←m,←h,←J,←t,Model.width,←K,Model.stride,MachineScoreGrid.stride,←n] using word w 19

theorem maskPorts {a : Sizes ℕ} {s : State} (w : Ports.Bound a s) :
    MachineSavedMaskScalars.Ports s (layout a).scalar :=
  ⟨word w 56,word w 57,word w 9,word w 10,word w 58⟩

theorem rowPorts {a : Sizes ℕ} {s : State} (w : Ports.Bound a s) (v : Valid a) (i : Fin (a.J+1)) (j : Fin a.levels) :
    rowStatic (rows a v i j) s := by
  intro l nr ng ni
  fin_cases l
  · exact word w 42
  · exact word w 43
  · exact word w 44
  · exact word w 45
  · exact word w 46
  · contradiction
  · contradiction
  · exact word w 47
  · contradiction
  · exact word w 48
  · exact word w 49
  · exact word w 50
  · exact word w 51
  · exact word w 52
  · exact word w 53

theorem stagePorts {a : Sizes ℕ} {s : State} (w : Ports.Bound a s) (i : Fin (a.J+1)) :
    stageStatic (stage a i) a.r a.N a.M a.sweeps s := by
  intro l lo hi h j c at_
  interval_cases l
  · exact word w 20
  · contradiction
  · exact word w 21
  · exact word w 22
  · contradiction
  · exact word w 23
  · exact word w 24
  · exact word w 25
  · exact word w 26
  · contradiction
  · exact word w 27
  · exact word w 28
  · exact word w 29
  · exact word w 30
  · exact word w 31
  · exact word w 32
  · exact word w 33
  · exact word w 34
  · exact word w 35
  · exact word w 36
  · exact word w 37
  · exact word w 38
  · exact word w 39
  · exact word w 40
  · contradiction
  · exact word w 41

theorem groupPorts {a : Sizes ℕ} {s : State} (w : Ports.Bound a s) :
    s.ints 2102=(layout a).transpose ∧ s.ints 2103=(layout a).unrotated ∧
    s.ints 2104=(layout a).tail ∧ s.ints 2105=(layout a).end_ :=
  ⟨word w 60,word w 61,word w 62,word w 63⟩

theorem phaseSources {a : Sizes ℕ} {s : State} (w : Ports.Bound a s) :
    s.ints 1800=(layout a).rx ∧ s.ints 1801=(layout a).rg ∧ s.ints 1863=(layout a).unpacked :=
  ⟨word w 54,word w 55,word w 59⟩

end SeparatedGMM.MachinePhaseLayout
