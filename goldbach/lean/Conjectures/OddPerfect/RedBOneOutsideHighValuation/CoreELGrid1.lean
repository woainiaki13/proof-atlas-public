import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid0
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid2
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid3
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourA
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreVFirst
import Mathlib.Tactic.NormNum.Prime

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong
namespace Grid

set_option maxRecDepth 4096 in
set_option maxHeartbeats 37350000 in
lemma Cell5.close {y : Point} (d : Cell5 y) : False := by
  rcases d.uvR with lvR|lvR|lvR|lvR
  · rcases d.utight with ltight|ltight
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,-24,0,0,-1829⟩ d.nn
          (plus (plus (plus (plus (times 48 d.h5) (times 12 d.h8)) (times 72 d.h10)) (plus (times 48 d.h12) (times 24 d.h14))) (plus (plus (plus (times 43 d.z1) (times 24 d.hbad)) (times 12 lvR)) (plus (times 24 ltight) (times 48 lgap_x)))) (by decide) rfl
      · rcases d.uI with lI|lI|lI|lI|lI|lI|lI
        · exact reject ⟨0,0,0,0,-12,-2,-28,0,0,0,0,0,-8,0,0,-361⟩ d.nn
            (plus (plus (plus (times 2 d.h10) (times 8 d.h14)) (plus (times 4 d.z0) (times 7 d.z1))) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lI))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-3,0,-42,0,0,0,0,0,-3,0,0,-487⟩ d.nn
            (plus (plus (plus (plus (times 6 d.h8) (times 18 d.h10)) (times 12 d.h12)) (plus (times 3 d.h14) (times 11 d.z1))) (plus (plus (times 6 d.hbad) (times 3 lvR)) (plus (times 3 lgap_x) (times 6 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,-24,0,0,-1873⟩ d.nn
            (plus (plus (plus (plus (times 60 d.h8) (times 72 d.h10)) (times 48 d.h12)) (plus (times 24 d.h14) (times 47 d.z1))) (plus (plus (times 24 d.hbad) (times 12 lvR)) (plus (times 24 ltight) (times 48 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-2,0,-28,0,0,0,0,0,-2,0,0,-297⟩ d.nn
            (plus (plus (plus (times 12 d.h10) (times 8 d.h12)) (plus (times 2 d.h14) (times 7 d.z1))) (plus (plus (times 4 d.hbad) (times 2 lvR)) (plus (times 6 lgap_x) (times 4 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,-24,0,0,-1541⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 72 d.h10)) (times 48 d.h12)) (plus (times 24 d.h14) (times 43 d.z1))) (plus (plus (plus (times 24 d.hbad) (times 12 lvR)) (times 24 ltight)) (plus (times 48 lgap_x) (times 48 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,-24,0,0,-2087⟩ d.nn
            (plus (plus (plus (plus (times 36 d.h8) (times 48 d.h10)) (times 32 d.h12)) (plus (times 24 d.h14) (times 4 d.z0))) (plus (plus (times 45 d.z1) (times 24 d.hbad)) (plus (times 8 lvR) (times 24 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-336,0,0,0,0,0,-72,-24,0,-4273⟩ d.nn
            (plus (plus (plus (plus (times 132 d.h8) (times 48 d.h10)) (times 48 d.h12)) (plus (times 72 d.h14) (times 24 d.h15))) (plus (plus (times 95 d.z1) (times 48 d.hbad)) (plus (times 12 lvR) (times 72 lI)))) (by decide) rfl
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,0,0,-1344,0,0,0,0,0,-120,0,0,-16057⟩ d.nn
          (plus (plus (plus (plus (times 312 d.h5) (times 276 d.h8)) (times 672 d.h10)) (plus (times 336 d.h12) (times 120 d.h14))) (plus (plus (plus (times 359 d.z1) (times 192 d.hbad)) (times 84 lvR)) (plus (times 168 ltight) (times 240 lgap_x)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-2209⟩ d.nn
          (plus (plus (plus (times 60 d.h8) (times 96 d.h10)) (plus (times 48 d.h12) (times 47 d.z1))) (plus (plus (times 24 d.hbad) (times 12 lvR)) (plus (times 24 ltight) (times 24 lgap_x)))) (by decide) rfl
  · rcases d.utight with ltight|ltight
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,0,0,-72,0,0,0,0,0,-24,0,-7,-859⟩ d.nn
          (plus (plus (plus (plus (times 20 d.h5) (times 42 d.h10)) (times 28 d.h12)) (plus (times 24 d.h14) (times 28 d.z1))) (plus (plus (plus (times 4 d.z2) (times 16 d.hbad)) (times 7 lvR)) (plus (times 28 ltight) (times 36 lgap_x)))) (by decide) rfl
      · rcases d.uI with lI|lI|lI|lI|lI|lI|lI
        · exact reject ⟨0,0,0,0,-12,-2,-28,0,0,0,0,0,-8,0,0,-361⟩ d.nn
            (plus (plus (plus (times 2 d.h10) (times 8 d.h14)) (plus (times 4 d.z0) (times 7 d.z1))) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lI))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-12,0,-168,0,0,0,0,0,-20,0,-11,-1709⟩ d.nn
            (plus (plus (plus (plus (times 66 d.h10) (times 44 d.h12)) (times 20 d.h14)) (plus (times 42 d.z1) (times 24 d.hbad))) (plus (plus (times 11 lvR) (times 4 ltight)) (plus (times 4 lgap_x) (times 40 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-775⟩ d.nn
            (plus (plus (plus (plus (times 24 d.h8) (times 30 d.h10)) (times 24 d.h12)) (plus (plus (times 18 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 ltight) (times 36 lI)))) (by decide) rfl
        · rcases d.unewKs with lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs
          · exact reject ⟨0,0,0,0,-4,0,-112,0,0,0,0,0,-20,0,-7,-1055⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h10) (times 28 d.h12)) (times 24 d.h13)) (plus (times 20 d.h14) (times 28 d.z1))) (plus (plus (plus (times 16 d.hbad) (times 7 lvR)) (times 24 lgap_x)) (plus (times 16 lI) (times 12 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-1,0,0,-258⟩ d.nn
              (plus (plus (plus (plus (times 13 d.h10) (times 12 d.h12)) (plus (times 4 d.h13) d.h14)) (plus (plus (times 5 d.h15) (times 5 d.h16)) (times 7 d.z1))) (plus (plus (plus (times 4 d.hbad) (times 3 lvR)) ltight) (plus (plus (times 10 lgap_x) (times 2 lI)) (times 2 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-36,0,-1344,0,0,0,0,0,-252,0,0,-14155⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 336 d.h10)) (times 336 d.h12)) (plus (times 252 d.h14) (times 341 d.z1))) (plus (plus (times 192 d.hbad) (times 276 lgap_x)) (plus (times 168 lI) (times 168 lnewKs)))) (by decide) rfl
          · rcases d.uvR4 with lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4
            · exact reject ⟨0,0,0,0,0,0,-252,0,0,0,0,0,-2,0,-23,-2455⟩ d.nn
                (plus (plus (plus (plus (times 126 d.h10) (times 94 d.h12)) (times 2 d.h14)) (plus (plus (times 10 d.h15) (times 10 d.h16)) (times 63 d.z1))) (plus (plus (plus (times 36 d.hbad) (times 62 lgap_x)) (times 32 lI)) (plus (times 33 lnewKs) (times 14 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,0,0,-3,-282⟩ d.nn
                (plus (plus (plus (plus (times 15 d.h10) (times 10 d.h12)) (times 7 d.z1)) (plus (times 4 d.hbad) lvR)) (plus (plus (times 6 lgap_x) (times 4 lI)) (plus (times 2 lnewKs) lvR4))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-212,0,0,0,0,0,0,0,0,-2145⟩ d.nn
                (plus (plus (plus (plus (times 116 d.h10) (times 112 d.h12)) (times 44 d.h15)) (plus (plus (times 44 d.h16) (times 63 d.z1)) (times 4 d.z2))) (plus (plus (plus (times 36 d.hbad) (times 12 lvR)) (times 76 lgap_x)) (plus (plus (times 20 lI) (times 24 lnewKs)) (times 8 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,-4,0,-5,-572⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h10) (times 18 d.h12)) (times 4 d.h14)) (plus (times 14 d.z1) (times 8 d.hbad))) (plus (plus (times 12 lgap_x) (times 8 lI)) (plus (times 5 lnewKs) (times 2 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-120,0,-1344,0,0,0,0,0,0,0,-21,-14932⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 714 d.h10)) (times 420 d.h12)) (plus (times 341 d.z1) (times 192 d.hbad))) (plus (plus (times 21 lvR) (times 276 lgap_x)) (plus (times 168 lI) (times 84 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,0,0,-3,-287⟩ d.nn
                (plus (plus (plus (plus (times 16 d.h10) (times 10 d.h12)) (times 7 d.z1)) (plus (times 4 d.hbad) (times 2 ltight))) (plus (plus (times 6 lgap_x) (times 4 lI)) (plus lnewKs (times 2 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-6,0,-84,0,0,0,0,0,-6,0,-7,-855⟩ d.nn
                (plus (plus (plus (plus (times 30 d.h10) (times 22 d.h12)) (times 10 d.h14)) (plus (times 21 d.z1) (times 12 d.hbad))) (plus (plus (times 18 lgap_x) (times 12 lI)) (plus (times 7 lnewKs) (times 4 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-204,0,-1344,0,0,0,0,0,0,0,-42,-14701⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 588 d.h10)) (times 336 d.h12)) (plus (times 84 d.h14) (times 341 d.z1))) (plus (plus (plus (times 192 d.hbad) (times 42 lvR)) (times 276 lgap_x)) (plus (times 168 lI) (times 84 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-2,0,-28,0,0,0,0,0,0,0,-4,-283⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h10) (times 8 d.h12)) (times 2 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (times 6 lgap_x) (times 4 lI)) (plus (times 2 lnewKs) (times 2 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,-2,0,-8,-545⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h10) (times 18 d.h12)) (times 4 d.h14)) (plus (times 14 d.z1) (times 8 d.hbad))) (plus (plus (plus lvR (times 12 lgap_x)) (times 8 lI)) (plus (times 7 lnewKs) (times 2 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-4,0,-112,0,0,0,0,0,0,0,-13,-1117⟩ d.nn
                (plus (plus (plus (plus (times 54 d.h10) (times 36 d.h12)) (times 4 d.h14)) (plus (times 28 d.z1) (times 16 d.hbad))) (plus (plus (plus (times 5 lvR) (times 24 lgap_x)) (times 16 lI)) (plus (times 8 lnewKs) (times 4 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,-5,-809⟩ d.nn
                (plus (plus (plus (plus (times 36 d.h10) (times 34 d.h12)) (times 2 d.h14)) (plus (plus (times 10 d.h15) (times 10 d.h16)) (times 21 d.z1))) (plus (plus (plus (times 12 d.hbad) (times 4 lvR)) (times 26 lgap_x)) (plus (plus (times 8 lI) (times 9 lnewKs)) (times 2 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-6,0,-84,0,0,0,0,0,-6,0,-7,-855⟩ d.nn
                (plus (plus (plus (plus (times 30 d.h10) (times 22 d.h12)) (times 10 d.h14)) (plus (times 21 d.z1) (times 12 d.hbad))) (plus (plus (times 18 lgap_x) (times 12 lI)) (plus (times 7 lnewKs) (times 4 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-204,0,-1344,0,0,0,0,0,0,0,-42,-14701⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 588 d.h10)) (times 336 d.h12)) (plus (times 84 d.h14) (times 341 d.z1))) (plus (plus (plus (times 192 d.hbad) (times 42 lvR)) (times 276 lgap_x)) (plus (times 168 lI) (times 84 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-2,0,-28,0,0,0,0,0,0,0,-4,-283⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h10) (times 8 d.h12)) (times 2 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (times 6 lgap_x) (times 4 lI)) (plus (times 2 lnewKs) (times 2 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-34,0,-84,0,0,0,0,0,-6,0,0,-853⟩ d.nn
                (plus (plus (plus (times 10 d.h10) (times 26 d.h14)) (plus (times 21 d.z1) (times 12 d.hbad))) (plus (plus (times 8 ltight) (times 18 lgap_x)) (plus (times 12 lI) (times 10 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-288,0,-1344,0,0,0,0,0,0,0,-63,-14470⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 462 d.h10)) (times 252 d.h12)) (plus (times 168 d.h14) (times 341 d.z1))) (plus (plus (plus (times 192 d.hbad) (times 63 lvR)) (times 276 lgap_x)) (plus (times 168 lI) (times 84 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-8,0,-56,0,0,0,0,0,0,0,-9,-555⟩ d.nn
                (plus (plus (plus (plus (times 18 d.h10) (times 12 d.h12)) (times 8 d.h14)) (plus (times 14 d.z1) (times 8 d.hbad))) (plus (plus (plus lvR (times 12 lgap_x)) (times 8 lI)) (plus (times 4 lnewKs) (times 4 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-2,0,-3,-264⟩ d.nn
                (plus (plus (plus (plus (times 10 d.h10) (times 8 d.h12)) (times 2 d.h13)) (plus (plus (times 4 d.h14) (times 7 d.z1)) (times 4 d.hbad))) (plus (plus (plus lvR (times 6 lgap_x)) (times 4 lI)) (plus (times 2 lnewKs) (times 2 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-112,0,0,0,0,0,-4,0,-11,-1111⟩ d.nn
                (plus (plus (plus (plus (times 50 d.h10) (times 36 d.h12)) (times 4 d.h13)) (plus (plus (times 8 d.h14) (times 28 d.z1)) (times 16 d.hbad))) (plus (plus (plus (times 7 lvR) (times 24 lgap_x)) (times 16 lI)) (plus (times 4 lnewKs) (times 4 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,0,0,0,-264⟩ d.nn
                (plus (plus (plus (plus (times 11 d.h10) (times 12 d.h12)) (plus d.h13 d.h14)) (plus (plus (times 5 d.h15) (times 5 d.h16)) (times 7 d.z1))) (plus (plus (plus (times 4 d.hbad) (times 2 lvR)) (times 10 lgap_x)) (plus (plus (times 2 lI) (times 2 lnewKs)) lvR4))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-2,0,-28,0,0,0,0,0,-2,0,-1,-265⟩ d.nn
                (plus (plus (plus (plus (times 6 d.h10) (times 6 d.h12)) (times 6 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (times 6 lgap_x) (times 4 lI)) (plus lnewKs (times 4 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-36,0,-1344,0,0,0,0,0,0,0,-84,-13987⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 588 d.h10)) (times 420 d.h12)) (plus (times 84 d.h14) (times 341 d.z1))) (plus (plus (plus (times 192 d.hbad) (times 84 lvR)) (times 276 lgap_x)) (plus (times 168 lI) (times 84 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-212,0,0,0,0,0,0,0,0,-2093⟩ d.nn
                (plus (plus (plus (plus (times 92 d.h10) (times 104 d.h12)) (plus (times 16 d.h14) (times 44 d.h15))) (plus (plus (times 44 d.h16) (times 63 d.z1)) (times 4 d.z2))) (plus (plus (plus (times 36 d.hbad) (times 16 lvR)) (times 76 lgap_x)) (plus (plus (times 20 lI) (times 12 lnewKs)) (times 16 lvR4)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-2,0,-2,-263⟩ d.nn
              (plus (plus (plus (plus (times 12 d.h10) (times 8 d.h12)) (times 4 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (plus (times 2 lvR) (times 6 ltight)) (times 6 lgap_x)) (plus (times 4 lI) (times 2 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-156,0,0,0,0,0,0,0,0,-1507⟩ d.nn
              (plus (plus (plus (plus (times 86 d.h10) (times 80 d.h12)) (plus (times 14 d.h14) (times 34 d.h15))) (plus (plus (times 34 d.h16) (times 49 d.z1)) (times 4 d.z2))) (plus (plus (plus (times 28 d.hbad) (times 20 lvR)) (times 30 ltight)) (plus (plus (times 56 lgap_x) (times 16 lI)) (times 14 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-336,0,0,0,0,0,-72,0,-21,-3520⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 66 d.h10)) (times 84 d.h12)) (plus (times 72 d.h14) (times 89 d.z1))) (plus (plus (plus (times 48 d.hbad) (times 21 lvR)) (times 60 lgap_x)) (plus (times 24 lI) (times 60 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,-2,0,-1,-520⟩ d.nn
              (plus (plus (plus (plus (times 21 d.h10) (times 24 d.h12)) (times 2 d.h14)) (plus (plus (times 10 d.h15) (times 10 d.h16)) (times 14 d.z1))) (plus (plus (plus (times 8 d.hbad) (times 6 lvR)) (times 20 lgap_x)) (plus (times 4 lI) (times 5 lnewKs)))) (by decide) rfl
        · rcases d.unewKs with lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs
          · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-883⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 30 d.h10)) (times 24 d.h12)) (plus (plus (times 36 d.h13) (times 18 d.h14)) (times 6 d.h15))) (plus (plus (plus (times 6 d.h16) (times 23 d.z1)) (times 12 d.hbad)) (plus (plus (times 6 lvR) (times 18 lgap_x)) (times 18 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-2,0,0,-226⟩ d.nn
              (plus (plus (plus (plus (times 12 d.h10) (times 12 d.h12)) (times 6 d.h13)) (plus (plus (times 2 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 7 d.z1) (times 4 d.hbad)) (times 3 lvR)) (plus (plus (times 12 lgap_x) (times 4 lI)) (times 3 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-8,0,0,-223⟩ d.nn
              (plus (plus (plus (plus (times 6 d.h10) (times 6 d.h12)) (times 8 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (times 3 ltight) (times 9 lgap_x)) (plus (times 10 lI) (times 3 lnewKs)))) (by decide) rfl
          · rcases d.uvR4 with lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4
            · exact reject ⟨0,0,0,0,0,0,-224,0,0,0,0,0,-4,0,0,-2035⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 96 d.h10)) (times 96 d.h12)) (plus (plus (times 4 d.h14) (times 36 d.h15)) (times 36 d.h16))) (plus (plus (plus (times 57 d.z1) (times 32 d.hbad)) (times 84 lgap_x)) (plus (plus (times 32 lI) (times 36 lnewKs)) (times 12 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,-18,-1493⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 96 d.h10)) (times 60 d.h12)) (plus (times 43 d.z1) (times 24 d.hbad))) (plus (plus (times 48 lgap_x) (times 48 lI)) (plus (times 18 lnewKs) (times 12 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-36,0,0,0,0,0,0,0,0,-325⟩ d.nn
                (plus (plus (plus (plus (times 28 d.h10) (times 26 d.h12)) (times 12 d.h15)) (plus (plus (times 12 d.h16) (times 14 d.z1)) (times 2 d.z2))) (plus (plus (plus (times 8 d.hbad) lvR) (times 18 lgap_x)) (plus (plus (times 10 lI) (times 7 lnewKs)) (times 4 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-392,0,0,0,0,0,-40,0,0,-3529⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 132 d.h10)) (times 144 d.h12)) (plus (plus (times 40 d.h14) (times 48 d.h15)) (times 48 d.h16))) (plus (plus (plus (times 99 d.z1) (times 56 d.hbad)) (times 144 lgap_x)) (plus (plus (times 80 lI) (times 48 lnewKs)) (times 12 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,0,0,-2,-633⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 32 d.h10)) (times 20 d.h12)) (plus (times 15 d.z1) (times 8 d.hbad))) (plus (plus (plus (times 4 ltight) (times 12 lgap_x)) (times 8 lI)) (plus (times 2 lnewKs) (times 4 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-224,0,0,0,0,0,-4,0,0,-2131⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 96 d.h10)) (times 96 d.h12)) (plus (plus (times 4 d.h14) (times 36 d.h15)) (times 36 d.h16))) (plus (plus (plus (times 57 d.z1) (times 32 d.hbad)) (times 84 lgap_x)) (plus (plus (times 32 lI) (times 24 lnewKs)) (times 12 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,-10,-2065⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (times 52 d.h12)) (plus (times 16 d.h14) (times 47 d.z1))) (plus (plus (plus (times 24 d.hbad) (times 48 ltight)) (times 24 lgap_x)) (plus (times 10 lnewKs) (times 16 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-180,0,-840,0,0,0,0,0,0,0,0,-9091⟩ d.nn
                (plus (plus (plus (plus (times 132 d.h8) (times 336 d.h10)) (times 168 d.h12)) (plus (times 84 d.h14) (times 221 d.z1))) (plus (plus (times 120 d.hbad) (times 204 lgap_x)) (plus (times 168 lI) (times 84 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,0,0,-22,-2807⟩ d.nn
                (plus (plus (plus (plus (times 36 d.h8) (times 108 d.h10)) (times 108 d.h12)) (plus (plus (times 16 d.h14) (times 32 d.h15)) (times 32 d.h16))) (plus (plus (plus (times 73 d.z1) (times 40 d.hbad)) (times 88 lgap_x)) (plus (plus (times 32 lI) (times 38 lnewKs)) (times 16 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,0,0,-22,-2679⟩ d.nn
                (plus (plus (plus (plus (times 36 d.h8) (times 108 d.h10)) (times 108 d.h12)) (plus (plus (times 16 d.h14) (times 32 d.h15)) (times 32 d.h16))) (plus (plus (plus (times 73 d.z1) (times 40 d.hbad)) (times 88 lgap_x)) (plus (plus (times 32 lI) (times 54 lnewKs)) (times 16 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,0,0,-42,-2619⟩ d.nn
                (plus (plus (plus (plus (times 36 d.h8) (times 132 d.h10)) (times 92 d.h12)) (plus (plus (times 16 d.h14) (times 73 d.z1)) (times 40 d.hbad))) (plus (plus (plus (times 4 lvR) (times 72 lgap_x)) (times 64 lI)) (plus (times 38 lnewKs) (times 16 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-1344,0,0,0,0,0,0,0,0,-12283⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 516 d.h10)) (plus (times 600 d.h12) (times 36 d.h14))) (plus (plus (times 276 d.h15) (times 276 d.h16)) (times 341 d.z1))) (plus (plus (plus (times 192 d.hbad) (times 60 lvR)) (times 540 lgap_x)) (plus (plus (times 144 lI) (times 180 lnewKs)) (times 36 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,-10,-2065⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (times 52 d.h12)) (plus (times 16 d.h14) (times 47 d.z1))) (plus (plus (plus (times 24 d.hbad) (times 48 ltight)) (times 24 lgap_x)) (plus (times 10 lnewKs) (times 16 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-180,0,-840,0,0,0,0,0,0,0,0,-9091⟩ d.nn
                (plus (plus (plus (plus (times 132 d.h8) (times 336 d.h10)) (times 168 d.h12)) (plus (times 84 d.h14) (times 221 d.z1))) (plus (plus (times 120 d.hbad) (times 204 lgap_x)) (plus (times 168 lI) (times 84 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,0,0,-22,-2807⟩ d.nn
                (plus (plus (plus (plus (times 36 d.h8) (times 108 d.h10)) (times 108 d.h12)) (plus (plus (times 16 d.h14) (times 32 d.h15)) (times 32 d.h16))) (plus (plus (plus (times 73 d.z1) (times 40 d.hbad)) (times 88 lgap_x)) (plus (plus (times 32 lI) (times 38 lnewKs)) (times 16 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-96,0,-252,0,0,0,0,0,0,-42,0,-2819⟩ d.nn
                (plus (plus (plus (times 48 d.h8) (times 84 d.h14)) (plus (times 42 d.h15) (times 67 d.z1))) (plus (plus (times 36 d.hbad) (times 42 ltight)) (plus (times 78 lgap_x) (times 42 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-264,0,-840,0,0,0,0,0,0,0,-21,-8860⟩ d.nn
                (plus (plus (plus (plus (times 132 d.h8) (times 210 d.h10)) (times 84 d.h12)) (plus (times 168 d.h14) (times 221 d.z1))) (plus (plus (plus (times 120 d.hbad) (times 21 lvR)) (times 204 lgap_x)) (plus (times 168 lI) (times 84 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,0,0,-12,-573⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 20 d.h10)) (times 16 d.h12)) (plus (plus (times 8 d.h14) (times 15 d.z1)) (times 8 d.hbad))) (plus (plus (plus (times 4 ltight) (times 12 lgap_x)) (times 8 lI)) (plus (times 8 lnewKs) (times 4 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,-18,-1681⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 36 d.h10)) (times 36 d.h12)) (plus (times 48 d.h13) (times 48 d.h14))) (plus (plus (plus (times 47 d.z1) (times 24 d.hbad)) (times 24 lgap_x)) (plus (times 18 lnewKs) (times 48 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,-42,-4895⟩ d.nn
                (plus (plus (plus (plus (times 84 d.h8) (times 228 d.h10)) (times 156 d.h12)) (plus (plus (times 48 d.h13) (times 48 d.h14)) (times 133 d.z1))) (plus (plus (plus (times 72 d.hbad) (times 36 lvR)) (times 120 lgap_x)) (plus (plus (times 96 lI) (times 6 lnewKs)) (times 48 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,0,0,0,-229⟩ d.nn
                (plus (plus (plus (plus (times 10 d.h10) (times 12 d.h12)) (plus (times 2 d.h13) (times 2 d.h14))) (plus (plus (times 6 d.h15) (times 6 d.h16)) (times 7 d.z1))) (plus (plus (plus (times 4 d.hbad) (times 2 lvR)) (times 12 lgap_x)) (plus (plus (times 4 lI) (times 2 lnewKs)) (times 2 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,-4,0,0,-529⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h8) (times 12 d.h10)) (times 12 d.h12)) (plus (times 16 d.h14) (times 15 d.z1))) (plus (plus (plus (times 8 d.hbad) (times 12 ltight)) (times 12 lgap_x)) (plus (times 8 lI) (times 12 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,-30,-5075⟩ d.nn
                (plus (plus (plus (plus (times 84 d.h8) (times 204 d.h10)) (times 156 d.h12)) (plus (plus (times 48 d.h14) (times 133 d.z1)) (times 72 d.hbad))) (plus (plus (plus (times 24 lvR) (times 120 lgap_x)) (times 96 lI)) (plus (times 6 lnewKs) (times 48 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-36,0,0,0,0,0,0,0,0,-299⟩ d.nn
                (plus (plus (plus (plus (times 16 d.h10) (times 22 d.h12)) (plus (times 8 d.h14) (times 12 d.h15))) (plus (plus (times 12 d.h16) (times 14 d.z1)) (times 2 d.z2))) (plus (plus (plus (times 8 d.hbad) (times 3 lvR)) (times 18 lgap_x)) (plus (plus (times 10 lI) lnewKs) (times 8 lvR4)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,-9,-1702⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 54 d.h10)) (times 36 d.h12)) (plus (times 48 d.h14) (times 47 d.z1))) (plus (plus (plus (times 24 d.hbad) (times 9 lvR)) (times 84 ltight)) (plus (times 24 lgap_x) (times 48 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-156,0,0,0,0,0,0,0,0,-1235⟩ d.nn
              (plus (plus (plus (plus (times 78 d.h10) (times 80 d.h12)) (plus (times 22 d.h14) (times 42 d.h15))) (plus (plus (times 42 d.h16) (times 49 d.z1)) (times 4 d.z2))) (plus (plus (plus (times 28 d.hbad) (times 20 lvR)) (times 38 ltight)) (plus (plus (times 72 lgap_x) (times 32 lI)) (times 22 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-919⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 12 d.h10)) (times 24 d.h12)) (plus (plus (times 18 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 lgap_x) (times 18 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-2,0,0,-232⟩ d.nn
              (plus (plus (plus (plus (times 9 d.h10) (times 12 d.h12)) (times 2 d.h14)) (plus (plus (times 6 d.h15) (times 6 d.h16)) (times 7 d.z1))) (plus (plus (plus (times 4 d.hbad) (times 3 lvR)) (times 12 lgap_x)) (plus (times 4 lI) (times 3 lnewKs)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-12,0,-336,0,0,0,0,0,-54,-6,-15,-4066⟩ d.nn
            (plus (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (times 60 d.h12)) (plus (times 54 d.h14) (times 6 d.h15))) (plus (plus (times 89 d.z1) (times 48 d.hbad)) (plus (times 15 lvR) (times 54 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-210,0,0,0,0,0,-54,-18,0,-2575⟩ d.nn
            (plus (plus (plus (plus (times 78 d.h8) (times 12 d.h10)) (times 24 d.h12)) (plus (times 54 d.h14) (times 24 d.h15))) (plus (plus (plus (times 6 d.h16) (times 59 d.z1)) (times 30 d.hbad)) (plus (times 6 lvR) (times 54 lI)))) (by decide) rfl
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,0,0,-420,0,0,0,0,0,-48,0,-21,-4747⟩ d.nn
          (plus (plus (plus (plus (times 108 d.h5) (times 60 d.h8)) (times 210 d.h10)) (plus (times 84 d.h12) (times 48 d.h14))) (plus (plus (plus (times 110 d.z1) (times 60 d.hbad)) (times 21 lvR)) (plus (times 84 ltight) (times 96 lgap_x)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-1027⟩ d.nn
          (plus (plus (plus (plus (times 24 d.h8) (times 48 d.h10)) (times 24 d.h12)) (plus (times 6 d.h15) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 ltight) (times 18 lgap_x)))) (by decide) rfl
  · exact reject ⟨0,0,0,0,-7,0,-21,0,0,0,0,0,0,0,0,-268⟩ d.nn
      (plus (plus (plus (times 3 d.h5) (times 9 d.h8)) (times 8 d.h14)) (plus (plus (times 6 d.z1) (times 3 d.hbad)) (times 4 lvR))) (by decide) rfl
  · rcases d.utight with ltight|ltight
    · exact reject ⟨0,0,0,0,-1,0,-7,0,0,0,0,0,0,0,-2,-70⟩ d.nn
        (plus (plus (plus d.h5 (times 3 d.h8)) (plus (times 4 d.h14) (times 2 d.z1))) (plus (plus d.hbad (times 2 lvR)) (times 4 ltight))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-1,0,-7,0,0,0,0,0,0,0,-1,-85⟩ d.nn
        (plus (plus (plus d.h5 (times 3 d.h8)) (plus (times 2 d.h10) (times 2 d.h14))) (plus (plus (times 2 d.z1) d.hbad) (plus lvR (times 2 ltight)))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 31500000 in
lemma Cell10.close {y : Point} (d : Cell10 y) : False := by
  rcases d.uvR with lvR|lvR|lvR|lvR
  · rcases d.utight with ltight|ltight
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,-24,0,0,-1829⟩ d.nn
          (plus (plus (plus (plus (times 48 d.h5) (times 12 d.h8)) (times 72 d.h10)) (plus (times 48 d.h12) (times 24 d.h14))) (plus (plus (plus (times 43 d.z1) (times 24 d.hbad)) (times 12 lvR)) (plus (times 24 ltight) (times 48 lgap_x)))) (by decide) rfl
      · rcases d.uI with lI|lI|lI|lI|lI|lI|lI
        · exact reject ⟨0,0,0,0,-12,-2,-28,0,0,0,0,0,-8,0,0,-361⟩ d.nn
            (plus (plus (plus (times 2 d.h10) (times 8 d.h14)) (plus (times 4 d.z0) (times 7 d.z1))) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lI))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-3,0,-42,0,0,0,0,0,-3,0,0,-487⟩ d.nn
            (plus (plus (plus (plus (times 6 d.h8) (times 18 d.h10)) (times 12 d.h12)) (plus (times 3 d.h14) (times 11 d.z1))) (plus (plus (times 6 d.hbad) (times 3 lvR)) (plus (times 3 lgap_x) (times 6 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,-24,0,0,-1873⟩ d.nn
            (plus (plus (plus (plus (times 60 d.h8) (times 72 d.h10)) (times 48 d.h12)) (plus (times 24 d.h14) (times 47 d.z1))) (plus (plus (times 24 d.hbad) (times 12 lvR)) (plus (times 24 ltight) (times 48 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-2,0,-28,0,0,0,0,0,-2,0,0,-297⟩ d.nn
            (plus (plus (plus (times 12 d.h10) (times 8 d.h12)) (plus (times 2 d.h14) (times 7 d.z1))) (plus (plus (times 4 d.hbad) (times 2 lvR)) (plus (times 6 lgap_x) (times 4 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,-24,0,0,-1541⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 72 d.h10)) (times 48 d.h12)) (plus (times 24 d.h14) (times 43 d.z1))) (plus (plus (plus (times 24 d.hbad) (times 12 lvR)) (times 24 ltight)) (plus (times 48 lgap_x) (times 48 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,-24,0,0,-2087⟩ d.nn
            (plus (plus (plus (plus (times 36 d.h8) (times 48 d.h10)) (times 32 d.h12)) (plus (times 24 d.h14) (times 4 d.z0))) (plus (plus (times 45 d.z1) (times 24 d.hbad)) (plus (times 8 lvR) (times 24 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-336,0,0,0,0,0,-72,-24,0,-4273⟩ d.nn
            (plus (plus (plus (plus (times 132 d.h8) (times 48 d.h10)) (times 48 d.h12)) (plus (times 72 d.h14) (times 24 d.h15))) (plus (plus (times 95 d.z1) (times 48 d.hbad)) (plus (times 12 lvR) (times 72 lI)))) (by decide) rfl
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,0,0,-1344,0,0,0,0,0,-120,0,0,-16057⟩ d.nn
          (plus (plus (plus (plus (times 312 d.h5) (times 276 d.h8)) (times 672 d.h10)) (plus (times 336 d.h12) (times 120 d.h14))) (plus (plus (plus (times 359 d.z1) (times 192 d.hbad)) (times 84 lvR)) (plus (times 168 ltight) (times 240 lgap_x)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-2209⟩ d.nn
          (plus (plus (plus (times 60 d.h8) (times 96 d.h10)) (plus (times 48 d.h12) (times 47 d.z1))) (plus (plus (times 24 d.hbad) (times 12 lvR)) (plus (times 24 ltight) (times 24 lgap_x)))) (by decide) rfl
  · rcases d.ulin9 with llin9|llin9|llin9
    · rcases d.utight with ltight|ltight
      · rcases d.ugap_x with lgap_x|lgap_x
        · rcases d.ugap3 with lgap3|lgap3|lgap3|lgap3
          · exact reject ⟨0,0,0,0,-28,0,-84,0,0,0,0,0,-32,0,0,-715⟩ d.nn
              (plus (plus (plus (times 44 d.h5) (times 32 d.h14)) (times 21 d.z1)) (plus (plus (times 12 d.hbad) (times 20 lgap_x)) (times 44 lgap3))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-4,0,-2,-255⟩ d.nn
              (plus (plus (plus (plus (times 4 d.h5) (times 12 d.h10)) (times 8 d.h12)) (plus (times 4 d.h14) (times 7 d.z1))) (plus (plus (plus (times 4 d.hbad) (times 2 lvR)) (times 8 ltight)) (plus (times 12 lgap_x) (times 4 lgap3)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,0,-308,0,0,0,0,0,-72,0,-17,-3224⟩ d.nn
              (plus (plus (plus (plus (times 68 d.h5) (times 102 d.h10)) (times 68 d.h12)) (plus (times 72 d.h14) (times 77 d.z1))) (plus (plus (times 44 d.hbad) (times 17 lvR)) (plus (times 68 ltight) (times 48 lgap3)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-4,0,-2,-283⟩ d.nn
              (plus (plus (plus (plus (times 12 d.h10) (times 8 d.h12)) (times 4 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (times 2 lvR) (times 8 ltight)) (plus (times 4 lgap_x) (times 4 lgap3)))) (by decide) rfl
        · rcases d.uI with lI|lI|lI|lI|lI|lI|lI
          · exact reject ⟨0,0,0,0,-12,-2,-28,0,0,0,0,0,-8,0,0,-361⟩ d.nn
              (plus (plus (plus (times 2 d.h10) (times 8 d.h14)) (plus (times 4 d.z0) (times 7 d.z1))) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lI))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,0,-168,0,0,0,0,0,-20,0,-11,-1709⟩ d.nn
              (plus (plus (plus (plus (times 66 d.h10) (times 44 d.h12)) (times 20 d.h14)) (plus (times 42 d.z1) (times 24 d.hbad))) (plus (plus (times 11 lvR) (times 4 ltight)) (plus (times 4 lgap_x) (times 40 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-775⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 30 d.h10)) (times 24 d.h12)) (plus (plus (times 18 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 ltight) (times 36 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-24844,0,0,0,0,0,-6979,0,0,-443214⟩ d.nn
              (plus (plus (plus (plus (times 44915 d.h10) (times 35932 d.h12)) (plus (times 6979 d.h14) (times 8983 d.h15))) (plus (plus (times 8983 d.h16) (times 24071 d.z1)) (times 16 d.z2))) (plus (plus (plus (times 13972 d.hbad) (times 8983 lvR)) (times 2584 llin9)) (plus (plus (times 15983 ltight) (times 27958 lgap_x)) (times 10966 lI)))) (by decide) rfl
          · rcases d.unewKs with lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-883⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h8) (times 30 d.h10)) (times 24 d.h12)) (plus (plus (times 36 d.h13) (times 18 d.h14)) (times 6 d.h15))) (plus (plus (plus (times 6 d.h16) (times 23 d.z1)) (times 12 d.hbad)) (plus (plus (times 6 lvR) (times 18 lgap_x)) (times 18 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-2,0,0,-226⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h10) (times 12 d.h12)) (times 6 d.h13)) (plus (plus (times 2 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 7 d.z1) (times 4 d.hbad)) (times 3 lvR)) (plus (plus (times 12 lgap_x) (times 4 lI)) (times 3 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-8,0,0,-223⟩ d.nn
                (plus (plus (plus (plus (times 6 d.h10) (times 6 d.h12)) (times 8 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (times 3 ltight) (times 9 lgap_x)) (plus (times 10 lI) (times 3 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-34004,0,0,0,0,0,-18460,0,0,-446183⟩ d.nn
                (plus (plus (plus (plus (times 42000 d.h10) (times 52500 d.h12)) (plus (times 18460 d.h14) (times 21000 d.h15))) (plus (plus (times 21000 d.h16) (times 35291 d.z1)) (times 24 d.z2))) (plus (plus (plus (times 20492 d.hbad) (times 5250 lvR)) (times 3876 llin9)) (plus (plus (times 56988 lgap_x) (times 32432 lI)) (times 15750 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,-9,-1702⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 54 d.h10)) (times 36 d.h12)) (plus (times 48 d.h14) (times 47 d.z1))) (plus (plus (plus (times 24 d.hbad) (times 9 lvR)) (times 84 ltight)) (plus (times 24 lgap_x) (times 48 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-55064,0,0,0,0,0,0,0,0,-448043⟩ d.nn
                (plus (plus (plus (plus (times 30795 d.h10) (times 29920 d.h12)) (plus (times 6605 d.h14) (times 14085 d.h15))) (plus (plus (times 14085 d.h16) (times 18231 d.z1)) (times 4 d.z2))) (plus (plus (plus (times 10472 d.hbad) (times 7480 lvR)) (plus (times 646 llin9) (times 15835 ltight))) (plus (plus (times 30668 lgap_x) (times 12462 lI)) (times 6605 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-919⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h8) (times 12 d.h10)) (times 24 d.h12)) (plus (plus (times 18 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 lgap_x) (times 18 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-2,0,0,-232⟩ d.nn
                (plus (plus (plus (plus (times 9 d.h10) (times 12 d.h12)) (times 2 d.h14)) (plus (plus (times 6 d.h15) (times 6 d.h16)) (times 7 d.z1))) (plus (plus (plus (times 4 d.hbad) (times 3 lvR)) (times 12 lgap_x)) (plus (times 4 lI) (times 3 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,0,-336,0,0,0,0,0,-54,-6,-15,-4066⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (times 60 d.h12)) (plus (times 54 d.h14) (times 6 d.h15))) (plus (plus (times 89 d.z1) (times 48 d.hbad)) (plus (times 15 lvR) (times 54 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-210,0,0,0,0,0,-54,-18,0,-2575⟩ d.nn
              (plus (plus (plus (plus (times 78 d.h8) (times 12 d.h10)) (times 24 d.h12)) (plus (times 54 d.h14) (times 24 d.h15))) (plus (plus (plus (times 6 d.h16) (times 59 d.z1)) (times 30 d.hbad)) (plus (times 6 lvR) (times 54 lI)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,0,-420,0,0,0,0,0,-48,0,-21,-4747⟩ d.nn
            (plus (plus (plus (plus (times 108 d.h5) (times 60 d.h8)) (times 210 d.h10)) (plus (times 84 d.h12) (times 48 d.h14))) (plus (plus (plus (times 110 d.z1) (times 60 d.hbad)) (times 21 lvR)) (plus (times 84 ltight) (times 96 lgap_x)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-1027⟩ d.nn
            (plus (plus (plus (plus (times 24 d.h8) (times 48 d.h10)) (times 24 d.h12)) (plus (times 6 d.h15) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 ltight) (times 18 lgap_x)))) (by decide) rfl
    · rcases d.utight with ltight|ltight
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,0,-6272,0,0,0,0,0,-6360,0,-1855,-167854⟩ d.nn
            (plus (plus (plus (plus (times 9460 d.h5) (times 11130 d.h10)) (times 7420 d.h12)) (plus (plus (times 6360 d.h14) (times 7325 d.z1)) (times 4 d.z2))) (plus (plus (plus (times 4240 d.hbad) (times 1855 lvR)) (times 1292 llin9)) (plus (times 7420 ltight) (times 10680 lgap_x)))) (by decide) rfl
        · rcases d.uI with lI|lI|lI|lI|lI|lI|lI
          · exact reject ⟨0,0,0,0,-12,-2,-28,0,0,0,0,0,-8,0,0,-361⟩ d.nn
              (plus (plus (plus (times 2 d.h10) (times 8 d.h14)) (plus (times 4 d.z0) (times 7 d.z1))) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lI))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,0,-168,0,0,0,0,0,-20,0,-11,-1709⟩ d.nn
              (plus (plus (plus (plus (times 66 d.h10) (times 44 d.h12)) (times 20 d.h14)) (plus (times 42 d.z1) (times 24 d.hbad))) (plus (plus (times 11 lvR) (times 4 ltight)) (plus (times 4 lgap_x) (times 40 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-775⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 30 d.h10)) (times 24 d.h12)) (plus (plus (times 18 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 ltight) (times 36 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-88004,0,0,0,0,0,-9465,0,0,-1063668⟩ d.nn
              (plus (plus (plus (plus (times 62025 d.h10) (times 49620 d.h12)) (plus (times 9465 d.h14) (times 12405 d.h15))) (plus (plus (times 12405 d.h16) (times 33515 d.z1)) (times 8 d.z2))) (plus (plus (plus (times 19260 d.hbad) (times 12405 lvR)) (times 2584 llin9)) (plus (plus (times 22365 ltight) (times 38850 lgap_x)) (times 14850 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-9352,0,0,0,0,0,-5970,0,0,-133359⟩ d.nn
              (plus (plus (plus (plus (times 12450 d.h10) (times 9960 d.h12)) (plus (times 5970 d.h14) (times 2490 d.h15))) (plus (plus (times 2490 d.h16) (times 8095 d.z1)) (times 4 d.z2))) (plus (plus (plus (times 4680 d.hbad) (times 2490 lvR)) (times 1292 llin9)) (plus (plus (times 7470 ltight) (times 12000 lgap_x)) (times 9900 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,0,-336,0,0,0,0,0,-54,-6,-15,-4066⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (times 60 d.h12)) (plus (times 54 d.h14) (times 6 d.h15))) (plus (plus (times 89 d.z1) (times 48 d.hbad)) (plus (times 15 lvR) (times 54 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-210,0,0,0,0,0,-54,-18,0,-2575⟩ d.nn
              (plus (plus (plus (plus (times 78 d.h8) (times 12 d.h10)) (times 24 d.h12)) (plus (times 54 d.h14) (times 24 d.h15))) (plus (plus (plus (times 6 d.h16) (times 59 d.z1)) (times 30 d.hbad)) (plus (times 6 lvR) (times 54 lI)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,0,-420,0,0,0,0,0,-48,0,-21,-4747⟩ d.nn
            (plus (plus (plus (plus (times 108 d.h5) (times 60 d.h8)) (times 210 d.h10)) (plus (times 84 d.h12) (times 48 d.h14))) (plus (plus (plus (times 110 d.z1) (times 60 d.hbad)) (times 21 lvR)) (plus (times 84 ltight) (times 96 lgap_x)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-1027⟩ d.nn
            (plus (plus (plus (plus (times 24 d.h8) (times 48 d.h10)) (times 24 d.h12)) (plus (times 6 d.h15) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 ltight) (times 18 lgap_x)))) (by decide) rfl
    · rcases d.utight with ltight|ltight
      · rcases d.ugap_x with lgap_x|lgap_x
        · rcases d.ugap3 with lgap3|lgap3|lgap3|lgap3
          · exact reject ⟨0,0,0,0,-28,0,-84,0,0,0,0,0,-32,0,0,-715⟩ d.nn
              (plus (plus (plus (times 44 d.h5) (times 32 d.h14)) (times 21 d.z1)) (plus (plus (times 12 d.hbad) (times 20 lgap_x)) (times 44 lgap3))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-4,0,-2,-255⟩ d.nn
              (plus (plus (plus (plus (times 4 d.h5) (times 12 d.h10)) (times 8 d.h12)) (plus (times 4 d.h14) (times 7 d.z1))) (plus (plus (plus (times 4 d.hbad) (times 2 lvR)) (times 8 ltight)) (plus (times 12 lgap_x) (times 4 lgap3)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,0,-308,0,0,0,0,0,-72,0,-17,-3224⟩ d.nn
              (plus (plus (plus (plus (times 68 d.h5) (times 102 d.h10)) (times 68 d.h12)) (plus (times 72 d.h14) (times 77 d.z1))) (plus (plus (times 44 d.hbad) (times 17 lvR)) (plus (times 68 ltight) (times 48 lgap3)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-4,0,-2,-283⟩ d.nn
              (plus (plus (plus (plus (times 12 d.h10) (times 8 d.h12)) (times 4 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (times 2 lvR) (times 8 ltight)) (plus (times 4 lgap_x) (times 4 lgap3)))) (by decide) rfl
        · rcases d.uI with lI|lI|lI|lI|lI|lI|lI
          · exact reject ⟨0,0,0,0,-12,-2,-28,0,0,0,0,0,-8,0,0,-361⟩ d.nn
              (plus (plus (plus (times 2 d.h10) (times 8 d.h14)) (plus (times 4 d.z0) (times 7 d.z1))) (plus (plus (times 4 d.hbad) (times 4 lgap_x)) (times 10 lI))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,0,-168,0,0,0,0,0,-20,0,-11,-1709⟩ d.nn
              (plus (plus (plus (plus (times 66 d.h10) (times 44 d.h12)) (times 20 d.h14)) (plus (times 42 d.z1) (times 24 d.hbad))) (plus (plus (times 11 lvR) (times 4 ltight)) (plus (times 4 lgap_x) (times 40 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-775⟩ d.nn
              (plus (plus (plus (plus (times 24 d.h8) (times 30 d.h10)) (times 24 d.h12)) (plus (plus (times 18 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 ltight) (times 36 lI)))) (by decide) rfl
          · rcases d.unewKs with lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs
            · exact reject ⟨0,0,0,0,-4,0,-112,0,0,0,0,0,-20,0,-7,-1055⟩ d.nn
                (plus (plus (plus (plus (times 42 d.h10) (times 28 d.h12)) (times 24 d.h13)) (plus (times 20 d.h14) (times 28 d.z1))) (plus (plus (plus (times 16 d.hbad) (times 7 lvR)) (times 24 lgap_x)) (plus (times 16 lI) (times 12 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-1,0,0,-258⟩ d.nn
                (plus (plus (plus (plus (times 13 d.h10) (times 12 d.h12)) (plus (times 4 d.h13) d.h14)) (plus (plus (times 5 d.h15) (times 5 d.h16)) (times 7 d.z1))) (plus (plus (plus (times 4 d.hbad) (times 3 lvR)) ltight) (plus (plus (times 10 lgap_x) (times 2 lI)) (times 2 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,-36,0,-1344,0,0,0,0,0,-252,0,0,-14155⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 336 d.h10)) (times 336 d.h12)) (plus (times 252 d.h14) (times 341 d.z1))) (plus (plus (times 192 d.hbad) (times 276 lgap_x)) (plus (times 168 lI) (times 168 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-30696,0,0,0,0,0,-2354,0,0,-381618⟩ d.nn
                (plus (plus (plus (plus (times 21904 d.h10) (times 24206 d.h12)) (plus (times 2354 d.h14) (times 8836 d.h15))) (plus (plus (times 8836 d.h16) (times 14533 d.z1)) (times 6 d.z2))) (plus (plus (plus (times 8386 d.hbad) (times 3267 lvR)) (times 646 llin9)) (plus (plus (times 20450 lgap_x) (times 4232 lI)) (times 5569 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-2,0,-2,-263⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h10) (times 8 d.h12)) (times 4 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (plus (times 2 lvR) (times 6 ltight)) (times 6 lgap_x)) (plus (times 4 lI) (times 2 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-37284,0,0,0,0,0,0,0,0,-483283⟩ d.nn
                (plus (plus (plus (plus (times 43753 d.h10) (times 38080 d.h12)) (plus (times 3847 d.h14) (times 13367 d.h15))) (plus (plus (times 13367 d.h16) (times 23039 d.z1)) (times 12 d.z2))) (plus (plus (plus (times 13328 d.hbad) (times 9520 lvR)) (plus (times 1292 llin9) (times 17971 ltight))) (plus (plus (times 32290 lgap_x) (times 6742 lI)) (times 3847 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-336,0,0,0,0,0,-72,0,-21,-3520⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 66 d.h10)) (times 84 d.h12)) (plus (times 72 d.h14) (times 89 d.z1))) (plus (plus (plus (times 48 d.hbad) (times 21 lvR)) (times 60 lgap_x)) (plus (times 24 lI) (times 60 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,-2,0,-1,-520⟩ d.nn
                (plus (plus (plus (plus (times 21 d.h10) (times 24 d.h12)) (times 2 d.h14)) (plus (plus (times 10 d.h15) (times 10 d.h16)) (times 14 d.z1))) (plus (plus (plus (times 8 d.hbad) (times 6 lvR)) (times 20 lgap_x)) (plus (times 4 lI) (times 5 lnewKs)))) (by decide) rfl
          · rcases d.unewKs with lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-883⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h8) (times 30 d.h10)) (times 24 d.h12)) (plus (plus (times 36 d.h13) (times 18 d.h14)) (times 6 d.h15))) (plus (plus (plus (times 6 d.h16) (times 23 d.z1)) (times 12 d.hbad)) (plus (plus (times 6 lvR) (times 18 lgap_x)) (times 18 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-2,0,0,-226⟩ d.nn
                (plus (plus (plus (plus (times 12 d.h10) (times 12 d.h12)) (times 6 d.h13)) (plus (plus (times 2 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 7 d.z1) (times 4 d.hbad)) (times 3 lvR)) (plus (plus (times 12 lgap_x) (times 4 lI)) (times 3 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-8,0,0,-223⟩ d.nn
                (plus (plus (plus (plus (times 6 d.h10) (times 6 d.h12)) (times 8 d.h14)) (plus (times 7 d.z1) (times 4 d.hbad))) (plus (plus (times 3 ltight) (times 9 lgap_x)) (plus (times 10 lI) (times 3 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-1072,0,0,0,0,0,-2354,0,0,-65276⟩ d.nn
                (plus (plus (plus (plus (times 9208 d.h10) (times 11510 d.h12)) (plus (times 2354 d.h14) (times 4604 d.h15))) (plus (plus (times 4604 d.h16) (times 7127 d.z1)) (times 6 d.z2))) (plus (plus (plus (times 4154 d.hbad) (times 1151 lvR)) (times 646 llin9)) (plus (plus (times 11986 lgap_x) (times 4232 lI)) (times 3453 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,-9,-1702⟩ d.nn
                (plus (plus (plus (plus (times 60 d.h8) (times 54 d.h10)) (times 36 d.h12)) (plus (times 48 d.h14) (times 47 d.z1))) (plus (plus (plus (times 24 d.hbad) (times 9 lvR)) (times 84 ltight)) (plus (times 24 lgap_x) (times 48 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-37284,0,0,0,0,0,0,0,0,-368669⟩ d.nn
                (plus (plus (plus (plus (times 40382 d.h10) (times 38080 d.h12)) (plus (times 7218 d.h14) (times 16738 d.h15))) (plus (plus (times 16738 d.h16) (times 23039 d.z1)) (times 12 d.z2))) (plus (plus (plus (times 13328 d.hbad) (times 9520 lvR)) (plus (times 1292 llin9) (times 21342 ltight))) (plus (plus (times 39032 lgap_x) (times 13484 lI)) (times 7218 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,-18,0,0,-919⟩ d.nn
                (plus (plus (plus (plus (times 24 d.h8) (times 12 d.h10)) (times 24 d.h12)) (plus (plus (times 18 d.h14) (times 6 d.h15)) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 lgap_x) (times 18 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-2,0,0,-232⟩ d.nn
                (plus (plus (plus (plus (times 9 d.h10) (times 12 d.h12)) (times 2 d.h14)) (plus (plus (times 6 d.h15) (times 6 d.h16)) (times 7 d.z1))) (plus (plus (plus (times 4 d.hbad) (times 3 lvR)) (times 12 lgap_x)) (plus (times 4 lI) (times 3 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-12,0,-336,0,0,0,0,0,-54,-6,-15,-4066⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 84 d.h10)) (times 60 d.h12)) (plus (times 54 d.h14) (times 6 d.h15))) (plus (plus (times 89 d.z1) (times 48 d.hbad)) (plus (times 15 lvR) (times 54 lI)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-210,0,0,0,0,0,-54,-18,0,-2575⟩ d.nn
              (plus (plus (plus (plus (times 78 d.h8) (times 12 d.h10)) (times 24 d.h12)) (plus (times 54 d.h14) (times 24 d.h15))) (plus (plus (plus (times 6 d.h16) (times 59 d.z1)) (times 30 d.hbad)) (plus (times 6 lvR) (times 54 lI)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,0,-420,0,0,0,0,0,-48,0,-21,-4747⟩ d.nn
            (plus (plus (plus (plus (times 108 d.h5) (times 60 d.h8)) (times 210 d.h10)) (plus (times 84 d.h12) (times 48 d.h14))) (plus (plus (plus (times 110 d.z1) (times 60 d.hbad)) (times 21 lvR)) (plus (times 84 ltight) (times 96 lgap_x)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-84,0,0,0,0,0,0,0,0,-1027⟩ d.nn
            (plus (plus (plus (plus (times 24 d.h8) (times 48 d.h10)) (times 24 d.h12)) (plus (times 6 d.h15) (times 6 d.h16))) (plus (plus (plus (times 23 d.z1) (times 12 d.hbad)) (times 6 lvR)) (plus (times 18 ltight) (times 18 lgap_x)))) (by decide) rfl
  · exact reject ⟨0,0,0,0,-7,0,-21,0,0,0,0,0,0,0,0,-268⟩ d.nn
      (plus (plus (plus (times 3 d.h5) (times 9 d.h8)) (times 8 d.h14)) (plus (plus (times 6 d.z1) (times 3 d.hbad)) (times 4 lvR))) (by decide) rfl
  · rcases d.utight with ltight|ltight
    · exact reject ⟨0,0,0,0,-1,0,-7,0,0,0,0,0,0,0,-2,-70⟩ d.nn
        (plus (plus (plus d.h5 (times 3 d.h8)) (plus (times 4 d.h14) (times 2 d.z1))) (plus (plus d.hbad (times 2 lvR)) (times 4 ltight))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-1,0,-7,0,0,0,0,0,0,0,-1,-85⟩ d.nn
        (plus (plus (plus d.h5 (times 3 d.h8)) (plus (times 2 d.h10) (times 2 d.h14))) (plus (plus (times 2 d.z1) d.hbad) (plus lvR (times 2 ltight)))) (by decide) rfl


end Grid
end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong

open Grid

set_option maxHeartbeats 1200000 in
lemma SIn.shell {a b W x m V G q H F J K n f R P M E : ℕ}
    (s : SIn b m V q H P J K M n E) (hw : 0 < W) (hx : 0 < x)
    (hy : W*x=P*H) (powR : ∃ i : ℕ, R=q^i) (hR : R ∣ m) (hRH : R ∣ H) :
    Shell (point a b W x m V G q H F J K n f R) := by
  have hq := s.pq.two_le
  have hb : 0 < b := lt_of_lt_of_le (by decide) s.hb
  have hm := s.hm
  have hV : 0 < V := lt_of_lt_of_le (by decide) s.hv
  have hH := s.hH
  have hJ := s.hJ0
  have hP := s.hP
  have hn := s.hn
  have hK : 0 < K := Nat.pos_of_ne_zero (by
    intro h
    have h1 := s.hK2
    rw [h,zero_pow (by decide : 2 ≠ 0)] at h1
    omega)
  have hr : 0 < R := by obtain ⟨i,hi⟩ := powR;rw [hi];exact pow_pos s.pq.pos _
  have hy1 := congrArg lg hy
  rw [lg_mul hw hx,lg_mul hP hH] at hy1
  rcases le_total P H with hl|hl
  · obtain ⟨_,v,k,v4⟩ := s.low hl powR hR hRH
    have hz : H/P*P=H := Nat.div_mul_cancel (VReturn.qcmp hq s.powP s.powH hl)
    have hZ : 0 < H/P := Nat.div_pos hl hP
    left
    refine ⟨?_,vRRule hw hx hV hH hJ hn hr hP hZ hy hz v,
      vR4Rule hw hx hV hH hJ hK hn hr hP hZ hy hz v4,
      newKsRule hw hx hV hH hJ hK hn hr hP hy k⟩
    norm_num [Ok,point]
    linarith only [lg_mono hP hl,hy1]
  right
  rcases le_total P (H^2) with hh|hh
  · obtain ⟨h1,h2,h3,h4,h5⟩ := s.mid hl hh
    left
    refine ⟨?_,?_,?_,discRule hV hH hJ hn h1,discB3Rule hb hm hV h4,
      discOddRule hw hx hV hH hJ hn hP hy h2,sPosRule hb hm hV h5⟩
    · norm_num [Ok,point]
      linarith only [lg_mono hH hl,hy1]
    · have h := lg_mono hP hh
      rw [lg_pow] at h
      norm_num [Ok,point] at h ⊢
      linarith only [h,hy1]
    have h := lg_mono (by positivity) h3
    simp (disch := positivity) only [lg_mul] at h
    norm_num [Ok,point]
    linarith only [h,hy1]
  right
  obtain ⟨h1,h2,h3,h4,h5⟩ := s.high hh
  have hp2 : ∃ i : ℕ, H^2=q^i := by
    obtain ⟨i,hi⟩ := s.powH
    exact ⟨i*2,by rw [hi,pow_mul]⟩
  have hz : P/H^2*H^2=P := Nat.div_mul_cancel (VReturn.qcmp hq hp2 s.powP hh)
  have hZ : 0 < P/H^2 := Nat.div_pos hh (pow_pos hH _)
  refine ⟨?_,discUV2Rule hb hw hx hm hV hH hP hZ hy hz h3,
    discSuper4Rule hV hH hJ hn h1,discB2Rule hb hw hx hm hV hH hP hZ hy hz h2,
    g2b5Rule hw hx hm hV hH hJ hn hP hZ hy hz (by simpa only [pow_one] using h4),
    g2b6Rule hw hx hm hV hH hJ hn hP hZ hy hz h5⟩
  have h := lg_mono (pow_pos hH _) hh
  rw [lg_pow] at h
  norm_num [Ok,point] at h ⊢
  linarith only [h,hy1]

end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong
open Grid

variable {a b q W m V E H P x U j K M J n w l f R : ℕ}

structure Aux (a b q W m V E H P x U j K M J n w l f R : ℕ) : Prop where
  p : MiddleData a b q W m V E H P x U j
  hxw : x < W
  hW : W=w*x
  hwq : ∃ i : ℕ, w=q^i
  ow : Odd w
  hE : E=a^2*f
  hF : W+j=U*V*f
  hf : 0 < f
  hK : V*E=W*x+K
  hK1 : K*H+1=V*(b+1+m)
  hK0 : 0 < K
  hL : K*U^2+w*(2*a+1)=a^2*l
  hel : Even l
  hl : 0 < l
  hM : M+1=V*(1+m)
  hJ : J*H=M^2+V
  hJb : J*H ≤ 8*m^2*V^2
  hn0 : 0 < n
  hn3 : n*b^3 ≤ 8*m*(W*x)^2
  hnH : n*H+J=2*K*M
  hd : J^2+4*V*n+n^2*H^2+4*P*V^2=H*(2*J*n+4*P*V*J)
  hR : R ∣ m
  hRH : R ∣ H
  powR : ∃ i : ℕ, R=q^i
  hRf : m ≤ R*f
  hR0 : 0 < R

lemma qpositive {u : ℕ} (pq : q.Prime) (h : ∃ i : ℕ, u=q^i) : 0 < u := by
  obtain ⟨i,rfl⟩ := h
  exact pow_pos pq.pos _

set_option maxHeartbeats 900000 in
lemma makeAux (pa : a.Prime) (oq : Odd q) (hm : m ∣ row b)
    (p : MiddleData a b q W m V E H P x U j) :
    ∃ K M J n w l f R : ℕ, Aux a b q W m V E H P x U j K M J n w l f R := by
  obtain ⟨_,⟨f,hf⟩,hxw⟩ := p.long
  have hF : W+j=U*V*f := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos pa.pos 2)
    rw [p.he,hf]
    ring
  have hj := p.hj
  have hfp : 0 < f := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hF;omega)
  obtain ⟨w,hw⟩ := VReturn.qcmp p.pq.two_le p.hx p.hw hxw.le
  have hwq := VReturn.qquot p.pq.two_le p.hx p.hw hw
  have ow : Odd w := by obtain ⟨i,hi⟩ := hwq;rw [hi];exact oq.pow
  have hW := hw.trans (mul_comm _ _)
  have hH := qpositive p.pq p.hh
  have he : V*E*H+1=W*x*H+V*(b+1+m) := by
    linarith only [p.hpow,congrArg (fun z => V*z) p.hrow]
  have hlt : W*x < V*E := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le H)
    linarith only [he,Nat.mul_le_mul_left (b+1+m) p.hv,Nat.zero_le b,Nat.zero_le m]
  obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le hlt.le
  have hK0 : 0 < K := by omega
  have hK1 : K*H+1=V*(b+1+m) := by
    linarith only [he,congrArg (fun z => z*H) hK]
  obtain ⟨M,J,n,hM,hJ,hJb,hn0,hn3,hnH,hd⟩ :=
    pair_disc_input hH p.hm p.hmb p.hv p.hy p.hpow hK1
  have hEq : a^2*(j*U)=a^2*(w*(a+2))+(K*U^2+w*(2*a+1)) := by
    have h1 : a^2*(W+j)*U=U^2*(W*x+K) := by rw [p.he,← hK];ring
    rw [hW] at h1
    linarith only [h1,congrArg (fun z => a^2*w*z) p.hA,congrArg (fun z => w*z^2) p.hA]
  have hle : w*(a+2) ≤ j*U := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pa.pos 2)
    rw [hEq]
    exact Nat.le_add_right _ _
  obtain ⟨l,h⟩ := Nat.exists_eq_add_of_le hle
  have hL : K*U^2+w*(2*a+1)=a^2*l := by
    rw [h,mul_add] at hEq
    exact (Nat.add_left_cancel hEq).symm
  have hl : 0 < l := Nat.pos_of_ne_zero (by
    intro he'
    rw [he',mul_zero] at hL
    have hh := qpositive p.pq hwq
    exact (show 0 < K*U^2+w*(2*a+1) by positivity).ne' hL)
  have hel : Even l := by
    have ou := (row_odd p.hoa).of_dvd_nat (show U ∣ row a from ⟨x,p.hA.trans (mul_comm _ _)⟩)
    obtain ⟨i,hi⟩ := p.hjo.mul ou
    obtain ⟨k,hk⟩ := ow.mul (p.hoa.add_even even_two)
    rw [Nat.even_iff]
    omega
  let R := m.gcd H
  have hR : R ∣ m := Nat.gcd_dvd_left _ _
  have hRH : R ∣ H := Nat.gcd_dvd_right _ _
  have hR0 : 0 < R := Nat.pos_of_dvd_of_pos hR p.hm
  have powR : ∃ i : ℕ, R=q^i := by
    obtain ⟨i,hh⟩ := p.hh
    rw [hh] at hRH
    obtain ⟨z,_,hz⟩ := (Nat.dvd_prime_pow p.pq).mp hRH
    exact ⟨_,hz⟩
  have hRf : m ≤ R*f := by
    have ht : m ∣ a^2*(H*f) := by
      rw [show a^2*(H*f)=H*E by rw [hf];ring,← p.hrow]
      exact dvd_add hm (dvd_refl _)
    have hu := ((pa.coprime_iff_not_dvd.mpr p.hnm).pow_left 2).symm.dvd_of_dvd_mul_left ht
    have hd' : m ∣ Nat.gcd (m*f) (H*f) := Nat.dvd_gcd (dvd_mul_right _ _) hu
    apply Nat.le_of_dvd (Nat.mul_pos hR0 hfp)
    rw [Nat.gcd_mul_right] at hd'
    simpa only [R,mul_comm] using hd'
  exact ⟨K,M,J,n,w,l,f,R,p,hxw,hW,hwq,ow,hf,hF,hfp,hK,hK1,hK0,hL,hel,hl,hM,hJ,hJb,
    hn0,hn3,hnH,hd,hR,hRH,powR,hRf,hR0⟩

set_option maxHeartbeats 950000 in
lemma Aux.discrete (s : Aux a b q W m V E H P x U j K M J n w l f R) :
    Discrete a b m V w l H U x f := by
  have p := s.p
  have hq := p.pq.two_le
  have hH := qpositive p.pq p.hh
  have hw := qpositive p.pq s.hwq
  have hx := qpositive p.pq p.hx
  have hw2 : ∃ i : ℕ, w^2=q^i := by
    obtain ⟨i,hi⟩ := s.hwq
    exact ⟨i*2,by rw [hi,pow_mul]⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show 1 ≤ m from p.hm)
  · exact_mod_cast (show 1 ≤ w from hw)
  · exact_mod_cast (show 1 ≤ l from s.hl)
  · exact_mod_cast (show 1 ≤ H from hH)
  · exact_mod_cast hx
  · obtain ⟨i,hi⟩ := p.hoa
    exact ⟨i,by exact_mod_cast hi⟩
  · obtain ⟨i,hi⟩ := s.ow
    exact ⟨i,by exact_mod_cast hi⟩
  · obtain ⟨i,hi⟩ := s.hel
    exact ⟨i,by exact_mod_cast hi⟩
  · exact_mod_cast p.hA
  · exact_mod_cast (show b^2+b+1+m=H*a^2*f from by rw [p.hrow,s.hE,mul_assoc])
  · have hm : (M:ℤ)+1=(V:ℤ)*(1+m) := by exact_mod_cast s.hM
    rw [show ((m:ℤ)+1)*V-1=M by linarith only [hm]]
    exact_mod_cast (show H ∣ M^2+V from ⟨J,s.hJ.symm.trans (mul_comm _ _)⟩)
  · intro h
    exact_mod_cast (VReturn.qcmp hq s.hwq p.hh (by exact_mod_cast h))
  · intro h
    exact_mod_cast (VReturn.qcmp hq p.hh s.hwq (by exact_mod_cast h))
  · intro h
    exact_mod_cast (VReturn.qcmp hq hw2 p.hh (by exact_mod_cast h))
  · intro r hr
    have hr0 : 0 < r := pos_of_mul_pos_right
      (show 0 < (w:ℤ)*r by rw [← hr];exact_mod_cast hH) (by positivity)
    let k := r.toNat
    have hke : (k:ℤ)=r := Int.toNat_of_nonneg hr0.le
    rw [← hke] at hr ⊢
    have hk : H=w*k := by exact_mod_cast hr
    have hkq := VReturn.qquot hq s.hwq p.hh hk
    have hW : ∃ i : ℕ, w*x=q^i := by rw [← s.hW];exact p.hw
    rcases le_total k (w*x) with h | h
    · left
      exact_mod_cast VReturn.qcmp hq hkq hW h
    · right
      exact_mod_cast VReturn.qcmp hq hW hkq h

set_option maxHeartbeats 900000 in
lemma Aux.acosts {G F : ℕ} (s : Aux a b q W m V E H P x U j K M J n w l f R) :
    ACosts (point a b W x m V G q H F J K n f R) := by
  have p := s.p
  have hw := qpositive p.pq s.hwq
  have hH := qpositive p.pq p.hh
  have hU : 0 < U := Nat.pos_of_ne_zero (by
    intro h
    have hA := p.hA
    rw [h,mul_zero] at hA
    omega)
  let Y := (H:ℝ)*f/w
  have hy : Y*w=(H:ℝ)*f := div_mul_cancel₀ _ (by positivity)
  have ss : RIn a b m V w l H U K x Y := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact_mod_cast p.ha
    · exact_mod_cast p.hab
    · exact_mod_cast (show 1 ≤ m from p.hm)
    · exact_mod_cast (show m+1 ≤ b from p.hmb)
    · exact_mod_cast p.hv6
    · exact_mod_cast (show 1 ≤ w from hw)
    · exact_mod_cast (show 1 ≤ l from s.hl)
    · exact_mod_cast (show 1 ≤ H from hH)
    · exact_mod_cast (show 1 ≤ U from hU)
    · exact_mod_cast (show 1 ≤ K from s.hK0)
    · exact_mod_cast p.hA
    · rw [hy]
      exact_mod_cast (show H*f*a^2=b^2+b+1+m by rw [p.hrow,s.hE];ring)
    · exact_mod_cast (show w*x^2*H=1+b^2*V by rw [← p.hpow,s.hW];ring)
    · exact_mod_cast s.hK1
    · exact_mod_cast s.hL
  have ii : Steps a b m V w l H U x Y := by
    have h := s.discrete.steps (F := Y) (by push_cast;exact hy)
    push_cast at h
    exact h
  exact Grid.a_costs ss ii s.hW

end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong
namespace Grid

variable {a b W x m V G q H F J K n f R : ℕ}

set_option maxHeartbeats 2400000 in
lemma core (ha : 0 < a) (hb : 0 < b) (hW : 0 < W) (hx : 0 < x) (hm : 0 < m) 
    (hV : 0 < V) (hG : 0 < G) (hq : 0 < q) (hH : 0 < H) (hF : 0 < F) 
    (hJ : 0 < J) (hK : 0 < K) (hn : 0 < n) (hf : 0 < f) (hR : 0 < R)
    (u0 : 2^2 ≤ V)
    (u1 : x ≤ 2*a^2)
    (u2 : a^96*W^91*m^100*2^725 ≤ b^160)
    (u3 : x*q ≤ W)
    (u4 : 2^14 ≤ q^5)
    (u5 : b^2*V ≤ W*x*H)
    (u6 : W*x*H ≤ 2*b^2*V)
    (u7 : J*H ≤ 2^3*m^2*V^2)
    (u8 : K*H ≤ 2*b*V)
    (u9 : n*b^3 ≤ 2^3*m*(W*x)^2)
    (u10 : a^2*f*V ≤ 2*W*x)
    (u11 : m ≤ R*f)
    (u12 : a^2*W^7*m^5*G^7*q^21 ≤ 2^5*b^8)
    : Core (point a b W x m V G q H F J K n f R) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨lg_pos ha,lg_pos hb,lg_pos hW,lg_pos hx,lg_pos hm,lg_pos hV,lg_pos hG,lg_pos hq,lg_pos hH,lg_pos hF,lg_pos hJ,lg_pos hK,lg_pos hn,lg_pos hf,lg_pos hR,Real.log_pos (by norm_num)⟩
  · have hh := lg_mono (by positivity) u0
    simp (disch := positivity) only [lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u1
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u2
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u3
    simp (disch := positivity) only [lg_mul] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u4
    simp (disch := positivity) only [lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u5
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u6
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u7
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u8
    simp (disch := positivity) only [lg_mul] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u9
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u10
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u11
    simp (disch := positivity) only [lg_mul] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · have hh := lg_mono (by positivity) u12
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 2000000 in
lemma gap3Rule (ha : 0 < a) (hb : 0 < b) (hW : 0 < W) (hx : 0 < x)
    (h : a ≤ 2^6 ∨
      b ≤ 2^6*a^3 ∨
      a*x^3 ≤ 2^6*W^2 ∨
      b*x^3 ≤ 2^6*a^3*W^2) :
    gap3 (point a b W x m V G q H F J K n f R) := by
  rcases h with hu|hu|hu|hu
  · left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 2000000 in
lemma tightRule (hb : 0 < b) (hm : 0 < m) (hV : 0 < V) (hH : 0 < H)
    (h : H ≤ 2^2*b ∨
      H^2 ≤ 2^5*m*b*V) :
    tight (point a b W x m V G q H F J K n f R) := by
  rcases h with hu|hu
  · left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 2000000 in
lemma lin7Rule (ha : 0 < a) (hW : 0 < W) (hx : 0 < x) (hG : 0 < G) (hq : 0 < q)
    (h : x^3 ≤ 2^10*a^4 ∨
      x ≤ 2^2*a*G^2 ∨
      W ≤ 2^3*q*a*G^2 ∨
      W ≤ 2^24*q*G^8) :
    lin7 (point a b W x m V G q H F J K n f R) := by
  rcases h with hu|hu|hu|hu
  · left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 2000000 in
lemma lin9Rule (ha : 0 < a) (hW : 0 < W) (hG : 0 < G) (hF : 0 < F)
    (h : F^2 ≤ W ∨
      F ≤ 2*G^4 ∨
      a^4*F^3 ≤ 2^7*W^4*G) :
    lin9 (point a b W x m V G q H F J K n f R) := by
  rcases h with hu|hu|hu
  · left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

set_option maxHeartbeats 2000000 in
lemma pv3Rule (hb : 0 < b) (hW : 0 < W) (hx : 0 < x) (hm : 0 < m) (hV : 0 < V) 
    (hG : 0 < G) (hH : 0 < H) (hF : 0 < F)
    (h : F^2 ≤ W ∨
      F ≤ 2*G^4 ∨
      H^2*F^5 ≤ 2^40*m^4*W^4 ∨
      F^3 ≤ 2^40*m^4*W^2 ∨
      H^2*V^4*F^4 ≤ 2^40*W^4 ∨
      V^4*F^2 ≤ 2^40*W^2 ∨
      F^13 ≤ 2^12*(W*x*H)^4 ∨
      (W*x*H)^4 ≤ 2^12*F^11*G^11 ∨
      F ≤ 2^4*G^12 ∨
      F ≤ 2*V ∨
      b ≤ F*G) :
    pv3 (point a b W x m V G q H F J K n f R) := by
  rcases h with hu|hu|hu|hu|hu|hu|hu|hu|hu|hu|hu
  · left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; right; right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; right; right; right; right; right; right; left; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  · right; right; right; right; right; right; right; right; right; right; have hh := lg_mono (by positivity) hu
    simp (disch := positivity) only [lg_mul] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]

lemma supportsRule (ha : 0 < a) (hW : 0 < W) (hx : 0 < x) (hG : 0 < G)
    (hq : 31 ≤ q) (hF : 0 < F)
    (h : x^5 ≤ 2^74*a^7*G^10 ∨
      W^285 ≤ 2^30936*q^285*a^60*F^323*G^4560 ∧
      lin9 (point a b W x m V G q H F J K n f R) ∧ pv3 (point a b W x m V G q H F J K n f R)) :
    Supports (point a b W x m V G q H F J K n f R) := by
  right
  have hq0 : 0 < q := by omega
  constructor
  · have hq' : 2^59 ≤ q^12 := (show (2:ℕ)^59 ≤ 31^12 by decide).trans (Nat.pow_le_pow_left hq 12)
    have hh := lg_mono (by positivity) hq'
    rw [lg_pow,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  rcases h with h|⟨h,l,p⟩
  · left
    have hh := lg_mono (by positivity) h
    simp (disch := positivity) only [lg_mul,lg_pow] at hh
    norm_num [Ok,point] at hh ⊢
    linarith only [hh]
  right
  refine ⟨?_,l,p⟩
  have hh := lg_mono (by positivity) h
  simp (disch := positivity) only [lg_mul,lg_pow] at hh
  norm_num [Ok,point] at hh ⊢
  linarith only [hh]

end Grid
end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong
open Grid

variable {a b q W m V E H P x U j K M J n w l f R G F : ℕ}

lemma Aux.sinput (s : Aux a b q W m V E H P x U j K M J n w l f R)
    (om : Odd m) (hqW : q ∣ W) : SIn b m V q H P J K M n E := by
  have p := s.p
  have hH := qpositive p.pq p.hh
  have hz : P*H^2=1+b^2*V := by rw [← p.hpow,p.hy];ring
  have hkm : K*H=b*V+M := by linarith only [s.hM,s.hK1]
  have hv0 := p.hv
  have hJ0 : 0 < J := Nat.pos_of_ne_zero (by
    intro h
    have hh := s.hJ
    rw [h,zero_mul] at hh
    omega)
  have hn : ¬q ∣ V := by
    intro h
    have hz' : q ∣ 1+b^2*V := by
      rw [← p.hpow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqW _) _
    exact p.pq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right h (b^2))).mp hz')
  have hk2 : K^2=P*V+n := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hH 2)
    linarith only [congrArg (fun z => z^2) hkm,congrArg (fun z => 2*M*z) hkm,
      congrArg (fun z => z*V) hz,s.hJ,congrArg (fun z => z*H) s.hnH]
  have hb : 5 ≤ b := by have := p.hab;have := p.ha;omega
  exact ⟨p.pq,p.hq,hb,p.hob,om,p.hm,p.hmb,p.hev,p.hv6,hn,hH,qpositive p.pq p.hp,
    p.hh,p.hp,hz,s.hK.trans (by rw [p.hy]),s.hM,hkm,s.hJ,hJ0,s.hn0,s.hnH,hk2,s.hd⟩

lemma Aux.kupper (s : Aux a b q W m V E H P x U j K M J n w l f R) :
    K*H ≤ 2*b*V ∧ K*b ≤ 2*(W*x) ∧ W*x*H ≤ 2*b^2*V := by
  have p := s.p
  have hH := qpositive p.pq p.hh
  have hb : 0 < b := p.hm.trans p.hmb
  have hv : 0 < V := lt_of_lt_of_le (by decide) p.hv
  have hk : K*H ≤ 2*b*V := by
    linarith only [s.hK1,Nat.mul_le_mul_left V (show m+1 ≤ b from p.hmb)]
  refine ⟨hk,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hH
    linarith only [Nat.mul_le_mul_right b hk,p.hpow]
  · linarith only [p.hpow,show 0 < b^2*V by positivity]

set_option maxHeartbeats 600000 in
lemma Aux.core (s : Aux a b q W m V E H P x U j K M J n w l f R)
    (hG : 0 < G) (hF : 0 < F) (hbad : a^2*W^7*m^5*G^7*q^21 ≤ 2^5*b^8) :
    Core (point a b W x m V G q H F J K n f R) := by
  have p := s.p
  have hq := p.hq
  have ha := p.ha
  have hb := p.hab
  have hv := p.hv
  have hJ := s.hJ
  have hu : 0 < U := Nat.pos_of_ne_zero (by
    intro h
    have hh := p.hA
    rw [h,mul_zero] at hh
    omega)
  have hJ0 : 0 < J := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hJ;omega)
  obtain ⟨hk,hkb,hh⟩ := s.kupper
  refine Grid.core (by omega) (by omega) (qpositive p.pq p.hw) (qpositive p.pq p.hx)
    p.hm (by omega) hG p.pq.pos (qpositive p.pq p.hh) hF hJ0 s.hK0 s.hn0 s.hf s.hR0
    (le_trans (by decide) p.hv6) ?_ p.tail (VReturn.qgap p.pq.two_le p.hx p.hw s.hxw)
    ((show (2:ℕ)^14 ≤ 7^5 by decide).trans (Nat.pow_le_pow_left hq _)) ?_ hh s.hJb
    hk s.hn3 ?_ s.hRf hbad
  · calc
      x ≤ x*U := Nat.le_mul_of_pos_right _ hu
      _ = row a := p.hA.symm
      _ ≤ _ := (row_bound (show 3 ≤ a by omega)).le
  · rw [p.hpow]
    exact Nat.le_add_left _ _
  · rw [← s.hE,mul_comm E V,s.hK]
    linarith only [hkb,Nat.mul_le_mul_left K (show 2 ≤ b by omega)]

lemma Aux.gap (s : Aux a b q W m V E H P x U j K M J n w l f R) :
    gap3 (point a b W x m V G q H F J K n f R) := by
  have p := s.p
  obtain ⟨i,hx⟩ := p.hx
  obtain ⟨g,hw⟩ := p.hw
  have hi : i ≤ g := (Nat.pow_le_pow_iff_right p.pq.one_lt).mp
    (by rw [← hx,← hw];exact s.hxw.le)
  have hR : a^2*j=W*(a+1)+K*U := by
    linarith only [p.he,congrArg (fun z => U*z) s.hK,congrArg (fun z => W*z) p.hA]
  have hr : K*U*b ≤ 2*W*row a := by
    change K*U*b ≤ 2*W*(a^2+a+1)
    rw [p.hA]
    linarith only [Nat.mul_le_mul_right U s.kupper.2.1]
  exact Grid.gap3Rule (lt_of_lt_of_le (by decide) p.ha) (p.hm.trans p.hmb)
    (qpositive p.pq p.hw) (qpositive p.pq p.hx)
    (gap_cube_div p.ha p.pq.pos hw hx hi hR hr ⟨U,p.hA⟩)

lemma Aux.tight (s : Aux a b q W m V E H P x U j K M J n w l f R) :
    Grid.tight (point a b W x m V G q H F J K n f R) := by
  have p := s.p
  have hb : 0 < b := p.hm.trans p.hmb
  have hv : 0 < V := lt_of_lt_of_le (by decide) p.hv
  have hH := qpositive p.pq p.hh
  have hh := s.kupper.2.2
  apply Grid.tightRule hb p.hm hv hH
  rcases p.ht with ht|ht
  · left
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hb hv)
    linarith only [hh,Nat.mul_le_mul_right H ht.le]
  · right
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^3*V by positivity)
    linarith only [Nat.mul_le_mul_right (H^2) ht,
      Nat.mul_le_mul_left (8*m) (Nat.pow_le_pow_left hh 2)]

end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong
private lemma pv_norm {T m u v M N V : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) (hd : M+1=V*(1+m))
    (ht : N ∣ T) (hN : N ∣ M^2+V) (h : V*u=T+v) :
    N ≤ 8*m^2*v^2 ∨ N ≤ 2*u^2 := by
  have hR : (N:ℤ) ∣ (((m:ℤ)+1)*v-u)^2+u*v := by
    obtain ⟨x,hx⟩ := hN
    obtain ⟨y,hy⟩ := ht
    zify at h hx hy hd
    have h1 : ((m:ℤ)+1)*v-u=(M:ℤ)*u-((m:ℤ)+1)*T := by
      linarith only [congrArg (fun z : ℤ => z*((m:ℤ)+1)) h,congrArg (fun z : ℤ => z*u) hd]
    rw [h1]
    refine ⟨(x:ℤ)*(u:ℤ)^2+(y:ℤ)*(((m:ℤ)+1)^2*T-2*(M:ℤ)*u*((m:ℤ)+1)-u),?_⟩
    linarith only [congrArg (fun z : ℤ => z*(u:ℤ)^2) hx,congrArg (fun z : ℤ => z*u) h,
      congrArg (fun z : ℤ => z*(((m:ℤ)+1)^2*T-2*(M:ℤ)*u*((m:ℤ)+1)-u)) hy]
  have hR' := Int.le_of_dvd (by positivity) hR
  have hk : N ≤ 4*m^2*v^2+u^2 := by
    zify at hm hu hv ⊢
    linarith only [hR',mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (show (0:ℤ) ≤ m+1 by positivity) (show (m:ℤ)+1 ≤ 2*m by omega) 2)
      (sq_nonneg (v:ℤ)),show 0 ≤ (2*(m:ℤ)+1)*u*v by positivity]
  by_contra! hc
  linarith only [hk,hc.1,hc.2]

private lemma pv_eq {b F h V : ℕ} (pb : b.Prime) (hh : 0 < h)
    (hV : 0 < V) (hz : 1+b^2*V=(F*h)^3) :
    F ≤ 2*V ∨ b ≤ F*h := by
  rcases le_total b (F*h) with hb'|hb'
  · exact .inr hb'
  left
  have hb := pb.pos
  have h1 : 1 < F*h := by
    by_contra! h0
    have h0 := Nat.pow_le_pow_left h0 3
    have : 0 < b^2*V := by positivity
    omega
  have hd : F*h-1 ∣ b^2*V := by
    refine ⟨(F*h)^2+F*h+1,?_⟩
    have ht : F*h-1+1=F*h := Nat.sub_add_cancel h1.le
    linarith only [hz,congrArg (fun z => z*((F*h)^2+F*h+1)) ht]
  have hnot : ¬ b ∣ F*h-1 := by
    intro hd'
    have := Nat.le_of_dvd (by omega : 0 < F*h-1) hd'
    omega
  have hd' := (((pb.coprime_iff_not_dvd.mpr hnot).symm).pow_right 2).dvd_of_dvd_mul_left hd
  have := Nat.le_of_dvd hV hd'
  have := Nat.le_mul_of_pos_right F hh
  omega

set_option maxHeartbeats 1300000 in
private lemma pv_three {b F h p V Z q : ℕ} (pb : b.Prime) (hh : 0 < h) (hV : 0 < V)
    (hq : 2 ≤ q) (hF : ∃ i : ℕ, F=q^i) (hZ : ∃ i : ℕ, Z=q^i)
    (hz : Z=1+b^2*V) (h1 : p ∣ V) (ht : F*h=p^4+p^3+p^2+p+1) (hp : 0 < p)
    (hf : F*h ≤ 2*p^4) :
    F^13 ≤ 2^12*Z^4 ∨ Z^4 ≤ 2^12*F^11*h^11 ∨ F ≤ 2^4*h^12 ∨ F ≤ 2*V ∨ b ≤ F*h := by
  have hF0 : 0 < F := Nat.pos_of_ne_zero (by intro h0;rw [h0,zero_mul] at ht;omega)
  have hf' : F ≤ 2*p^4 := (Nat.le_mul_of_pos_right _ hh).trans hf
  have hF3 : ∃ i : ℕ, F^3=q^i := by
    obtain ⟨i,h⟩ := hF
    exact ⟨i*3,by rw [h,pow_mul]⟩
  have hmod : F*h ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ht]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hmod' : Z ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hv := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    rw [hz]
    push_cast
    rw [hv]
    ring
  by_cases he : Z=(F*h)^3
  · exact .inr (.inr (.inr (pv_eq pb hh hV (hz.symm.trans he))))
  rcases le_total (F^3) Z with hh'|hh'
  · obtain ⟨D,hD⟩ := VReturn.qcmp hq hF3 hZ hh'
    have hD1 : D ≡ h^3 [MOD p] := by
      calc
        _ = D*1^3 := by simp
        _ ≡ D*(F*h)^3 [MOD p] := (hmod.symm.pow 3).mul_left D
        _ = Z*h^3 := by rw [hD];ring
        _ ≡ 1*h^3 [MOD p] := hmod'.mul_right _
        _ = h^3 := by ring
    have hne : D ≠ h^3 := by intro h0;apply he;rw [hD,h0,mul_pow]
    rcases lt_or_gt_of_ne hne with h'|h'
    · have hp' := (Nat.le_of_dvd (Nat.sub_pos_of_lt h')
        ((Nat.modEq_iff_dvd' h'.le).mp hD1)).trans (Nat.sub_le _ _)
      exact .inr (.inr (.inl (hf'.trans (by
        linarith only [Nat.pow_le_pow_left hp' 4,Nat.zero_le (h^12)]))))
    have hp' := (Nat.le_of_dvd (Nat.sub_pos_of_lt h')
      ((Nat.modEq_iff_dvd' h'.le).mp hD1.symm)).trans (Nat.sub_le _ _)
    left
    rw [hD]
    linarith only [Nat.mul_le_mul_left (F^12) hf',
      Nat.mul_le_mul_left (F^12) (Nat.pow_le_pow_left hp' 4),Nat.zero_le (F^12*D^4)]
  obtain ⟨D,hD⟩ := VReturn.qcmp hq hZ hF3 hh'
  have hmod1 : 1 ≡ D*h^3 [MOD p] := by
    calc
      _ = 1^3 := by ring
      _ ≡ (F*h)^3 [MOD p] := hmod.symm.pow _
      _ = Z*(D*h^3) := by rw [mul_pow,hD,mul_assoc]
      _ ≡ 1*(D*h^3) [MOD p] := hmod'.mul_right _
      _ = D*h^3 := by ring
  have hd1 : 1 < D*h^3 := by
    have hD0 : 0 < D := Nat.pos_of_ne_zero (by
      intro he';rw [he',mul_zero] at hD;exact (pow_pos hF0 3).ne' hD)
    have hD' : 0 < D*h^3 := by positivity
    have hne : D*h^3 ≠ 1 := by
      intro h1'
      apply he
      rw [mul_pow,hD,mul_assoc,h1',mul_one]
    omega
  have hp' := (Nat.le_of_dvd (Nat.sub_pos_of_lt hd1)
    ((Nat.modEq_iff_dvd' hd1.le).mp hmod1)).trans (Nat.sub_le _ _)
  right;left
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hF0 hh)
  have h2 : Z^4*(D*h^3)^4 = F^12*h^12 := by
    rw [← mul_pow,← mul_assoc,← hD]
    ring
  linarith only [Nat.mul_le_mul_left (Z^4) hf,Nat.mul_le_mul_left (Z^4)
    (Nat.pow_le_pow_left hp' 4),h2,Nat.zero_le (F^12*h^12)]

set_option maxHeartbeats 1600000 in
lemma pv_bound {a b q W x m V H M F G j p r h : ℕ}
    (pb : b.Prime) (hq : 7 ≤ q) (hm : 0 < m) (hv : 0 < V)
    (hw : 0 < W) (hW : ∃ i : ℕ, W=q^i) (hx : ∃ i : ℕ, x=q^i)
    (hH : ∃ i : ℕ, H=q^i) (hM : M+1=V*(1+m)) (hn : H ∣ M^2+V)
    (hz : W*x*H=1+b^2*V) (hj : a*j ≤ 2*W) (hd : V ∣ W+j)
    (pp : p.Prime) (hpa : p < a) (hh : 0 < h) (hg : h ≤ G) (hf : F=q^r)
    (hr : sig (p^4)=F*h) (hpj : p^4 ∣ W+j) :
    H^2*F^5 ≤ 2^40*m^4*W^4 ∨ F^3 ≤ 2^40*m^4*W^2 ∨
    H^2*V^4*F^4 ≤ 2^40*W^4 ∨ V^4*F^2 ≤ 2^40*W^2 ∨
    F^13 ≤ 2^12*(W*x*H)^4 ∨ (W*x*H)^4 ≤ 2^12*F^11*G^11 ∨
    F ≤ 2^4*G^12 ∨ F ≤ 2*V ∨ b ≤ F*G := by
  have hF : ∃ i : ℕ, F=q^i := ⟨_,hf⟩
  have hF0 : 0 < F := by rw [hf];exact pow_pos (by omega) _
  have ha := pp.two_le
  have hj2 : j ≤ W := by linarith only [hj,Nat.mul_le_mul_right j (show 2 ≤ a by omega)]
  have h4 : F*h=p^4+p^3+p^2+p+1 := by
    rw [← hr,sig_pp pp]
    simp [Finset.sum_range_succ]
    ring
  have h5 : F*h ≤ 2*p^4 := by
    linarith only [h4,ha,Nat.mul_le_mul_right p ha,Nat.mul_le_mul_right (p^2) ha,
      Nat.mul_le_mul_right (p^3) ha]
  by_cases hpv : p ∣ V
  · have hZ : ∃ i : ℕ, W*x*H=q^i := by
      obtain ⟨i,hi⟩ := hW
      obtain ⟨k,hk⟩ := hx
      obtain ⟨j,hj⟩ := hH
      exact ⟨i+k+j,by rw [hi,hk,hj,pow_add,pow_add]⟩
    right;right;right;right
    rcases pv_three pb hh hv (by omega) hF hZ hz hpv h4 pp.pos h5 with c|c|c|c|c
    · exact .inl c
    · exact .inr (.inl (c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _))))
    · exact .inr (.inr (.inl (c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)))))
    · exact .inr (.inr (.inr (.inl c)))
    exact .inr (.inr (.inr (.inr (c.trans (Nat.mul_le_mul_left _ hg)))))
  have hfw : F ≤ W := by
    by_contra! hf'
    have hFW := VReturn.qgap (by omega) hW hF hf'
    linarith only [hFW,Nat.mul_le_mul_left W hq,Nat.le_of_dvd (by omega : 0 < W+j) hpj,
      h5,Nat.le_mul_of_pos_right F hh,hj2,hw]
  obtain ⟨T,hT⟩ := VReturn.qcmp (by omega) hF hW hfw
  have hTq := VReturn.qquot (by omega) hF hW hT
  obtain ⟨v,hv0,he,_,hv4,_⟩ := SmallRows.v_parts pp hw hr hT hpj
  have h6 : v*p ≤ 6*T := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pp.pos 4)
    linarith only [Nat.mul_le_mul_right p hv4,
      Nat.mul_le_mul_left h (Nat.mul_le_mul_right j hpa.le),
      Nat.mul_le_mul_left h hj,Nat.mul_le_mul_right T h5,
      congrArg (fun x => 2*h*x) hT]
  have h7 : V ∣ T+v := by
    rw [he]
    refine dvd_mul_of_dvd_right ?_ _
    apply (((pp.coprime_iff_not_dvd.mpr hpv).pow_left 4).symm).dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' hpj]
    exact hd
  obtain ⟨u,hu⟩ := h7
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro he';rw [he',mul_zero] at hu;omega)
  have hd1 : min H T ∣ T := by
    rcases le_total H T with h|h
    · rw [min_eq_left h];exact VReturn.qcmp (by omega) hH hTq h
    rw [min_eq_right h]
  have hd2 : min H T ∣ H := by
    rcases le_total H T with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h];exact VReturn.qcmp (by omega) hTq hH h
  rcases pv_norm hm hu0 hv0 hM hd1 (hd2.trans hn) hu.symm with h|h
  · have hb : (min H T)*p^2 ≤ 2^9*m^2*T^2 := by
      linarith only [Nat.mul_le_mul_right (p^2) h,Nat.mul_le_mul_left (m^2)
        (Nat.pow_le_pow_left h6 2),Nat.zero_le (m^2*T^2)]
    have hc : (min H T)^2*F ≤ 2^40*m^4*T^4 := by
      linarith only [Nat.mul_le_mul_left ((min H T)^2)
        ((Nat.le_mul_of_pos_right _ hh).trans h5),Nat.pow_le_pow_left hb 2,Nat.zero_le (m^4*T^4)]
    rcases min_choice H T with he'|he'
    · left
      rw [hT]
      rw [he'] at hc
      linarith only [Nat.mul_le_mul_left (F^4) hc]
    right;left
    rw [hT]
    rw [he'] at hc
    have ht : 0 < T := Nat.pos_of_ne_zero (by intro ht;rw [ht,mul_zero] at hT;omega)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 2)
    linarith only [Nat.mul_le_mul_left (F^2) hc]
  right;right
  have hu4 : V*u ≤ 4*T := by linarith only [hu,h6,Nat.mul_le_mul_left v ha]
  have hb : min H T*V^2 ≤ 2^6*T^2 := by
    linarith only [Nat.mul_le_mul_right (V^2) h,Nat.pow_le_pow_left hu4 2,Nat.zero_le (T^2)]
  have hc : (min H T)^2*V^4 ≤ 2^40*T^4 := by
    linarith only [Nat.pow_le_pow_left hb 2,Nat.zero_le (T^4)]
  rcases min_choice H T with he'|he'
  · left
    rw [hT]
    rw [he'] at hc
    linarith only [Nat.mul_le_mul_left (F^4) hc]
  right;left
  rw [hT]
  rw [he'] at hc
  have ht : 0 < T := Nat.pos_of_ne_zero (by intro ht;rw [ht,mul_zero] at hT;omega)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 2)
  linarith only [Nat.mul_le_mul_left (F^2) hc]

end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

variable {a b c q e s m V E H P x U j K M J n w l f R G : ℕ}

namespace ELong
open Grid

set_option maxHeartbeats 900000 in
lemma volume (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hm : row b=c*m) (hsig : b^2*V=sig (q^e)*(q-1))
    (p : MiddleData a b q (weight q s) m V E H P x U j) :
    ∃ G : ℕ, 0 < G ∧ sig s=tailQ q s*G ∧ s ∣ G*(weight q s+j) ∧
      a^2*(weight q s)^7*m^5*G^7*q^21 ≤ 2^5*b^8 := by
  let W := weight q s
  let G := sig s / tailQ q s
  have ha := d.pa.pos
  have hb := d.pb.pos
  have hc := d.pc.pos
  have hp := d.pq.pos
  have hG : sig s=tailQ q s*G := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hg : 0 < G := Nat.pos_of_ne_zero (by
    intro h;rw [h,mul_zero] at hG;exact (sig_pos d.ps).ne' hG)
  have hgw : G*W = q*sig s := by unfold W weight;rw [mul_left_comm,mul_comm G,← hG]
  refine ⟨G,hg,hG,?_,?_⟩
  · have hz : W*x*H=q^(e+1) := by rw [p.hpow,hsig,add_comm,d.geom]
    have hr : row b*(c+1)=c*(H*E) := by
      have hh : row b+m=H*E := p.hrow
      rw [← hh,hm]
      ring
    have hA : row a=x*U := p.hA
    have h1 : sig (q^e)*G*U*E=2*s*a^2*b^2 := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pow_pos hp (e+1)) hc)
      calc
        _ = sig (q^e)*(G*W)*(row a*row b*(c+1)) := by
          rw [← hz,hA,mul_assoc (x*U),hr]
          ring
        _ = q*(sig (q^e)*sig s*(row a*row b*(c+1))) := by rw [hgw];ring
        _ = _ := by rw [d.full,pow_succ q e];ring
    have he : a^2*(W+j)=U*V*E := p.he
    have h2 : G*(W+j)=2*(q-1)*s := by
      apply Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (sig_pos (pow_pos hp e)) (pow_pos ha 2))
      linarith only [congrArg (fun z => z*V) h1,congrArg (fun z => z*sig (q^e)*G) he,
        congrArg (fun z => 2*s*a^2*z) hsig]
    change s ∣ G*(W+j)
    rw [h2]
    exact dvd_mul_left _ _
  · have hgw' : G*W ≤ 2*q*s := by
      rw [hgw]
      linarith only [Nat.mul_le_mul_left q d.size_sig.le]
    have hc' : c*m ≤ 2*b^2 :=
      hm.symm.le.trans (row_bound (show 3 ≤ b from le_trans (by decide) d.b7)).le
    have hbad : 2^7*a^2*b^2*(q^4*s)^7 ≤ c^5 := le_of_not_gt bad
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb 2)
    calc
      _ = a^2*b^2*q^21*m^5*(G*W)^7 := by change a^2*W^7*m^5*G^7*q^21*b^2 = _;ring
      _ ≤ a^2*b^2*q^21*m^5*(2*q*s)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgw' _)
      _ = 2^7*a^2*b^2*(q^4*s)^7*m^5 := by ring
      _ ≤ c^5*m^5 := Nat.mul_le_mul_right _ hbad
      _ = (c*m)^5 := (mul_pow _ _ _).symm
      _ ≤ (2*b^2)^5 := Nat.pow_le_pow_left hc' _
      _ = _ := by ring

set_option maxHeartbeats 1100000 in
lemma Aux.support (t : Aux a b q (weight q s) m V E H P x U j K M J n w l f R)
    (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    (hg : 0 < G) (hG : sig s=tailQ q s*G) (hd : s ∣ G*(weight q s+j)) :
    ∃ F : ℕ, 0 < F ∧ Supports (point a b (weight q s) x m V G q H F J K n f R) := by
  have p := t.p
  have h3 := d.q_mod_three bad
  have hw := d.weight_pos
  have hx := qpositive p.pq p.hx
  obtain ⟨i,hi⟩ := p.hx
  have ht : q^i ∣ row a := by rw [← hi];exact ⟨U,p.hA⟩
  rcases lt_or_ge q 31 with hq|hq
  · have h := d.outer_small_rows p.hq h3 hq p.hj p.hjq hG hd ht
    rw [← hi] at h
    exact ⟨1,zero_lt_one,Or.inl (Grid.lin7Rule d.pa.pos hw hx hg d.pq.pos h)⟩
  have h := d.outer_rows p.hq h3 p.hj p.hjq hG hd ht
  rw [← hi] at h
  rcases h with h | ⟨F,hF,hsize,hh,hr⟩
  · exact ⟨1,zero_lt_one,Grid.supportsRule d.pa.pos hw hx hg hq zero_lt_one (Or.inl h)⟩
  refine ⟨F,hF,Grid.supportsRule d.pa.pos hw hx hg hq hF (Or.inr ⟨hsize,?_,?_⟩)⟩
  · apply Grid.lin9Rule d.pa.pos hw hg hF
    rcases hh with h|h|h
    · exact Or.inl h
    · right;right
      calc
        _ ≤ a^4*(8*j^4*G) := Nat.mul_le_mul_left _ h
        _ = 8*(a*j)^4*G := by ring
        _ ≤ 8*(2*weight q s)^4*G :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p.haj _))
        _ = _ := by ring
    exact Or.inr (Or.inl h)
  have hv : 0 < V := lt_of_lt_of_le (by decide) p.hv
  apply Grid.pv3Rule d.pb.pos hw hx p.hm hv hg (qpositive p.pq p.hh) hF
  rcases hr with h | h | ⟨r,i',u,pr,_,hra,hu,hug,he,hs,hj⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right;right
  have hj' : V ∣ weight q s+j := ⟨U*f,by rw [t.hF];ring⟩
  exact pv_bound d.pb p.hq p.hm hv hw p.hw p.hx p.hh t.hM
    ⟨J,t.hJ.symm.trans (mul_comm _ _)⟩ p.hpow p.haj hj' pr hra hu hug he hs hj

lemma close {y : Point} (hc : Core y) (ha : ACosts y) (hg : gap3 y) (ht : tight y)
    (hr : Supports y) (hs : Shell y) : False := by
  rcases Grid.join hc ha hg ht hr hs with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Cell0.close h
  · exact Cell1.close h
  · exact Cell2.close h
  · exact Cell3.close h
  · exact Cell4.close h
  · exact Cell5.close h
  · exact Cell6.close h
  · exact Cell7.close h
  · exact Cell8.close h
  · exact Cell9.close h
  · exact Cell10.close h
  · exact Cell11.close h
  · exact Cell12.close h
  · exact Cell13.close h
  · exact Cell14.close h

end ELong

open ELong in
lemma Data.middle_long (d : Data a b c q e s) (bad : ¬ Bound a b c q s)
    {m V E H P x U j : ℕ} (hm : row b=c*m) (hsig : b^2*V=sig (q^e)*(q-1))
    (p : MiddleData a b q (weight q s) m V E H P x U j) : False := by
  have hd : m ∣ row b := ⟨c,hm.trans (mul_comm _ _)⟩
  obtain ⟨K,M,J,n,w,l,f,R,t⟩ := makeAux d.pa d.oq hd p
  obtain ⟨G,hg,hG,hs,hu⟩ := volume d bad hm hsig p
  obtain ⟨F,hF,hr⟩ := t.support d bad hg hG hs
  have om := (row_odd p.hob).of_dvd_nat hd
  have hqW : q ∣ weight q s := dvd_mul_right _ _
  have si := t.sinput om hqW
  exact ELong.close (t.core hg hF hu) t.acosts t.gap t.tight hr
    (si.shell d.weight_pos (qpositive p.pq p.hx) p.hy t.powR t.hR t.hRH)

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Second

variable {a b I T L P Y j N : ℕ}

set_option maxHeartbeats 1200000 in
private lemma first (ha : 11 ≤ a) (hab : a < b) (_hy : 0 < Y)
    (hi : 0 < I) (he : I+L=b^2*T) (hl : L ≤ T)
    (hj : a^2*b^2*(Y+j)*I=Y*row a*row b*(I+L)) :
    (a+b)*Y ≤ a*b*j ∧ a*(a*b*j) ≤ a*((a+b)*Y)+14*b*Y ∧
    a*b*j ≤ 4*b*Y ∧ j ≤ Y := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hb2 : 2 ≤ b^2 := by nlinarith only [ha,hab]
  have hib : 2*T ≤ I+L := by rw [he];exact Nat.mul_le_mul_right _ hb2
  have hlt : b^2*L ≤ 2*I := by
    refine (Nat.mul_le_mul_left _ hl).trans ?_
    omega
  have hrow (x : ℕ) (h : 11 ≤ x) : row x ≤ 2*x^2 := by unfold row;nlinarith
  have hh : row a*row b*L ≤ 8*b^2*I := by
    calc
      _ ≤ (2*a^2)*(2*b^2)*L :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (hrow a ha) (hrow b (by omega)))
      _ = 4*a^2*(b^2*L) := by ring
      _ ≤ 4*b^2*(2*I) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le _)) hlt
      _ = _ := by ring
  let C := a^2+b^2+a*b+a+b+1
  have hc : C ≤ 6*b^2 := by
    unfold C
    nlinarith only [hab,ha,hb2,Nat.pow_le_pow_left hab.le 2,Nat.mul_le_mul_right b hab.le]
  have hj' : a*b*I*(a*b*j)=a*b*I*((a+b)*Y)+Y*(C*I+row a*row b*L) := by
    unfold C row
    unfold row at hj
    linarith only [hj]
  have h1 : (a+b)*Y ≤ a*b*j := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a*b*I by positivity)
    rw [hj']
    exact Nat.le_add_right _ _
  have h2 : a*(a*b*j) ≤ a*((a+b)*Y)+14*b*Y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b*I by positivity)
    linarith only [hj',Nat.mul_le_mul_left Y hh,
      Nat.mul_le_mul_left Y (Nat.mul_le_mul_right I hc)]
  have h3 : a*b*j ≤ 4*b*Y := by
    apply Nat.le_of_mul_le_mul_left _ ha0
    linarith only [h2,Nat.mul_le_mul_right (a*Y) hab.le,
      Nat.mul_le_mul_right (b*Y) (show 7 ≤ a by omega)]
  have h4 : j ≤ Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ha0 hb0)
    exact h3.trans (Nat.mul_le_mul_right Y (Nat.mul_le_mul_right b (by omega)))
  exact ⟨h1,h2,h3,h4⟩

set_option maxHeartbeats 1200000 in
private lemma approx (ha : 11 ≤ a) (hab : a < b) (hy : 0 < Y)
    (hi : 0 < I) (ht : 0 < T) (he : I+L=b^2*T) (hl : L ≤ T)
    (hj : a^2*b^2*(Y+j)*I=Y*row a*row b*(I+L))
    (hn : N*T*Y^2=I*j^2+L*Y^2) :
    (a+b)^2 ≤ a^2*N ∧
    a^3*T*N ≤ a*T*(a+b)^2+84*b^2*T+a^3*L := by
  obtain ⟨h1,h2,h3,h4⟩ := first ha hab hy hi he hl hj
  have hm : a*b*j+(a+b)*Y ≤ 6*b*Y := by
    linarith only [h3,Nat.mul_le_mul_right Y hab.le]
  have hk : a*(a*b*j)^2 ≤ a*((a+b)*Y)^2+84*b^2*Y^2 := by
    linarith only [Nat.mul_le_mul_right (a*b*j+(a+b)*Y) h2,
      Nat.mul_le_mul_left (14*b*Y) hm]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < T*Y^2 by positivity)
    linarith only [Nat.mul_le_mul_right T (Nat.pow_le_pow_left h1 2),
      Nat.mul_le_mul_left (a^2*L) (Nat.pow_le_pow_left h4 2),
      congrArg (fun x : ℕ => a^2*x) hn,
      congrArg (fun x : ℕ => a^2*j^2*x) he]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Y^2 by positivity)
  linarith only [Nat.mul_le_mul_right T hk, Nat.zero_le (a^3*L*j^2),
    congrArg (fun x : ℕ => a^3*x) hn,
    congrArg (fun x : ℕ => a^3*j^2*x) he]

set_option maxHeartbeats 1200000 in
private lemma integral_gap {w : ℕ}
    (ha : 11 ≤ a) (hab : a < b) (hb : 512*b ≤ a^2)
    (hp : row b = a^2*P)
    (h1 : 1024*b^2 ≤ 512*b*(a*w)+2*a^2)
    (h2 : 512*b*(a*w) ≤ 1024*b^2+85*a^2) : False := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hab2 := Nat.pow_le_pow_left hab.le 2
  have hv : a*w ≤ 3*b := by
    apply Nat.le_of_mul_le_mul_left _ hb0
    linarith only [h2,hab2,Nat.zero_le (a^2)]
  have h3 : 512*(a*w)^2 ≤ 2048*b^2+425*a^2 := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    linarith only [Nat.mul_le_mul_right (a*w) h2,
      Nat.mul_le_mul_right (2*b) h2, Nat.mul_le_mul_right (85*a^2) hv]
  have h4 : 2048*b^2 ≤ 512*(a*w)^2+8*a^2 := by
    zify at h1 ⊢
    linarith only [h1,sq_nonneg ((a:ℤ)*w - 2*b)]
  unfold row at hp
  have h5 : w^2 < 4*P+1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (a^2))
    linarith only [h3,hp,hb,hb0]
  have h6 : 4*P < w^2+1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (a^2))
    linarith only [h4,hp,hb,hb0]
  have he : (a*w)^2 = 4*(b^2+b+1) := by
    rw [mul_pow,show w^2=4*P by omega,hp]
    ring
  rcases le_or_gt (a*w) (2*b+1) with h|h
  · linarith only [he,Nat.pow_le_pow_left h 2]
  linarith only [he,Nat.pow_le_pow_left (show 2*b+2 ≤ a*w by omega) 2,hb0]

set_option maxHeartbeats 1200000 in
lemma fine (ha : 11 ≤ a) (hab : a < b) (hy : 0 < Y)
    (hi : 0 < I) (ht : 0 < T) (he : I+L=b^2*T) (hp : row b = a^2*P)
    (hj : a^2*b^2*(Y+j)*I=Y*row a*row b*(I+L))
    (hn : N*T*Y^2=I*j^2+L*Y^2) :
    a^4 ≤ 512*b^3 ∨ a*T ≤ 512*b*L := by
  by_contra! h
  obtain ⟨ha4,ht'⟩ := h
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hl : L ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ ha0
    linarith only [ht',Nat.mul_le_mul_right L hab.le,Nat.zero_le (b*L)]
  have hb : 512*b ≤ a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb0 2)
    linarith only [ha4,Nat.mul_le_mul_left (a^2) (Nat.pow_le_pow_left hab.le 2)]
  have hb' : 512*b^2 ≤ a^3 := by
    apply Nat.le_of_mul_le_mul_right _ ha0
    linarith only [ha4,Nat.mul_le_mul_right (b^2) hab.le]
  obtain ⟨h1,h2⟩ := approx ha hab hy hi ht he hl hj hn
  have hp' := hp
  unfold row at hp'
  have hn' : P+1 ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos ha0 2)
    linarith only [h1,hp',Nat.mul_le_mul_right b ha,hb0]
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hn'
  refine integral_gap (w:=w) ha hab hb hp ?_ ?_
  · apply Nat.le_of_mul_le_mul_left _ ha0
    linarith only [Nat.mul_le_mul_right (512*b) h1,congrArg (fun x : ℕ => 512*b*x) hp',
      hb',Nat.le_self_pow (by decide : 2 ≠ 0) b]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2*T by positivity)
  linarith only [Nat.mul_le_mul_right (512*b) h2,congrArg (fun x : ℕ => 512*a*b*T*x) hp',
    Nat.mul_le_mul_right (84*T) ha4.le,Nat.mul_le_mul_right (a^3) ht'.le,
    Nat.zero_le (a*b^2*T),Nat.zero_le (a*b*T)]

end Empty.Second

namespace Empty

set_option maxHeartbeats 1000000 in
lemma Input.second {a b q α β i T L : ℕ} (d : Input a b q α β i L)
    (dt : Interpolation.Setup a b q α β i T L 0 2)
    (hb : a^2 ∣ row b) (hi : i ≤ 2*(α+β)) :
    a^4 ≤ 512*b^3 ∨ a*T ≤ 512*b*L := by
  have hq := d.pq.pos
  have ha := d.pa.pos
  have hb0 := d.pb.pos
  have hI := pow_pos hq i
  have hi' : α+β ≤ i := by
    apply (Nat.pow_le_pow_iff_right d.pq.one_lt).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ha)).trans d.hi
  let Y := q^(i-(α+β))
  let K := q^(2*(α+β)-i)
  have hy : 0 < Y := pow_pos hq _
  have he : q^i+L=b^2*T := by simpa only [pow_zero,one_mul] using dt.he
  have ht : 0 < T := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at he;omega)
  have hy' : Y*q^α*q^β=q^i := by
    unfold Y
    rw [mul_assoc,← pow_add,← pow_add,Nat.sub_add_cancel hi']
  have hk : K*Y^2=q^i := by
    unfold K Y
    rw [← pow_mul,← pow_add,show 2*(α+β)-i+(i-(α+β))*2=i by omega]
  obtain ⟨U,hu⟩ := d.hA
  have hcop := ((Nat.coprime_primes d.pa d.pq).mpr d.hqa.ne').pow_left 2
  obtain ⟨M,hm⟩ := (hcop.pow_right β).mul_dvd_of_dvd_of_dvd hb d.hB
  have hj : a^2*b^2*(U*M*T)*q^i=Y*row a*row b*(q^i+L) := by
    rw [hu,hm,he,← hy']
    ring
  have hj' : Y ≤ U*M*T := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2*b^2*q^i by positivity)
    calc
      _ = Y*(a^2*b^2)*q^i := by ring
      _ ≤ Y*(row a*row b)*(q^i+L) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by unfold row;omega) (by unfold row;omega)))
        (Nat.le_add_right _ _)
      _ = _ := by linarith only [hj]
  obtain ⟨j,hj2⟩ := Nat.exists_eq_add_of_le hj'
  have hd : T ∣ K*j^2+L := by
    apply (ZMod.natCast_eq_zero_iff _ T).mp
    have h1 : (Y:ZMod T)+j=0 := by
      rw [← Nat.cast_add,← hj2]
      exact (ZMod.natCast_eq_zero_iff _ T).mpr (dvd_mul_left _ _)
    have h2 := (ZMod.natCast_eq_zero_iff (K*Y^2+L) T).mpr
      (by rw [hk,he];exact dvd_mul_left _ _)
    push_cast at h2 ⊢
    rw [eq_neg_of_add_eq_zero_left h1,neg_sq] at h2
    exact h2
  obtain ⟨N,hn⟩ := hd
  rw [hj2] at hj
  refine Second.fine (P:=q^β*M) (N:=N) d.ha d.hab hy hI ht he
    (hm.trans (by ring)) hj ?_
  rw [mul_comm N T,← hn,← hk]
  ring

end Empty

namespace Empty.Short

variable {a b P I T L X R : ℕ}

set_option maxHeartbeats 1400000 in
private lemma small (ha : 0 < a) (hb : a ≤ 99)
    (hx : 8*X ≤ 3*a^2) (hr : R ≤ X) (hbr : 8*a^2*R ≤ 9*b^2)
    (hi : a*X*R ≤ I) (hl : 4 ≤ L) :
    X^7*R^7 ≤ 2^58*a^2*b^2*I^2*L^5 := by
  have h1 : X^5*R^5 ≤ 2^58*a^4*b^2*L^5 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^10*a^2 by positivity)
    calc
      _ = (8*X)^5*(8*R)^4*(8*a^2*R) := by ring
      _ ≤ (3*a^2)^5*(3*a^2)^4*(9*b^2) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hx _)
          (Nat.pow_le_pow_left ((Nat.mul_le_mul_left 8 hr).trans hx) _)) hbr
      _ = (3^9*9*a^12)*(a^6*b^2) := by ring
      _ ≤ (3^9*9*99^12)*(a^6*b^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
      _ ≤ (8^10*2^58*L^5)*(a^6*b^2) := Nat.mul_le_mul_right _
        ((by decide : (3:ℕ)^9*9*99^12 ≤ 8^10*2^58*4^5).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ha 2)
  calc
    _ = (X^5*R^5)*(a*X*R)^2 := by ring
    _ ≤ (2^58*a^4*b^2*L^5)*I^2 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left hi _)
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
private lemma size (ha : 100 ≤ a) (hab : a < b) (hP : row b=a^2*P)
    (hr : R ≤ P) (hI : I ≤ R^3) (ht : 12 ≤ T)
    (he : I+L=b^2*T) (hb : b*L < I) :
    3*a^3 ≤ b^2 := by
  have hb0 : 0 < b := by omega
  have hB : 16*(a^2*R) ≤ 17*b^2 := by
    refine (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (a^2) hr)).trans ?_
    rw [← hP]
    unfold row
    nlinarith only [ha,hab]
  have hl : 11*L ≤ I := (Nat.mul_le_mul_right _ (show 11 ≤ b by omega)).trans hb.le
  have hli : 11*b^2 ≤ I := by
    linarith only [Nat.mul_le_mul_left (b^2) ht,he,hl]
  suffices h : (3*a^3)^2 ≤ (b^2)^2 by
    by_contra! h'
    exact h.not_gt (Nat.pow_lt_pow_left h' (by decide))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 17^3*b^2 by positivity)
  calc
    _ ≤ (16*a^2)^3*(11*b^2) := by
      rw [show (3*a^3)^2*(17^3*b^2)=(3^2*17^3)*(a^6*b^2) by ring,
          show (16*a^2)^3*(11*b^2)=(16^3*11)*(a^6*b^2) by ring]
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ (16*a^2)^3*R^3 := Nat.mul_le_mul_left _ (hli.trans hI)
    _ = (16*(a^2*R))^3 := by ring
    _ ≤ (17*b^2)^3 := Nat.pow_le_pow_left hB _
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
private lemma compare (ha : 100 ≤ a) (hab : a < b) (hP : row b=a^2*P)
    (hsize : 3*a^3 ≤ b^2) (he : I+L=b^2*T)
    (hl : 4 ≤ L) (haL : 16*a^2*L ≤ I) (hbL : 3*b*L ≤ 2*I) :
    b*L+a^3*T < I ∧
    (3*(1+2*a)*P+9*(b+1)+6*a*(b+1)+3*a^2+a^3)*T+(3*a^2+9*a+9)*L < I := by
  have ha0 : 0 < a := by omega
  have hl0 : 0 < L := by omega
  have hl1 : 16*L ≤ I := by
    linarith only [haL,Nat.le_mul_of_pos_left L (pow_pos ha0 2)]
  constructor
  · rcases le_total b (a^2) with h|h
    · linarith only [haL,Nat.mul_le_mul_right L h,Nat.mul_le_mul_right T hsize,he,hl1,hl]
    have h' : 100*a^3 ≤ b^2 := by
      linarith only [Nat.mul_le_mul_right (a^3) ha,Nat.pow_le_pow_left h 2]
    linarith only [hbL,he,Nat.mul_le_mul_right T h',hl1,hl]
  have h17 : 17*a ≤ b := by
    suffices h : (17*a)^2 ≤ b^2 by
      by_contra! h'
      exact h.not_gt (Nat.pow_lt_pow_left h' (by decide))
    linarith only [hsize,Nat.mul_le_mul_right (a^2) ha,Nat.zero_le (a^2)]
  have hB : 8*(a^2*P) ≤ 9*b^2 := by
    rw [← hP]
    unfold row
    nlinarith only [ha,hab]
  have h1 : 12*(3*(1+2*a)*P) ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_left _ ha0
    linarith only [Nat.mul_le_mul_right (a*P) ha,hB,
      Nat.mul_le_mul_right (b^2) ha,Nat.zero_le (b^2)]
  have h2 : 2*(9*(b+1)+6*a*(b+1)+3*a^2) ≤ 13*a*b := by
    linarith only [Nat.mul_le_mul_right a h17,Nat.mul_le_mul_right b ha,ha,hab]
  have h3 : 5*(3*(1+2*a)*P+9*(b+1)+6*a*(b+1)+3*a^2+a^3) ≤ 4*b^2 := by
    linarith only [h1,h2,hsize,Nat.mul_le_mul_right b h17,Nat.zero_le (b^2)]
  have h4 : 5*(3*a^2+9*a+9)+4 < 16*a^2 := by nlinarith only [ha]
  linarith only [Nat.mul_le_mul_right T h3,Nat.mul_lt_mul_of_pos_right h4 hl0,he,haL]

set_option maxHeartbeats 1600000 in
private lemma impossible (ha : 100 ≤ a) (hab : a < b)
    (hP : row b=a^2*P) (hsize : 3*a^3 ≤ b^2)
    (he : I+L=b^2*T) (hl : 4 ≤ L) (haL : 16*a^2*L ≤ I) (hbL : 3*b*L ≤ 2*I)
    (h3 : 3 ∣ T) (hn : ¬ 3 ∣ b*L) (hd : I ∣ (row a)^2*P)
    (hr : I ∣ (b-a)^3 ∨ I ∣ (a+b+1)^3) : False := by
  obtain ⟨hplus,hminus⟩ := compare ha hab hP hsize he hl haL hbL
  have hP' : (b:ZMod I)^2+b+1=(a:ZMod I)^2*P := by
    unfold row at hP
    have hx := congrArg (fun x : ℕ => (x : ZMod I)) hP
    push_cast at hx
    exact hx
  have hL : (L:ZMod I)=(b:ZMod I)^2*T := by
    have h := congrArg (fun x : ℕ => (x : ZMod I)) he
    push_cast at h
    rwa [ZMod.natCast_self,zero_add] at h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  unfold row at hz
  push_cast at hz
  have clash {x y : ℕ} (hx : x < I) (hy : y < I) (h1 : ¬3 ∣ x)
      (h2 : 3 ∣ y) (hxy : (x:ZMod I)=y) : False := by
    have h := (ZMod.natCast_eq_natCast_iff x y I).mp hxy
    change x % I = y % I at h
    rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
    exact h1 (h.symm ▸ h2)
  rcases hr with hr|hr
  · have hw := (ZMod.natCast_eq_zero_iff _ _).mpr hr
    rw [Nat.cast_pow,Nat.cast_sub hab.le] at hw
    refine clash ((Nat.le_add_right (b*L) (a^3*T)).trans_lt hplus) hminus hn ?_ ?_
    · exact dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_left
        (show 3 ∣ 3*a^2+9*a+9 by exact ⟨a^2+3*a+3,by ring⟩) _)
    push_cast
    rw [hL]
    linear_combination (T:ZMod I)*hw - 3*(T:ZMod I)*hz - 3*((a:ZMod I)^2+2*a+3)*T*hP'
  have hw := (ZMod.natCast_eq_zero_iff _ _).mpr hr
  push_cast at hw
  have hminus' : (3*(1+2*a)*P+8+6*b+3*a)*T+(3*a^2+3*a+6)*L < I := by
    have h1 : 3*(1+2*a)*P+8+6*b+3*a ≤
        3*(1+2*a)*P+9*(b+1)+6*a*(b+1)+3*a^2+a^3 := by
      linarith only [Nat.zero_le (a*b),Nat.zero_le (a^2),Nat.zero_le (a^3),ha,hab]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right T h1)
      (Nat.mul_le_mul_right L (by omega))) hminus
  refine clash hplus hminus' ?_ ?_ ?_
  · intro h
    exact hn ((Nat.dvd_add_left (dvd_mul_of_dvd_right h3 _)).mp h)
  · exact dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_left
      (show 3 ∣ 3*a^2+3*a+6 by exact ⟨a^2+a+2,by ring⟩) _)
  push_cast
  rw [hL]
  linear_combination (T:ZMod I)*hw - 3*(T:ZMod I)*hz - 3*((a:ZMod I)^2+2*a+3)*T*hP'

end Empty.Short

set_option maxHeartbeats 1600000 in
lemma Empty.Input.short {a b q α β i L T : ℕ}
    (d : Empty.Input a b q α β i L)
    (dt : Interpolation.Setup a b q α β i T L 0 2)
    (hb : a^2 ∣ row b) (hβ : β ≤ α) :
    β*3 < i := by
  by_contra! hi
  have hab := d.hab
  have ha := d.ha
  have hq := d.hq
  have hq0 := d.pq.pos
  have hd : a ∣ row b := (dvd_pow_self a (by decide : 2 ≠ 0)).trans hb
  have hba : ¬ b ∣ row a := fun h => d.hrec h hd
  have hA3 : 3 ∣ row a := by
    have he : sig (b^2)=row b := by
      rw [sig_pp d.pb]
      simp [Finset.sum_range_succ,row]
      ring
    rw [← he] at hd
    have h3 : 3 ∣ a-1 := (prime_index d.pb d.pa (by decide) hd).resolve_left (by omega)
    obtain ⟨k,hk⟩ := h3
    unfold row
    rw [show a=3*k+1 by omega]
    exact ⟨3*k^2+3*k+1,by ring⟩
  have hA : 8*q^α ≤ 3*a^2 := by
    have hcop : Nat.Coprime 3 (q^α) :=
      ((Nat.coprime_primes (by decide : Nat.Prime 3) d.pq).mpr (by omega)).pow_right _
    have h := Nat.le_of_dvd (show 0 < row a by unfold row;omega)
      (hcop.mul_dvd_of_dvd_of_dvd hA3 d.hA)
    unfold row at h
    nlinarith only [h,ha]
  obtain ⟨P,hP⟩ := hb
  have hp : 0 < P := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hP;unfold row at hP;omega)
  have hr : q^β ∣ P := by
    have hc := ((Nat.coprime_primes d.pq d.pa).mpr d.hqa.ne).pow_left β
    exact (hc.pow_right 2).dvd_of_dvd_mul_left (hP ▸ d.hB)
  have hr' := Nat.le_of_dvd hp hr
  have ha' : 100 ≤ a := by
    by_contra! h
    apply d.hbad
    refine Empty.Short.small d.pa.pos (by omega) hA (Nat.pow_le_pow_right hq0 hβ) ?_ d.hi d.hl
    have hh : a^2*q^β ≤ row b := by rw [hP];exact Nat.mul_le_mul_left _ hr'
    unfold row at hh
    have hb11 : 11 ≤ b := by omega
    nlinarith only [hh,hb11]
  have he : q^i+L=b^2*T := by simpa only [pow_zero,one_mul] using dt.he
  have ht : 12 ≤ T := by
    have hc : Nat.Coprime 4 (b^2) := ((Nat.coprime_two_left.mpr d.ob).pow_left 2).pow_right _
    have h4 := hc.dvd_of_dvd_mul_left (he ▸ d.h4)
    have h3 := dt.ht3
    have ht : 0 < T := Nat.pos_of_ne_zero (by
      intro h
      rw [h,mul_zero] at he
      have := d.hl
      omega)
    omega
  have hI : q^i ∣ (q^β)^3 := by rw [← pow_mul];exact pow_dvd_pow q hi
  have hI' := Nat.le_of_dvd (pow_pos (pow_pos hq0 β) 3) hI
  have hs := Empty.Short.size ha' hab hP hr' hI' ht he d.hlb
  have haR := (pow_dvd_pow q hβ).trans d.hA
  refine Empty.Short.impossible ha' hab hP hs he d.hl d.hla (d.hlb' hba)
    dt.ht3 ?_ ?_ ?_
  · intro h
    exact d.hl3 (((by decide : Nat.Prime 3).dvd_mul.mp h).resolve_left dt.hb3)
  · apply hI.trans
    rw [pow_succ]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd haR 2) hr
  rcases pair_cross_roots d.pq hq hab haR d.hB with h|h
  · exact .inl (hI.trans (pow_dvd_pow_of_dvd h 3))
  exact .inr (hI.trans (pow_dvd_pow_of_dvd h 3))

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux Supply

namespace Empty

structure AllSupport (s q : ℕ) : Prop where
  ps : 0 < s
  pq : q.Prime
  hq : 7 ≤ q
  h30 : 3 ∣ q-1
  h3 : 3 ∈ s.primeFactors
  odd : Odd s
  even : ∀ p ∈ s.primeFactors, s.factorization p=2 ∨ s.factorization p=4
  hbal : q*sig s ≤ 2*(q-1)*s
  feed : ∀ r : ℕ, r.Prime → r ∣ sig s → r=q ∨ r ∈ s.primeFactors
  three : s.factorization 3 = 2 → ¬9 ∣ sig s

variable {a b c q e s α β i L G j p r : ℕ}

lemma Budget.allSupport (d : Budget a b q s α β i L G j) (dt : Data a b c q e s)
    (h30 : 3 ∣ q-1) (h3 : 3 ∣ s) (ht : 3 ∣ row a*row b) : AllSupport s q := by
  have hq := d.h.hq
  refine ⟨dt.ps,dt.pq,hq,h30,Nat.mem_primeFactors.mpr ⟨by decide,h3,dt.ps.ne'⟩,
    dt.odd_s,fun _ h => dt.tail_even h,?_,?_,?_⟩
  · rw [d.hG,← d.hbal]
    unfold weight
    linarith only [Nat.zero_le (G*j)]
  · intro r hr hd
    rw [d.hG] at hd
    rcases hr.dvd_mul.mp hd with h|h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hr dt.pq).mp (hr.dvd_of_dvd_pow h)
    exact .inr (Nat.mem_primeFactors.mpr ⟨hr,h.trans d.hgs,dt.ps.ne'⟩)
  intro h hd
  have hz : 27 ∣ 2*q^e*s*(a^2*b^2*c) := by
    rw [←dt.full]
    exact (show 9*3 ∣ _ from mul_dvd_mul (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left ht _))
  have hP : Nat.Prime 3 := by decide
  have H : ∀ n : ℕ, n.Prime → 3<n → Nat.Coprime 3 n :=
    fun n hn hl => (Nat.coprime_primes hP hn).mpr hl.ne
  have ha := dt.qa
  have hb := dt.ab
  have hc := dt.bc
  have hc0 : Nat.Coprime 3 (2*q^e*(a^2*b^2*c)) :=
    ((show Nat.Coprime 3 2 by decide).mul_right ((H q dt.pq (by omega)).pow_right _)).mul_right
      ((((H a dt.pa (by omega)).pow_right _).mul_right
        ((H b dt.pb (by omega)).pow_right _)).mul_right (H c dt.pc (by omega)))
  rw [mul_right_comm] at hz
  have hd' : 3^3 ∣ s := (hc0.pow_left 3).dvd_of_dvd_mul_left hz
  have := (hP.pow_dvd_iff_le_factorization dt.ps.ne').mp hd'
  omega

namespace AllSupport

lemma prod_eq (d : AllSupport s q) : sig s = ∏ p ∈ s.primeFactors, sig (p^s.factorization p) := by
  have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma d.ps.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  simpa [sig, ArithmeticFunction.sigma_one_apply] using h

lemma via2 (d : AllSupport s q) (hp : p ∈ s.primeFactors) (he : s.factorization p=2)
    (hr : r.Prime) (hn : r ≠ q) (hd : r ∣ p^2+p+1) : r ∈ s.primeFactors := by
  refine (d.feed _ hr ?_).resolve_left hn
  rw [d.prod_eq]
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun p => sig (p^s.factorization p)) hp)
  rw [he,sig_pp (Nat.prime_of_mem_primeFactors hp)]
  simpa [Finset.sum_range_succ,add_assoc,add_comm,add_left_comm] using hd

lemma via4 (d : AllSupport s q) (hp : p ∈ s.primeFactors) (he : s.factorization p=4)
    (hr : r.Prime) (hn : r ≠ q) (hd : r ∣ p^4+p^3+p^2+p+1) : r ∈ s.primeFactors := by
  refine (d.feed _ hr ?_).resolve_left hn
  rw [d.prod_eq]
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun p => sig (p^s.factorization p)) hp)
  rw [he,sig_pp (Nat.prime_of_mem_primeFactors hp)]
  simpa [Finset.sum_range_succ,add_assoc,add_comm,add_left_comm] using hd

lemma no_double (d : AllSupport s q) (h3 : s.factorization 3=2)
    (hp : p ∈ s.primeFactors) (hr : r ∈ s.primeFactors) (hne : p ≠ r)
    (hP : s.factorization p=2) (hR : s.factorization r=2)
    (hd : 3 ∣ p^2+p+1) (hd' : 3 ∣ r^2+r+1) : False := by
  apply d.three h3
  rw [d.prod_eq]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _
    (show ({p,r} : Finset ℕ) ⊆ s.primeFactors by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption))
  rw [Finset.prod_insert (by simpa using hne),Finset.prod_singleton,hP,hR,
    sig_pp (Nat.prime_of_mem_primeFactors hp),sig_pp (Nat.prime_of_mem_primeFactors hr)]
  simpa [Finset.sum_range_succ,add_assoc,add_comm,add_left_comm] using mul_dvd_mul hd hd'

private def low (p : ℕ) : ℚ := ((p:ℚ)^2+p+1)/(p:ℚ)^2

private lemma low_le (d : AllSupport s q) (hp : p ∈ s.primeFactors) :
    low p ≤ rate s p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h := pp.pos
  unfold low rate
  rcases d.even p hp with he|he
  · rw [he,sig_pp pp]
    simp [Finset.sum_range_succ]
    exact le_of_eq (by ring)
  rw [he,sig_pp pp]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,Nat.cast_add,
    Nat.cast_pow,Nat.cast_zero,Nat.cast_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ (p:ℚ)^2*(p+1) by positivity]

private lemma via {p r : ℕ} (d : AllSupport s q) (hp : p ∈ s.primeFactors)
    (he : s.factorization p=2) (hr : r.Prime) (hd : r ∣ p^2+p+1) :
    r ∈ insert q s.primeFactors := by
  by_cases h : r=q
  · exact Finset.mem_insert.mpr (.inl h)
  exact Finset.mem_insert.mpr (.inr (d.via2 hp he hr h hd))

private lemma bound (d : AllSupport s q) {I : Finset ℕ} {k : ℚ}
    (hi : I ⊆ insert q s.primeFactors)
    (h : ∀ J : Finset ℕ, J ⊆ I → J ⊆ s.primeFactors →
      k*(∏ p ∈ J, low p) ≤ (sig s:ℚ)/s) :
    k*(∏ p ∈ I, low p) ≤ 2 := by
  have hs : (0:ℚ)<s := by exact_mod_cast d.ps
  have hq : (0:ℚ)<q := by exact_mod_cast d.pq.pos
  have hb : (q:ℚ)*(sig s:ℚ) ≤ 2*((q:ℚ)-1)*s := by
    have ht := d.hbal
    have ht' : (q:ℚ)*(sig s:ℚ) ≤ 2*((q-1:ℕ):ℚ)*s := by exact_mod_cast ht
    rwa [Nat.cast_sub d.pq.pos,Nat.cast_one] at ht'
  by_cases hqI : q ∈ I
  · have hi' : I.erase q ⊆ s.primeFactors := by
      intro p hp
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
      exact (Finset.mem_insert.mp (hi hm)).resolve_left hne
    have hJ := h (I.erase q) (Finset.erase_subset _ _) hi'
    rw [← Finset.mul_prod_erase I low hqI,mul_left_comm]
    have hz : 0 ≤ low q := by unfold low;positivity
    refine (mul_le_mul_of_nonneg_left hJ hz).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hs]
    unfold low
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℚ)<(q:ℚ)^2)]
    apply le_of_mul_le_mul_left _ hq
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : (0:ℚ) ≤ (q:ℚ)^2+q+1),hs]
  have hi' : I ⊆ s.primeFactors := fun p hp =>
    (Finset.mem_insert.mp (hi hp)).resolve_left (by intro h;subst p;exact hqI hp)
  apply (h I (Finset.Subset.refl I) hi').trans
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_left _ hq
  linarith only [hb,hs]

private lemma low_rate (d : AllSupport s q) {I : Finset ℕ} (hi : I ⊆ insert q s.primeFactors) :
    (∏ p ∈ I, low p) ≤ 2 := by
  rw [← one_mul (∏ p ∈ I, low p)]
  refine d.bound hi ?_
  intro J _ hj
  rw [one_mul,← prod_rate d.ps]
  exact le_trans (Finset.prod_le_prod₀ (f:=low) (g:=rate s)
    (fun p _ => by unfold low;positivity) (fun p h => d.low_le (hj h))) (rate_mono hj)

private lemma bad3 (d : AllSupport s q) (h : s.factorization 3=4) {I : Finset ℕ}
    (hi : I ⊆ insert q s.primeFactors) (hn : 3 ∉ I)
    (ht : 2 < 121/81*(∏ p ∈ I, low p)) : False := by
  apply ht.not_ge
  refine d.bound hi ?_
  intro J hJ hj
  have hr := rate_mono (show insert 3 J ⊆ s.primeFactors from Finset.insert_subset d.h3 hj)
  have h3 : rate s 3 = 121/81 := by
    unfold rate
    rw [h,sig_pp (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  rw [Finset.prod_insert (show 3 ∉ J from fun h => hn (hJ h)),prod_rate d.ps,h3] at hr
  have hl : (∏ p ∈ J, low p) ≤ ∏ p ∈ J, rate s p :=
    Finset.prod_le_prod₀ (fun p _ => by unfold low;positivity) (fun p hp => d.low_le (hj hp))
  exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans hr

private lemma skip11 (d : AllSupport s q) : 11 ≠ q := by
  have := d.h30
  omega

lemma three_sq (d : AllSupport s q) : s.factorization 3=2 := by
  rcases d.even _ d.h3 with h|h
  · exact h
  have hq := d.hq
  have h11 := d.via4 d.h3 h (r:=11) (by decide) d.skip11 (by decide)
  have h11' : 11 ∈ insert q s.primeFactors := Finset.mem_insert.mpr (.inr h11)
  exfalso
  rcases d.even _ h11 with he|he
  · have h7 := d.via h11 he (r:=7) (by decide) (by decide)
    have h19 := d.via h11 he (r:=19) (by decide) (by decide)
    exact d.bad3 h (I:={7,11,19}) (by
      intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption) (by decide) (by norm_num [low])
  have h5 := d.via4 h11 he (r:=5) (by decide) (by omega) (by decide)
  have h5' : 5 ∈ insert q s.primeFactors := Finset.mem_insert.mpr (.inr h5)
  exact d.bad3 h (I:={5,11}) (by
    intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption) (by decide) (by norm_num [low])

lemma mem13 (d : AllSupport s q) : 13 ∈ insert q s.primeFactors :=
  d.via d.h3 d.three_sq (by decide) (by decide)

lemma not11 (d : AllSupport s q) : 11 ∉ s.primeFactors := by
  intro h11
  have hq := d.hq
  have h3 : 3 ∈ insert q s.primeFactors := Finset.mem_insert.mpr (.inr d.h3)
  have h11' : 11 ∈ insert q s.primeFactors := Finset.mem_insert.mpr (.inr h11)
  have h13 := d.mem13
  rcases d.even _ h11 with he|he
  · have h7 := d.via h11 he (r:=7) (by decide) (by decide)
    have h19 := d.via h11 he (r:=19) (by decide) (by decide)
    have := d.low_rate (I:={3,7,11,13,19}) (by
      intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption)
    norm_num [low] at this
  have h5 := d.via4 h11 he (r:=5) (by decide) (by omega) (by decide)
  have h5' : 5 ∈ insert q s.primeFactors := Finset.mem_insert.mpr (.inr h5)
  have := d.low_rate (I:={3,5,11,13}) (by
    intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption)
  norm_num [low] at this

lemma not5 (d : AllSupport s q) : 5 ∉ s.primeFactors := by
  intro h5
  have h3 : 3 ∈ insert q s.primeFactors := Finset.mem_insert.mpr (.inr d.h3)
  have h5' : 5 ∈ insert q s.primeFactors := Finset.mem_insert.mpr (.inr h5)
  have h13 := d.mem13
  rcases d.even _ h5 with he|he
  · have h31 := d.via h5 he (r:=31) (by decide) (by decide)
    have := d.low_rate (I:={3,5,13,31}) (by
      intro z hz;simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> assumption)
    norm_num [low] at this
  exact d.not11 (d.via4 h5 he (by decide) d.skip11 (by decide))

private lemma miss11 (d : AllSupport s q) {p : ℕ} (hp : p ∈ s.primeFactors)
    (hd : 11 ∣ p^4+p^3+p^2+p+1) : s.factorization p=2 :=
  (d.even _ hp).resolve_right fun h => d.not11 (d.via4 hp h (by decide) d.skip11 hd)

set_option maxHeartbeats 1600000 in
lemma result (d : AllSupport s q) : q=13 ∨ q=61 := by
  by_cases h : q=13
  · exact .inl h
  right
  have h13 := (Finset.mem_insert.mp d.mem13).resolve_left (Ne.symm h)
  have hq := d.hq
  have h30 := d.h30
  rcases d.even _ h13 with he|he
  · by_contra hn
    have h61 := d.via2 h13 he (r:=61) (by norm_num) (Ne.symm hn) (by decide)
    rcases d.even _ h61 with h61'|h61'
    · exact d.no_double d.three_sq h13 h61 (by decide) he h61' (by decide) (by decide)
    exact d.not5 (d.via4 h61 h61' (by decide) (by omega) (by decide))
  have h9 := d.via4 h13 he (r:=30941) (by norm_num) (by omega) (by decide)
  have h2 := (d.even _ h9).resolve_right (fun hh =>
    d.not5 (d.via4 h9 hh (by decide) (by omega) (by decide)))
  have ha := d.via h9 h2 (r:=157) (by norm_num) (by decide)
  have hb := d.via h9 h2 (r:=433) (by norm_num) (by decide)
  have hc := d.via h9 h2 (r:=14083) (by norm_num) (by decide)
  exfalso
  rcases Finset.mem_insert.mp ha with h157|h157
  · have h433 := (Finset.mem_insert.mp hb).resolve_left (by omega)
    have h14083 := (Finset.mem_insert.mp hc).resolve_left (by omega)
    exact d.no_double d.three_sq h433 h14083 (by decide) (d.miss11 h433 (by decide))
      (d.miss11 h14083 (by decide)) (by decide) (by decide)
  rcases Finset.mem_insert.mp hb with h433|h433
  · have h14083 := (Finset.mem_insert.mp hc).resolve_left (by omega)
    exact d.no_double d.three_sq h157 h14083 (by decide) (d.miss11 h157 (by decide))
      (d.miss11 h14083 (by decide)) (by decide) (by decide)
  exact d.no_double d.three_sq h157 h433 (by decide) (d.miss11 h157 (by decide))
    (d.miss11 h433 (by decide)) (by decide) (by decide)

end AllSupport

namespace Wheel
private lemma three_of_edge_all {p r : ℕ} (pp : p.Prime) (pr : r.Prime)
    (hr : 5 ≤ r) (hd : r ∣ row p) : 3 ∣ row r := by
  have h1 : sig (p^2)=row p := by
    rw [sig_pp pp]
    simp [Finset.sum_range_succ,row]
    ring
  rw [← h1] at hd
  obtain ⟨k,hk⟩ := (prime_index pp pr (by decide) hd).resolve_left (by omega)
  exact ⟨3*k^2+3*k+1,by unfold row;rw [show r=3*k+1 by omega];ring⟩

lemma all_support (d : Data a b c q e s) (u : Budget a b q s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) (h30 : 3 ∣ q-1) : AllSupport s q := by
  have h3 : 3 ∣ row a*row b := by
    rcases hd with h|h
    · exact dvd_mul_of_dvd_right (three_of_edge_all d.pa d.pb (by have := d.b7;omega) h) _
    exact dvd_mul_of_dvd_left (three_of_edge_all d.pb d.pa d.a5 h) _
  refine u.allSupport d h30 ?_ h3
  have h3n : 3 ∣ q^e*s*a^2*b^2*c := by
    rw [← d.bal,mul_assoc (sig (q^e)*sig s)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
  have hP : Nat.Prime 3 := by decide
  have hn : ∀ p : ℕ, p.Prime → 3 < p → ¬3 ∣ p :=
    fun _ hp ht h => ht.ne ((Nat.prime_dvd_prime_iff_eq hP hp).mp h)
  have ha := d.a5
  have hb := d.b7
  have hc := d.bc
  have hq := u.h.hq
  have h1 := (hP.dvd_mul.mp h3n).resolve_right (hn c d.pc (by omega))
  have h2 := (hP.dvd_mul.mp h1).resolve_right (fun h =>
    hn b d.pb (by omega) (hP.dvd_of_dvd_pow h))
  have h4 := (hP.dvd_mul.mp h2).resolve_right (fun h =>
    hn a d.pa (by omega) (hP.dvd_of_dvd_pow h))
  exact (hP.dvd_mul.mp h4).resolve_left (fun h => hn q d.pq (by omega) (hP.dvd_of_dvd_pow h))


lemma primes (d : Data a b c q e s) (u : Budget a b q s α β i L G j)
    (hd : b ∣ row a ∨ a ∣ row b) (h3 : 3 ∣ q-1) : q=13 ∨ q=61 :=
  (all_support d u hd h3).result

end Wheel
end Empty
end RedBOneOutsideHighValuationAux
