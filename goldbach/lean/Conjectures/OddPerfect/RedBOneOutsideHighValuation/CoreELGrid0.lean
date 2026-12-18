import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid3
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourA
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreVLast
import Mathlib.Tactic.FieldSimp

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace ELong
namespace Grid

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma Cell8.close {y : Point} (d : Cell8 y) : False := by
  rcases d.udiscSuper4 with ldiscSuper4|ldiscSuper4
  · rcases d.uDhi with lDhi|lDhi|lDhi|lDhi
    · exact reject ⟨0,0,0,0,0,0,-100,0,0,0,-16,0,0,0,0,-1041⟩ d.nn
        (plus (plus (plus (plus (times 48 d.h10) (times 32 d.h12)) (times 16 d.h14)) (plus (times 4 d.z1) (times 35 d.z2))) (plus (plus (times 4 d.z3) (times 20 d.hbad)) (plus (times 16 ldiscSuper4) (times 20 lDhi)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-20,0,-145,0,0,0,-61,0,0,0,0,-2811⟩ d.nn
        (plus (plus (plus (plus (times 63 d.h8) (times 183 d.h10)) (times 122 d.h12)) (plus (times 61 d.h14) (times 119 d.z2))) (plus (plus (times 31 d.z3) (times 65 d.hbad)) (plus (times 61 ldiscSuper4) (times 29 lDhi)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-44,0,-772,0,0,0,-144,0,0,0,0,-8269⟩ d.nn
        (plus (plus (plus (plus (times 56 d.h5) (times 340 d.h10)) (times 196 d.h12)) (plus (times 52 d.h14) (times 203 d.z2))) (plus (plus (times 4 d.z3) (times 116 d.hbad)) (plus (times 52 ldiscSuper4) (times 92 lDhi)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-168,0,-2036,0,0,0,-600,0,0,0,0,-25005⟩ d.nn
        (plus (plus (plus (plus (times 448 d.h5) (times 1524 d.h10)) (times 924 d.h12)) (plus (times 324 d.h14) (times 819 d.z2))) (plus (plus (times 124 d.z3) (times 468 d.hbad)) (plus (times 324 ldiscSuper4) (times 276 lDhi)))) (by decide) rfl
  · exact reject ⟨0,0,0,0,-6,0,-756,0,0,0,0,0,0,0,0,-15674⟩ d.nn
      (plus (plus (plus (plus (times 588 d.h8) (times 945 d.h10)) (times 567 d.h12)) (plus (times 63 d.z0) (times 66 d.z1))) (plus (plus (times 448 d.z2) (times 84 d.z3)) (plus (times 228 d.hbad) (times 189 ldiscSuper4)))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4950000 in
lemma Cell3.close {y : Point} (d : Cell3 y) : False := by
  rcases d.udiscSuper4 with ldiscSuper4|ldiscSuper4
  · rcases d.ulin7 with llin7|llin7|llin7|llin7
    · exact reject ⟨0,0,0,0,0,0,-35,0,0,0,-5,0,0,0,0,-157⟩ d.nn
        (plus (plus (plus (plus (times 10 d.h8) (times 23 d.h9)) (times 15 d.h10)) (plus (times 10 d.h12) (times 5 d.h14))) (plus (plus (times 5 d.z1) (times 5 d.hbad)) (plus (times 5 ldiscSuper4) (times 5 llin7)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-40,0,-70,0,0,0,-105,0,0,0,0,-2389⟩ d.nn
        (plus (plus (plus (times 105 d.h8) (times 231 d.h9)) (plus (times 210 d.h10) (times 105 d.h12))) (plus (plus (times 35 d.z0) (times 20 d.z1)) (plus (times 50 d.hbad) (times 140 llin7)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-20,0,-90,0,0,0,-35,0,0,0,0,-1239⟩ d.nn
        (plus (plus (plus (plus (times 135 d.h8) (times 141 d.h9)) (times 90 d.h10)) (plus (times 55 d.h12) (times 20 d.h14))) (plus (plus (times 5 d.z0) (times 30 d.hbad)) (plus (times 20 ldiscSuper4) (times 60 llin7)))) (by decide) rfl
    · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
      · exact reject ⟨0,0,0,0,0,0,-25,0,0,0,-5,0,0,0,0,-339⟩ d.nn
          (plus (plus (plus (plus (times 15 d.h5) (times 50 d.h8)) (times 71 d.h9)) (plus (times 40 d.h10) (times 15 d.h12))) (plus (plus (plus (times 10 d.h14) (times 15 d.hbad)) (times 10 ldiscSuper4)) (plus (times 10 llin7) (times 5 ldiscUV2)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-3,0,-13,0,0,0,-12,0,0,0,0,-306⟩ d.nn
          (plus (plus (plus (times 11 d.h5) (times 37 d.h8)) (plus (times 52 d.h9) (times 40 d.h10))) (plus (plus (times 12 d.h12) (times 11 d.hbad)) (plus (times 8 llin7) (times 4 ldiscUV2)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-190,0,0,0,0,0,0,0,0,-6568⟩ d.nn
          (plus (plus (plus (plus (times 90 d.h3) (times 210 d.h5)) (times 710 d.h8)) (plus (times 992 d.h9) (times 690 d.h10))) (plus (plus (times 155 d.z0) (times 210 d.hbad)) (plus (times 160 llin7) (times 75 ldiscUV2)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,-90,-590,0,0,0,0,0,0,0,0,-7658⟩ d.nn
          (plus (plus (plus (times 210 d.h5) (times 685 d.h8)) (plus (times 997 d.h9) (times 690 d.h10))) (plus (plus (times 55 d.z0) (times 210 d.hbad)) (plus (times 110 llin7) (times 75 ldiscUV2)))) (by decide) rfl
  · rcases d.ulin7 with llin7|llin7|llin7|llin7
    · exact reject ⟨0,0,0,0,-20,0,-910,0,0,0,0,0,0,0,0,-5384⟩ d.nn
        (plus (plus (plus (plus (times 350 d.h8) (times 616 d.h9)) (times 525 d.h10)) (plus (times 315 d.h12) (times 35 d.z0))) (plus (plus (times 10 d.z1) (times 130 d.hbad)) (plus (times 105 ldiscSuper4) (times 70 llin7)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-20,0,-90,0,0,0,-35,0,0,0,0,-1419⟩ d.nn
        (plus (plus (plus (times 75 d.h8) (times 141 d.h9)) (plus (times 120 d.h10) (times 65 d.h12))) (plus (plus (times 15 d.z0) (times 30 d.hbad)) (plus (times 10 ldiscSuper4) (times 60 llin7)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-20,0,-90,0,0,0,-35,0,0,0,0,-1359⟩ d.nn
        (plus (plus (plus (times 135 d.h8) (times 141 d.h9)) (plus (times 120 d.h10) (times 65 d.h12))) (plus (plus (times 15 d.z0) (times 30 d.hbad)) (plus (times 10 ldiscSuper4) (times 60 llin7)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-15,0,-205,0,0,0,0,0,0,0,0,-2494⟩ d.nn
        (plus (plus (plus (plus (times 75 d.h5) (times 245 d.h8)) (times 356 d.h9)) (plus (times 300 d.h10) (times 180 d.h12))) (plus (plus (times 20 d.z0) (times 75 d.hbad)) (plus (times 60 ldiscSuper4) (times 40 llin7)))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
lemma Cell9.close {y : Point} (d : Cell9 y) : False := by
  rcases d.udiscSuper4 with ldiscSuper4|ldiscSuper4
  · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
    · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
      · exact reject ⟨0,0,0,0,0,0,-8,0,0,0,0,0,0,0,0,-1231⟩ d.nn
          (plus (plus (plus (plus (times 80 d.h3) (times 36 d.h8)) (times 300 d.h10)) (plus (plus (times 108 d.h12) (times 108 d.h14)) (times 185 d.z2))) (plus (plus (plus (times 72 d.z3) (times 104 d.hbad)) (times 108 ldiscSuper4)) (plus (times 28 ldiscUV2) (times 148 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,-9,-112,0,0,0,0,0,-6,0,0,-1160⟩ d.nn
          (plus (plus (plus (times 24 d.h8) (times 33 d.h10)) (plus (times 6 d.h14) (times 5 d.z0))) (plus (plus (times 30 d.z2) (times 16 d.hbad)) (plus (times 6 ldiscUV2) (times 32 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-4,0,-280,0,0,0,0,0,0,0,0,-3167⟩ d.nn
          (plus (plus (plus (times 84 d.h8) (times 112 d.h10)) (plus (times 68 d.z1) (times 77 d.z2))) (plus (plus (times 40 d.hbad) (times 28 ldiscUV2)) (times 28 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
          (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z1) (plus (plus (times 14 d.z2) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
    · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
      · exact reject ⟨0,0,0,0,0,-52,-88,0,0,0,-92,0,0,0,0,-2883⟩ d.nn
          (plus (plus (plus (times 84 d.h8) (times 428 d.h10)) (plus (times 92 d.h12) (times 189 d.z2))) (plus (plus (times 64 d.z3) (times 104 d.hbad)) (plus (times 48 ldiscUV2) (times 120 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-156,-252,-1512,0,0,0,0,0,0,0,0,-17239⟩ d.nn
          (plus (plus (plus (times 420 d.h8) (times 588 d.h10)) (plus (times 48 d.z1) (times 413 d.z2))) (plus (plus (times 216 d.hbad) (times 84 ldiscUV2)) (times 336 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-6,0,-28,0,0,0,-7,0,0,0,0,-302⟩ d.nn
          (plus (plus (plus (times 14 d.h10) (times 7 d.h12)) (times 11 d.z1)) (plus (plus (times 7 d.z2) (times 4 d.hbad)) (times 7 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
          (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z1) (plus (plus (times 14 d.z2) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
    · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
      · exact reject ⟨0,0,0,0,0,0,-48,0,0,0,0,0,0,0,0,-1548⟩ d.nn
          (plus (plus (plus (plus (times 39 d.h3) (times 48 d.h8)) (times 169 d.h10)) (plus (plus (times 74 d.h12) (times 74 d.h14)) (times 116 d.z2))) (plus (plus (plus (times 40 d.z3) (times 64 d.hbad)) (times 74 ldiscSuper4)) (plus (times 7 ldiscUV2) (times 76 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,-15,-168,0,0,0,0,0,0,0,0,-2042⟩ d.nn
          (plus (plus (plus (times 48 d.h8) (times 63 d.h10)) (plus (times 15 d.z0) (times 6 d.z1))) (plus (plus (times 46 d.z2) (times 24 d.hbad)) (plus (times 6 ldiscUV2) (times 36 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-4,0,-280,0,0,0,0,0,0,0,0,-3615⟩ d.nn
          (plus (plus (plus (times 84 d.h8) (times 112 d.h10)) (plus (times 14 d.z0) (times 68 d.z1))) (plus (plus (times 77 d.z2) (times 40 d.hbad)) (plus (times 14 ldiscUV2) (times 28 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
          (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z1) (plus (plus (times 14 d.z2) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
    · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
      · exact reject ⟨0,0,0,0,0,-68,-312,0,0,0,0,0,0,0,0,-6531⟩ d.nn
          (plus (plus (plus (plus (times 228 d.h8) (times 388 d.h10)) (times 96 d.h12)) (plus (times 96 d.h14) (times 257 d.z2))) (plus (plus (plus (times 64 d.z3) (times 136 d.hbad)) (times 96 ldiscSuper4)) (plus (times 28 ldiscUV2) (times 88 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,-12,-280,0,0,0,0,0,0,0,0,-3757⟩ d.nn
          (plus (plus (plus (times 108 d.h8) (times 108 d.h10)) (plus (times 8 d.z0) (times 24 d.z1))) (plus (plus (times 79 d.z2) (times 40 d.hbad)) (plus (times 12 ldiscUV2) (times 32 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-6,0,-420,0,0,0,0,0,0,0,0,-5839⟩ d.nn
          (plus (plus (plus (times 168 d.h8) (times 168 d.h10)) (plus (times 81 d.z1) (times 119 d.z2))) (plus (plus (times 60 d.hbad) (times 21 ldiscUV2)) (times 21 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
          (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z1) (plus (plus (times 14 d.z2) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
  · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
    · exact reject ⟨0,0,0,0,-4,0,-504,0,0,0,0,0,0,0,0,-9793⟩ d.nn
        (plus (plus (plus (plus (times 348 d.h8) (times 630 d.h10)) (times 378 d.h12)) (plus (times 42 d.z0) (times 295 d.z2))) (plus (plus (times 56 d.z3) (times 152 d.hbad)) (plus (times 126 ldiscSuper4) (times 44 lLcost)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,0,0,-56,0,0,0,0,0,-6,0,0,-613⟩ d.nn
        (plus (plus (plus (plus (times 12 d.h8) (times 15 d.h10)) (times 9 d.h12)) (plus (times 6 d.h14) d.z0)) (plus (plus (times 15 d.z2) (times 8 d.hbad)) (plus (times 3 ldiscSuper4) (times 16 lLcost)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-32,0,-280,0,0,0,0,0,0,0,0,-3559⟩ d.nn
        (plus (plus (plus (times 84 d.h8) (times 140 d.h10)) (plus (times 84 d.h12) (times 68 d.z1))) (plus (plus (times 77 d.z2) (times 40 d.hbad)) (plus (times 28 ldiscSuper4) (times 28 lLcost)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
        (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z1) (plus (plus (times 14 d.z2) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7650000 in
lemma Cell7.close {y : Point} (d : Cell7 y) : False := by
  rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
  · rcases d.udisc with ldisc|ldisc
    · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
      · exact reject ⟨0,0,0,0,-16,0,-168,0,0,0,0,0,0,0,0,-4837⟩ d.nn
          (plus (plus (plus (plus (times 132 d.h8) (times 462 d.h10)) (times 252 d.h12)) (plus (times 193 d.z4) (times 56 d.z5))) (plus (plus (times 104 d.hbad) (times 42 ldiscOdd)) (plus (times 126 ldisc) (times 92 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-2,0,-112,0,0,0,0,0,-10,0,0,-1271⟩ d.nn
          (plus (plus (plus (plus (times 24 d.h8) (times 33 d.h10)) (times 18 d.h12)) (plus (times 10 d.h14) (times 30 d.z4))) (plus (plus (times 16 d.hbad) (times 3 ldiscOdd)) (plus (times 9 ldisc) (times 32 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4415⟩ d.nn
          (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (plus (times 84 d.h12) (times 90 d.z3))) (plus (plus (times 91 d.z4) (times 48 d.hbad)) (plus (times 42 ldisc) (times 42 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
          (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
    · rcases d.usPos with lsPos|lsPos
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1579⟩ d.nn
            (plus (plus (plus (plus (times 132 d.h8) (times 320 d.h10)) (times 16 d.h12)) (plus (plus (times 16 d.h14) (times 16 d.z2)) (times 193 d.z4))) (plus (plus (plus (times 56 d.z5) (times 104 d.hbad)) (times 168 ldiscOdd)) (plus (times 236 lsPos) (times 92 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-144,0,-840,0,0,0,0,0,0,-24,0,-8659⟩ d.nn
            (plus (plus (plus (plus (times 132 d.h8) (times 120 d.h10)) (times 12 d.h12)) (plus (times 144 d.h14) (times 24 d.h15))) (plus (plus (plus (times 12 d.z2) (times 221 d.z4)) (times 120 d.hbad)) (plus (times 132 ldisc) (times 288 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-264,0,-840,0,0,0,0,0,0,0,0,-9431⟩ d.nn
            (plus (plus (plus (plus (times 84 d.h8) (times 168 d.h10)) (times 84 d.h12)) (plus (times 168 d.h14) (times 84 d.z2))) (plus (plus (plus (times 288 d.z3) (times 217 d.z4)) (times 120 d.hbad)) (plus (times 84 ldisc) (times 168 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,0,0,-216,0,0,0,0,0,0,0,0,-4205⟩ d.nn
            (plus (plus (plus (plus (times 156 d.h8) (times 212 d.h10)) (times 60 d.h14)) (plus (times 167 d.z4) (times 40 d.z5))) (plus (plus (plus (times 88 d.hbad) (times 76 ldiscOdd)) (times 60 ldisc)) (plus (times 76 lsPos) (times 52 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,-28,0,0,-2981⟩ d.nn
            (plus (plus (plus (plus (times 60 d.h8) (times 44 d.h10)) (times 40 d.h14)) (plus (times 75 d.z4) (times 40 d.hbad))) (plus (plus (times 16 ldiscOdd) (times 12 ldisc)) (plus (times 16 lsPos) (times 80 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-672,0,0,0,0,0,0,0,0,-8733⟩ d.nn
            (plus (plus (plus (plus (times 276 d.h8) (times 214 d.h10)) (times 20 d.h14)) (plus (times 126 d.z3) (times 191 d.z4))) (plus (plus (plus (times 96 d.hbad) (times 82 ldiscOdd)) (times 20 ldisc)) (plus (times 92 lsPos) (times 30 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
            (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl
  · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-2547⟩ d.nn
      (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (plus (times 56 d.h12) (times 24 d.z3))) (plus (plus (times 49 d.z4) (times 24 d.hbad)) (times 28 ldiscOdd))) (by decide) rfl
  · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
    · exact reject ⟨0,0,0,0,-100,0,-168,0,0,0,0,0,0,0,0,-4039⟩ d.nn
        (plus (plus (plus (plus (times 132 d.h8) (times 84 d.h10)) (times 84 d.h12)) (plus (times 252 d.h14) (times 84 d.z2))) (plus (plus (plus (times 193 d.z4) (times 56 d.z5)) (times 104 d.hbad)) (plus (times 168 ldiscOdd) (times 92 lLcost)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-4,0,-56,0,0,0,0,0,-5,0,0,-607⟩ d.nn
        (plus (plus (plus (plus (times 12 d.h8) (times 3 d.h10)) (times 3 d.h12)) (plus (times 14 d.h14) (times 3 d.z2))) (plus (plus (times 15 d.z4) (times 8 d.hbad)) (plus (times 6 ldiscOdd) (times 16 lLcost)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-72,0,-336,0,0,0,0,0,0,0,0,-4121⟩ d.nn
        (plus (plus (plus (plus (times 84 d.h8) (times 42 d.h10)) (times 42 d.h12)) (plus (times 84 d.h14) (times 42 d.z2))) (plus (plus (plus (times 90 d.z3) (times 91 d.z4)) (times 48 d.hbad)) (plus (times 42 ldiscOdd) (times 42 lLcost)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-19,-14,-56,0,0,0,0,0,-7,0,0,-625⟩ d.nn
        (plus (plus (plus (times 14 d.h10) (times 7 d.h14)) d.z3) (plus (plus (times 14 d.z4) (times 8 d.hbad)) (times 14 lLcost))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7650000 in
lemma Cell6.close {y : Point} (d : Cell6 y) : False := by
  rcases d.udisc with ldisc|ldisc
  · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
    · exact reject ⟨0,0,0,0,-24,0,-252,0,0,0,0,0,0,0,0,-9314⟩ d.nn
        (plus (plus (plus (plus (times 336 d.h8) (times 693 d.h10)) (times 378 d.h12)) (plus (times 138 d.z3) (times 301 d.z4))) (plus (plus (times 84 d.z5) (times 156 d.hbad)) (plus (times 189 ldisc) (times 63 ldiscOdd)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,0,0,-512,0,0,0,0,0,0,0,0,-8629⟩ d.nn
        (plus (plus (plus (plus (times 40 d.h5) (times 276 d.h8)) (times 384 d.h10)) (plus (times 240 d.h12) (times 12 d.z0))) (plus (plus (plus (times 191 d.z4) (times 16 d.z5)) (times 96 d.hbad)) (plus (times 24 ldisc) (times 96 ldiscOdd)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-150,0,-252,0,0,0,0,0,0,0,0,-8999⟩ d.nn
        (plus (plus (plus (plus (times 336 d.h8) (times 504 d.h10)) (times 252 d.h12)) (plus (times 126 d.h14) (times 138 d.z3))) (plus (plus (plus (times 301 d.z4) (times 84 d.z5)) (times 156 d.hbad)) (plus (times 126 ldisc) (times 126 ldiscOdd)))) (by decide) rfl
  · rcases d.udiscB3 with ldiscB3|ldiscB3
    · rcases d.uDbHi with lDbHi|lDbHi|lDbHi|lDbHi|lDbHi|lDbHi
      · exact reject ⟨0,0,0,0,0,0,-780,0,0,0,0,0,0,0,0,-16103⟩ d.nn
          (plus (plus (plus (plus (times 720 d.h8) (times 252 d.h10)) (times 208 d.h12)) (plus (plus (times 668 d.h14) (times 208 d.z2)) (times 585 d.z4))) (plus (plus (plus (times 132 d.z5) (times 300 d.hbad)) (times 460 ldisc)) (plus (times 416 ldiscB3) (times 108 lDbHi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-12,-8,-28,0,0,0,0,0,-2,0,0,-369⟩ d.nn
          (plus (plus (plus (times 4 d.h5) (times 10 d.h10)) (plus (times 2 d.h12) (times 4 d.h14))) (plus (plus (times 2 d.z2) (times 7 d.z4)) (plus (times 4 d.hbad) (times 12 lDbHi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-123,0,0,0,0,0,0,0,0,-1583⟩ d.nn
          (plus (plus (plus (plus (times 45 d.h8) (times 36 d.h10)) (times 22 d.h12)) (plus (plus (times 80 d.h14) (times 22 d.z2)) (times 72 d.z4))) (plus (plus (plus (times 15 d.z5) (times 39 d.hbad)) (times 58 ldisc)) (plus (times 44 ldiscB3) (times 27 lDbHi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-480,0,0,0,0,0,0,0,0,-9667⟩ d.nn
          (plus (plus (plus (plus (times 396 d.h8) (times 216 d.h10)) (times 164 d.h12)) (plus (plus (times 544 d.h14) (times 164 d.z2)) (times 453 d.z4))) (plus (plus (plus (times 120 d.z5) (times 240 d.hbad)) (times 380 ldisc)) (plus (times 328 ldiscB3) (times 72 lDbHi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-108,0,-504,0,0,0,0,0,0,0,0,-5135⟩ d.nn
          (plus (plus (plus (times 84 d.h8) (times 84 d.h10)) (plus (times 84 d.h14) (times 96 d.z3))) (plus (plus (times 133 d.z4) (times 72 d.hbad)) (plus (times 84 ldisc) (times 84 lDbHi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-300,0,0,0,0,0,0,0,0,-1909⟩ d.nn
          (plus (plus (plus (plus (times 18 d.h10) (times 62 d.h12)) (times 142 d.h14)) (plus (plus (times 62 d.z2) (times 162 d.z3)) (times 105 d.z4))) (plus (plus (plus (times 12 d.z5) (times 60 d.hbad)) (times 80 ldisc)) (plus (times 34 ldiscB3) (times 90 lDbHi)))) (by decide) rfl
    · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
      · rcases d.uDbHi with lDbHi|lDbHi|lDbHi|lDbHi|lDbHi|lDbHi
        · exact reject ⟨0,0,0,0,0,0,-780,0,0,0,0,0,0,0,0,-15895⟩ d.nn
            (plus (plus (plus (plus (times 720 d.h8) (times 668 d.h10)) (times 252 d.h14)) (plus (times 585 d.z4) (times 132 d.z5))) (plus (plus (plus (times 300 d.hbad) (times 252 ldisc)) (times 208 ldiscB3)) (plus (times 208 ldiscOdd) (times 108 lDbHi)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-12,-9,-28,0,0,0,0,0,-2,0,0,-359⟩ d.nn
            (plus (plus (plus (times 4 d.h5) (times 12 d.h10)) (plus (times 2 d.h14) (times 7 d.z4))) (plus (plus (times 4 d.hbad) ldiscB3) (times 12 lDbHi))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-123,0,0,0,0,0,0,0,0,-1561⟩ d.nn
            (plus (plus (plus (plus (times 45 d.h8) (times 80 d.h10)) (times 36 d.h14)) (plus (times 72 d.z4) (times 15 d.z5))) (plus (plus (plus (times 39 d.hbad) (times 36 ldisc)) (times 22 ldiscB3)) (plus (times 22 ldiscOdd) (times 27 lDbHi)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-480,0,0,0,0,0,0,0,0,-9503⟩ d.nn
            (plus (plus (plus (plus (times 396 d.h8) (times 544 d.h10)) (times 216 d.h14)) (plus (times 453 d.z4) (times 120 d.z5))) (plus (plus (plus (times 240 d.hbad) (times 216 ldisc)) (times 164 ldiscB3)) (plus (times 164 ldiscOdd) (times 72 lDbHi)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-504,0,0,0,0,0,0,0,0,-5561⟩ d.nn
            (plus (plus (plus (plus (times 156 d.h8) (times 120 d.h10)) (times 48 d.h14)) (plus (times 24 d.z3) (times 139 d.z4))) (plus (plus (plus (times 72 d.hbad) (times 48 ldisc)) (times 36 ldiscB3)) (plus (times 36 ldiscOdd) (times 48 lDbHi)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-168,0,0,0,0,0,0,0,0,-1089⟩ d.nn
            (plus (plus (plus (plus (times 12 d.h8) (times 32 d.h10)) (times 24 d.h14)) (plus (times 48 d.z3) (times 43 d.z4))) (plus (plus (plus (times 24 d.hbad) (times 24 ldisc)) (times 16 ldiscB3)) (plus (times 4 ldiscOdd) (times 36 lDbHi)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-1016,0,0,0,0,0,0,0,0,-15853⟩ d.nn
          (plus (plus (plus (plus (times 112 d.h5) (times 492 d.h8)) (times 636 d.h10)) (plus (times 408 d.h12) (times 24 d.h14))) (plus (plus (plus (times 335 d.z4) (times 16 d.z5)) (times 168 d.hbad)) (plus (times 24 ldisc) (times 204 ldiscOdd)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-372,0,-2016,0,0,0,0,0,0,0,0,-35125⟩ d.nn
          (plus (plus (plus (plus (times 1428 d.h8) (times 756 d.h10)) (times 756 d.h14)) (plus (times 60 d.z3) (times 1043 d.z4))) (plus (plus (times 168 d.z5) (times 528 d.hbad)) (plus (times 252 ldiscB3) (times 756 ldiscOdd)))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16650000 in
lemma Cell1.close {y : Point} (d : Cell1 y) : False := by
  rcases d.udiscB3 with ldiscB3|ldiscB3
  · rcases d.udisc with ldisc|ldisc
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,-10,0,-70,0,0,0,0,0,0,0,0,-402⟩ d.nn
          (plus (plus (plus (plus (times 20 d.h5) (times 5 d.h8)) (times 43 d.h9)) (plus (times 40 d.h10) (times 20 d.h12))) (plus (plus (times 5 d.z0) (times 10 d.hbad)) (plus (times 10 ldisc) (times 20 lgap_x)))) (by decide) rfl
      · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
        · rcases d.ulin7 with llin7|llin7|llin7|llin7
          · exact reject ⟨0,0,0,0,0,0,-630,0,0,0,0,0,0,0,0,-4049⟩ d.nn
              (plus (plus (plus (plus (times 240 d.h8) (times 426 d.h9)) (times 365 d.h10)) (plus (times 210 d.h12) (times 10 d.z3))) (plus (plus (plus (times 90 d.hbad) (times 30 ldiscB3)) (times 105 ldisc)) (plus (times 25 ldiscOdd) (times 50 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-84,0,0,0,0,0,0,0,0,-987⟩ d.nn
              (plus (plus (plus (plus (times 50 d.h8) (times 94 d.h9)) (times 77 d.h10)) (plus (times 42 d.h12) (times 20 d.hbad))) (plus (plus (times 21 ldisc) (times 6 lgap_x)) (plus (times 7 ldiscOdd) (times 28 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-84,0,0,0,0,0,0,0,0,-959⟩ d.nn
              (plus (plus (plus (plus (times 78 d.h8) (times 94 d.h9)) (times 77 d.h10)) (plus (times 42 d.h12) (times 20 d.hbad))) (plus (plus (times 21 ldisc) (times 6 lgap_x)) (plus (times 7 ldiscOdd) (times 28 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-930,0,0,0,0,0,0,0,0,-7637⟩ d.nn
              (plus (plus (plus (plus (times 500 d.h8) (times 888 d.h9)) (times 665 d.h10)) (plus (times 410 d.h12) (times 190 d.hbad))) (plus (plus (plus (times 130 ldiscB3) (times 205 ldisc)) (times 190 lgap_x)) (plus (times 25 ldiscOdd) (times 50 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-10,0,-210,0,0,0,0,0,0,0,0,-1484⟩ d.nn
            (plus (plus (plus (times 75 d.h8) (times 141 d.h9)) (plus (times 105 d.h10) (times 70 d.h12))) (plus (plus (times 30 d.hbad) (times 30 lgap_x)) (times 35 ldiscOdd))) (by decide) rfl
        · rcases d.ulin7 with llin7|llin7|llin7|llin7
          · exact reject ⟨0,0,0,0,-5,0,-84,0,0,0,0,0,0,0,0,-529⟩ d.nn
              (plus (plus (plus (plus (times 33 d.h8) (times 57 d.h9)) (times 39 d.h10)) (plus (times 22 d.h12) (times 6 d.h14))) (plus (plus (plus (times 12 d.hbad) (times 5 ldiscB3)) (times 11 ldisc)) (plus (times 6 ldiscOdd) (times 6 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-15,0,-42,0,0,0,0,0,0,0,0,-476⟩ d.nn
              (plus (plus (plus (plus (times 25 d.h8) (times 47 d.h9)) (times 28 d.h10)) (plus (times 14 d.h12) (times 7 d.h14))) (plus (plus (plus (times 10 d.hbad) (times 7 ldisc)) (times 3 lgap_x)) (plus (times 7 ldiscOdd) (times 14 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-15,0,-42,0,0,0,0,0,0,0,0,-462⟩ d.nn
              (plus (plus (plus (plus (times 39 d.h8) (times 47 d.h9)) (times 28 d.h10)) (plus (times 14 d.h12) (times 7 d.h14))) (plus (plus (plus (times 10 d.hbad) (times 7 ldisc)) (times 3 lgap_x)) (plus (times 7 ldiscOdd) (times 14 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-135,0,0,0,0,0,0,0,0,-1013⟩ d.nn
              (plus (plus (plus (plus (times 65 d.h8) (times 117 d.h9)) (times 80 d.h10)) (plus (plus (times 50 d.h12) (times 5 d.h14)) (times 25 d.hbad))) (plus (plus (plus (times 20 ldiscB3) (times 25 ldisc)) (times 25 lgap_x)) (plus (times 5 ldiscOdd) (times 5 llin7)))) (by decide) rfl
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,-27,0,-105,0,0,0,0,0,0,0,0,-433⟩ d.nn
          (plus (plus (plus (plus (times 33 d.h5) (times 63 d.h9)) (times 18 d.h10)) (plus (times 5 d.h12) (times 28 d.h14))) (plus (plus (plus (times 5 d.z2) (times 15 d.hbad)) (times 10 ldiscB3)) (plus (times 23 ldisc) (times 36 lgap_x)))) (by decide) rfl
      · rcases d.ulin7 with llin7|llin7|llin7|llin7
        · exact reject ⟨0,0,0,0,0,0,-105,0,0,0,0,0,0,0,0,-401⟩ d.nn
            (plus (plus (plus (plus (times 30 d.h8) (times 69 d.h9)) (times 15 d.h10)) (plus (plus (times 10 d.h12) (times 35 d.h14)) (times 10 d.z2))) (plus (plus (plus (times 15 d.z3) (times 15 d.hbad)) (times 20 ldiscB3)) (plus (times 25 ldisc) (times 15 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-65,0,0,0,0,0,0,0,0,0,0,-824⟩ d.nn
            (plus (plus (plus (times 35 d.h8) (times 91 d.h9)) (plus (times 35 d.h10) (times 35 d.h14))) (plus (plus (times 15 d.z3) (times 20 d.hbad)) (plus (times 35 ldisc) (times 70 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-10,0,-30,0,0,0,0,0,0,0,0,-363⟩ d.nn
            (plus (plus (plus (plus (times 45 d.h8) (times 47 d.h9)) (times 10 d.h10)) (plus (times 5 d.h12) (times 20 d.h14))) (plus (plus (plus (times 5 d.z2) (times 10 d.hbad)) (times 10 ldiscB3)) (plus (times 15 ldisc) (times 20 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-60,0,0,0,0,0,0,0,0,-487⟩ d.nn
            (plus (plus (plus (plus (times 55 d.h8) (times 93 d.h9)) (times 10 d.h10)) (plus (plus (times 15 d.h12) (times 40 d.h14)) (times 15 d.z2))) (plus (plus (plus (times 20 d.hbad) (times 30 ldiscB3)) (times 25 ldisc)) (plus (times 20 lgap_x) (times 10 llin7)))) (by decide) rfl
  · rcases d.udisc with ldisc|ldisc
    · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,-35,0,-385,0,0,0,0,0,0,0,0,-2346⟩ d.nn
            (plus (plus (plus (plus (times 95 d.h5) (times 65 d.h8)) (times 244 d.h9)) (plus (times 220 d.h10) (times 120 d.h12))) (plus (plus (times 55 d.hbad) (times 60 ldisc)) (plus (times 20 ldiscOdd) (times 80 lgap_x)))) (by decide) rfl
        · rcases d.ulin7 with llin7|llin7|llin7|llin7
          · exact reject ⟨0,0,0,0,0,0,-210,0,0,0,0,0,0,0,0,-1264⟩ d.nn
              (plus (plus (plus (plus (times 75 d.h8) (times 141 d.h9)) (times 120 d.h10)) (plus (times 60 d.h12) (times 10 d.z3))) (plus (plus (plus (times 30 d.hbad) (times 5 ldiscB3)) (times 30 ldisc)) (plus (times 15 ldiscOdd) (times 20 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-84,0,0,0,0,0,0,0,0,-987⟩ d.nn
              (plus (plus (plus (plus (times 50 d.h8) (times 94 d.h9)) (times 77 d.h10)) (plus (times 42 d.h12) (times 20 d.hbad))) (plus (plus (times 21 ldisc) (times 7 ldiscOdd)) (plus (times 6 lgap_x) (times 28 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-16,0,-84,0,0,0,0,0,0,0,0,-959⟩ d.nn
              (plus (plus (plus (plus (times 78 d.h8) (times 94 d.h9)) (times 77 d.h10)) (plus (times 42 d.h12) (times 20 d.hbad))) (plus (plus (times 21 ldisc) (times 7 ldiscOdd)) (plus (times 6 lgap_x) (times 28 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-26,0,-42,0,0,0,0,0,0,0,0,-777⟩ d.nn
              (plus (plus (plus (plus (times 62 d.h8) (times 102 d.h9)) (times 77 d.h10)) (plus (times 42 d.h12) (times 22 d.hbad))) (plus (plus (times 21 ldisc) (times 7 ldiscOdd)) (plus (times 22 lgap_x) (times 14 llin7)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,0,0,0,-1918⟩ d.nn
            (plus (plus (plus (plus (times 50 d.h5) (times 95 d.h8)) (times 187 d.h9)) (plus (times 160 d.h10) (times 100 d.h12))) (plus (plus (plus (times 5 d.z0) (times 40 d.hbad)) (times 10 ldisc)) (plus (times 40 ldiscOdd) (times 20 lgap_x)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-10,0,-210,0,0,0,0,0,0,0,0,-1484⟩ d.nn
            (plus (plus (plus (times 75 d.h8) (times 141 d.h9)) (plus (times 105 d.h10) (times 70 d.h12))) (plus (plus (times 30 d.hbad) (times 35 ldiscOdd)) (times 30 lgap_x))) (by decide) rfl
      · rcases d.ulin7 with llin7|llin7|llin7|llin7
        · exact reject ⟨0,0,0,0,-10,0,-84,0,0,0,0,0,0,0,0,-439⟩ d.nn
            (plus (plus (plus (plus (times 33 d.h8) (times 57 d.h9)) (times 19 d.h10)) (plus (times 2 d.h12) (times 16 d.h14))) (plus (plus (plus (times 12 d.hbad) (times 5 ldiscB3)) ldisc) (plus (times 16 ldiscOdd) (times 6 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-60,0,-120,0,0,0,0,0,-15,0,0,-1877⟩ d.nn
            (plus (plus (plus (plus (times 100 d.h8) (times 188 d.h9)) (times 100 d.h10)) (plus (times 50 d.h12) (times 40 d.h14))) (plus (plus (times 40 d.hbad) (times 25 ldisc)) (plus (times 25 ldiscOdd) (times 80 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-15,0,-45,0,0,0,0,0,0,0,0,-510⟩ d.nn
            (plus (plus (plus (plus (times 3 d.h5) (times 45 d.h8)) (times 52 d.h9)) (plus (times 32 d.h10) (times 16 d.h12))) (plus (plus (plus (times 8 d.h14) (times 11 d.hbad)) (times 8 ldisc)) (plus (times 8 ldiscOdd) (times 16 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-15,0,-13,0,0,0,0,0,0,0,0,-358⟩ d.nn
            (plus (plus (plus (plus (times 11 d.h5) (times 37 d.h8)) (times 52 d.h9)) (plus (times 32 d.h10) (times 16 d.h12))) (plus (plus (plus (times 8 d.h14) (times 11 d.hbad)) (times 8 ldisc)) (plus (times 8 ldiscOdd) (times 8 llin7)))) (by decide) rfl
    · rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,-27,0,-105,0,0,0,0,0,0,0,0,-428⟩ d.nn
            (plus (plus (plus (plus (times 33 d.h5) (times 63 d.h9)) (times 28 d.h10)) (plus (times 18 d.h14) (times 15 d.hbad))) (plus (plus (times 5 ldiscB3) (times 18 ldisc)) (plus (times 5 ldiscOdd) (times 36 lgap_x)))) (by decide) rfl
        · rcases d.ulin7 with llin7|llin7|llin7|llin7
          · exact reject ⟨0,0,0,0,0,0,-105,0,0,0,0,0,0,0,0,-391⟩ d.nn
              (plus (plus (plus (plus (times 30 d.h8) (times 69 d.h9)) (times 35 d.h10)) (plus (times 15 d.h14) (times 15 d.z3))) (plus (plus (plus (times 15 d.hbad) (times 10 ldiscB3)) (times 15 ldisc)) (plus (times 10 ldiscOdd) (times 15 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-10,0,-30,0,0,0,0,0,0,0,0,-378⟩ d.nn
              (plus (plus (plus (plus (times 25 d.h8) (times 47 d.h9)) (times 20 d.h10)) (plus (times 10 d.h14) (times 10 d.hbad))) (plus (plus (times 5 ldiscB3) (times 10 ldisc)) (plus (times 5 ldiscOdd) (times 20 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-10,0,-30,0,0,0,0,0,0,0,0,-358⟩ d.nn
              (plus (plus (plus (plus (times 45 d.h8) (times 47 d.h9)) (times 20 d.h10)) (plus (times 10 d.h14) (times 10 d.hbad))) (plus (plus (times 5 ldiscB3) (times 10 ldisc)) (plus (times 5 ldiscOdd) (times 20 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-60,0,0,0,0,0,0,0,0,-472⟩ d.nn
              (plus (plus (plus (plus (times 55 d.h8) (times 93 d.h9)) (times 40 d.h10)) (plus (times 10 d.h14) (times 20 d.hbad))) (plus (plus (plus (times 15 ldiscB3) (times 10 ldisc)) (times 15 ldiscOdd)) (plus (times 20 lgap_x) (times 10 llin7)))) (by decide) rfl
      · rcases d.ugap_x with lgap_x|lgap_x
        · exact reject ⟨0,0,0,0,0,0,-490,0,0,0,0,0,0,0,0,-3404⟩ d.nn
            (plus (plus (plus (plus (times 80 d.h5) (times 185 d.h8)) (times 331 d.h9)) (plus (times 265 d.h10) (times 170 d.h12))) (plus (plus (plus (times 10 d.h14) (times 70 d.hbad)) (times 10 ldisc)) (plus (times 85 ldiscOdd) (times 20 lgap_x)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-10,0,-210,0,0,0,0,0,0,0,0,-1484⟩ d.nn
            (plus (plus (plus (times 75 d.h8) (times 141 d.h9)) (plus (times 105 d.h10) (times 70 d.h12))) (plus (plus (times 30 d.hbad) (times 35 ldiscOdd)) (times 30 lgap_x))) (by decide) rfl
      · rcases d.ulin7 with llin7|llin7|llin7|llin7
        · exact reject ⟨0,0,0,0,-10,0,-84,0,0,0,0,0,0,0,0,-432⟩ d.nn
            (plus (plus (plus (plus (times 33 d.h8) (times 57 d.h9)) (times 16 d.h10)) (plus d.h12 (times 18 d.h14))) (plus (plus (plus d.z2 (times 12 d.hbad)) (times 5 ldiscB3)) (plus (times 17 ldiscOdd) (times 6 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-30,0,-60,0,0,0,-15,0,0,0,0,-881⟩ d.nn
            (plus (plus (plus (plus (times 50 d.h8) (times 94 d.h9)) (times 35 d.h10)) (plus (times 20 d.h12) (times 30 d.h14))) (plus (plus (times 5 d.z2) (times 20 d.hbad)) (plus (times 25 ldiscOdd) (times 40 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-15,0,-45,0,0,0,0,0,0,0,0,-454⟩ d.nn
            (plus (plus (plus (plus (times 3 d.h5) (times 45 d.h8)) (times 52 d.h9)) (plus (times 8 d.h10) (times 8 d.h12))) (plus (plus (plus (times 24 d.h14) (times 8 d.z2)) (times 11 d.hbad)) (plus (times 16 ldiscOdd) (times 16 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-65,0,-275,0,0,0,0,0,0,0,0,-2386⟩ d.nn
            (plus (plus (plus (plus (times 85 d.h5) (times 275 d.h8)) (times 404 d.h9)) (plus (times 120 d.h10) (times 120 d.h14))) (plus (plus (times 85 d.hbad) (times 40 ldiscB3)) (plus (times 120 ldiscOdd) (times 40 llin7)))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 13050000 in
lemma Cell2.close {y : Point} (d : Cell2 y) : False := by
  rcases d.udiscOdd with ldiscOdd|ldiscOdd|ldiscOdd
  · rcases d.udisc with ldisc|ldisc
    · rcases d.ulin7 with llin7|llin7|llin7|llin7
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,-6,0,-126,0,0,0,0,0,0,0,0,-657⟩ d.nn
            (plus (plus (plus (plus (times 32 d.h8) (times 82 d.h9)) (times 77 d.h10)) (plus (times 42 d.h12) (times 18 d.hbad))) (plus (plus (times 7 ldiscOdd) (times 21 ldisc)) (plus (times 14 llin7) (times 10 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-8,0,-168,0,0,0,0,0,0,0,0,-1007⟩ d.nn
            (plus (plus (plus (plus (times 56 d.h8) (times 112 d.h9)) (times 77 d.h10)) (plus (times 42 d.h12) (times 10 d.z3))) (plus (plus (times 24 d.hbad) (times 7 ldiscOdd)) (plus (times 21 ldisc) (times 28 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-60,0,-280,0,0,0,0,0,0,0,0,-1753⟩ d.nn
            (plus (plus (plus (times 70 d.h8) (times 182 d.h9)) (plus (times 140 d.h10) (times 70 d.h12))) (plus (plus (times 75 d.z3) (times 40 d.hbad)) (plus (times 35 ldisc) (times 35 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-95,-70,-280,0,0,0,0,0,-35,0,0,-1347⟩ d.nn
            (plus (plus (plus (times 168 d.h9) (times 70 d.h10)) (times 35 d.h14)) (plus (plus (times 5 d.z3) (times 40 d.hbad)) (times 70 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-80,0,-420,0,0,0,0,0,0,0,0,-5079⟩ d.nn
          (plus (plus (plus (plus (times 280 d.h8) (times 476 d.h9)) (times 385 d.h10)) (plus (times 210 d.h12) (times 30 d.z3))) (plus (plus (times 100 d.hbad) (times 35 ldiscOdd)) (plus (times 105 ldisc) (times 140 llin7)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-80,0,-420,0,0,0,0,0,0,0,0,-4939⟩ d.nn
          (plus (plus (plus (plus (times 420 d.h8) (times 476 d.h9)) (times 385 d.h10)) (plus (times 210 d.h12) (times 30 d.z3))) (plus (plus (times 100 d.hbad) (times 35 ldiscOdd)) (plus (times 105 ldisc) (times 140 llin7)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-130,0,-210,0,0,0,0,0,0,0,0,-4413⟩ d.nn
          (plus (plus (plus (plus (times 420 d.h8) (times 532 d.h9)) (times 385 d.h10)) (plus (times 210 d.h12) (times 110 d.z3))) (plus (plus (times 110 d.hbad) (times 35 ldiscOdd)) (plus (times 105 ldisc) (times 70 llin7)))) (by decide) rfl
    · rcases d.usPos with lsPos|lsPos
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · rcases d.ulin7 with llin7|llin7|llin7|llin7
          · exact reject ⟨0,0,0,0,0,0,-63,0,0,0,0,0,0,0,0,-72⟩ d.nn
              (plus (plus (plus (plus (times 16 d.h8) (times 41 d.h9)) (times 25 d.h10)) (plus (plus (times 3 d.h12) (times 3 d.h14)) (times 3 d.z2))) (plus (plus (plus (times 9 d.hbad) (times 14 ldiscOdd)) (times 18 lsPos)) (plus (times 5 lLcost) (times 7 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-30,0,0,0,0,0,0,0,0,-413⟩ d.nn
              (plus (plus (plus (plus (times 25 d.h8) (times 47 d.h9)) (times 10 d.h10)) (plus (times 15 d.h12) (times 20 d.h14))) (plus (plus (plus (times 15 d.z2) (times 10 d.hbad)) (times 10 ldiscOdd)) (plus (times 5 ldisc) (times 20 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-30,0,0,0,0,0,0,0,0,-393⟩ d.nn
              (plus (plus (plus (plus (times 45 d.h8) (times 47 d.h9)) (times 10 d.h10)) (plus (times 15 d.h12) (times 20 d.h14))) (plus (plus (plus (times 15 d.z2) (times 10 d.hbad)) (times 10 ldiscOdd)) (plus (times 5 ldisc) (times 20 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-15,0,0,0,0,0,0,0,0,-502⟩ d.nn
              (plus (plus (plus (plus (times 66 d.h8) (times 82 d.h9)) (times 13 d.h10)) (plus (plus (times 27 d.h12) (times 31 d.h14)) (times 27 d.z2))) (plus (plus (plus (times 17 d.z3) (times 17 d.hbad)) (times 18 ldiscOdd)) (plus (times 4 ldisc) (times 13 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-4,0,-42,0,0,0,0,0,0,0,0,-173⟩ d.nn
            (plus (plus (plus (plus (times 9 d.h8) (times 27 d.h9)) (times 6 d.h10)) (plus (times 3 d.h12) (times 8 d.h14))) (plus (plus (plus (times 3 d.z2) (times 6 d.hbad)) (times 2 ldiscOdd)) (plus (times 5 ldisc) (times 12 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-110,0,-350,0,0,0,0,0,0,0,0,-1633⟩ d.nn
            (plus (plus (plus (plus (times 35 d.h8) (times 217 d.h9)) (times 70 d.h10)) (plus (times 35 d.h12) (times 70 d.h14))) (plus (plus (plus (times 35 d.z2) (times 120 d.z3)) (times 50 d.hbad)) (plus (times 35 ldisc) (times 70 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-95,-70,-280,0,0,0,0,0,-35,0,0,-1347⟩ d.nn
            (plus (plus (plus (times 168 d.h9) (times 70 d.h10)) (times 35 d.h14)) (plus (plus (times 5 d.z3) (times 40 d.hbad)) (times 70 lLcost))) (by decide) rfl
      · rcases d.ulin7 with llin7|llin7|llin7|llin7
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,0,0,-315,0,0,0,0,0,0,0,0,-1573⟩ d.nn
              (plus (plus (plus (plus (times 115 d.h8) (times 212 d.h9)) (times 105 d.h10)) (plus (times 25 d.h14) (times 45 d.hbad))) (plus (plus (plus (times 40 ldiscOdd) (times 25 ldisc)) (times 40 lsPos)) (plus (times 25 llin7) (times 5 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-420,0,0,0,0,0,0,0,0,-2216⟩ d.nn
              (plus (plus (plus (plus (times 160 d.h8) (times 284 d.h9)) (times 115 d.h10)) (plus (times 25 d.h14) (times 35 d.z3))) (plus (plus (plus (times 60 d.hbad) (times 45 ldiscOdd)) (times 25 ldisc)) (plus (times 45 lsPos) (times 50 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-1680,0,0,0,0,0,0,0,0,-9704⟩ d.nn
              (plus (plus (plus (plus (times 690 d.h8) (times 1146 d.h9)) (times 535 d.h10)) (plus (times 50 d.h14) (times 315 d.z3))) (plus (plus (plus (times 240 d.hbad) (times 205 ldiscOdd)) (times 50 ldisc)) (plus (times 230 lsPos) (times 75 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-95,-70,-280,0,0,0,0,0,-35,0,0,-1347⟩ d.nn
              (plus (plus (plus (times 168 d.h9) (times 70 d.h10)) (times 35 d.h14)) (plus (plus (times 5 d.z3) (times 40 d.hbad)) (times 70 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-390,0,0,0,0,0,0,0,0,-2962⟩ d.nn
            (plus (plus (plus (plus (times 220 d.h8) (times 338 d.h9)) (times 155 d.h10)) (plus (times 25 d.h14) (times 45 d.z3))) (plus (plus (plus (times 70 d.hbad) (times 65 ldiscOdd)) (times 25 ldisc)) (plus (times 65 lsPos) (times 50 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-390,0,0,0,0,0,0,0,0,-2912⟩ d.nn
            (plus (plus (plus (plus (times 270 d.h8) (times 338 d.h9)) (times 155 d.h10)) (plus (times 25 d.h14) (times 45 d.z3))) (plus (plus (plus (times 70 d.hbad) (times 65 ldiscOdd)) (times 25 ldisc)) (plus (times 65 lsPos) (times 50 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-465,0,0,0,0,0,0,0,0,-3637⟩ d.nn
            (plus (plus (plus (plus (times 345 d.h8) (times 463 d.h9)) (times 205 d.h10)) (plus (times 25 d.h14) (times 95 d.z3))) (plus (plus (plus (times 95 d.hbad) (times 90 ldiscOdd)) (times 25 ldisc)) (plus (times 90 lsPos) (times 25 llin7)))) (by decide) rfl
  · exact reject ⟨0,0,0,0,-10,0,-210,0,0,0,0,0,0,0,0,-1628⟩ d.nn
      (plus (plus (plus (times 105 d.h8) (times 147 d.h9)) (plus (times 105 d.h10) (times 70 d.h12))) (plus (plus (times 30 d.z3) (times 30 d.hbad)) (times 35 ldiscOdd))) (by decide) rfl
  · rcases d.ulin7 with llin7|llin7|llin7|llin7
    · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
      · exact reject ⟨0,0,0,0,-10,0,-63,0,0,0,0,0,0,0,0,-262⟩ d.nn
          (plus (plus (plus (plus (times 16 d.h8) (times 41 d.h9)) (times 7 d.h10)) (plus (times 7 d.h12) (times 21 d.h14))) (plus (plus (plus (times 7 d.z2) (times 9 d.hbad)) (times 14 ldiscOdd)) (plus (times 7 llin7) (times 5 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-11,0,-84,0,0,0,0,0,0,0,0,-437⟩ d.nn
          (plus (plus (plus (plus (times 28 d.h8) (times 56 d.h9)) (times 7 d.h10)) (plus (times 7 d.h12) (times 21 d.h14))) (plus (plus (plus (times 7 d.z2) (times 5 d.z3)) (times 12 d.hbad)) (plus (times 14 ldiscOdd) (times 14 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-30,0,-175,0,0,0,0,0,0,0,0,-914⟩ d.nn
          (plus (plus (plus (plus (times 55 d.h8) (times 116 d.h9)) (times 20 d.h10)) (plus (times 20 d.h12) (times 55 d.h14))) (plus (plus (plus (times 20 d.z2) (times 25 d.hbad)) (times 35 ldiscOdd)) (plus (times 15 llin7) (times 5 lLcost)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-95,-70,-280,0,0,0,0,0,-35,0,0,-1347⟩ d.nn
          (plus (plus (plus (times 168 d.h9) (times 70 d.h10)) (times 35 d.h14)) (plus (plus (times 5 d.z3) (times 40 d.hbad)) (times 70 lLcost))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-75,0,-210,0,0,0,0,0,0,0,0,-2207⟩ d.nn
        (plus (plus (plus (plus (times 140 d.h8) (times 238 d.h9)) (times 35 d.h10)) (plus (times 35 d.h12) (times 105 d.h14))) (plus (plus (plus (times 35 d.z2) (times 15 d.z3)) (times 50 d.hbad)) (plus (times 70 ldiscOdd) (times 70 llin7)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-75,0,-210,0,0,0,0,0,0,0,0,-2137⟩ d.nn
        (plus (plus (plus (plus (times 210 d.h8) (times 238 d.h9)) (times 35 d.h10)) (plus (times 35 d.h12) (times 105 d.h14))) (plus (plus (plus (times 35 d.z2) (times 15 d.z3)) (times 50 d.hbad)) (plus (times 70 ldiscOdd) (times 70 llin7)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-100,0,-105,0,0,0,0,0,0,0,0,-1874⟩ d.nn
        (plus (plus (plus (plus (times 210 d.h8) (times 266 d.h9)) (times 35 d.h10)) (plus (times 35 d.h12) (times 105 d.h14))) (plus (plus (plus (times 35 d.z2) (times 55 d.z3)) (times 55 d.hbad)) (plus (times 70 ldiscOdd) (times 35 llin7)))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 27900000 in
lemma Cell0.close {y : Point} (d : Cell0 y) : False := by
  rcases d.uvR with lvR|lvR|lvR|lvR
  · rcases d.utight with ltight|ltight
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,-10,0,0,-307⟩ d.nn
          (plus (plus (plus (plus (times 20 d.h5) (times 5 d.h8)) (times 43 d.h9)) (plus (times 30 d.h10) (times 20 d.h12))) (plus (plus (plus (times 10 d.h14) (times 10 d.hbad)) (times 5 lvR)) (plus (times 10 ltight) (times 20 lgap_x)))) (by decide) rfl
      · rcases d.uI with lI|lI|lI|lI|lI|lI|lI
        · exact reject ⟨0,0,0,0,-30,-5,-70,0,0,0,0,0,-20,0,0,-458⟩ d.nn
            (plus (plus (plus (times 42 d.h9) (times 5 d.h10)) (plus (times 20 d.h14) (times 10 d.z0))) (plus (plus (times 10 d.hbad) (times 10 lgap_x)) (times 25 lI))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-5,0,-70,0,0,0,0,0,-5,0,0,-346⟩ d.nn
            (plus (plus (plus (plus (times 10 d.h8) (times 44 d.h9)) (times 30 d.h10)) (plus (times 20 d.h12) (times 5 d.h14))) (plus (plus (times 10 d.hbad) (times 5 lvR)) (plus (times 5 lgap_x) (times 10 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,-10,0,0,-283⟩ d.nn
            (plus (plus (plus (plus (times 25 d.h8) (times 47 d.h9)) (times 30 d.h10)) (plus (times 20 d.h12) (times 10 d.h14))) (plus (plus (times 10 d.hbad) (times 5 lvR)) (plus (times 10 ltight) (times 20 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-770,0,0,0,0,0,-30,0,0,-3783⟩ d.nn
            (plus (plus (plus (plus (times 125 d.h8) (times 487 d.h9)) (times 390 d.h10)) (plus (times 260 d.h12) (times 30 d.h14))) (plus (plus (plus (times 110 d.hbad) (times 65 lvR)) (times 70 ltight)) (plus (times 140 lgap_x) (times 60 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,-10,0,0,-187⟩ d.nn
            (plus (plus (plus (plus (times 5 d.h8) (times 43 d.h9)) (times 30 d.h10)) (plus (times 20 d.h12) (times 10 d.h14))) (plus (plus (plus (times 10 d.hbad) (times 5 lvR)) (times 10 ltight)) (plus (times 20 lgap_x) (times 20 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-6,-4,-98,0,0,0,0,0,-10,0,0,-555⟩ d.nn
            (plus (plus (plus (times 21 d.h8) (times 63 d.h9)) (plus (times 34 d.h10) (times 20 d.h12))) (plus (plus (times 10 d.h14) (times 14 d.hbad)) (plus (times 5 lvR) (times 14 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,-6,-2,0,-155⟩ d.nn
            (plus (plus (plus (plus (times 11 d.h8) (times 19 d.h9)) (times 4 d.h10)) (plus (times 4 d.h12) (times 6 d.h14))) (plus (plus (times 2 d.h15) (times 4 d.hbad)) (plus lvR (times 6 lI)))) (by decide) rfl
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,0,0,-560,0,0,0,0,0,-50,0,0,-2891⟩ d.nn
          (plus (plus (plus (plus (times 130 d.h5) (times 115 d.h8)) (times 359 d.h9)) (plus (times 280 d.h10) (times 140 d.h12))) (plus (plus (plus (times 50 d.h14) (times 80 d.hbad)) (times 35 lvR)) (plus (times 70 ltight) (times 100 lgap_x)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,0,0,0,-423⟩ d.nn
          (plus (plus (plus (times 25 d.h8) (times 47 d.h9)) (plus (times 40 d.h10) (times 20 d.h12))) (plus (plus (times 10 d.hbad) (times 5 lvR)) (plus (times 10 ltight) (times 10 lgap_x)))) (by decide) rfl
  · rcases d.utight with ltight|ltight
    · rcases d.ugap_x with lgap_x|lgap_x
      · rcases d.ulin7 with llin7|llin7|llin7|llin7
        · exact reject ⟨0,0,0,0,-20,0,-140,0,0,0,0,0,-40,0,-5,-481⟩ d.nn
            (plus (plus (plus (plus (times 84 d.h9) (times 30 d.h10)) (times 20 d.h12)) (plus (times 40 d.h14) (times 20 d.hbad))) (plus (plus (times 5 lvR) (times 20 ltight)) (plus (times 40 lgap_x) (times 20 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-88,0,0,0,0,0,0,0,-104,0,-1,-1321⟩ d.nn
            (plus (plus (plus (plus (times 4 d.h5) (times 168 d.h9)) (times 6 d.h10)) (plus (times 4 d.h12) (times 104 d.h14))) (plus (plus (plus (times 40 d.hbad) lvR) (times 4 ltight)) (plus (times 68 lgap_x) (times 140 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-14,0,0,0,0,0,0,0,-16,0,0,-175⟩ d.nn
            (plus (plus (plus d.h5 (times 20 d.h8)) (plus (times 25 d.h9) (times 16 d.h14))) (plus (plus (times 6 d.hbad) (times 11 lgap_x)) (times 21 llin7))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-400,0,0,0,0,0,-120,0,-35,-1543⟩ d.nn
            (plus (plus (plus (plus (times 180 d.h5) (times 332 d.h9)) (times 210 d.h10)) (plus (times 140 d.h12) (times 120 d.h14))) (plus (plus (plus (times 80 d.hbad) (times 35 lvR)) (times 140 ltight)) (plus (times 200 lgap_x) (times 20 llin7)))) (by decide) rfl
      · rcases d.uI with lI|lI|lI|lI|lI|lI|lI
        · exact reject ⟨0,0,0,0,-140,-80,-280,0,0,0,0,0,-20,0,-5,-1897⟩ d.nn
            (plus (plus (plus (times 168 d.h9) (times 110 d.h10)) (plus (times 20 d.h12) (times 20 d.h14))) (plus (plus (times 40 d.hbad) (times 5 lvR)) (plus (times 40 lgap_x) (times 100 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-60,0,-840,0,0,0,0,0,-100,0,-55,-3211⟩ d.nn
            (plus (plus (plus (plus (times 504 d.h9) (times 330 d.h10)) (times 220 d.h12)) (plus (times 100 d.h14) (times 120 d.hbad))) (plus (plus (times 55 lvR) (times 20 ltight)) (plus (times 20 lgap_x) (times 200 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,-15,0,0,-159⟩ d.nn
            (plus (plus (plus (plus (times 20 d.h8) (times 46 d.h9)) (times 25 d.h10)) (plus (plus (times 20 d.h12) (times 15 d.h14)) (times 5 d.h15))) (plus (plus (plus (times 5 d.h16) (times 10 d.hbad)) (times 5 lvR)) (plus (times 15 ltight) (times 30 lI)))) (by decide) rfl
        · rcases d.ulin7 with llin7|llin7|llin7|llin7
          · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,-15,0,0,-183⟩ d.nn
              (plus (plus (plus (plus (times 42 d.h9) (times 25 d.h10)) (times 20 d.h12)) (plus (plus (times 15 d.h14) (times 5 d.h15)) (times 5 d.h16))) (plus (plus (plus (times 10 d.hbad) (times 5 lvR)) (times 5 ltight)) (plus (times 10 lI) (times 10 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-20,0,-20,0,0,0,0,0,-40,0,-5,-561⟩ d.nn
              (plus (plus (plus (times 84 d.h9) (times 30 d.h10)) (plus (times 20 d.h12) (times 40 d.h14))) (plus (plus (times 20 d.hbad) (times 5 lvR)) (plus (times 20 lI) (times 60 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-20,0,-20,0,0,0,0,0,-40,0,-5,-501⟩ d.nn
              (plus (plus (plus (plus (times 60 d.h8) (times 84 d.h9)) (times 30 d.h10)) (plus (times 20 d.h12) (times 40 d.h14))) (plus (plus (times 20 d.hbad) (times 5 lvR)) (plus (times 20 lI) (times 60 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-2420,0,0,0,0,0,-340,0,-245,-9173⟩ d.nn
              (plus (plus (plus (plus (times 1912 d.h9) (times 1470 d.h10)) (times 980 d.h12)) (plus (times 340 d.h14) (times 460 d.hbad))) (plus (plus (plus (times 245 lvR) (times 500 ltight)) (times 700 lgap_x)) (plus (times 480 lI) (times 100 llin7)))) (by decide) rfl
        · rcases d.ulin7 with llin7|llin7|llin7|llin7
          · rcases d.unewKs with lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs|lnewKs
            · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,-15,0,0,-249⟩ d.nn
                (plus (plus (plus (plus (times 20 d.h8) (times 46 d.h9)) (times 25 d.h10)) (plus (plus (times 20 d.h12) (times 30 d.h13)) (times 15 d.h14))) (plus (plus (plus (times 5 d.h15) (times 5 d.h16)) (times 10 d.hbad)) (plus (plus (times 5 lvR) (times 15 lgap_x)) (times 15 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-140,0,0,0,0,0,-10,0,0,-241⟩ d.nn
                (plus (plus (plus (plus (times 84 d.h9) (times 60 d.h10)) (times 60 d.h12)) (plus (plus (times 30 d.h13) (times 10 d.h14)) (times 30 d.h15))) (plus (plus (plus (times 30 d.h16) (times 20 d.hbad)) (times 15 lvR)) (plus (plus (times 60 lgap_x) (times 20 lI)) (times 15 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-140,0,0,0,0,0,-40,0,0,-226⟩ d.nn
                (plus (plus (plus (plus (times 84 d.h9) (times 30 d.h10)) (times 30 d.h12)) (plus (times 40 d.h14) (times 20 d.hbad))) (plus (plus (times 15 ltight) (times 45 lgap_x)) (plus (times 50 lI) (times 15 lnewKs)))) (by decide) rfl
            · rcases d.uvR4 with lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4|lvR4
              · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,-5,0,0,-734⟩ d.nn
                  (plus (plus (plus (plus (times 15 d.h8) (times 171 d.h9)) (times 120 d.h10)) (plus (plus (times 120 d.h12) (times 5 d.h14)) (times 45 d.h15))) (plus (plus (plus (times 45 d.h16) (times 40 d.hbad)) (times 105 lgap_x)) (plus (plus (times 40 lI) (times 45 lnewKs)) (times 15 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-2240,0,0,0,0,0,0,0,0,-8289⟩ d.nn
                  (plus (plus (plus (plus (times 610 d.h8) (times 1466 d.h9)) (times 1340 d.h10)) (plus (plus (times 910 d.h12) (times 220 d.h15)) (times 220 d.h16))) (plus (plus (plus (times 320 d.hbad) (times 55 lvR)) (times 120 lI)) (plus (plus (times 300 llin7) (times 165 lnewKs)) (times 180 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-980,0,0,0,0,0,0,0,0,-1967⟩ d.nn
                  (plus (plus (plus (plus (times 588 d.h9) (times 450 d.h10)) (times 450 d.h12)) (plus (plus (times 200 d.h15) (times 200 d.h16)) (times 140 d.hbad))) (plus (plus (plus (times 25 lvR) (times 380 lgap_x)) (times 160 lI)) (plus (plus (times 20 llin7) (times 125 lnewKs)) (times 50 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-490,0,0,0,0,0,-50,0,0,-1268⟩ d.nn
                  (plus (plus (plus (plus (times 15 d.h8) (times 297 d.h9)) (times 165 d.h10)) (plus (plus (times 180 d.h12) (times 50 d.h14)) (times 60 d.h15))) (plus (plus (plus (times 60 d.h16) (times 70 d.hbad)) (times 180 lgap_x)) (plus (plus (times 100 lI) (times 60 lnewKs)) (times 15 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,0,0,0,-1542⟩ d.nn
                  (plus (plus (plus (plus (times 100 d.h8) (times 188 d.h9)) (times 175 d.h10)) (plus (times 100 d.h12) (times 40 d.hbad))) (plus (plus (plus (times 25 ltight) (times 5 lgap_x)) (times 10 lI)) (plus (times 20 llin7) (times 25 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,0,0,0,-222⟩ d.nn
                  (plus (plus (plus (plus (times 5 d.h8) (times 43 d.h9)) (times 35 d.h10)) (plus (plus (times 30 d.h12) (times 10 d.h15)) (times 10 d.h16))) (plus (plus (plus (times 10 d.hbad) (times 5 ltight)) (times 25 lgap_x)) (plus (plus (times 10 lI) (times 5 lnewKs)) (times 5 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-25,0,-280,0,0,0,0,0,0,0,0,-1477⟩ d.nn
                  (plus (plus (plus (plus (times 100 d.h8) (times 188 d.h9)) (times 140 d.h10)) (plus (times 70 d.h12) (times 35 d.h14))) (plus (plus (times 40 d.hbad) (times 105 ltight)) (plus (times 40 lgap_x) (times 35 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-35,0,-203,0,0,0,0,0,0,0,0,-1091⟩ d.nn
                  (plus (plus (plus (plus (times 71 d.h8) (times 136 d.h9)) (times 88 d.h10)) (plus (times 44 d.h12) (times 22 d.h14))) (plus (plus (times 29 d.hbad) (times 10 lI)) (plus (times 17 llin7) (times 22 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-560,0,0,0,0,0,0,0,-55,-2406⟩ d.nn
                  (plus (plus (plus (plus (times 190 d.h8) (times 374 d.h9)) (times 270 d.h10)) (plus (plus (times 190 d.h12) (times 60 d.h14)) (times 40 d.h15))) (plus (plus (plus (times 40 d.h16) (times 80 d.hbad)) (times 80 ltight)) (plus (plus (times 60 llin7) (times 35 lnewKs)) (times 60 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,0,0,-15,-998⟩ d.nn
                  (plus (plus (plus (plus (times 70 d.h8) (times 182 d.h9)) (times 110 d.h10)) (plus (plus (times 110 d.h12) (times 20 d.h14)) (times 40 d.h15))) (plus (plus (plus (times 40 d.h16) (times 40 d.hbad)) (times 40 lgap_x)) (plus (plus (times 20 llin7) (times 55 lnewKs)) (times 20 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-196,0,0,0,0,0,0,0,-9,-786⟩ d.nn
                  (plus (plus (plus (plus (times 62 d.h8) (times 130 d.h9)) (times 94 d.h10)) (plus (plus (times 74 d.h12) (times 12 d.h14)) (times 20 d.h15))) (plus (plus (plus (times 20 d.h16) (times 28 d.hbad)) (times 8 lvR)) (plus (plus (times 24 llin7) (times 21 lnewKs)) (times 12 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-560,0,0,0,0,0,0,0,0,-1659⟩ d.nn
                  (plus (plus (plus (plus (times 100 d.h8) (times 356 d.h9)) (plus (times 230 d.h10) (times 250 d.h12))) (plus (plus (times 30 d.h14) (times 130 d.h15)) (times 130 d.h16))) (plus (plus (plus (times 80 d.hbad) (times 25 lvR)) (times 90 lgap_x)) (plus (plus (times 60 llin7) (times 75 lnewKs)) (times 30 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-25,0,-280,0,0,0,0,0,0,0,0,-1477⟩ d.nn
                  (plus (plus (plus (plus (times 100 d.h8) (times 188 d.h9)) (times 140 d.h10)) (plus (times 70 d.h12) (times 35 d.h14))) (plus (plus (times 40 d.hbad) (times 105 ltight)) (plus (times 40 lgap_x) (times 35 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-35,0,-203,0,0,0,0,0,0,0,0,-1091⟩ d.nn
                  (plus (plus (plus (plus (times 71 d.h8) (times 136 d.h9)) (times 88 d.h10)) (plus (times 44 d.h12) (times 22 d.h14))) (plus (plus (times 29 d.hbad) (times 10 lI)) (plus (times 17 llin7) (times 22 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-560,0,0,0,0,0,0,0,-55,-2406⟩ d.nn
                  (plus (plus (plus (plus (times 190 d.h8) (times 374 d.h9)) (times 270 d.h10)) (plus (plus (times 190 d.h12) (times 60 d.h14)) (times 40 d.h15))) (plus (plus (plus (times 40 d.h16) (times 80 d.hbad)) (times 80 ltight)) (plus (plus (times 60 llin7) (times 35 lnewKs)) (times 60 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-80,0,-210,0,0,0,0,0,0,0,0,-1064⟩ d.nn
                  (plus (plus (plus (times 75 d.h8) (times 141 d.h9)) (plus (times 35 d.h10) (times 70 d.h14))) (plus (plus (times 30 d.hbad) (times 70 ltight)) (plus (times 30 lgap_x) (times 35 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,-114,0,-406,0,0,0,0,0,0,0,-11,-2061⟩ d.nn
                  (plus (plus (plus (plus (times 142 d.h8) (times 272 d.h9)) (times 110 d.h10)) (plus (times 44 d.h12) (times 88 d.h14))) (plus (plus (plus (times 58 d.hbad) (times 11 lvR)) (times 20 lI)) (plus (times 34 llin7) (times 44 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-175,0,0,0,0,0,0,0,-35,-762⟩ d.nn
                  (plus (plus (plus (plus (times 65 d.h8) (times 118 d.h9)) (times 60 d.h10)) (plus (plus (times 50 d.h12) (times 30 d.h14)) (times 5 d.h15))) (plus (plus (plus (times 5 d.h16) (times 25 d.hbad)) (times 10 ltight)) (plus (plus (times 15 llin7) (times 25 lnewKs)) (times 15 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-28,0,0,0,0,0,0,0,0,-91⟩ d.nn
                  (plus (plus (plus (plus (times 6 d.h8) (times 18 d.h9)) (plus (times 8 d.h10) (times 10 d.h12))) (plus (plus (times 4 d.h13) (times 4 d.h14)) (times 4 d.h15))) (plus (plus (plus (times 4 d.h16) (times 4 d.hbad)) lvR) (plus (plus (times 8 lgap_x) (times 3 lnewKs)) (times 4 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-280,0,0,0,0,0,0,0,0,-1072⟩ d.nn
                  (plus (plus (plus (plus (times 75 d.h8) (times 183 d.h9)) (plus (times 125 d.h10) (times 100 d.h12))) (plus (plus (times 25 d.h13) (times 25 d.h14)) (times 25 d.h15))) (plus (plus (plus (times 25 d.h16) (times 40 d.hbad)) (plus (times 25 lvR) (times 30 lgap_x))) (plus (plus (times 10 lI) (times 20 llin7)) (times 25 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,0,0,0,-128⟩ d.nn
                  (plus (plus (plus (plus (times 42 d.h9) (times 25 d.h10)) (plus (times 30 d.h12) (times 5 d.h13))) (plus (plus (times 5 d.h14) (times 15 d.h15)) (times 15 d.h16))) (plus (plus (plus (times 10 d.hbad) (times 5 lvR)) (times 30 lgap_x)) (plus (plus (times 10 lI) (times 5 lnewKs)) (times 5 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-140,0,0,0,0,0,-10,0,0,-373⟩ d.nn
                  (plus (plus (plus (plus (times 15 d.h8) (times 87 d.h9)) (times 30 d.h10)) (plus (plus (times 45 d.h12) (times 25 d.h14)) (times 15 d.h15))) (plus (plus (plus (times 15 d.h16) (times 20 d.hbad)) (times 45 lgap_x)) (plus (plus (times 20 lI) (times 15 lnewKs)) (times 15 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-805,0,0,0,0,0,0,0,0,-3207⟩ d.nn
                  (plus (plus (plus (plus (times 200 d.h8) (times 523 d.h9)) (plus (times 325 d.h10) (times 275 d.h12))) (plus (plus (times 75 d.h14) (times 50 d.h15)) (times 50 d.h16))) (plus (plus (plus (times 115 d.hbad) (times 50 lvR)) (times 105 lgap_x)) (plus (plus (times 60 lI) (times 45 llin7)) (times 75 lvR4)))) (by decide) rfl
              · exact reject ⟨0,0,0,0,0,0,-490,0,0,0,0,0,0,0,0,-821⟩ d.nn
                  (plus (plus (plus (plus (times 294 d.h9) (times 150 d.h10)) (plus (times 200 d.h12) (times 50 d.h14))) (plus (plus (times 100 d.h15) (times 100 d.h16)) (times 70 d.hbad))) (plus (plus (plus (times 25 lvR) (times 190 lgap_x)) (times 80 lI)) (plus (plus (times 10 llin7) (times 25 lnewKs)) (times 50 lvR4)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,0,0,0,-219⟩ d.nn
                (plus (plus (plus (plus (times 20 d.h8) (times 46 d.h9)) (times 25 d.h10)) (plus (plus (times 20 d.h12) (times 15 d.h14)) (times 5 d.h15))) (plus (plus (plus (times 5 d.h16) (times 10 d.hbad)) (times 5 lvR)) (plus (plus (times 30 ltight) (times 15 lgap_x)) (times 15 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-245,0,0,0,0,0,0,0,0,-323⟩ d.nn
                (plus (plus (plus (plus (times 147 d.h9) (times 100 d.h10)) (plus (times 100 d.h12) (times 25 d.h14))) (plus (plus (times 50 d.h15) (times 50 d.h16)) (times 35 d.hbad))) (plus (plus (plus (times 25 lvR) (times 50 ltight)) (times 95 lgap_x)) (plus (plus (times 40 lI) (times 5 llin7)) (times 25 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,-15,0,0,-279⟩ d.nn
                (plus (plus (plus (plus (times 20 d.h8) (times 46 d.h9)) (times 10 d.h10)) (plus (plus (times 20 d.h12) (times 15 d.h14)) (times 5 d.h15))) (plus (plus (plus (times 5 d.h16) (times 10 d.hbad)) (times 5 lvR)) (plus (times 15 lgap_x) (times 15 lnewKs)))) (by decide) rfl
            · exact reject ⟨0,0,0,0,0,0,-140,0,0,0,0,0,-10,0,0,-271⟩ d.nn
                (plus (plus (plus (plus (times 84 d.h9) (times 45 d.h10)) (times 60 d.h12)) (plus (plus (times 10 d.h14) (times 30 d.h15)) (times 30 d.h16))) (plus (plus (plus (times 20 d.hbad) (times 15 lvR)) (times 60 lgap_x)) (plus (times 20 lI) (times 15 lnewKs)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,0,0,0,0,0,0,-140,-40,-15,-2691⟩ d.nn
              (plus (plus (plus (plus (times 140 d.h8) (times 364 d.h9)) (times 150 d.h10)) (plus (plus (times 140 d.h12) (times 140 d.h14)) (times 60 d.h15))) (plus (plus (plus (times 20 d.h16) (times 80 d.hbad)) (times 35 lvR)) (plus (times 80 ltight) (times 280 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-10,0,0,0,0,0,-15,0,0,-309⟩ d.nn
              (plus (plus (plus (plus (times 50 d.h8) (times 46 d.h9)) (times 25 d.h10)) (plus (plus (times 20 d.h12) (times 15 d.h14)) (times 5 d.h15))) (plus (plus (plus (times 5 d.h16) (times 10 d.hbad)) (times 5 lvR)) (plus (times 15 ltight) (times 30 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-95,0,0,0,0,0,-45,0,0,-1152⟩ d.nn
              (plus (plus (plus (plus (times 145 d.h8) (times 293 d.h9)) (times 200 d.h10)) (plus (plus (times 160 d.h12) (times 45 d.h14)) (times 40 d.h15))) (plus (plus (plus (times 40 d.h16) (times 65 d.hbad)) (times 40 lvR)) (plus (plus (times 120 ltight) (times 105 lgap_x)) (times 45 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-840,0,-15820,0,0,0,0,0,-2800,0,-805,-90077⟩ d.nn
            (plus (plus (plus (plus (times 20 d.h7) (times 2380 d.h8)) (times 9968 d.h9)) (plus (times 4830 d.h10) (times 3220 d.h12))) (plus (plus (times 2800 d.h14) (times 2260 d.hbad)) (plus (times 805 lvR) (times 3220 lI)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-175,0,0,0,0,0,-45,-15,0,-897⟩ d.nn
            (plus (plus (plus (plus (times 65 d.h8) (times 118 d.h9)) (times 10 d.h10)) (plus (times 20 d.h12) (times 45 d.h14))) (plus (plus (plus (times 20 d.h15) (times 5 d.h16)) (times 25 d.hbad)) (plus (times 5 lvR) (times 45 lI)))) (by decide) rfl
    · rcases d.ugap_x with lgap_x|lgap_x
      · exact reject ⟨0,0,0,0,0,0,-140,0,0,0,0,0,-16,0,-7,-651⟩ d.nn
          (plus (plus (plus (plus (times 36 d.h5) (times 20 d.h8)) (times 88 d.h9)) (plus (times 70 d.h10) (times 28 d.h12))) (plus (plus (plus (times 16 d.h14) (times 20 d.hbad)) (times 7 lvR)) (plus (times 28 ltight) (times 32 lgap_x)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,0,-70,0,0,0,0,0,0,0,0,-369⟩ d.nn
          (plus (plus (plus (plus (times 20 d.h8) (times 46 d.h9)) (times 40 d.h10)) (plus (times 20 d.h12) (times 5 d.h15))) (plus (plus (plus (times 5 d.h16) (times 10 d.hbad)) (times 5 lvR)) (plus (times 15 ltight) (times 15 lgap_x)))) (by decide) rfl
  · exact reject ⟨0,0,0,0,-35,0,-105,0,0,0,0,0,0,0,0,-578⟩ d.nn
      (plus (plus (plus (times 15 d.h5) (times 45 d.h8)) (times 72 d.h9)) (plus (plus (times 40 d.h14) (times 15 d.hbad)) (times 20 lvR))) (by decide) rfl
  · rcases d.utight with ltight|ltight
    · exact reject ⟨0,0,0,0,-5,0,-35,0,0,0,0,0,0,0,-10,-96⟩ d.nn
        (plus (plus (plus (times 5 d.h5) (times 15 d.h8)) (plus (times 24 d.h9) (times 20 d.h14))) (plus (plus (times 5 d.hbad) (times 10 lvR)) (times 20 ltight))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-5,0,-35,0,0,0,0,0,0,0,-5,-171⟩ d.nn
        (plus (plus (plus (times 5 d.h5) (times 15 d.h8)) (plus (times 24 d.h9) (times 10 d.h10))) (plus (plus (times 10 d.h14) (times 5 d.hbad)) (plus (times 5 lvR) (times 10 ltight)))) (by decide) rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20700000 in
lemma Cell4.close {y : Point} (d : Cell4 y) : False := by
  rcases d.udiscSuper4 with ldiscSuper4|ldiscSuper4
  · rcases d.uDlo with lDlo|lDlo
    · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
      · rcases d.ulin7 with llin7|llin7|llin7|llin7
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,0,0,-385,0,0,0,0,0,0,0,0,-1146⟩ d.nn
              (plus (plus (plus (plus (times 25 d.h3) (times 90 d.h8)) (times 249 d.h9)) (plus (plus (times 150 d.h10) (times 45 d.h12)) (times 45 d.h14))) (plus (plus (plus (times 55 d.hbad) (times 45 ldiscSuper4)) (times 20 ldiscUV2)) (plus (times 45 llin7) (times 35 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-14,0,0,0,-3,0,0,0,0,-67⟩ d.nn
              (plus (plus (plus (times 3 d.h8) (times 9 d.h9)) (plus (times 6 d.h10) (times 3 d.h12))) (plus (plus d.z0 (times 2 d.hbad)) (times 4 lLcost))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-980,0,0,0,0,0,0,0,0,-4236⟩ d.nn
              (plus (plus (plus (plus (times 305 d.h8) (times 649 d.h9)) (times 400 d.h10)) (plus (times 5 d.z0) (times 205 d.z1))) (plus (plus (times 140 d.hbad) (times 100 ldiscUV2)) (plus (times 10 llin7) (times 85 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-95,-70,-280,0,0,0,0,0,-35,0,0,-1347⟩ d.nn
              (plus (plus (plus (times 168 d.h9) (times 70 d.h10)) (times 35 d.h14)) (plus (plus (times 5 d.z1) (times 40 d.hbad)) (times 70 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-10,0,-90,0,0,0,-35,0,0,0,0,-1279⟩ d.nn
            (plus (plus (plus (times 75 d.h8) (times 141 d.h9)) (plus (times 110 d.h10) (times 35 d.h12))) (plus (plus (times 15 d.z0) (times 30 d.hbad)) (plus (times 10 ldiscUV2) (times 60 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-290,0,0,0,-35,0,0,0,0,-2627⟩ d.nn
            (plus (plus (plus (plus (times 295 d.h8) (times 333 d.h9)) (times 230 d.h10)) (plus (times 35 d.h12) (times 25 d.z0))) (plus (plus (times 20 d.z1) (times 70 d.hbad)) (plus (times 40 ldiscUV2) (times 100 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-1865,0,0,0,0,0,0,0,0,-9587⟩ d.nn
            (plus (plus (plus (plus (times 910 d.h8) (times 1738 d.h9)) (times 900 d.h10)) (plus (plus (times 120 d.h12) (times 120 d.h14)) (times 25 d.z0))) (plus (plus (plus (times 375 d.hbad) (times 120 ldiscSuper4)) (times 150 lDlo)) (plus (times 195 ldiscUV2) (times 95 llin7)))) (by decide) rfl
      · rcases d.ulin7 with llin7|llin7|llin7|llin7
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,0,-5,-350,0,0,0,-55,0,0,0,0,-1423⟩ d.nn
              (plus (plus (plus (times 85 d.h8) (times 227 d.h9)) (plus (times 195 d.h10) (times 55 d.h12))) (plus (plus (times 50 d.hbad) (times 20 ldiscUV2)) (plus (times 40 llin7) (times 30 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-1,0,-168,0,0,0,-21,0,0,0,0,-881⟩ d.nn
              (plus (plus (plus (times 56 d.h8) (times 112 d.h9)) (plus (times 70 d.h10) (times 21 d.h12))) (plus (plus (times 10 d.z1) (times 24 d.hbad)) (plus (times 7 ldiscUV2) (times 28 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-7,0,-238,0,0,0,-43,0,0,0,0,-1213⟩ d.nn
              (plus (plus (plus (times 66 d.h8) (times 156 d.h9)) (plus (times 130 d.h10) (times 43 d.h12))) (plus (plus (times 34 d.hbad) (times 11 ldiscUV2)) (plus (times 22 llin7) (times 10 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-95,-70,-280,0,0,0,0,0,-35,0,0,-1347⟩ d.nn
              (plus (plus (plus (times 168 d.h9) (times 70 d.h10)) (times 35 d.h14)) (plus (plus (times 5 d.z1) (times 40 d.hbad)) (times 70 lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-45,0,-420,0,0,0,-105,0,0,0,0,-4449⟩ d.nn
            (plus (plus (plus (times 280 d.h8) (times 476 d.h9)) (plus (times 350 d.h10) (times 105 d.h12))) (plus (plus (times 30 d.z1) (times 100 d.hbad)) (plus (times 35 ldiscUV2) (times 140 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-45,0,-420,0,0,0,-105,0,0,0,0,-4309⟩ d.nn
            (plus (plus (plus (times 420 d.h8) (times 476 d.h9)) (plus (times 350 d.h10) (times 105 d.h12))) (plus (plus (times 30 d.z1) (times 100 d.hbad)) (plus (times 35 ldiscUV2) (times 140 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-32,0,-201,0,0,0,-51,0,0,0,0,-1658⟩ d.nn
            (plus (plus (plus (times 138 d.h8) (times 254 d.h9)) (plus (times 170 d.h10) (times 51 d.h12))) (plus (plus (times 55 d.hbad) (times 22 lDlo)) (plus (times 17 ldiscUV2) (times 23 llin7)))) (by decide) rfl
      · rcases d.ulin7 with llin7|llin7|llin7|llin7
        · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
          · exact reject ⟨0,0,0,0,0,0,-245,0,0,0,0,0,0,0,0,-1014⟩ d.nn
              (plus (plus (plus (plus (times 10 d.h3) (times 70 d.h8)) (times 161 d.h9)) (plus (plus (times 85 d.h10) (times 35 d.h12)) (times 35 d.h14))) (plus (plus (plus (times 35 d.hbad) (times 35 ldiscSuper4)) (times 5 ldiscUV2)) (plus (times 25 llin7) (times 15 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,-25,-280,0,0,0,0,0,0,0,0,-1456⟩ d.nn
              (plus (plus (plus (times 80 d.h8) (times 184 d.h9)) (plus (times 105 d.h10) (times 25 d.z0))) (plus (plus (times 10 d.z1) (times 40 d.hbad)) (plus (times 10 ldiscUV2) (times 60 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-182,0,0,0,0,0,0,0,0,-1030⟩ d.nn
              (plus (plus (plus (plus (times 49 d.h8) (times 119 d.h9)) (times 72 d.h10)) (plus (times 10 d.z0) (times 31 d.z1))) (plus (plus (times 26 d.hbad) (times 4 lDlo)) (plus (times 9 ldiscUV2) (times 15 lLcost)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,0,0,-3360,0,0,0,0,0,-110,0,0,-21502⟩ d.nn
              (plus (plus (plus (plus (times 1160 d.h8) (times 2248 d.h9)) (times 1160 d.h10)) (plus (times 110 d.h14) (times 155 d.z0))) (plus (plus (times 350 d.z1) (times 480 d.hbad)) (plus (times 145 ldiscUV2) (times 260 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-35,-620,0,0,0,0,0,0,0,0,-6692⟩ d.nn
            (plus (plus (plus (times 400 d.h8) (times 668 d.h9)) (plus (times 435 d.h10) (times 95 d.z0))) (plus (plus (times 50 d.z1) (times 140 d.hbad)) (plus (times 50 ldiscUV2) (times 180 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-35,-620,0,0,0,0,0,0,0,0,-6512⟩ d.nn
            (plus (plus (plus (times 580 d.h8) (times 668 d.h9)) (plus (times 435 d.h10) (times 95 d.z0))) (plus (plus (times 50 d.z1) (times 140 d.hbad)) (plus (times 50 ldiscUV2) (times 180 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,0,-102,0,0,0,0,0,0,0,0,-1010⟩ d.nn
            (plus (plus (plus (plus (times 84 d.h8) (times 124 d.h9)) (times 72 d.h10)) (plus (times 15 d.z0) (times 16 d.z1))) (plus (plus (times 26 d.hbad) (times 4 lDlo)) (plus (times 9 ldiscUV2) (times 10 llin7)))) (by decide) rfl
      · rcases d.ulin7 with llin7|llin7|llin7|llin7
        · exact reject ⟨0,0,0,0,0,-1,-28,0,0,0,0,0,0,0,0,-164⟩ d.nn
            (plus (plus (plus (plus (times 11 d.h8) (times 19 d.h9)) (times 11 d.h10)) (plus (times 2 d.h12) (times 2 d.h14))) (plus (plus (times 4 d.hbad) (times 2 ldiscSuper4)) (plus ldiscUV2 (times 2 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-5,-410,0,0,0,0,0,0,0,0,-3516⟩ d.nn
            (plus (plus (plus (times 225 d.h8) (times 339 d.h9)) (plus (times 205 d.h10) (times 10 d.z0))) (plus (plus (times 50 d.z1) (times 70 d.hbad)) (plus (times 25 ldiscUV2) (times 40 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-1,-38,0,0,0,0,0,0,0,0,-258⟩ d.nn
            (plus (plus (plus (times 16 d.h8) (times 28 d.h9)) (plus (times 17 d.h10) d.z0)) (plus (plus (times 6 d.hbad) (times 2 lDlo)) (plus (times 2 ldiscUV2) (times 2 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-120,-6550,0,0,0,0,0,0,0,0,-42532⟩ d.nn
            (plus (plus (plus (times 2465 d.h8) (times 4883 d.h9)) (plus (times 2880 d.h10) (times 155 d.z0))) (plus (plus (times 1050 d.hbad) (times 420 lDlo)) (plus (times 345 ldiscUV2) (times 100 llin7)))) (by decide) rfl
    · rcases d.udiscUV2 with ldiscUV2|ldiscUV2|ldiscUV2|ldiscUV2
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,0,-2,-308,0,0,0,0,0,0,0,0,-1343⟩ d.nn
            (plus (plus (plus (plus (times 81 d.h8) (times 201 d.h9)) (times 111 d.h10)) (plus (times 9 d.h12) (times 9 d.h14))) (plus (plus (plus (times 44 d.hbad) (times 9 ldiscSuper4)) (times 18 lDlo)) (plus (times 25 ldiscUV2) lLcost))) (by decide) rfl
        · exact reject ⟨0,0,0,0,0,-5,-630,0,0,0,0,0,0,0,0,-2773⟩ d.nn
            (plus (plus (plus (plus (times 170 d.h8) (times 412 d.h9)) (times 225 d.h10)) (plus (times 20 d.h12) (times 20 d.h14))) (plus (plus (plus (times 90 d.hbad) (times 20 ldiscSuper4)) (times 35 lDlo)) (plus (times 50 ldiscUV2) (times 5 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-1015,0,-7560,0,0,0,-1670,0,0,0,0,-34414⟩ d.nn
            (plus (plus (plus (times 4536 d.h9) (times 3560 d.h10)) (plus (times 1670 d.h12) (times 165 d.z0))) (plus (plus (times 1080 d.hbad) (times 660 lDlo)) (plus (times 55 ldiscUV2) (times 570 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-95,-70,-280,0,0,0,0,0,-35,0,0,-1347⟩ d.nn
            (plus (plus (plus (times 168 d.h9) (times 70 d.h10)) (times 35 d.h14)) (plus (plus (times 5 d.z1) (times 40 d.hbad)) (times 70 lLcost))) (by decide) rfl
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · rcases d.ulin7 with llin7|llin7|llin7|llin7
          · exact reject ⟨0,0,0,0,-285,0,-3290,0,0,0,-575,0,0,0,0,-11801⟩ d.nn
              (plus (plus (plus (times 1974 d.h9) (times 1490 d.h10)) (plus (times 575 d.h12) (times 470 d.hbad))) (plus (plus (times 320 lDlo) (times 85 ldiscUV2)) (plus (times 350 lLcost) (times 10 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-25,0,-250,0,0,0,-55,0,0,0,0,-2083⟩ d.nn
              (plus (plus (plus (times 110 d.h8) (times 232 d.h9)) (plus (times 170 d.h10) (times 55 d.h12))) (plus (plus (times 50 d.hbad) (times 10 lDlo)) (plus (times 15 ldiscUV2) (times 50 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-25,0,-250,0,0,0,-55,0,0,0,0,-2033⟩ d.nn
              (plus (plus (plus (times 160 d.h8) (times 232 d.h9)) (plus (times 170 d.h10) (times 55 d.h12))) (plus (plus (times 50 d.hbad) (times 10 lDlo)) (plus (times 15 ldiscUV2) (times 50 llin7)))) (by decide) rfl
          · exact reject ⟨0,0,0,0,-200,0,-1325,0,0,0,-305,0,0,0,0,-9488⟩ d.nn
              (plus (plus (plus (times 560 d.h8) (times 1252 d.h9)) (plus (times 870 d.h10) (times 305 d.h12))) (plus (plus (times 275 d.hbad) (times 110 lDlo)) (plus (times 65 ldiscUV2) (times 75 llin7)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-5,0,-140,0,0,0,-20,0,0,0,0,-719⟩ d.nn
            (plus (plus (plus (times 35 d.h8) (times 91 d.h9)) (plus (times 60 d.h10) (times 20 d.h12))) (plus (plus (times 20 d.hbad) (times 5 lDlo)) (plus (times 5 ldiscUV2) (times 15 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-325,0,-2800,0,0,0,-535,0,0,0,0,-13531⟩ d.nn
            (plus (plus (plus (times 220 d.h8) (times 1724 d.h9)) (plus (times 1290 d.h10) (times 535 d.h12))) (plus (plus (times 400 d.hbad) (times 220 lDlo)) (plus (times 55 ldiscUV2) (times 150 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-95,-70,-280,0,0,0,0,0,-35,0,0,-1347⟩ d.nn
            (plus (plus (plus (times 168 d.h9) (times 70 d.h10)) (times 35 d.h14)) (plus (plus (times 5 d.z1) (times 40 d.hbad)) (times 70 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,0,-5,-1400,0,0,0,0,0,0,0,0,-7954⟩ d.nn
          (plus (plus (plus (plus (times 380 d.h8) (times 916 d.h9)) (times 495 d.h10)) (plus (times 50 d.h12) (times 50 d.h14))) (plus (plus (plus (times 50 d.z0) (times 200 d.hbad)) (times 50 ldiscSuper4)) (plus (times 80 lDlo) (times 55 ldiscUV2)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-1225,-875,-17955,0,0,0,0,0,0,0,0,-115714⟩ d.nn
          (plus (plus (plus (times 45 d.h7) (times 3465 d.h8)) (plus (times 11466 d.h9) (times 8995 d.h10))) (plus (plus (times 2565 d.hbad) (times 1890 lDlo)) (times 1015 ldiscUV2))) (by decide) rfl
  · rcases d.uDlo with lDlo|lDlo
    · rcases d.ulin7 with llin7|llin7|llin7|llin7
      · rcases d.uLcost with lLcost|lLcost|lLcost|lLcost
        · exact reject ⟨0,0,0,0,-20,0,-910,0,0,0,0,0,0,0,0,-5256⟩ d.nn
            (plus (plus (plus (plus (times 340 d.h8) (times 614 d.h9)) (times 525 d.h10)) (plus (times 315 d.h12) (times 35 d.z0))) (plus (plus (times 130 d.hbad) (times 105 ldiscSuper4)) (plus (times 70 llin7) (times 10 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-30,0,-1120,0,0,0,0,0,0,0,0,-6494⟩ d.nn
            (plus (plus (plus (plus (times 420 d.h8) (times 756 d.h9)) (times 525 d.h10)) (plus (times 315 d.h12) (times 35 d.z0))) (plus (plus (times 90 d.z1) (times 160 d.hbad)) (plus (times 105 ldiscSuper4) (times 140 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-60,0,-2310,0,0,0,0,0,0,0,0,-13648⟩ d.nn
            (plus (plus (plus (plus (times 880 d.h8) (times 1562 d.h9)) (times 1325 d.h10)) (plus (times 795 d.h12) (times 85 d.z0))) (plus (plus (times 330 d.hbad) (times 265 ldiscSuper4)) (plus (times 170 llin7) (times 10 lLcost)))) (by decide) rfl
        · exact reject ⟨0,0,0,0,-95,-70,-280,0,0,0,0,0,-35,0,0,-1347⟩ d.nn
            (plus (plus (plus (times 168 d.h9) (times 70 d.h10)) (times 35 d.h14)) (plus (plus (times 5 d.z1) (times 40 d.hbad)) (times 70 lLcost))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-20,0,-90,0,0,0,-35,0,0,0,0,-1419⟩ d.nn
          (plus (plus (plus (times 75 d.h8) (times 141 d.h9)) (plus (times 120 d.h10) (times 65 d.h12))) (plus (plus (times 15 d.z0) (times 30 d.hbad)) (plus (times 10 ldiscSuper4) (times 60 llin7)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-10,0,-100,0,0,0,0,0,0,0,0,-914⟩ d.nn
          (plus (plus (plus (plus (times 80 d.h8) (times 96 d.h9)) (times 75 d.h10)) (plus (times 45 d.h12) (times 5 d.z0))) (plus (plus (times 10 d.z1) (times 20 d.hbad)) (plus (times 15 ldiscSuper4) (times 20 llin7)))) (by decide) rfl
      · exact reject ⟨0,0,0,0,-195,0,-1865,0,0,0,0,0,0,0,0,-13037⟩ d.nn
          (plus (plus (plus (plus (times 910 d.h8) (times 1738 d.h9)) (times 1275 d.h10)) (plus (times 765 d.h12) (times 85 d.z0))) (plus (plus (times 375 d.hbad) (times 255 ldiscSuper4)) (plus (times 150 lDlo) (times 95 llin7)))) (by decide) rfl
    · exact reject ⟨0,0,0,0,-80,0,-1050,0,0,0,-5,0,0,0,0,-6033⟩ d.nn
        (plus (plus (plus (times 285 d.h8) (times 687 d.h9)) (plus (times 510 d.h10) (times 305 d.h12))) (plus (plus (times 15 d.z0) (times 150 d.hbad)) (plus (times 100 ldiscSuper4) (times 60 lDlo)))) (by decide) rfl


end Grid
end ELong

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace SmallRows

private lemma digit_sign_le {A B D q j : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hd : ¬ q ∣ D) (hA : q^j ∣ A^2+3*D^2) (hB : q^j ∣ B^2+3*D^2)
    (h : A ≤ B) :
    ∃ w z : ℕ, q^j*w ≤ A+B ∧ (w=0 → A=B) ∧
      A^2+(q^j*w)*z=B^2 ∧ (q^j*w)^2+z^2=2*A^2+2*B^2 := by
  have he : (B-A)*(A+B)+A^2=B^2 ∧ (B-A)^2+(A+B)^2=2*A^2+2*B^2 := by
    have hh := Nat.sub_add_cancel h
    constructor
    · linarith only [congrArg (fun x => x*(A+B)) hh]
    · linarith only [congrArg (fun x => x*(B-A)) hh,
        congrArg (fun x => x*A) hh,congrArg (fun x => x*B) hh]
  have hdv : q^j ∣ (B-A)*(A+B) := by
    have hs := Nat.dvd_sub hB hA
    rwa [← he.1,add_assoc,Nat.add_sub_cancel] at hs
  have hsplit : q^j ∣ B-A ∨ q^j ∣ A+B := by
    by_cases hj : j=0
    · left;rw [hj,pow_zero];exact one_dvd _
    by_cases hc : q ∣ B-A
    · have hx : ¬ q ∣ A+B := by
        intro h'
        have hz : q ∣ 2*A := by
          rw [show 2*A=A+B-(B-A) by omega]
          exact Nat.dvd_sub h' hc
        have hz' := (pq.dvd_mul.mp hz).resolve_left (by
          intro htwo
          have := Nat.le_of_dvd (by decide : 0 < 2) htwo
          omega)
        have hx := hz'.trans (dvd_pow_self A (by decide : 2 ≠ 0))
        have h3 := (Nat.dvd_add_right hx).mp ((dvd_pow_self q hj).trans hA)
        rcases pq.dvd_mul.mp h3 with h4|h4
        · have := Nat.le_of_dvd (show 0 < 3 by decide) h4
          omega
        exact hd (pq.dvd_of_dvd_pow h4)
      exact Or.inl (((pq.coprime_iff_not_dvd.mpr hx).pow_left j).dvd_of_dvd_mul_right hdv)
    exact Or.inr (((pq.coprime_iff_not_dvd.mpr hc).pow_left j).dvd_of_dvd_mul_left hdv)
  rcases hsplit with ⟨w,hw⟩|⟨w,hw⟩
  · refine ⟨w,A+B,by omega,?_,?_,?_⟩
    · intro hw0;rw [hw0,mul_zero] at hw;omega
    · rw [← hw,add_comm];exact he.1
    · rw [← hw];exact he.2
  · refine ⟨w,B-A,hw.ge,?_,?_,?_⟩
    · intro hw0;rw [hw0,mul_zero] at hw;omega
    · rw [← hw,mul_comm,add_comm];exact he.1
    · rw [← hw,add_comm];exact he.2

private lemma digit_sign {A B D q j : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hd : ¬ q ∣ D) (hA : q^j ∣ A^2+3*D^2) (hB : q^j ∣ B^2+3*D^2) :
    ∃ w z : ℕ, q^j*w ≤ A+B ∧ (w=0 → A=B) ∧
      (A^2+(q^j*w)*z=B^2 ∨ B^2+(q^j*w)*z=A^2) ∧ (q^j*w)^2+z^2=2*A^2+2*B^2 := by
  rcases le_total A B with h|h
  · obtain ⟨w,z,hw,h0,he,hz⟩ := digit_sign_le pq hq hd hA hB h
    exact ⟨w,z,hw,h0,.inl he,hz⟩
  obtain ⟨w,z,hw,h0,he,hz⟩ := digit_sign_le pq hq hd hB hA h
  exact ⟨w,z,by rwa [add_comm],fun h => (h0 h).symm,.inr he,by rwa [add_comm (2*A^2)]⟩

set_option maxHeartbeats 2400000 in
private lemma square_norm_three {p a q i t g : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hp : 3 ≤ p) (ha : 0 < a) (hg : 0 < g) (hr : row p=q^i*g) (h' : q^t ∣ row a)
    (h2 : i*2 ≤ t) (h3 : t ≤ i*3) (h4 : (q^i)^2 ≤ 8*a) :
    q^t*(q^i)^2 ≤ 2^17*a^2 ∨ q^t ≤ 2^20*a*g^4 := by
  let P := q^i
  have hp0 : 0 < P := pow_pos pq.pos _
  let A := 3*(2*a+1)
  let B := (2*p+1)*(3+2*row p)
  have he : B^2+3*3^2=P^2*(g^2*(36+16*P*g)) := by
    have hv : B^2+3*3^2=(row p)^2*(36+16*row p) := by unfold B row;ring
    rw [hv,hr,mul_pow]
    unfold P
    ring
  have hA : q^t ∣ A^2+3*3^2 := by
    rw [show A^2+3*3^2=36*row a by unfold A row;ring]
    exact dvd_mul_of_dvd_right h' _
  have hd : ¬q ∣ 3 := fun h => (Nat.le_of_dvd (by decide : 0 < 3) h).not_gt (by omega)
  have hB : q^(i*2) ∣ B^2+3*3^2 := by rw [pow_mul,he]; exact dvd_mul_right _ _
  obtain ⟨w,z,hw,_,hh,hz⟩ := digit_sign pq hq hd ((pow_dvd_pow q h2).trans hA) hB
  rw [pow_mul] at hw hh hz
  let N := q^(t-i*2)
  have hn : N ∣ P := pow_dvd_pow q (by omega : t-i*2 ≤ i)
  have heq : q^t=P^2*N := by unfold P N;rw [← pow_mul,← pow_add,Nat.add_sub_of_le h2]
  obtain ⟨r,hr0⟩ := hA
  rw [heq] at hr0
  have hsign : g^2*(36+16*P*g)=N*r+w*z ∨ N*r=g^2*(36+16*P*g)+w*z := by
    rcases hh with hh|hh
    · left
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp0 2)
      change A^2+P^2*w*z=B^2 at hh
      linarith only [he,hr0,hh]
    right
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp0 2)
    change B^2+P^2*w*z=A^2 at hh
    linarith only [he,hr0,hh]
  have hn0 : (P:ZMod N)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  have hzn : (z:ZMod N)^2+108=0 := by
    have s := congrArg (fun x : ℕ => (x : ZMod N)) he
    have t0 := congrArg (fun x : ℕ => (x : ZMod N)) hr0
    change (P^2*w)^2+z^2=2*A^2+2*B^2 at hz
    have t1 := congrArg (fun x : ℕ => (x : ZMod N)) hz
    push_cast at s t0 t1
    rw [hn0] at s t0 t1
    linear_combination t1 + 2*t0 + 2*s
  have hgn : ((g:ZMod N)^2*36)^2=((w:ZMod N)*z)^2 := by
    have hn1 : (N:ZMod N)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    rcases hsign with hs|hs
    · have hx := congrArg (fun x : ℕ => (x : ZMod N)) hs
      push_cast at hx
      rw [hn0,hn1] at hx
      have hv : (g:ZMod N)^2*36=w*z := by simpa using hx
      rw [hv]
    have hx := congrArg (fun x : ℕ => (x : ZMod N)) hs
    push_cast at hx
    rw [hn0,hn1] at hx
    have hh : (g:ZMod N)^2*36= -((w:ZMod N)*z) := by
      apply eq_neg_of_add_eq_zero_left
      simpa using hx.symm
    rw [hh,neg_sq]
  have hN : N ≤ 1296*g^4+108*w^2 := by
    apply Nat.le_of_dvd (by positivity)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination hgn + (w:ZMod N)^2*hzn
  have hY : P^2*w ≤ 9*a+15*p*P*g := by
    change P^2*w ≤ A+B at hw
    unfold A B at hw
    change row p=P*g at hr
    rw [hr] at hw
    have hs : 1 ≤ P*g := Nat.mul_pos hp0 hg
    linarith only [hw,ha,Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega)
      (show 3+2*(P*g)≤5*(P*g) by omega)]
  have hb : P^2 ≤ 8*a := h4
  have hR : q^t ≤ 1296*P^2*g^4+108*P^2*w^2 := by
    rw [heq];linarith only [Nat.mul_le_mul_left (P^2) hN]
  have hx : 1296*P^2*g^4 ≤ 2^14*a*g^4 := by
    linarith only [Nat.mul_le_mul_right (g^4) hb,Nat.zero_le (a*g^4)]
  rcases le_total (108*P^2*w^2) (2^14*a*g^4) with hh|hh
  · right;linarith only [hx,hh,hR,Nat.zero_le (a*g^4)]
  have hW : q^t ≤ 216*P^2*w^2 := by linarith only [hh,hx,hR]
  rcases le_total (p*P*g) a with h|h
  · left
    have hw0 : P^2*w ≤ 24*a := by linarith only [hY,h]
    calc
      q^t*P^2 ≤ (216*P^2*w^2)*P^2 := Nat.mul_le_mul_right _ hW
      _ = 216*(P^2*w)^2 := by ring
      _ ≤ 216*(24*a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw0 2)
      _ = (216*24^2)*a^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  right
  have hw0 : P*w ≤ 24*p*g := by
    apply Nat.le_of_mul_le_mul_left _ hp0
    linarith only [hY,h]
  have hp2 : p^2 ≤ P*g := by change p^2 ≤ q^i*g;rw [← hr];unfold row;omega
  have hP : P ≤ P^2 := by simpa using (Nat.pow_le_pow_right hp0 (show 1 ≤ 2 by decide))
  have h1 := Nat.mul_le_mul_right (g^3) (hP.trans hb)
  linarith only [hW,Nat.pow_le_pow_left hw0 2,Nat.mul_le_mul_right (g^2) hp2,h1,
    Nat.mul_le_mul_left a (Nat.pow_le_pow_right hg (show 3 ≤ 4 by decide)),Nat.zero_le (a*g^4)]

set_option maxHeartbeats 1600000 in
private lemma next_digit {p a q i t g k D T C z U : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hp : 3 ≤ p) (ha : 0 < a) (hg : 0 < g) (hr : row p=q^i*g) (h' : q^t ∣ row a)
    (hD : ¬q ∣ D) (hC : 0 < C) (hc : C ≤ 2^16)
    (hk : 3 ≤ k) (hk' : k ≤ 5) (hP : 2^16*g^6 < q^i)
    (he : T^2+3*D^2=(row p)^k*(C+row p*z))
    (hu : D*(2*a+1)+T ≤ U) (hu' : U ≤ 2^17*a)
    (hprev : p^(2*k-1) ≤ 4*a)
    (hbig : 2^125*a^6*g^15 < (q^t)^5) :
    (p^2)^k ≤ U*g^k := by
  have hR : 2^17*a < q^t := by
    by_contra! h
    apply hbig.not_ge
    calc
      _ ≤ (2^17*a)^5 := Nat.pow_le_pow_left h 5
      _ = 2^85*a^5 := by ring
      _ ≤ 2^125*a^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ha (by decide))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hg _)
  by_cases h : (q^i)^k ≤ U
  · calc
      _ ≤ (row p)^k := Nat.pow_le_pow_left (by unfold row;omega) _
      _ = (q^i)^k*g^k := by rw [hr,mul_pow]
      _ ≤ _ := Nat.mul_le_mul_right _ h
  exfalso
  let j := min t (i*k)
  have hj : U < q^j := by
    rcases le_total t (i*k) with ht|ht
    · rw [show j=t from min_eq_left ht];exact hu'.trans_lt hR
    rw [show j=i*k from min_eq_right ht,pow_mul];exact lt_of_not_ge h
  let A := D*(2*a+1)
  have hA : q^t ∣ A^2+3*D^2 := by
    rw [show A^2+3*D^2=4*D^2*row a by unfold A row;ring];exact dvd_mul_of_dvd_right h' _
  have hT : q^j ∣ T^2+3*D^2 := by
    rw [he,hr,mul_pow]
    apply (pow_dvd_pow q (show j ≤ i*k from min_le_right _ _)).trans
    rw [pow_mul];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨w,_,hw,hw0,_,_⟩ := digit_sign pq hq hD
    ((pow_dvd_pow q (show j ≤ t from min_le_left _ _)).trans hA) hT
  have hAT : A=T := hw0 (by
    by_contra h
    exact hj.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans (hw.trans hu)))
  rw [hAT,he] at hA
  let m := min t (i*(k+1))
  have h1 : q^m ∣ (row p)^k*C := by
    have h1 := (pow_dvd_pow q (show m ≤ t from min_le_left _ _)).trans hA
    rw [mul_add] at h1
    apply (Nat.dvd_add_left _).mp h1
    rw [← mul_assoc,← pow_succ]
    apply (pow_dvd_pow q (show m ≤ i*(k+1) from min_le_right _ _)).trans
    rw [pow_mul,hr,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h2 := Nat.le_of_dvd (Nat.mul_pos (pow_pos (show 0 < row p by unfold row;omega) k) hC) h1
  have hu0 : q^t ≤ (row p)^k*C := by
    rcases le_total t (i*(k+1)) with ht|ht
    · rw [show m=t from min_eq_left ht] at h2;exact h2
    rw [show m=i*(k+1) from min_eq_right ht,pow_mul,pow_succ,hr,mul_pow,mul_assoc] at h2
    have h3 := Nat.le_of_mul_le_mul_left h2 (pow_pos (pow_pos pq.pos _) k)
    exact False.elim (hP.not_ge (h3.trans (by
      rw [mul_comm];exact Nat.mul_le_mul hc (Nat.pow_le_pow_right hg (by omega)))))
  have hp0 : 0 < p := by omega
  have hl : row p ≤ 2*p^2 := by unfold row;linarith only [hp,Nat.mul_le_mul_left p hp]
  have hsize : (row p)^(k*5) ≤ 2^25*(4*a)^6 := by
    calc
      _ ≤ (2*p^2)^(k*5) := Nat.pow_le_pow_left hl _
      _ = 2^(k*5)*p^(2*(k*5)) := by rw [mul_pow,← pow_mul]
      _ ≤ 2^25*p^((2*k-1)*6) := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right hp0 (by omega))
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [pow_mul];exact Nat.pow_le_pow_left hprev _)
  apply hbig.not_ge
  calc
    _ ≤ ((row p)^k*C)^5 := Nat.pow_le_pow_left hu0 _
    _ = (row p)^(k*5)*C^5 := by rw [mul_pow,pow_mul]
    _ ≤ (2^25*(4*a)^6)*(2^16)^5 := Nat.mul_le_mul hsize (Nat.pow_le_pow_left hc _)
    _ = 2^117*a^6 := by ring
    _ ≤ 2^125*a^6 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hg _)

end SmallRows
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace SmallRows

set_option maxHeartbeats 2500000 in
private lemma square_step_9 {p a q i t g : ℕ}
    (pq : q.Prime) (hq : 7 ≤ q) (hA : q^t ∣ row a)
    (ha : 0 < a) (hp : 3 ≤ p) (hr : row p = q^i*g) :
    p^17 ≤ 4*a ∨ q^t ≤ 2^27*p^17 ∨ p ≤ 2^27*g^9 := by
  let L := row p
  let C (z : ℕ) := 6561+4374*z+4374*z^2+4860*z^3+5670*z^4+6804*z^5+8316*z^6+10296*z^7+12870*z^8
  have hL : 0 < L := by unfold L row; omega
  have hL2 : p^2 ≤ L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^8 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  apply square_step (k := 9) (u := 27) (C := C L) pq hq hA ha (by omega) hr hD
  · let B (z : ℕ) := 637991640+382794984*z+347995440*z^2+354439800*z^3+381704400*z^4+425327760*z^5+485188704*z^6+563165460*z^7+662547600*z^8
    have hpol (z : ℕ) : z^9*B z + 3*(C z)^2 = 4*z*(C z)^2+3*(3^8)^2 := by
      unfold C B
      ring
    refine ⟨B L, ?_⟩
    have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2 + 3*(3^8)^2 = L^9*B L
    linarith only [hpol L,congrArg (fun r => r*(C L)^2) hl]
  · have hcl : 12870*L^8 ≤ C L := by
      unfold C
      omega
    have hcl' := le_trans (Nat.mul_le_mul_left 12870 (Nat.pow_le_pow_left hL2 8)) hcl
    change 3*(3^8)*p^17 ≤ 4*((2*p+1)*C L)
    linarith only [Nat.mul_le_mul_left (2*p+1) hcl',
      Nat.zero_le (p^17),Nat.zero_le (p^16)]
  · have hcu : C L ≤ 64125*L^8 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 8),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 8),
        Nat.pow_le_pow_right hL (by decide : 2 ≤ 8),
        Nat.pow_le_pow_right hL (by decide : 3 ≤ 8),
        Nat.pow_le_pow_right hL (by decide : 4 ≤ 8),
        Nat.pow_le_pow_right hL (by decide : 5 ≤ 8),
        Nat.pow_le_pow_right hL (by decide : 6 ≤ 8),
        Nat.pow_le_pow_right hL (by decide : 7 ≤ 8)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 8))
    change 2*((2*p+1)*C L) ≤ 2^27*p^17
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^17)]
  · decide



set_option maxHeartbeats 2000000 in
private lemma next_digit_3 {p a q i t g : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hp : 3 ≤ p) (ha : 0 < a) (hg : 0 < g) (hr : row p=q^i*g) (h' : q^t ∣ row a)
    (hP : 2^16*g^6 < q^i) (hprev : p^5 ≤ 4*a) (hbig : 2^125*a^6*g^15 < (q^t)^5) :
    p^6 ≤ 2^11*a*g^3 := by
  let L := row p
  let C (z : ℕ) := 9+6*z+6*z^2
  have hL : 0 < L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  have hhi : 2*((2*p+1)*C L) ≤ 2^9*p^5 := by
    have hcu : C L ≤ 21*L^2 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 2),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 2)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 2))
    change 2*((2*p+1)*C L) ≤ 2^9*p^5
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^5)]
  rw [show p^6 = (p^2)^3 by ring]
  refine next_digit (k:=3) (C:=360) (z:=180+144*L) (T:=(2*p+1)*C L)
    pq hq hp ha hg hr h' hD (by decide) (by decide) (by decide) (by decide) hP ?_ ?_
    (Nat.mul_le_mul_right _ (by decide)) hprev hbig
  · have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2+3*(3^2)^2=L^3*(360+L*(180+144*L))
    unfold C
    linarith only [congrArg (fun r => r*(9+6*L+6*L^2)^2) hl]
  · linarith only [hhi,hprev,ha]

set_option maxHeartbeats 2000000 in
private lemma next_digit_4 {p a q i t g : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hp : 3 ≤ p) (ha : 0 < a) (hg : 0 < g) (hr : row p=q^i*g) (h' : q^t ∣ row a)
    (hP : 2^16*g^6 < q^i) (hprev : p^7 ≤ 4*a) (hbig : 2^125*a^6*g^15 < (q^t)^5) :
    p^8 ≤ 2^14*a*g^4 := by
  let L := row p
  let C (z : ℕ) := 27+18*z+18*z^2+20*z^3
  have hL : 0 < L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^3 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  have hhi : 2*((2*p+1)*C L) ≤ 2^12*p^7 := by
    have hcu : C L ≤ 83*L^3 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 3),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 3),
        Nat.pow_le_pow_right hL (by decide : 2 ≤ 3)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 3))
    change 2*((2*p+1)*C L) ≤ 2^12*p^7
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^7)]
  rw [show p^8 = (p^2)^4 by ring]
  refine next_digit (k:=4) (C:=3780) (z:=2016+1680*L+1600*L^2) (T:=(2*p+1)*C L)
    pq hq hp ha hg hr h' hD (by decide) (by decide) (by decide) (by decide) hP ?_ ?_
    (Nat.mul_le_mul_right _ (by decide)) hprev hbig
  · have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2+3*(3^3)^2=L^4*(3780+L*(2016+1680*L+1600*L^2))
    unfold C
    linarith only [congrArg (fun r => r*(27+18*L+18*L^2+20*L^3)^2) hl]
  · linarith only [hhi,hprev,ha]

set_option maxHeartbeats 2000000 in
private lemma next_digit_5 {p a q i t g : ℕ} (pq : q.Prime) (hq : 7 ≤ q)
    (hp : 3 ≤ p) (ha : 0 < a) (hg : 0 < g) (hr : row p=q^i*g) (h' : q^t ∣ row a)
    (hP : 2^16*g^6 < q^i) (hprev : p^9 ≤ 4*a) (hbig : 2^125*a^6*g^15 < (q^t)^5) :
    p^10 ≤ 2^17*a*g^5 := by
  let L := row p
  let C (z : ℕ) := 81+54*z+54*z^2+60*z^3+70*z^4
  have hL : 0 < L := by unfold L row; omega
  have hL3 : L ≤ 2*p^2 := by unfold L row; linarith only [hp,Nat.mul_le_mul_left p hp]
  have hD : ¬q ∣ 3^4 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) (pq.dvd_of_dvd_pow h)
    omega
  have hhi : 2*((2*p+1)*C L) ≤ 2^15*p^9 := by
    have hcu : C L ≤ 319*L^4 := by
      unfold C
      linarith only [Nat.pow_le_pow_right hL (by decide : 0 ≤ 4),
        Nat.pow_le_pow_right hL (by decide : 1 ≤ 4),
        Nat.pow_le_pow_right hL (by decide : 2 ≤ 4),
        Nat.pow_le_pow_right hL (by decide : 3 ≤ 4)]
    have hcu' := hcu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 4))
    change 2*((2*p+1)*C L) ≤ 2^15*p^9
    linarith only [Nat.mul_le_mul (show 2*p+1 ≤ 3*p by omega) hcu', Nat.zero_le (p^9)]
  rw [show p^10 = (p^2)^5 by ring]
  refine next_digit (k:=5) (C:=40824) (z:=22680+19440*L+18900*L^2+19600*L^3) (T:=(2*p+1)*C L)
    pq hq hp ha hg hr h' hD (by decide) (by decide) (by decide) (by decide) hP ?_ ?_
    (Nat.mul_le_mul_right _ (by decide)) hprev hbig
  · have hl : 4*L=(2*p+1)^2+3 := by unfold L row; ring
    change ((2*p+1)*C L)^2+3*(3^4)^2=L^5*(40824+L*(22680+19440*L+18900*L^2+19600*L^3))
    unfold C
    linarith only [congrArg (fun r => r*(81+54*L+54*L^2+60*L^3+70*L^4)^2) hl]
  · linarith only [hhi,hprev,ha]

set_option maxHeartbeats 2400000 in
private lemma square_norm_strong {p a q i t g : ℕ} (hp : p.Prime) (op : Odd p)
    (ha : a.Prime) (oa : Odd a) (hpa : p < a) (pq : q.Prime) (hq : 7 ≤ q)
    (hr : row p=q^i*g) (h' : q^t ∣ row a) (hg : 0 < g) :
    ((q^t)^5 ≤ 2^125*a^6*g^15 ∨ q^t ≤ 4*a*g^2) ∨ (q^i)^2 ≤ 8*a ∨ q^i ≤ 2^12*g^3 := by
  have hi : q^i ∣ row p := ⟨_,hr⟩
  have hx : 0 < q^i := pow_pos pq.pos _
  rcases le_total i t with hit|hit
  case inr =>
    left
    right
    have hl := common_row_sum hpa pq hq ((pow_dvd_pow q hit).trans hi) h'
    exact le_trans (by omega : q^t ≤ 4*a) (Nat.le_mul_of_pos_right _ (pow_pos hg _))
  rcases le_total (i*2) t with hi2|hi2
  · right
    have hs : (q^i)^2 ≤ 8*a ∨ (q^i)^2 ≤ 32*p^3 := by
      have hh := cubic_small op oa hp.two_le hpa pq hq hi ((pow_dvd_pow q hi2).trans h')
        (show i ≤ i*2 by omega)
      rw [pow_mul] at hh
      exact hh.elim id id
    rcases hs with hs|hs
    · exact Or.inl hs
    right
    have hp2 : p^2 ≤ q^i*g := by rw [← hr]; unfold row; omega
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hx 3)
    linarith only [Nat.pow_le_pow_left hs 2,Nat.pow_le_pow_left hp2 3,Nat.zero_le ((q^i)^3*g^3)]
  left
  have haa := (pow_dvd_pow q hit).trans h'
  have hq2 : q^i ≤ 2*a := by
    have := common_row_sum hpa pq hq hi haa
    omega
  obtain ⟨y,z,hy,hz,he⟩ : ∃ y z : ℕ, q^i*y ≤ 2*a ∧
      (q^i*y)^2+(z^2+3)=2*row a+2*row p ∧ row a = row p+q^i*y*z := by
    have hh : (a-p)^2+((p+a+1)^2+3)=2*row a+2*row p ∧
        row a = row p+(a-p)*(p+a+1) := by
      have hpa' : a-p+p=a := Nat.sub_add_cancel hpa.le
      unfold row
      constructor
      · linarith only [congrArg (fun x => x*(a-p)) hpa',
          congrArg (fun x => x*a) hpa',congrArg (fun x => x*p) hpa']
      · linarith only [congrArg (fun x => x*(p+a+1)) hpa']
    rcases pair_cross_roots pq hq hpa hi haa with h|h
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,p+a+1,by omega,by rw [← hy]; exact hh.1,by rw [← hy]; exact hh.2⟩
    obtain ⟨y,hy⟩ := h
    refine ⟨y,a-p,by omega,?_,?_⟩
    · rw [← hy]
      linarith only [hh.1]
    · rw [← hy,mul_comm (p+a+1)]
      exact hh.2
  let N := q^(t-i)
  have hN : N ∣ q^i := pow_dvd_pow q (by omega)
  have hprod : q^t = q^i*N := by unfold N; rw [← pow_add,Nat.add_sub_of_le hit]
  have hd : N ∣ g+y*z := by
    have he' : row a = q^i*(g+y*z) := by rw [he,hr]; ring
    rw [hprod,he'] at h'
    exact Nat.dvd_of_mul_dvd_mul_left hx h'
  have hz' : N ∣ z^2+3 := by
    apply hN.trans
    have hh : q^i ∣ (q^i*y)^2 := (dvd_mul_right _ _).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    apply (Nat.dvd_add_right hh).mp
    · rw [hz]
      exact dvd_add (dvd_mul_of_dvd_right haa _) (dvd_mul_of_dvd_right hi _)
  have hbound : N ≤ g^2+3*y^2 := by
    apply Nat.le_of_dvd (by positivity)
    have h1 := (ZMod.natCast_eq_zero_iff _ N).mpr hd
    have h2 := (ZMod.natCast_eq_zero_iff _ N).mpr hz'
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at h1 h2 ⊢
    linear_combination ((g:ZMod N)-y*z)*h1 + (y:ZMod N)^2*h2
  rcases le_total (3*y^2) (g^2) with h|h
  · right
    rw [hprod]
    calc
      _ ≤ 2*a*(2*g^2) := Nat.mul_le_mul hq2 (by omega)
      _ = _ := by ring
  have hxy : q^t*q^i ≤ 24*a^2 := by
    calc
      _ = q^i*N*q^i := by rw [← hprod]
      _ ≤ q^i*(6*y^2)*q^i :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 6*(q^i*y)^2 := by ring
      _ ≤ 6*(2*a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _)
      _ = _ := by ring
  left
  have hR : q^t ≤ 8*a ∨ q^t ≤ 32*p^3 := by
    rcases cubic_small op oa hp.two_le hpa pq hq hi h' hit with h|h|h
    · exact h
    · left;exact le_trans (show q^t ≤ (q^i)^2 by rw [←pow_mul];exact Nat.pow_le_pow_right pq.pos hi2) h
    right;exact le_trans (show q^t ≤ (q^i)^2 by rw [←pow_mul];exact Nat.pow_le_pow_right pq.pos hi2) h
  rcases hR with hR|hR
  · calc
      _ ≤ (8*a)^5 := Nat.pow_le_pow_left hR _
      _ = 2^15*a^5 := by ring
      _ ≤ 2^125*a^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ha.pos (by decide))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hg _)
  have hp2 : p^2 ≤ q^i*g := by rw [← hr];unfold row;omega
  calc
    _ = (q^t)^3*(q^t)^2 := by ring
    _ ≤ (q^t)^3*(32*p^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR _)
    _ = 2^10*(q^t)^3*(p^2)^3 := by ring
    _ ≤ 2^10*(q^t)^3*(q^i*g)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _)
    _ = 2^10*(q^t*q^i)^3*g^3 := by ring
    _ ≤ 2^10*(24*a^2)^3*g^3 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy _))
    _ = (2^10*24^3)*a^6*g^3 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
        (Nat.pow_le_pow_right hg (by decide))


set_option maxHeartbeats 6000000 in
lemma outer_square_refined {p a q i t g : ℕ} (hp : p.Prime) (op : Odd p) (ha : a.Prime)
    (oa : Odd a) (hpa : p < a) (pq : q.Prime) (hq : 7 ≤ q)
    (h : sig (p^2)=q^i*g) (h' : q^t ∣ row a) :
    (q^t)^5 ≤ 2^125*a^6*g^15 ∨ (q^i)^19 ≤ 2^408*a^2*g^114 := by
  by_cases hx : (q^t)^5 ≤ 2^125*a^6*g^15
  · exact Or.inl hx
  replace hx := lt_of_not_ge hx
  right
  have hr : row p = q^i*g := by
    rw [sig_pp hp] at h
    rw [← h]
    simp [Finset.sum_range_succ,row]
    ring
  have hg : 0 < g := by
    by_contra! hg
    rw [show g = 0 by omega,mul_zero] at hr
    unfold row at hr
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨z,hz⟩ := op
    omega
  have hbound : q^i ≤ 2*p^2 := by
    have hg1 := Nat.le_mul_of_pos_right (q^i) hg
    rw [← hr] at hg1
    unfold row at hg1
    linarith only [hg1,hp3,Nat.mul_le_mul_left p hp3]
  have capacity : 2^19*p^38 ≤ 2^408*a^2*g^133 → (q^i)^19 ≤ 2^408*a^2*g^114 := by
    intro hB
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hg 19)
    calc
      _ = (row p)^19 := by rw [hr,mul_pow]
      _ ≤ (2*p^2)^19 := Nat.pow_le_pow_left (by
        unfold row
        linarith only [hp3,Nat.mul_le_mul_left p hp3]) _
      _ = 2^19*p^38 := by ring
      _ ≤ 2^408*a^2*g^133 := hB
      _ = _ := by rw [show (2:ℕ)^408 = 2^240*2^168 by rfl];ring
  by_contra hbad
  have hlarge : 2^10 ≤ p := by
    by_contra! hs
    apply hbad
    apply capacity
    calc
      _ ≤ 2^19*(2^10)^38 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs.le _)
      _ ≤ 2^408 := by decide
      _ ≤ 2^408*a^2*g^133 :=
        (Nat.le_mul_of_pos_right _ (pow_pos ha.pos 2)).trans
          (Nat.le_mul_of_pos_right _ (pow_pos hg _))
  have hP : 2^16*g^6 < q^i := by
    by_contra! h
    apply hbad
    calc
      _ ≤ (2^16*g^6)^19 := Nat.pow_le_pow_left h _
      _ = 2^304*g^114 := by rw [show (2:ℕ)^304 = 2^240 * 2^64 by rfl];ring
      _ ≤ 2^408*a^2*g^114 := Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 304 ≤ 408)).trans
          (Nat.le_mul_of_pos_right _ (pow_pos ha.pos _)))
  have h4 : (q^i)^2 ≤ 8*a := by
    rcases square_norm_strong hp op ha oa hpa pq hq hr h' hg with h0|h0|h0
    · exfalso
      apply hx.not_ge
      rcases h0 with hcx|hx0
      · exact hcx
      calc
        _ ≤ (4*a*g^2)^5 := Nat.pow_le_pow_left hx0 _
        _ = 2^10*a^5*g^10 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by decide)
          (Nat.pow_le_pow_right ha.pos (by decide))) (Nat.pow_le_pow_right hg (by decide))
    · exact h0
    exact False.elim (hP.not_ge (h0.trans (Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right hg (by decide)))))
  have h5 : p^5 ≤ 4*a := by
    rcases square_step_3 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply hx.not_ge
      rcases le_total t (i*2) with hl|hl
      · have ht : q^t ≤ 8*a := le_trans
          (show q^t ≤ (q^i)^2 by rw [←pow_mul]; exact Nat.pow_le_pow_right pq.pos hl) h4
        calc
          _ ≤ (8*a)^5 := Nat.pow_le_pow_left ht _
          _ = 2^15*a^5 := by ring
          _ ≤ 2^125*a^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ha.pos (by decide))
          _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hg _)
      rcases le_total t (i*3) with h3|h3
      · rcases square_norm_three pq hq hp3 ha.pos hg hr h' hl h3 h4 with hn|hn
        · have hs : q^t ≤ 2^9*(q^i)^3*g^3 := by
            have hp2 : p^2 ≤ q^i*g := by rw [←hr];unfold row;omega
            calc
              _ ≤ 2^9*(p^2)^3 := h1.trans (Nat.mul_le_mul_left _ (by
                rw [←pow_mul];exact Nat.pow_le_pow_right hp.pos (by decide)))
              _ ≤ 2^9*(q^i*g)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _)
              _ = _ := by ring
          apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos pq.pos i) 6)
          calc
            _ = (q^t*(q^i)^2)^3*(q^t)^2 := by ring
            _ ≤ (2^17*a^2)^3*(2^9*(q^i)^3*g^3)^2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left hs _)
            _ = 2^69*a^6*g^6*(q^i)^6 := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
              (Nat.pow_le_pow_right hg (by decide)))
        have hgg : g^5 ≤ 8*a := by
          have hv := le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^16)) hP.le
          have hv' : q^i ≤ (q^i)^2 := by
            simpa using (Nat.pow_le_pow_right (pow_pos pq.pos i) (show 1 ≤ 2 by decide))
          exact (Nat.pow_le_pow_right hg (show 5 ≤ 6 by decide)).trans
            (hv.trans (hv'.trans h4))
        calc
          _ ≤ (2^20*a*g^4)^5 := Nat.pow_le_pow_left hn _
          _ = 2^100*a^5*g^15*g^5 := by ring
          _ ≤ 2^100*a^5*g^15*(8*a) := Nat.mul_le_mul_left _ hgg
          _ = 2^103*a^6*g^15 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hpt : (q^i)^3 ≤ 2^9*p^5 := le_trans
        (show (q^i)^3 ≤ q^t by rw [←pow_mul];exact Nat.pow_le_pow_right pq.pos h3) h1
      have hp2 : p^2 ≤ q^i*g := by rw [←hr];unfold row;omega
      have hsm : p ≤ 2^9*g^3 := by
        apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 5)
        calc
          _ = (p^2)^3 := by ring
          _ ≤ (q^i*g)^3 := Nat.pow_le_pow_left hp2 _
          _ = (q^i)^3*g^3 := mul_pow _ _ _
          _ ≤ 2^9*p^5*g^3 := Nat.mul_le_mul_right _ hpt
          _ = _ := by ring
      have hn : q^i ≤ 2^19*g^6 := by
        calc
          _ ≤ 2*(2^9*g^3)^2 := hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsm _))
          _ = _ := by ring
      exact False.elim (hbad (by
        calc
          _ ≤ (2^19*g^6)^19 := Nat.pow_le_pow_left hn _
          _ = 2^361*g^114 := by rw [show (2:ℕ)^361 = 2^240 * 2^121 by rfl];ring
          _ ≤ 2^408*a^2*g^114 := Nat.mul_le_mul_right _
            ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 361 ≤ 408)).trans
              (Nat.le_mul_of_pos_right _ (pow_pos ha.pos _)))))
    · exfalso
      apply hbad
      calc
        _ = ((q^i)^2)^2*(q^i)^15 := by ring
        _ ≤ (8*a)^2*(2*(2^9*g^3)^2)^15 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h4 2)
            (Nat.pow_le_pow_left (hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2))) 15)
        _ = 2^291*a^2*g^90 := by rw [show (2:ℕ)^291 = 2^240 * 2^51 by rfl]; ring
        _ ≤ 2^408*a^2*g^114 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))

  have h7 : p^7 ≤ 4*a := by
    rcases square_step_4 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply hx.not_ge
      have hnext := next_digit_3 pq hq hp3 ha.pos hg hr h' hP h5 hx
      calc
        _ ≤ (2^12*p^7)^5 := Nat.pow_le_pow_left h1 _
        _ = 2^60*((p^6)^5*(p^5)^1) := by ring
        _ ≤ 2^60*((2^11*a*g^3)^5*(4*a)^1) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.pow_le_pow_left hnext _) (Nat.pow_le_pow_left h5 _))
        _ = 2^117*a^6*g^15 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
          (Nat.pow_le_pow_right hg (by decide))
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^5)^2*p^28 := by ring
        _ ≤ 2^19*(4*a)^2*(2^12*g^4)^28 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^359*a^2*g^112 := by rw [show (2:ℕ)^359 = 2^240 * 2^119 by rfl];ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h9 : p^9 ≤ 4*a := by
    rcases square_step_5 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply hx.not_ge
      have hnext := next_digit_4 pq hq hp3 ha.pos hg hr h' hP h7 hx
      calc
        _ ≤ (2^15*p^9)^5 := Nat.pow_le_pow_left h1 _
        _ = 2^75*((p^8)^3*(p^7)^3) := by ring
        _ ≤ 2^75*((2^14*a*g^4)^3*(4*a)^3) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.pow_le_pow_left hnext _) (Nat.pow_le_pow_left h7 _))
        _ = 2^123*a^6*g^12 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
          (Nat.pow_le_pow_right hg (by decide))
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^7)^2*p^24 := by ring
        _ ≤ 2^19*(4*a)^2*(2^15*g^5)^24 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h7 _))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^383*a^2*g^120 := by rw [show (2:ℕ)^383 = 2^240 * 2^143 by rfl];ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h11 : p^11 ≤ 4*a := by
    rcases square_step_6 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply hx.not_ge
      have hnext := next_digit_5 pq hq hp3 ha.pos hg hr h' hP h9 hx
      calc
        _ ≤ (2^18*p^11)^5 := Nat.pow_le_pow_left h1 _
        _ = 2^90*((p^10)^1*(p^9)^5) := by ring
        _ ≤ 2^90*((2^17*a*g^5)^1*(4*a)^5) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.pow_le_pow_left hnext _) (Nat.pow_le_pow_left h9 _))
        _ = 2^117*a^6*g^5 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
          (Nat.pow_le_pow_right hg (by decide))
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^9)^2*p^20 := by ring
        _ ≤ 2^19*(4*a)^2*(2^18*g^6)^20 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 _))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^383*a^2*g^120 := by rw [show (2:ℕ)^383 = 2^240 * 2^143 by rfl];ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h13 : p^13 ≤ 4*a := by
    rcases square_step_7 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply hx.not_ge
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 1)
      calc
        _ ≤ (2^21*p^13)^5*p^1 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
        _ = 2^105*(p^11)^6 := by ring
        _ ≤ 2^105*(4*a)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h11 _)
        _ = 2^117*a^6 := by ring
        _ ≤ (2^125*(2^10)^1)*a^6 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^125*p^1)*a^6 := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^125*a^6*p^1 := by ring
        _ ≤ 2^125*a^6*g^15*p^1 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos hg _))
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^11)^2*p^16 := by ring
        _ ≤ 2^19*(4*a)^2*(2^21*g^7)^16 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h11 _))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^359*a^2*g^112 := by rw [show (2:ℕ)^359 = 2^240 * 2^119 by rfl];ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h15 : p^15 ≤ 4*a := by
    rcases square_step_8 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply hx.not_ge
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 3)
      calc
        _ ≤ (2^24*p^15)^5*p^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
        _ = 2^120*(p^13)^6 := by ring
        _ ≤ 2^120*(4*a)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h13 _)
        _ = 2^132*a^6 := by ring
        _ ≤ (2^125*(2^10)^3)*a^6 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^125*p^3)*a^6 := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^125*a^6*p^3 := by ring
        _ ≤ 2^125*a^6*g^15*p^3 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos hg _))
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^13)^2*p^12 := by ring
        _ ≤ 2^19*(4*a)^2*(2^24*g^8)^12 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h13 _))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^311*a^2*g^96 := by rw [show (2:ℕ)^311 = 2^240 * 2^71 by rfl];ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h17 : p^17 ≤ 4*a := by
    rcases square_step_9 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply hx.not_ge
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 5)
      calc
        _ ≤ (2^27*p^17)^5*p^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
        _ = 2^135*(p^15)^6 := by ring
        _ ≤ 2^135*(4*a)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15 _)
        _ = 2^147*a^6 := by ring
        _ ≤ (2^125*(2^10)^5)*a^6 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^125*p^5)*a^6 := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^125*a^6*p^5 := by ring
        _ ≤ 2^125*a^6*g^15*p^5 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos hg _))
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^15)^2*p^8 := by ring
        _ ≤ 2^19*(4*a)^2*(2^27*g^9)^8 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h15 _))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^239*a^2*g^72 := by ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  have h19 : p^19 ≤ 4*a := by
    rcases square_step_10 pq hq h' ha.pos hp3 hr with h1|h1|h1
    · exact h1
    · exfalso
      apply hx.not_ge
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 7)
      calc
        _ ≤ (2^30*p^19)^5*p^7 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
        _ = 2^150*(p^17)^6 := by ring
        _ ≤ 2^150*(4*a)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h17 _)
        _ = 2^162*a^6 := by ring
        _ ≤ (2^125*(2^10)^7)*a^6 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (2^125*p^7)*a^6 := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlarge _))
        _ = 2^125*a^6*p^7 := by ring
        _ ≤ 2^125*a^6*g^15*p^7 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos hg _))
    · exfalso
      apply hbad
      apply capacity
      calc
        _ = 2^19*(p^17)^2*p^4 := by ring
        _ ≤ 2^19*(4*a)^2*(2^30*g^10)^4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h17 _))
            (Nat.pow_le_pow_left h1 _)
        _ = 2^143*a^2*g^40 := by ring
        _ ≤ 2^408*a^2*g^133 := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))) (Nat.pow_le_pow_right hg (by decide))
  apply hbad
  apply capacity
  calc
    _ = 2^19*(p^19)^2 := by ring
    _ ≤ 2^19*(4*a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h19 2)
    _ = 2^23*a^2 := by ring
    _ ≤ 2^408*a^2*g^133 := (Nat.mul_le_mul_right _ (by decide : 2^23 ≤ (2:ℕ)^408)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hg _))

end SmallRows

set_option maxHeartbeats 1500000 in
lemma Data.outer_rows_refined {a b c q e s t j G v : ℕ}
    (d : Data a b c q e s) (hq : 7 ≤ q) (h3 : 3 ∣ q-1)
    (hj : 5 ≤ j) (hjq : ¬q ∣ j) (hG : sig s = tailQ q s*G)
    (hd : s ∣ G*(weight q s+j)) 
    (pv : v.Prime) (ov : Odd v) (hv : a ≤ v) (ht : q^t ∣ row v) :
    (q^t)^5 ≤ 2^125*v^6*G^15 ∨
    ∃ F h : ℕ, 0 < F ∧ 0 < h ∧ h ≤ G ∧
      (weight q s)^285*h^3724 ≤ 2^30936*q^285*v^60*F^323*G^4560 ∧
      (F^2 ≤ weight q s ∨ F^3 ≤ 8*j^4*h ∨ F ≤ 2*G^4) ∧
      (F^2 ≤ weight q s ∨ F ≤ 2*G^4 ∨ ∃ p r : ℕ, p.Prime ∧ Odd p ∧ p<a ∧
        F=q^r ∧ sig (p^4)=F*h ∧ p^4 ∣ weight q s+j) := by
  obtain ⟨X,F,Y,g,h,z,_,hF,_,hg,hh,hz,hghz,hw,hX,hY,_,hsize,hrow⟩ :=
    d.cofactor_split hq h3 hj hjq hG hd
  rcases le_or_gt ((q^t)^5) (2^125*v^6*G^15) with hsmall|hbig
  · exact Or.inl hsmall
  right
  have hgt : g ≤ G := (Nat.le_mul_of_pos_right _ hh).trans
    ((Nat.le_mul_of_pos_right _ hz).trans hghz)
  have hht : h ≤ G := (Nat.le_mul_of_pos_left _ hg).trans
    ((Nat.le_mul_of_pos_right _ hz).trans hghz)
  have hx : X^19 ≤ 2^408*v^2*g^114 := by
    rcases hX with rfl|⟨p,i,hp,op,hpa,rfl,hr⟩
    · rw [one_pow]
      have := pv.pos
      exact Nat.succ_le_of_lt (by positivity)
    rcases SmallRows.outer_square_refined hp op pv ov (lt_of_lt_of_le hpa hv) d.pq hq hr ht with h0|h0
    · exact False.elim (hbig.not_ge (h0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgt _))))
    exact h0
  have hy : Y^15 ≤ 2^492*F*(z^105*h^7) := by
    rcases hY with rfl|⟨p,r,i,t',hp,op,hr,orr,hne,hit,rfl,rfl,hp',hr'⟩
    · rw [one_pow]
      exact Nat.succ_le_of_lt (by positivity)
    exact SmallRows.outer_fourth_plus hp op hr orr hne d.pq hq h3 hit hp' hr'
  exact ⟨F,h,hF,hh,hht,outer_pack_plus hg hghz hw hx hy,hsize,hrow⟩

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Supply

variable {p r k s q G : ℕ} {D : Finset ℕ}

def rate (s p : ℕ) : ℚ := (sig (p^s.factorization p) : ℚ) / (p : ℚ)^s.factorization p

lemma rate_nonneg (s p : ℕ) : 0 ≤ rate s p := by unfold rate;positivity

lemma one_rate (hp : p ∈ s.primeFactors) : 1 ≤ rate s p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h := pp.pos
  unfold rate
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show p^s.factorization p ≤ sig (p^s.factorization p) by
    rw [sig_pp pp]
    exact Finset.single_le_sum (f:=fun j => p^j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega)))

lemma rate_mono (hs : D ⊆ s.primeFactors) :
    (∏ p ∈ D, rate s p) ≤ ∏ p ∈ s.primeFactors, rate s p :=
  Finset.prod_le_prod_of_subset_of_one_le₀ hs (fun p _ => rate_nonneg s p) (fun p hp _ => one_rate hp)

lemma prod_rate (hs : 0 < s) :
    (∏ p ∈ s.primeFactors, rate s p) = (sig s : ℚ)/s := by
  have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma hs.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  have h' : sig s = ∏ p ∈ s.primeFactors, sig (p^s.factorization p) := by
    simpa [sig,ArithmeticFunction.sigma_one_apply] using h
  unfold rate
  rw [Finset.prod_div_distrib,← Nat.cast_prod,← h']
  congr 1
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization hs.ne').symm

lemma rate_bound (d : Small s q G) (hp : p ∈ s.primeFactors) :
    rate s p ≤ (p:ℚ)/(p-1) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h : (1:ℚ) < p := by exact_mod_cast pp.one_lt
  have h' : 0 < (p:ℚ) := by linarith
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  rw [sig_pp pp]
  rcases d.even p hp with he|he
  · rw [he];simp [Finset.sum_range_succ]
    linarith
  rw [he];simp [Finset.sum_range_succ]
  linarith

private lemma rate_step {x : ℚ} (hx : 3 ≤ x) :
    x/(x-1)*(2*x/(2*x-2)) ≤ x/(x-2) := by
  have h1 : 0 < x-1 := by linarith
  have h2 : 0 < 2*x-2 := by linarith
  have h3 : 0 < x-2 := by linarith
  field_simp
  linarith

private lemma pure_gap_aux (hp : p.Prime) (hr : r.Prime)
    (hl : 43 ≤ p) (hk : k=2 ∨ k=4) (hpr : p < r) (hb : sig (p^k)^2 ≤ sig (r^k)) :
    2*p ≤ r := by
  by_contra! he
  have h1 := (sig_pp_bounds hr (by omega) (show 0 < k by omega)).2
  have h2 : sig (r^k) ≤ 2*r^k := by
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    linarith only [h1,Nat.mul_le_mul_right (r^k) (show r+2 ≤ 2*r by omega)]
  have h3 : p^k ≤ sig (p^k) := by
    rw [sig_pp hp]
    exact Finset.single_le_sum (f:=fun j => p^j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hh := (Nat.pow_le_pow_left h3 2).trans
    (hb.trans (h2.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left he.le k))))
  have hu : 43^k ≤ p^k := Nat.pow_le_pow_left hl _
  have hz : 0 < p^k := pow_pos hp.pos _
  rw [mul_pow] at hh
  have hle : p^k ≤ 2*2^k := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [mul_assoc,← sq]
    exact hh
  rcases hk with rfl|rfl <;> norm_num at hle hu <;> omega

private lemma pure_gap (d : Small s q G) (ho : Odd s) (oq : Odd q)
    (hp : p ∈ s.primeFactors) (hr : r ∈ s.primeFactors) (hl : 43 ≤ p)
    (hk : k=2 ∨ k=4) (he : s.factorization p=k) (he' : s.factorization r=k)
    (hx : charge s q p=1) (hy : charge s q r=1) (hpr : p < r) :
    2*p ≤ r := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pr := Nat.prime_of_mem_primeFactors hr
  have hu := charge_eq s q p
  have hv := charge_eq s q r
  rw [he,hx,mul_one] at hu
  rw [he',hy,mul_one] at hv
  have hs : sig (p^k) ≤ sig (r^k) := by
    rw [sig_pp pp,sig_pp pr]
    exact Finset.sum_le_sum (fun _ _ => Nat.pow_le_pow_left hpr.le _)
  have hi : (sig (p^k)).factorization q ≤ (sig (r^k)).factorization q :=
    (Nat.pow_le_pow_iff_right d.pq.one_lt).mp (by rw [← hu,← hv];exact hs)
  have h := SmallRows.common_cost pp pr d.pq (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr))
    d.hq ((show 3 ∣ 6 by decide).trans d.h6) oq hk hpr
    (dvd_of_eq hu.symm) (g:=1) (hv.trans (mul_one _).symm) hi
  rw [one_pow,mul_one,← hu,← hv] at h
  exact pure_gap_aux pp pr hl hk hpr h

set_option maxHeartbeats 1600000 in
lemma pure_bound (d : Small s q G) (ho : Odd s) (oq : Odd q) (hk : k=2 ∨ k=4)
    {m : ℕ} (hm : 43 ≤ m) (hd : ∀ p ∈ D, p ∈ s.primeFactors ∧ m ≤ p ∧
      s.factorization p=k ∧ charge s q p=1) :
    (∏ p ∈ D, rate s p) ≤ (m:ℚ)/(m-2) := by
  induction D using Finset.strongInductionOn generalizing m with
  | _ I ih =>
    have h1 : (43:ℚ) ≤ m := by exact_mod_cast hm
    rcases I.eq_empty_or_nonempty with he|hn
    · rw [he,Finset.prod_empty,le_div_iff₀ (by linarith)];linarith
    let p := I.min' hn
    have hp : p ∈ I := I.min'_mem hn
    obtain ⟨hs,hmp,he,hc⟩ := hd p hp
    have hp0 := hm.trans hmp
    have hD : ∀ r ∈ I.erase p, r ∈ s.primeFactors ∧ 2*p ≤ r ∧
        s.factorization r=k ∧ charge s q r=1 := by
      intro r hr
      obtain ⟨hne,hr'⟩ := Finset.mem_erase.mp hr
      obtain ⟨hr1,_,hr2,hr3⟩ := hd r hr'
      have hpr : p < r := lt_of_le_of_ne (I.min'_le _ hr') hne.symm
      exact ⟨hr1,pure_gap d ho oq hs hr1 hp0 hk he hr2 hc hr3 hpr,hr2,hr3⟩
    have h0 := ih (I.erase p) (Finset.erase_ssubset hp) (m:=2*p) (by omega) hD
    have h2 : (m:ℚ) ≤ p := by exact_mod_cast hmp
    rw [← Finset.mul_prod_erase _ _ hp]
    refine (mul_le_mul (rate_bound d hs) h0 (Finset.prod_nonneg
      (fun x _ => rate_nonneg s x)) (div_nonneg (by positivity) (by linarith))).trans ?_
    push_cast
    refine (rate_step (x:=p) (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

end Supply

end RedBOneOutsideHighValuationAux
