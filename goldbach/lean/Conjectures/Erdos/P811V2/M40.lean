import Conjectures.Erdos.P811V2.BatchJX
import Conjectures.Erdos.P811V2.M39
open aY.vQ renaming lateForbidden → KW, someRule → XV
open bF.dH renaming baseColor → QJ, low → KE
open Bool renaming and_self → Z4
open Equiv renaming Perm → Z5
open Finset renaming sum_congr → Z6, sum_comm → Z7, sum_mul → Z8, mul_sum → Z9, sum_le_sum → ZA, sum_filter → ZB, mem_univ → ZC
open List renaming all_append → Zz0
open cP.Rule renaming linkPos → zLP, noRainbow → zNR, matchPos → zMP, matchWitness → zMW, balanceCut → zBC
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
namespace aY
def a0L (i: Fin N5.prem): vQ N5.plan :=
  ([
    XV (KE (.anchor 0 1 6)),
    XV (KE (.anchor 0 1 8)),
    XV (KE (.anchor 0 1 9)),
    XV (KE (zLP 0 4 2)),
    XV (KE (zLP 1 2 0)),
    XV (KE (zLP 1 2 1)),
    XV (KE (zLP 1 2 2)),
    XV (KE (zLP 2 4 2)),
    XV (KE (zLP 3 4 0)),
    XV (KE (zLP 5 4 1)),
    XV (KE (zLP 6 4 0)),
    XV (KE (.project 7)),
    XV (KE (zLP 7 1 1)),
    XV (KE (zLP 7 2 1)),
    XV (KE (zLP 7 2 2)),
    XV (KE (zLP 7 3 2)),
    XV (KE (zLP 7 4 1)),
    XV (KE (zLP 7 5 0)),
    XV (KE (zLP 7 5 1)),
    XV (KE (.project 8)),
    XV (KE (zLP 8 0 1)),
    XV (KE (zLP 8 2 0)),
    XV (KE (zLP 8 2 1)),
    XV (KE (zLP 8 3 0)),
    XV (KE (zLP 8 3 1)),
    XV (KE (zLP 8 4 1)),
    XV (KE (zLP 9 3 0)),
    XV (KE (zLP 9 4 1)),
    XV (KE (.project 10)),
    XV (KE (zLP 10 0 2)),
    XV (KE (zLP 10 1 1)),
    XV (KE (zLP 10 2 2)),
    XV (KE (zLP 10 3 0)),
    XV (KE (zLP 10 4 1)),
    XV (KE (zLP 10 5 0)),
    XV (KE (zLP 11 0 1)),
    XV (KE (zLP 11 1 2)),
    XV (KE (zLP 11 2 1)),
    XV (KE (zLP 11 3 1)),
    XV (KE (zLP 11 4 0)),
    XV (KE (zLP 11 4 2)),
    XV (KE (zLP 11 5 1)),
    XV (KE (zLP 12 0 1)),
    XV (KE (zLP 12 1 2)),
    XV (KE (zLP 12 2 1)),
    XV (KE (zLP 12 3 1)),
    XV (KE (zLP 12 4 0)),
    XV (KE (zLP 12 5 1)),
    XV (KE (.project 13)),
    XV (KE (zLP 13 1 2)),
    XV (KE (zLP 13 2 0)),
    XV (KE (zLP 13 3 1)),
    XV (KE (zLP 13 4 0)),
    XV (KE (zLP 13 5 0)),
    XV (KE (zLP 14 4 1)),
    XV (KE (zLP 15 4 2)),
    XV (KE (zLP 18 4 2)),
    XV (KE (zLP 20 4 0)),
    XV (KE (zLP 21 4 1)),
    KW 0 [1,5,7,9],
    KW 0 [1,6,9,10],
    KW 0 [1,6,9,11],
    KW 0 [1,8,10,11],
    XV (KE (zNR 0 1 1 12)),
    XV (KE (zNR 0 1 1 14)),
    XV (KE (zNR 0 1 3 11)),
    XV (KE (zNR 0 1 5 13)),
    XV (KE (zNR 0 1 6 10)),
    XV (KE (zNR 0 1 7 9)),
    XV (KE (zNR 0 1 9 3)),
    XV (KE (zNR 0 1 11 3)),
    XV (KE (zNR 0 1 12 1)),
    XV (KE (zNR 0 1 14 1)),
    XV (KE (zNR 0 2 11 6)),
    XV (KE (zNR 0 2 13 10)),
    XV (KE (zNR 1 2 4 10)),
    XV (KE (zNR 1 2 6 10)),
    XV (KE (zNR 1 2 11 3)),
    XV (KE (zNR 1 2 11 6)),
    XV (KE (zNR 1 2 13 0)),
    XV (KE (zNR 1 2 13 5)),
    .lateTwo ⟨1,by decide⟩ ⟨7,by decide⟩ 2 0,
    .lateTwo ⟨1,by decide⟩ ⟨8,by decide⟩ 2 1,
    .lateTwo ⟨1,by decide⟩ ⟨8,by decide⟩ 2 5,
    .lateTwo ⟨1,by decide⟩ ⟨8,by decide⟩ 4 2,
    .lateTwo ⟨1,by decide⟩ ⟨13,by decide⟩ 2 0,
    .lateTwo ⟨4,by decide⟩ ⟨8,by decide⟩ 4 2,
    .lateTwo ⟨8,by decide⟩ ⟨9,by decide⟩ 2 4,
    .lateTwo ⟨8,by decide⟩ ⟨9,by decide⟩ 3 0,
    .lateTwo ⟨8,by decide⟩ ⟨9,by decide⟩ 3 1,
    .lateTwo ⟨8,by decide⟩ ⟨9,by decide⟩ 3 2,
    .lateTwo ⟨8,by decide⟩ ⟨9,by decide⟩ 3 5,
    .lateTwo ⟨8,by decide⟩ ⟨12,by decide⟩ 2 4,
    .lateTwo ⟨8,by decide⟩ ⟨16,by decide⟩ 2 4,
    .lateTwo ⟨8,by decide⟩ ⟨17,by decide⟩ 2 4,
    .lateTwo ⟨8,by decide⟩ ⟨19,by decide⟩ 2 4,
    XV (KE (.colored 4)),
    XV (KE (zMP 8 3 0)),
    XV (KE (zMP 7 5 0)),
    XV (KE (zMW 0 2 0)),
    XV (KE (zMW 0 2 1)),
    XV (KE (zMW 0 2 2)),
    XV (KE (zMW 0 2 3)),
    XV (KE (zMW 0 2 4)),
    XV (KE (zMW 0 2 5)),
    XV (KE (zBC 0 4 8 1 3)),
    XV (KE (zBC 0 4 32 1 5))
  ]: List (vQ N5.plan))[i.val]?.getD (XV (QJ 0 0))
def R6 (i: Fin Kz.prem): vQ Kz.plan :=
  ([
    XV (QJ 2 2),
    XV (KE (.anchor 0 1 4)),
    XV (KE (.anchor 0 1 8)),
    XV (KE (.anchor 0 1 9)),
    XV (KE (.project 1)),
    XV (KE (zLP 1 3 2)),
    XV (KE (zLP 1 4 1)),
    XV (KE (zLP 1 5 1)),
    XV (KE (zLP 2 2 0)),
    XV (KE (zLP 2 2 1)),
    XV (KE (zLP 2 2 2)),
    XV (KE (.project 4)),
    XV (KE (zLP 4 0 1)),
    XV (KE (zLP 4 1 2)),
    XV (KE (zLP 4 2 1)),
    XV (KE (zLP 4 3 1)),
    XV (KE (zLP 4 4 0)),
    XV (KE (zLP 4 5 1)),
    XV (KE (.project 6)),
    XV (KE (zLP 6 0 1)),
    XV (KE (zLP 6 1 2)),
    XV (KE (zLP 6 2 1)),
    XV (KE (zLP 6 3 0)),
    XV (KE (zLP 6 4 1)),
    XV (KE (zLP 6 5 0)),
    XV (KE (.project 9)),
    XV (KE (zLP 9 0 1)),
    XV (KE (zLP 9 3 0)),
    XV (KE (zLP 9 3 1)),
    XV (KE (zLP 9 3 2)),
    XV (KE (zLP 9 4 1)),
    XV (KE (.project 11)),
    XV (KE (zLP 11 3 2)),
    XV (KE (zLP 11 4 1)),
    XV (KE (.project 12)),
    XV (KE (zLP 12 0 2)),
    XV (KE (zLP 12 1 1)),
    XV (KE (zLP 12 2 2)),
    XV (KE (zLP 12 3 0)),
    XV (KE (zLP 12 3 2)),
    XV (KE (zLP 12 4 1)),
    XV (KE (zLP 12 5 0)),
    XV (KE (zLP 12 5 2)),
    XV (KE (.project 14)),
    XV (KE (zLP 14 0 1)),
    XV (KE (zLP 14 1 2)),
    XV (KE (zLP 14 2 1)),
    XV (KE (zLP 14 3 1)),
    XV (KE (zLP 14 4 0)),
    XV (KE (zLP 14 5 1)),
    XV (KE (zLP 15 1 2)),
    XV (KE (zLP 15 3 1)),
    XV (KE (zLP 15 4 0)),
    XV (KE (zLP 15 5 0)),
    XV (KE (zLP 16 0 1)),
    XV (KE (zLP 16 1 1)),
    XV (KE (zLP 16 4 1)),
    XV (KE (zLP 16 5 0)),
    XV (KE (.project 23)),
    XV (KE (zLP 23 0 0)),
    XV (KE (zLP 23 1 2)),
    XV (KE (zLP 23 2 2)),
    XV (KE (zLP 23 3 0)),
    XV (KE (zLP 23 4 0)),
    XV (KE (zLP 23 5 1)),
    KW 0 [1,2,3,6],
    KW 0 [1,3,4,9],
    KW 0 [1,6,9,10],
    KW 2 [2,6,9,10],
    XV (KE (zNR 0 1 1 12)),
    XV (KE (zNR 0 1 1 14)),
    XV (KE (zNR 0 1 6 10)),
    XV (KE (zNR 0 1 6 11)),
    XV (KE (zNR 0 1 9 3)),
    XV (KE (zNR 0 1 12 1)),
    XV (KE (zNR 0 1 14 1)),
    XV (KE (zNR 0 2 6 11)),
    XV (KE (zNR 0 2 9 8)),
    XV (KE (zNR 0 2 11 6)),
    XV (KE (zNR 0 2 13 10)),
    XV (KE (zNR 1 2 2 8)),
    XV (KE (zNR 1 2 4 10)),
    XV (KE (zNR 1 2 6 10)),
    XV (KE (zNR 1 2 13 0)),
    XV (KE (zNR 1 2 13 5)),
    .lateTwo ⟨1,by decide⟩ ⟨9,by decide⟩ 0 3,
    .lateTwo ⟨1,by decide⟩ ⟨9,by decide⟩ 1 3,
    .lateTwo ⟨1,by decide⟩ ⟨9,by decide⟩ 2 3,
    .lateTwo ⟨2,by decide⟩ ⟨9,by decide⟩ 2 1,
    .lateTwo ⟨2,by decide⟩ ⟨9,by decide⟩ 2 5,
    .lateTwo ⟨2,by decide⟩ ⟨15,by decide⟩ 2 0,
    .lateTwo ⟨9,by decide⟩ ⟨11,by decide⟩ 3 0,
    .lateTwo ⟨9,by decide⟩ ⟨11,by decide⟩ 3 1,
    .lateTwo ⟨9,by decide⟩ ⟨11,by decide⟩ 3 2,
    .lateTwo ⟨9,by decide⟩ ⟨11,by decide⟩ 3 5,
    .lateTwo ⟨9,by decide⟩ ⟨15,by decide⟩ 2 1,
    .lateTwo ⟨9,by decide⟩ ⟨15,by decide⟩ 3 2,
    .lateTwo ⟨9,by decide⟩ ⟨16,by decide⟩ 2 0,
    .lateTwo ⟨9,by decide⟩ ⟨16,by decide⟩ 2 3,
    .lateTwo ⟨9,by decide⟩ ⟨16,by decide⟩ 3 2,
    XV (KE (zMP 2 2 0)),
    XV (KE (zMP 9 3 0)),
    XV (KE (zMW 0 3 0)),
    XV (KE (zMW 0 3 1)),
    XV (KE (zMW 0 3 2)),
    XV (KE (zMW 0 3 3)),
    XV (KE (zMW 0 3 4)),
    XV (KE (zMW 0 3 5)),
    XV (KE (zBC 0 8 4 0 2)),
    XV (KE (zBC 0 8 8 1 3))
  ]: List (vQ Kz.plan))[i.val]?.getD (XV (QJ 0 0))
def a0M (i: Fin N6.prem): vQ N6.plan :=
  ([
    XV (KE (.anchor 0 1 8)),
    XV (KE (.anchor 0 1 9)),
    XV (KE (zLP 1 2 0)),
    XV (KE (zLP 1 2 1)),
    XV (KE (zLP 1 2 2)),
    XV (KE (zLP 2 0 1)),
    XV (KE (zLP 2 2 1)),
    XV (KE (zLP 2 5 1)),
    XV (KE (zLP 3 0 1)),
    XV (KE (zLP 3 2 1)),
    XV (KE (zLP 3 5 1)),
    XV (KE (zLP 4 2 1)),
    XV (KE (zLP 4 5 1)),
    XV (KE (zLP 6 0 2)),
    XV (KE (zLP 6 2 2)),
    XV (KE (zLP 6 5 1)),
    XV (KE (zLP 7 0 0)),
    XV (KE (zLP 7 2 0)),
    XV (KE (zLP 7 5 2)),
    XV (KE (.project 9)),
    XV (KE (zLP 9 0 1)),
    XV (KE (zLP 9 3 0)),
    XV (KE (zLP 9 3 1)),
    XV (KE (zLP 9 3 2)),
    XV (KE (zLP 9 4 1)),
    XV (KE (zLP 10 0 2)),
    XV (KE (zLP 10 5 1)),
    XV (KE (.project 12)),
    XV (KE (zLP 12 0 2)),
    XV (KE (zLP 12 1 1)),
    XV (KE (zLP 12 2 2)),
    XV (KE (zLP 12 3 0)),
    XV (KE (zLP 12 4 1)),
    XV (KE (zLP 12 5 0)),
    XV (KE (zLP 13 0 1)),
    XV (KE (zLP 13 2 1)),
    XV (KE (zLP 13 5 1)),
    XV (KE (zLP 14 0 1)),
    XV (KE (zLP 14 2 1)),
    XV (KE (zLP 14 5 1)),
    XV (KE (zLP 15 3 1)),
    XV (KE (zLP 15 4 0)),
    XV (KE (zLP 15 5 0)),
    XV (KE (zLP 16 1 1)),
    XV (KE (zLP 16 4 1)),
    XV (KE (zLP 16 5 0)),
    XV (KE (zLP 19 0 2)),
    XV (KE (zLP 19 2 0)),
    XV (KE (zLP 19 5 0)),
    XV (KE (zLP 20 0 1)),
    XV (KE (zLP 20 2 1)),
    XV (KE (zLP 20 5 1)),
    XV (KE (zLP 21 2 1)),
    XV (KE (zLP 21 5 1)),
    KW 0 [1,6,9,10],
    XV (KE (zNR 0 1 0 13)),
    XV (KE (zNR 0 1 1 12)),
    XV (KE (zNR 0 1 1 14)),
    XV (KE (zNR 0 1 5 13)),
    XV (KE (zNR 0 1 6 10)),
    XV (KE (zNR 0 1 6 11)),
    XV (KE (zNR 0 1 9 3)),
    XV (KE (zNR 0 1 11 3)),
    XV (KE (zNR 0 1 12 1)),
    XV (KE (zNR 0 1 14 1)),
    XV (KE (zNR 0 2 6 11)),
    XV (KE (zNR 0 2 13 10)),
    XV (KE (zNR 1 2 4 10)),
    XV (KE (zNR 1 2 6 10)),
    XV (KE (zNR 1 2 8 2)),
    XV (KE (zNR 1 2 13 0)),
    XV (KE (zNR 1 2 13 3)),
    XV (KE (zNR 1 2 13 5)),
    .lateTwo ⟨1,by decide⟩ ⟨9,by decide⟩ 2 1,
    .lateTwo ⟨1,by decide⟩ ⟨9,by decide⟩ 2 5,
    .lateTwo ⟨1,by decide⟩ ⟨15,by decide⟩ 2 0,
    .lateTwo ⟨4,by decide⟩ ⟨9,by decide⟩ 0 3,
    .lateTwo ⟨9,by decide⟩ ⟨10,by decide⟩ 3 2,
    .lateTwo ⟨9,by decide⟩ ⟨11,by decide⟩ 3 0,
    .lateTwo ⟨9,by decide⟩ ⟨11,by decide⟩ 3 2,
    .lateTwo ⟨9,by decide⟩ ⟨11,by decide⟩ 3 5,
    .lateTwo ⟨9,by decide⟩ ⟨15,by decide⟩ 2 1,
    .lateTwo ⟨9,by decide⟩ ⟨15,by decide⟩ 3 2,
    .lateTwo ⟨9,by decide⟩ ⟨16,by decide⟩ 2 0,
    .lateTwo ⟨9,by decide⟩ ⟨16,by decide⟩ 2 3,
    .lateTwo ⟨9,by decide⟩ ⟨21,by decide⟩ 3 0,
    .lateTwo ⟨12,by decide⟩ ⟨19,by decide⟩ 5 2,
    XV (KE (zMP 1 2 0)),
    XV (KE (zMW 0 3 0)),
    XV (KE (zMW 0 3 1)),
    XV (KE (zMW 0 3 3)),
    XV (KE (zMW 0 3 4)),
    XV (KE (zMW 0 3 5)),
    XV (KE (zBC 0 8 4 0 2)),
    XV (KE (zMW 1 1 0)),
    XV (KE (zMW 1 1 2)),
    XV (KE (zMW 1 1 5)),
    XV (KE (zMW 1 2 0)),
    XV (KE (zMW 1 2 2)),
    XV (KE (zMW 1 2 5)),
    XV (KE (zMW 1 4 0)),
    XV (KE (zMW 1 4 2)),
    XV (KE (zMW 1 4 5)),
    XV (KE (zMP 9 3 1)),
    XV (KE (zBC 1 22 26 5 3))
  ]: List (vQ N6.plan))[i.val]?.getD (XV (QJ 0 0))
def Jq (i: Fin EW.prem): vQ EW.plan :=
  ([
    XV (KE (.anchor 0 1 4)),
    XV (KE (.anchor 0 1 6)),
    XV (KE (.anchor 0 1 8)),
    XV (KE (.anchor 0 1 9)),
    XV (KE (zLP 0 4 1)),
    XV (KE (zLP 0 5 0)),
    XV (KE (zLP 1 2 0)),
    XV (KE (zLP 1 2 1)),
    XV (KE (zLP 1 2 2)),
    XV (KE (zLP 1 5 2)),
    XV (KE (zLP 2 4 2)),
    XV (KE (zLP 2 5 1)),
    XV (KE (zLP 3 5 1)),
    XV (KE (.project 4)),
    XV (KE (zLP 4 2 2)),
    XV (KE (zLP 4 3 1)),
    XV (KE (zLP 4 4 1)),
    XV (KE (zLP 4 5 0)),
    XV (KE (zLP 5 0 1)),
    XV (KE (zLP 5 2 1)),
    XV (KE (zLP 5 3 0)),
    XV (KE (zLP 5 4 0)),
    XV (KE (zLP 5 4 1)),
    XV (KE (zLP 5 5 0)),
    XV (KE (zLP 5 5 1)),
    XV (KE (.project 6)),
    XV (KE (zLP 6 1 2)),
    XV (KE (zLP 6 3 0)),
    XV (KE (zLP 6 4 1)),
    XV (KE (zLP 6 5 1)),
    XV (KE (zLP 7 3 1)),
    XV (KE (zLP 7 4 0)),
    XV (KE (zLP 7 5 1)),
    XV (KE (zLP 8 0 1)),
    XV (KE (zLP 8 2 1)),
    XV (KE (zLP 8 3 1)),
    XV (KE (zLP 8 4 0)),
    XV (KE (zLP 8 5 1)),
    XV (KE (.project 9)),
    XV (KE (zLP 9 1 0)),
    XV (KE (zLP 9 2 1)),
    XV (KE (zLP 9 3 2)),
    XV (KE (zLP 9 4 0)),
    XV (KE (zLP 9 5 1)),
    XV (KE (zLP 9 5 2)),
    XV (KE (.project 10)),
    XV (KE (zLP 10 0 2)),
    XV (KE (zLP 10 1 0)),
    XV (KE (zLP 10 2 2)),
    XV (KE (zLP 10 3 1)),
    XV (KE (zLP 10 4 0)),
    XV (KE (zLP 10 5 1)),
    XV (KE (zLP 11 1 0)),
    XV (KE (zLP 11 4 1)),
    XV (KE (zLP 11 5 1)),
    XV (KE (zLP 12 0 0)),
    XV (KE (zLP 12 2 0)),
    XV (KE (zLP 12 3 0)),
    XV (KE (zLP 12 4 1)),
    XV (KE (zLP 12 5 0)),
    XV (KE (zLP 13 0 0)),
    XV (KE (zLP 13 2 0)),
    XV (KE (zLP 13 3 0)),
    XV (KE (zLP 13 4 1)),
    XV (KE (zLP 13 5 0)),
    XV (KE (zLP 14 2 0)),
    XV (KE (zLP 14 3 0)),
    XV (KE (zLP 14 5 0)),
    XV (KE (zLP 15 0 0)),
    XV (KE (zLP 15 2 0)),
    XV (KE (zLP 15 3 0)),
    XV (KE (zLP 15 4 2)),
    XV (KE (zLP 15 5 0)),
    XV (KE (zLP 16 0 0)),
    XV (KE (zLP 16 2 0)),
    XV (KE (zLP 16 3 0)),
    XV (KE (zLP 16 5 0)),
    XV (KE (zLP 17 0 0)),
    XV (KE (zLP 17 2 0)),
    XV (KE (zLP 17 3 1)),
    XV (KE (zLP 17 4 2)),
    XV (KE (zLP 17 5 1)),
    XV (KE (zLP 18 2 0)),
    XV (KE (zLP 18 3 1)),
    XV (KE (zLP 18 5 1)),
    XV (KE (.project 19)),
    XV (KE (zLP 19 0 0)),
    XV (KE (zLP 19 1 1)),
    XV (KE (zLP 19 2 0)),
    XV (KE (zLP 19 3 1)),
    XV (KE (zLP 19 4 0)),
    XV (KE (zLP 19 5 1)),
    XV (KE (.project 20)),
    XV (KE (zLP 20 0 0)),
    XV (KE (zLP 20 2 0)),
    XV (KE (zLP 20 2 1)),
    XV (KE (zLP 20 3 0)),
    XV (KE (zLP 20 3 1)),
    XV (KE (zLP 20 3 2)),
    XV (KE (zLP 20 4 0)),
    XV (KE (zLP 21 4 1)),
    KW 1 [1,2,3,6],
    KW 1 [1,5,7,8],
    KW 1 [1,6,9,10],
    KW 1 [1,5,7,11],
    KW 1 [4,6,8,11],
    XV (KE (zNR 0 1 1 12)),
    XV (KE (zNR 0 1 1 14)),
    XV (KE (zNR 0 1 3 11)),
    XV (KE (zNR 0 1 7 4)),
    XV (KE (zNR 0 1 7 9)),
    XV (KE (zNR 0 1 10 6)),
    XV (KE (zNR 0 1 11 3)),
    XV (KE (zNR 0 1 12 1)),
    XV (KE (zNR 0 1 13 0)),
    XV (KE (zNR 0 1 13 5)),
    XV (KE (zNR 0 1 14 1)),
    XV (KE (zNR 0 2 1 14)),
    XV (KE (zNR 0 2 4 10)),
    XV (KE (zNR 0 2 6 10)),
    XV (KE (zNR 0 2 8 2)),
    XV (KE (zNR 0 2 11 3)),
    XV (KE (zNR 0 2 11 6)),
    XV (KE (zNR 0 2 13 0)),
    XV (KE (zNR 0 2 13 5)),
    XV (KE (zNR 1 2 6 11)),
    XV (KE (zNR 1 2 9 8)),
    XV (KE (zNR 1 2 11 6)),
    XV (KE (zNR 1 2 13 10)),
    .lateTwo ⟨1,by decide⟩ ⟨6,by decide⟩ 2 0,
    .lateTwo ⟨1,by decide⟩ ⟨9,by decide⟩ 2 0,
    .lateTwo ⟨1,by decide⟩ ⟨20,by decide⟩ 2 1,
    .lateTwo ⟨1,by decide⟩ ⟨20,by decide⟩ 2 5,
    .lateTwo ⟨1,by decide⟩ ⟨20,by decide⟩ 4 2,
    .lateTwo ⟨3,by decide⟩ ⟨20,by decide⟩ 4 2,
    .lateTwo ⟨4,by decide⟩ ⟨10,by decide⟩ 0 5,
    .lateTwo ⟨6,by decide⟩ ⟨20,by decide⟩ 2 3,
    .lateTwo ⟨7,by decide⟩ ⟨20,by decide⟩ 0 3,
    .lateTwo ⟨7,by decide⟩ ⟨20,by decide⟩ 2 3,
    .lateTwo ⟨7,by decide⟩ ⟨20,by decide⟩ 4 2,
    .lateTwo ⟨7,by decide⟩ ⟨20,by decide⟩ 5 3,
    .lateTwo ⟨8,by decide⟩ ⟨20,by decide⟩ 4 2,
    .lateTwo ⟨10,by decide⟩ ⟨21,by decide⟩ 0 5,
    .lateTwo ⟨11,by decide⟩ ⟨20,by decide⟩ 0 2,
    .lateTwo ⟨11,by decide⟩ ⟨20,by decide⟩ 2 3,
    .lateTwo ⟨11,by decide⟩ ⟨20,by decide⟩ 3 2,
    .lateTwo ⟨14,by decide⟩ ⟨20,by decide⟩ 0 3,
    .lateTwo ⟨14,by decide⟩ ⟨20,by decide⟩ 4 2,
    .lateTwo ⟨16,by decide⟩ ⟨20,by decide⟩ 4 2,
    .lateTwo ⟨18,by decide⟩ ⟨20,by decide⟩ 0 3,
    .lateTwo ⟨18,by decide⟩ ⟨20,by decide⟩ 4 2,
    XV (KE (.colored 4)),
    XV (KE (.colored 5)),
    XV (KE (zMP 4 1 0)),
    XV (KE (zMP 1 2 0)),
    XV (KE (zMW 0 1 0)),
    XV (KE (zMW 0 1 2)),
    XV (KE (zMW 0 1 3)),
    XV (KE (zMW 0 1 4)),
    XV (KE (zMW 0 1 5)),
    XV (KE (zMW 0 2 0)),
    XV (KE (zMW 0 2 2)),
    XV (KE (zMW 0 2 3)),
    XV (KE (zMW 0 2 4)),
    XV (KE (zMW 0 2 5)),
    XV (KE (zMW 0 3 0)),
    XV (KE (zMW 0 3 1)),
    XV (KE (zMW 0 3 2)),
    XV (KE (zMW 0 3 3)),
    XV (KE (zMW 0 3 4)),
    XV (KE (zMW 0 3 5)),
    XV (KE (zMW 0 4 0)),
    XV (KE (zMW 0 4 2)),
    XV (KE (zMW 0 4 3)),
    XV (KE (zMW 0 4 5)),
    XV (KE (zMP 20 3 0)),
    XV (KE (zBC 0 8 4 0 2)),
    XV (KE (zBC 0 18 18 0 1)),
    XV (KE (zBC 0 14 11 5 3)),
    XV (KE (zBC 0 22 22 0 2))
  ]: List (vQ EW.plan))[i.val]?.getD (XV (QJ 0 0))
end aY
end
section

end
section
namespace bF.Recursive.abp
private def Ak: List (dH plan):= dH.rows plan 40 0x8033980cd6033180ce4033100ce2033480cd0033000cc061501194047401190046b011a80462011a40468011d40265009900273009ac0272009880269009a00275001b40065001d0006b0018c0062001a40061001a0006000
private lemma D9: Ak.all dH.ok=true:= XJ
private def yJ: List (dH plan):= dH.rows plan 40 0x14073101ce2073081ce0073001cc0e0d031d00c6c031cc0c63031a80c62031c40c6d029940a74029cc0a6b029c80a62029a40a68029d4086d02194086c0219008730218c0872021a808710218408600218102a033280ce8033
private lemma Da: yJ.all dH.ok=true:= XJ
private def yT: List (dH plan):= dH.rows plan 40 0x624a2a4a69ca40ca4f4256c206c265c23dc26d42454274c21442234259c268422ea20ea22e220e2244a23ca21ca24c224ba25b226aa262a24a2249a268a260a25404b5a073a01cd8073201ce6073181ce4073
private lemma Db: yT.all dH.ok=true:= XJ
private def Bc: List (dH plan):= dH.rows plan 40 0x110cd0c90c50c00228435231006b08cc8c88c10129402b40c400ac033032034211a152111458a1140e04e540e00ea80e00ea40e00e700a00e680a00e2e943d945c944c946a94799418949794c594
private lemma ED: Bc.all dH.ok=true:= XJ
private def Bd: List (dH plan):= dH.rows plan 40 0x10005ad68d66d62d60bbec76dfdc78309070c180724350774840730b2c710b2c75471c75071c7a201078d0107850107b46946181d5d19518d1851ac1a419c1941820653060019441ab1880558c6181553180055a86
private lemma EH: Bd.all dH.ok=true:= XJ
private def Bh: List (dH plan):= dH.rows plan 40 0x1c4cae226369131b3898dc44c2d226167130b8897da44bece25f7112eb489759c4baf425b7812dbb096dc44b2d22596712cba0789480912a24b0304a80009412581e0530340a20381440e02801c0500300aa0301500602a8000530000a105a17b56956756356
private lemma EI: Bh.all dH.ok=true:= XJ
private def F3: List (dH plan):= dH.rows plan 40 0x489fde04fee227d6913eb389f5c44f6d227b6713dbd09e5e04f2c82797a13bbc09dd904eef42757813ab209d5ec4e6f427378139b889c5a44e2f027171137b489bd9c4def426d78136b209b5c44d6d226b67135b889a5a44d2ce2697a133bc099d904cee226569132b
private lemma MW: F3.all dH.ok=true:= XJ
private def Jr: List (dH plan):= dH.rows plan 40 0x98a65a4532c19114bb48a5d9c52ee22956914ab38a55e8526f029376149b88a45a4522ce2917a147bc0a3d9051ee228d7a146bc0a35c4516d228b67145b88a25e8512f028971143b48a1d9c50ef428578142b20a15c4506d228367141b88a05a4502ce2817113fb
private lemma MY: Jr.all dH.ok=true:= XJ
private def Jt: List (dH plan):= dH.rows plan 40 0x98b15a458ace2c379160bc0b05e457ed22bf7315eb48af5cc576d22bb7915cb48ae5e456ef02b76715ab98acda4566f22b178158bc8abda455ee62ad69156bc8aada4556e62a969154bc8a9da454ece2a579151b48a8d9c542f229f6914fbc8a75a453ae629b6914db
private lemma MZ: Jt.all dH.ok=true:= XJ
private def Ju: List (dH plan):= dH.rows plan 17 0x1cc8b5da45aef22d56916abc8b4da45a6f22d169168b38b3dcc59ad22cd67165bc8b25a4592e62c769163b
private lemma N4: Ju.all dH.ok=true:= XJ
def vF: tL plan :=
  ⟨.mixed 0 1,Ak ++ yJ ++ yT ++ Bc ++ Bd ++ Bh ++ F3 ++ Jr ++ Jt ++ Ju,9,0x4f00134004900000b200000003c351315400000f14400000007c6a00231500000000003c352a80000552880000000f800001a0007c76352a00000550014400542280000d30015400542314000000007800000f0d4aa00000001a5500084002628800005523000005500000000d2a9448a00000ac001f000003e35000001a510011800452a12c00000008000000f0d4aa000014000552880000550014400002a80000550000038002a8e0a24b22800002b0007c00000f8d400510019000002880000130007c00001a8003e41000380000098003e0000000aa3500038c850220ec00452a0000036000006c510034c005500000003828800aa4b001508c4c⟩
lemma vH: vF.Fj=true:= by
  change (Ak ++ yJ ++ yT ++ Bc ++ Bd ++ Bh ++ F3 ++ Jr ++ Jt ++ Ju).all dH.ok=true
  simp only [Zz0,Z4,D9,Da,Db,ED,EH,EI,MW,MY,MZ,N4]
private def rawBank : j8.kD := (.join 240 (.join 120 (.join 60 (.blob 0 60 false 0xb90148085014809b014009301380cb01300ab013008901300a9012808701280c7012008501200c301180a301180bd011007d0110075010804d012c049011c045010c00a02dc040020c04002d403e020403e02cc03c02ac03c01fc03c02c403a01f403a02bc0380284038026403601cc036010403f00f403b00e403700200c900d008300d00c700c808100c80a900c00a500b807d00b809f00b009700a80b700a007b00a007900980b300900ab00900b1008807500880a1008009900780c900700ad007007b00700c700680a900600770060075005809f00500730050097004801d006c019005c015004c002 0x7620746072a070e06f206d606ba069e06820666064a062e061205f605da05be05a205400524050804ec04d004b40498047c046004440428040c03f003d403720356033a031e030202e602ca02ae02920276025a023e0222020601ea01ce01b20196017a015e01420126010a00ee00d200b6009a007e00620000) (.blob 60 60 false 0xc602600b802600c802580be02480c002380c202300ae02300c602200bc02200c802180be02180ca02100b202080b601f80c401e00c801c809a0230092023009a022809202280a0021009e021009602100a202080a202000a601f80aa01f00a801f00a201e80a201e00aa01d00a801d00ca03180c202c809901c00cb01b809701b808f01b80c901b008d01b00c501a809301a808901a80bf01a008301a00b7019807b019807101bc06d01ac069019c0100284064030c062027c0620304060022c060026c05e021c05e02e405c029c058023405802f405602ec054028c054 0x6f206d606ba069e06820666064a062e061205f605da05be05a20586056a054e0532051604fa04de04c204a6048a046e04520436041a03fe03e203c603aa038e0372033a031e030202e602ca02ae02920276025a023e0222020601ea01ce016c01500134011800fc00e000c400a8008c007000540038001c0000)) (.join 180 (.blob 120 60 false 0x43c06c01b410e01ac10c01a410a019c1080194106018c1040184102017c10003fc05c01740fe03f405a016c0fc01640fa03e4056015c0f803dc054014c0f403c404e01340ee012c0ec01240ea011c0e801140e60394042010c0e4010403503880e100f803f00cc0e000f4031037803b00bc0dc036c02c035c02800a401d03580d50098027006c0d400940190348023005c0d00024003004400b01c4065016404d010403500a401d01b4061015404900f4031009401901ac05f014c04700ec02f008c017019804c01a801c01c001601c0014015001a015001602c80ac02d00aa02e00a802d80a802e80a402f00a202c00a0030009e031809a 0x7c407a8078c077007540738071c070006e406c806ac069006740658063c0620060405e805cc05b005940578055c05400524050804ec04c204a6047c04520428040c03f003c603aa03800356032c031e0310030202f40284021401a40188016c01500134011800fc00e000c400a8008c007000540038001c0000) (.blob 180 60 false 0x9609900a00988098098809609880a00980098098009609800a00978098097809609780a009700980970096097008c096808a096808809680a00960098096009609601af01c01af011807101bc06b0194063017c055014404f013404b011c03d00e403700c402d00ac025008401f0064015004c1aa06b406006b401a01b4069019c061017405b0164057014c0490114043010403f00ec03500cc02f00a4027008c01d006c01706a81a901b01a901801a900e01a701a01a701981a701681a701001a700f81a700701a70060144056c159055c153050c14104fc13b0104029056803f009c15800f40250558039008415205140120134142012c140012413e011413a039010d04040f503740d103d8113041c0ef038c0d7035010f043410b04240eb03a40e703940f0044c111043c10d042c0da041c105040c10103bc0ed03ac0e90438107041410103fc0fd03f80fb03e40f5038c0e103740d703540d103f00fb03e40f5038c0e103740d703540d104300ef03b40eb038c0e1037c0d703540d304000ef03b40eb038c0e1037c0d703540d303580ed03ac0e9039c0e503e00ef03ac0e9039c0e503800ef03ac0e9039c0e501c411201bc110 0xdba0d9e0d820d660d4a0d2e0d120cf60cda0cbe0ca20c860c6a0c4e0c320c160bfa0bde0bc20ba60b8a0b6e0a1009f409d8087a085e08420826080a07ee07d207b6079a077e076206e406ba06900666063c0620060405e805cc05b0055c0508048a043603b8036402d8024c01c0013400e0008c0038001c0000))) (.join 360 (.join 300 (.blob 240 60 false 0x22828c028028a026028a025828a0280288023028802282880280286026028602582860230284022828401d8284028028202602820258282028028002602800258280028027e026027e022827e028027c026027c025827c028027a026027a025827a0230278022827801d82780230276022827601d82760230274022827401d827402a827202302720228272028027002602700228270028026e026026e025826e023026c022826c01d826c028026a026026a025826a0280268026026802582680230266022826601d826602802640260264 0x69006740658063c0620060405e805cc05b005940578055c05400524050804ec04d004b40498047c046004440428040c03f003d403b8039c038003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000) (.blob 300 60 false 0x2882c402602c402582c202a02c002282c002a02be02602be02882bc02602bc02882ba02602ba02a02b802602b802a02b602282b602582b402882b202602b202a02b002282b002a02ae02602ae02882ac02602ac02a02aa02602aa02882a802602a802a02a602602a602582a402a02a202602a202582a002a029e026029e02a029c026029c028829a026029a028829802602980a5c2950a4c2910a3c28d0a2c2890a1c2850a0c28109fc27d09ec27909dc27509cc27109bc26d09ac269099c265098c261097c25d096c25906981a8028029602602960258296028029402602940258294023029202282920220292028029002602900258290023028e022828e01d828e028028c023028c 0x8500834081807fc07e007c407a8078c077007540738071c070006e406c806ac069006740658063c0620060405e805cc05b005940578055c05400524050804ec04d004b40498047c046004440428040c03f003d403b801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000)) (.join 420 (.blob 360 60 false 0xa4c28f0a342890a1427909dc27509cc26d099c25b06a010303ac0c8028406b018c05f014404f011c02f006c019005c06b017c04c011c2930a3c28509e427709d427309b4267096c1a806980a0040c0eb028407101bc06b018c05f0154051013c04d012c04700f403700c402b009401f0064015004c10303ac07101bc06b018c05f0154051013c04700e803700ac01f00540130a4c28f0a342890a1427909dc27509cc26d099c25b06a01a6026006d018404900bc01b005c06d018404900ec02f006c01702a406d0184055012403d009406d018404900ec02f007401b005c06d0184053012403b00bc023007401b005c06d0184049008801d006c017014801d006c01701b4061014c049010c03b00bc023007401b005c0f803ac0e70394061014c0490118043010403b00bc023007401b005c06d0184053012404300ec02f008c01d006c019005c0f901b4061014c049011c04300ec02f008c01d006c019005c10f042c049011c045010c02603e406d01840530124047010c03b00bc027008c01d006c019005c0f902a406d01840530124047010c03b00bc027008c01d006c019005c0f902a806d0184053012c049011c043010403b00d402f009c023007401b005c0ab01b4061015404900c401903e406d0184053012c049011c045010c04100fc03b00d402f009c023007401b005c06d0184049010001903e40d701b4069019c06101640530124045010c04100fc03b00d403300bc027008c01d006c017032001d006c019005c0be014c04700ec02f008c017043c10903ac0e70394053011c03b00bc026008c017043c0fb03e40f503740d102a00610134049011c043007401b03e00e501b406101240190230053011c03b00bc023005c061014c0490118043010403f00ec02f008c01d006c01701b4061012402e038c0e1035c0d5018405b014c049011804300ec02f008c01b005c15b0564157050c14104fc13b03d80ef038c0d7028401d006c019005c10f02a0069018405b013404900fc01d006c061017405b014c049011804300ec02f008c01b005c06d01ac069019c061017405b014c04d0124047010c04100fc03b00bc029009c023007401b005c10f042c10903ac0e7039402601a8067017405b014c043010403f00ec03500bc029008c01703f4069019c061011004100fc01d006c10e040c0fd015404d010403f00f4031009401d006c0190b5c2d50b4c2d10b3c2cd0b2c2c90b1c2c50b0c2c10afc2bd0aec2b90adc2b50acc2b10abc2ad0aac2a90a9c2a50a8c2a10a7c29d0a6c29906b01ae02a02d602602d602a02d402602d402a02d202602d202a02d002602d002582ce02882cc02602cc02582ca02a02c802602c802882c602602c6 0x1ebc1d421d0a1c541b121a24195218fe189c183a17ca173e16dc16a4160a15d2152a148213be135c128a11aa10ae104c0f420efc0dc80d820d200c780bb40b600afe0a480a10093e085e07d2072a05f6059404d00452039c01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000) (.blob 420 60 false 0x42810e01a006c03c4093013c083013c04f010403d012803000600a80118054044810c03b8106044005e014007000d801e01a804c0190038008006200b001401b802a00480c702140490134049044c10703bc054069c0490b042b70ac42930a3c28d0a2428509e427709d427309b4267096c1ac06a007001c4055013404900f40a201c4065016404d0a4c28f0a342890a1427f09e427709d427309c426d099c25b06a01a6025808c01c4055012403d025c07101ac065018c05f0154051013c04d011c03d00e403700b4025008401f00541a701c406f01b406b0a4c28f0a342890a1427909dc27509cc26d099c25b06a007101bc06c01ac063017c055014404f013404700f403900b4025005406101241a70438103015404d00f4031009401b018404900681ac0318061015404901180a101c406b018405f01540510134049011c037007c0aa013404b0124047018404900bc01b0a4c28f0a1427909dc27509cc26d099c25b06a00a000f403900dc061012402f006c01702a006b017c047 0xbec0bde0bd00bc20bb40ba60b980b8a0b6e0b440b360b280b1a0b0c0afe0af00ae20ad40ac60ab80aaa0a9c0a8e0a800a720a640a560a480a3a0a2c0a1e0a100a0209f409e609d809ca09bc09ae09a00984094c0930083407ee07a806ba0674056a0524038e037202f402ca027601ce01880150007e00380000))))
private def fastBank : j8.kD := .generated (fun i => match i with
  | 0 => rawBank.clause 0
  | k+1 => rawBank.clause (k+1))
private def assumptions := vF.loss.source.extra ++ vF.loss.rootLits
private theorem rowsEq : vF.loss.inner = (List.range 377).map fastBank.clause := by decide +kernel
private def ts0 : List Nat := [0x196bfd2b98f0b6dbc199df216aad7dabf24e0dd0b9ef1261ec03abb566a0d3d95728648c878eb1ce34c6388b0fe15c0780b3b673ce59bf34e68ccf94f296b3d43a3b46e9f,0x57cab9e331633c65a275a77ac9f8f71b626c3384303eadd199f33865ecbb8bf1764a,0x52c9d9172063fc678bf0de12c11a1b3ae71ce19ab33e65ca394327ed8,0xb2d3d94718692cd596f096c1,0xa6c818770deb8d3b9e737e68c898d31677bd51a874fe9ed37a2f446d8,0x2964dc979031fe2fc558a30e61ac2784b04e7cce79873065ccb78c7186d8,0xef7ecdf8d31677fefbac34ee9bc9990b1e62ec5b8af11e17c2983b02eb4d63a7f45e7fcfd9772cf7c,0x3b235b6cdd93b0b57e8dc9388706e84,0x55ea7d4b9031ff7fd47a5b47e7cce78c7186bd,0xfb13619c2181f3ee5ecbb8630be89,0xc16bcd4fa974d698d27a472063fc3986b09e12d47a5b47e7cce79873065ccb78c7186a9,0x50c899a333e88,0x9b0ce10cbd9771769dd71a874f63dc6d8c33e670c7fa974fe89,0xa9d23e03beeb1d3593b0ee99cdf9bb1a62cd6fac34ee93c998bb15e14d43a7f4f69bd179fb2eebc,0x4ec87ac744651efb9ab0966e,0x50c879d737688,0x1e02d1b9db34e01,0x55ea9d7baf353ea6d47a6b4c696d29a4747ed8,0xf712e19c239fb3666bcc38af15689,0x18bd0f9c727640c6d8b3c4f85d73a834fe9ed3ba6f45e1b,0x9b08689,0x2ec53a032f78d,0xf717e2cd138df13610f1f877c678ad178d70ce7c,0xa70de93d019c726637c6d8bb0a787d4f9fb2ee4ec81877c878cf15e27c2eb3d47a5b47f8b]
private theorem ok0 : j8.bvp 9 fastBank assumptions 377 ts0 = true := by decide +kernel
private def ts24 : List Nat := [0xb343e7ec99ac3bee9fd3ba6f45e35,0xc765ecbb8f717792d6396f27612f23e2759e19,0x30998318793f19e1b4de28,0x30998318628,0xa1d3d8db1867cce18ff52eb8,0x9ef3ae69cbb95f28e4bc7f8e719e2dc4f82701df7be3796efdd9ba7736e0dab8870f627c3f9b334e1dc39e2f14e1be6bc1f70e80ce38df1b787d4f93b20789f11e17cb795d61a7749e4cc5d8af0a72fe41c3b85f08df9bcf6767ecbb81f03794d67a8f4fe9bd2da3f4773e,0x3e04c05a373fe63cc58f31de01,0x199b2f62693c5f8a309e12d359f33065ccb78f70ef8cf15b2b63ec6d49a8744e37c6b89b0ce10c0fb173de5acb383f07781,0x5debad31a4f48e28c3584f0969acc19732de3dc3be33c56a1d41a5f48689c6f8d713619c2181f4e65acb38b7cbea3d3fa5b47ec3,0x667cc79a,0x6703e89,0xf30767fcb3e7321e3dc6189f08e86d039bf2e60bc15827cde88,0x666cbd89a6b49e2fc5187309e12c139f330e60cb996f1ef8cd95b1f636a4d43a271be35c4d86708607cf797b2ee24c47e7762f81,0x13ce73ccf95724e3dc6f8c715e25c0f806fadefbc7776ebdd1b976ff3e,0x36f5feafd43a8324e37c6b89b10e19c2183703eaed59a7b3de5ecbb89311e95,0x1b7aff57eaed59a875069ec9388706e95,0x4f79d734e5dcaf94725e3fc738cf16e27c1380efbdf1bcb77eecdd3b9b7073e,0xef11e17c1d81736e5ecb58e31be88,0x3cc1d9ff2ce19f41b6f4ae57c7b89f08e0cf3fb3f5fea1d41a072e655c6987f0ae0ac1380f017a3f15abf576acd3d9db37e69c9388706e88,0x3cc4785f07605cff9772ce88,0x9ef3ae69caf92f1fe39c678b713e09c077def8de5bbf766e9dcdb8367fa4f1581fd2e50c9190f1d639c63cdf98f2de4fc8b8870de15c1b7f6f5dc7b5f39e6fcd199f29e52f3dab74ff3e,0xd1da18939f73de75cd39772be51c978ff1ce33c5b89f04e03bef7c6f2ddfbb374ee6dc1a3b3de1e,0x1a5afb55642e7dcf39cf33e55c938f71be31c5789703e01beb7bef1dddbaf746e5dbf9df067a1d5f927d3eaed5995728648c878eb1ce31c4587f0ae03c05cdf98f2de4fc8b8870de15c1b7f6f5dc79db39e72cdf9a734667ca794b6beb4d138df1ae26c3384303e85d0596b2ce05f4dab74fea8,0x1762dd1797b2d62c]
private theorem ok24 : j8.bvp 9 fastBank assumptions 401 ts24 = true := by decide +kernel
private def ts48 : List Nat := [0x15724639c2b80f01676ce79a733e53ca5a2713610f538d70ce07f4bab74ffa1,0xbc776ee9dcbb6765ec7d77adf56ea9d43a6749e8dd13ce627c23dc3b6f66eb3d2ba3e58cad95725657ca593f26e4bedfdabb4761ebfd63a974ee85d036e68ccf19cf38e61cb98c718779,0xd3f37e63c8b8870de15c1b7f6f5dc79cb296d7d1389b087a9c6b86703faaf4b95f27e44c758db1060cf57b6741e79cf19c704622,0x5eb696d1da1b3f676a8,0xaf833d179fcab94324643c758e718e1fc2b80f017ade6fcc796f27e45c4386f0ae0dbfb7aee3dafad33b673cdf9a734667ca794b1f637c6b89b0ce10c0fe0f3ee5ecbb8630bfa8f59ab74ffa1,0x34b5f6aac85cfb9e739e67cab9271ee37c638af12e07c037d6f7de3bbb75ee8dcbb7f3be0cdb7abf24e0df4f8d30fe19c2b81f017a5d69abb56676cdf9a729ea8,0x1a9b4f4664a,0x6b86703fa5cab857016db,0x4ef9c732e53c8f8ef1ae29c477fef9dedbc376eeadcfb936f7b1c9388306e0cf45e7fd87afc21ea72a635c2d813d2fa3e2fc0b6b67ace994324646c8b9131d639c6388bd7737e63cb793f22e21c3785706dfdbd771e73ce59a333f3e,0x4ef9c732e53c8f8ef1ae29c477fef9dedbc376eeadcfb936f73e,0xab0e613c139872e68a,0x35c21ec7d2e30f6992710e20c1b833d179ff67ec32a650c8f9131d639c2d8139b730e59c9b90f17e1fc3384f05e05bf77a6e2dad9eb3a666ccb94b23645c81ecbd77a9,0xb876decdd67a5747c0580767ecec11ddfbaf73ee3dbbb5f69ecfd8bb075eeb9d5fa9f51e9fd37a5f48e8bd0fa0f3fe7dcf39cf33e55c938f71be31c5789703e01beb7bef1dddbaf746e5dbfb7746e85d099e32bf79,0x107a0bd7e26c21ea7d1e34c6388b39e72cdf94f297b0ca994323e44c758e70b604f6dd93ad755e6dcc396726e43c3f86709e0bbf77a6e2db5b5b3d674ccd99723645f5db3f6778a,0x26b49e2ac3984f04ea4cc39731eec2,0x838ab0e614c15a073666bcbf89f12fb5f71adb57e49f6de8bb275aeabcdb9872ce4dc8787f0ce13c177eef4dc5b6b6b645f6febb50e8a,0x52c9b9cf30e31c61a232a650c898ef11e17c1d817db764eb5d579af30e59c9b90f0fe19c2782efdde9b876d6d6d0f9d336e66ccb97b2d646c8b8e31be36f73ebb4664a,0x197ba,0x19fba,0x18b017bb,0x18b0afbb,0x18b2afbb,0x18f027bb,0x18f0b7bb]
private theorem ok48 : j8.bvp 9 fastBank assumptions 425 ts48 = true := by decide +kernel
private def ts72 : List Nat := [0x18f23fbb,0x19306fbb,0x19310fbb,0x19324fbb,0x1b71c7bb,0x1c727fbc,0x1e3067bc,0x1e3107bc,0x1e32bfbc,0x1e71d7bc,0x1e7227bc,0x5afbf,0x57fc5,0x50fc6,0x597c7,0x5b7ca,0x4d693c5587309e09fa3f3fe76a4cc39731eec2,0x2062ac3984f04fcaf8df1739e61cb98c71868a,0x7988f0be0ec0bf4fe67c7cff9772ce88,0x3fd4,0xcfd4,0x1afd4,0x29c47a032f610db7f5feb7d5fa7f4be67cbf95f27e47c7f8df17e27c3f85f07e07bff7def74761e,0x1070a60ad039af2fe27c4bf63e57c6f8b8ab0e68a]
private theorem ok72 : j8.bvp 9 fastBank assumptions 449 ts72 = true := by decide +kernel
private def ts96 : List Nat := [0x13e11cd9f67ebfd6fabf4fe97ccf97f2be4fc8f8ff1be2fc4f87f0be0fc0f7fefbdeedb,0x1cfda,0x517da,0x19f297db,0x1d7277db,0x59fdd,0x58fde]
private theorem ok96 : j8.bvp 9 fastBank assumptions 473 ts96 = true := by decide +kernel
private theorem closedR : j8.EU 9 fastBank 480 0x783effdcfa3f43e6ec0 assumptions = true := by decide +kernel
lemma xW : aBT vF.loss := by
  intro v hs ha
  have h0 : j8.dG v fastBank 377 := by
    intro i hi
    apply hs
    rw [rowsEq]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have h24 := j8.eug ha ts0 377 h0 ok0
  have h48 := j8.eug ha ts24 401 h24 ok24
  have h72 := j8.eug ha ts48 425 h48 ok48
  have h96 := j8.eug ha ts72 449 h72 ok72
  have h103 := j8.eug ha ts96 473 h96 ok96
  exact j8.ae5 h103 ha closedR
end bF.Recursive.abp
end
section
open dD dM dM.Num
namespace dL

end dL
end
section
namespace bF.Recursive.abo
private def Ak: List (dH plan):= dH.rows plan 40 0x120434010c0043a80cca033a00cc8033580cc6033100cd2033400cc003301810046b011c80462011a40468011d40265009d00264009ac0262009a40268009d40065001d00064001ac0072001a80062001a40061001a0006000
private lemma D9: Ak.all dH.ok=true:= XJ
private def yJ: List (dH plan):= dH.rows plan 40 0x13039ac0e63039a80e61039c00e6003981c2a0632818e80635818c40634818e00634018c0063030540a6d029940a6c029900a730298c0a72029a80a71029a40a61029c00a68029800a60506810ca0436010e60431810d4043
private lemma Da: yJ.all dH.ok=true:= XJ
private def yT: List (dH plan):= dH.rows plan 40 0x225112510e5126110e1125d111d135513151251124d120d13451305128425ad049d0126c049cc126b0498c127204988126904984127004980126090a820da0836020e60835020c20838020c0083a81cda073a01cd8073
private lemma Db: yT.all dH.ok=true:= XJ
private def Bc: List (dH plan):= dH.rows plan 40 0xa4322881341207ea01207eac0e06e600e06e400e06e141205ea01205e4c0c03e680c03e741200e2c0e00e100a00e3d941d944c947994389497944794a694c594c49474945494d394e294b294ad84cb8446848284d0845d445c446b446a44
private lemma ED: Bc.all dH.ok=true:= XJ
private def Bd: List (dH plan):= dH.rows plan 40 0xb7ec760bd07202807950207810107404107b4620256519d1951851ac1a419c1941ab19b19318b1831aa1a219a18405548608154a180055086646200546015606100542005c92592842342
private lemma EH: Bd.all dH.ok=true:= XJ
private def Bh: List (dH plan):= dH.rows plan 40 0x50104a09340f02a01e05102c0a0038140050280060510040a0008140120288180500300aaf4d27a74d2751fbe7b6676636616672690154c9849aa065aa66a62a60a6a809689a34205ed59d59558d5855980554b7ec72b7ec7
private lemma EI: Bh.all dH.ok=true:= XJ
private def F3: List (dH plan):= dH.rows plan 40 0x362797913cb409e5c04eedc2776813bbd89d5e44ead0275701356a002ad00055a8052b480a5698262d104c5a0098b500116a0202d40385a0060b50081690102d30185a6020b44041698002d504c4a80889440d12801a25101c4a2028944031280062544900809440a1280142500204a
private lemma MW: F3.all dH.ok=true:= XJ
private def Jr: List (dH plan):= dH.rows plan 40 0x70a4da0526e02916e148b40a45c051edc28f68147b80a35b851ad028d7b145bc8a2da0516e02896e144b40a25ec50ef228768143bd8a15e450ad028570141b70a0da0506f228167140b40a0580502f627f7913fb889fd9c4fee027d6e13eb409f5ec4f6f227b6813db
private lemma MY: Jr.all dH.ok=true:= XJ
private def Jt: List (dH plan):= dH.rows plan 40 0x40aadc4552ce2a970154b60aa580552f62a779153b88a9d9c54ee02a56e152b40a95ec546f22a368151b80a85b8542d02a17b14fbc8a7da053ef629d7914eb88a759c53ae029b6e14db40a6dec532f22997114cb38a65ec52ef22976814bb80a55b852ad029570149b
private lemma MZ: Jt.all dH.ok=true:= XJ
private def Ju: List (dH plan):= dH.rows plan 40 0x98b1db458eda2c569162bc8b0dcc586da2c379160b28b05e457eca2bf6d15eb00af5e4576e62bb6d15dbc8ae5bc572da2b96d15bb48addb456ad22b560cd8acde4566e22b367159bd8ac5e4562e22b167158b80abdb855ed02af7b156bc8ab5a055ae02ab6e155b
private lemma N4: Ju.all dH.ok=true:= XJ
private def Fp: List (dH plan):= dH.rows plan 40 0xc8b9d945cef22e573172b68b95b45c6d22e379170b98b85b45c2f22df6d16fb10b7de45baca2dd7916db98b6db45b6da2d96916cb68b5da45aef22d57316ab68b55e45a6ca2d379168b28b45b459ed22cf79166b78b35b459af22cb73165b68b2db4592d22c979163b
private lemma Nm: Fp.all dH.ok=true:= XJ
private def Fv: List (dH plan):= dH.rows plan 40 0xe8c05e4602c83017917fbd0bfd905fef42fd6417eb10bf5805faf22fb6717dbd0bede45f2f42f97417cbc8bddbc5eec82f77a17ab20bd5885eac02f561cc8bcdcc5e6da2f379178b98bc5b45e2f22ef65177bc8bb5cc5dada2ed79175b28bade45d2e62e96d174b
private lemma Np: Fv.all dH.ok=true:= XJ
private def M8: List (dH plan):= dH.rows plan 40 0x20c6dbc632c83196218cb00c659462ef43176418bb00c5de462ade3156418abc8c4d9c626f431379188bd0c4590622f230f7a187b20c3de461af430d64186bd8c2de4616f430b79184bd0c2590612f23077a183b20c1dbc60aca30564182b00c15e4606f430374181b
private lemma a0O: M8.all dH.ok=true:= XJ
private def Fw: List (dH plan):= dH.rows plan 40 0x1664666f433364199be8cc5e4662c833165197bd0cbd9065ec032f7d196bc8cb59065af232b7a195b20cade4652f432964194bc8c9de864ee832779192b78c959064af232367191bd0c8de4642f432164190bc8c7de863ec831f7918eb38c75e863af231b7a18db
private lemma Nq: Fw.all dH.ok=true:= XJ
private def a0P: List (dH plan):= dH.rows plan 40 0xd0d45c86a2f434f661a7bc8d35e869ae434d791a5bd0d2d90696f23497a1a4b20d25e468ede347721a3bd0d159868af23436f1a1b20d0de4682f4341721a0bd0cfd9867ef233d7a19eb90cf5e8676cc33b7919cb78ce5c8672f23377a19bb90cdde466ade3357219ab
private lemma aaX: a0P.all dH.ok=true:= XJ
private def a0Q: List (dH plan):= dH.rows plan 40 0xd0db5c86daf236b7a1b5b90dade86d2cc369791b3bd0d9dc86cef23656f1b2b90d95e46c6f4363721b1bc8d85e86c2c8361791afbd0d7dc86bef235d7a1aeb20d75e46b6de35b641adbc8d65bc6b2e4359791abbd0d5dc86aef4355661aabc8d4de86a6e4353791a8b
private lemma aaY: a0Q.all dH.ok=true:= XJ
private def adB: List (dH plan):= dH.rows plan 11 0xf323737a1b9b20dcde46e2de371721b8bc8dbde86dee436f791b6b
private lemma ayG: adB.all dH.ok=true:= XJ
def vF: tL plan :=
  ⟨.mixed 0 1,Ak ++ yJ ++ yT ++ Bc ++ Bd ++ Bh ++ F3 ++ Jr ++ Jt ++ Ju ++ Fp ++ Fv ++ M8 ++ Fw ++ a0P ++ a0Q ++ adB,9,0x590017c00002f978005a00000b2002f12c00000016c005900001c8002d8000029221a0005a2e00000000000052442e800b6002d000bc0000168b25c2580000001180000232c968be5800000005e00000bc440017cb0002c8000059000008a5e0000088002f000b200000a4be582e00000002e958000000110ba5800164005e0000000412b000b20000164bc000010400440017800592c170967100000a8000011096002780000e500000a85e0000000e22f12c00000038800442f13cb4000017800002f000005e179649c000011000590017000002a000b80000170b25a2f80000590000088002f000b24e38988000028000005936000e200001b0007127800000c000005e59001c49c000055000007111c006c000005e590000082712580000002080000412c12cb80000140005800170000022000b8712f800002600164005800000bc002c800886c00000bc002c800b0000017800001796400443612c004f00170000013000b2002c000b85f0000000442c000005c3980000e200110000071000b8732580000e200170000071000885827800005c00000b80022160be5a00001c4002c000002f2c800b80000178000017964005c36138000022000b80000110005c001789c0000110005c001789600279c4c463⟩
lemma vH: vF.Fj=true:= by
  change (Ak ++ yJ ++ yT ++ Bc ++ Bd ++ Bh ++ F3 ++ Jr ++ Jt ++ Ju ++ Fp ++ Fv ++ M8 ++ Fw ++ a0P ++ a0Q ++ adB).all dH.ok=true
  simp only [Zz0,Z4,D9,Da,Db,ED,EH,EI,MW,MY,MZ,N4,Nm,Np,a0O,Nq,aaX,aaY,ayG]
private def rawBank : j8.kD := (.join 408 (.join 204 (.join 102 (.join 51 (.blob 0 51 false 0x9901500d101480b10148091014805d016c059015c055014c00c031c0500294050031404e037404c028404c02fc04a02e404802c40460244046034c044027c04403440420274042031c040026c040026403e02f403c02d403a023c03a0114043010403f00f403b002009d00d80c500d00d500c809900c80bb00c00b300b80d300b009700b00d100a809500a80c700a009100980bd00900b500880db008009700800d9007809500780c500700d500680c1006809100680bb006008f00600b30058021007c01d006c019005c002 0x666064a062e061205f605940578055c05400524050804ec04d004b40498047c046004440428040c03f003d403b8039c0380031e030202e602ca02ae02920276025a023e0222020601ea01ce01b20196017a015e01420126010a00ee00d200b6009a007e00620000) (.blob 51 51 false 0xe502200b102200a902200e102180a502180ad021009f02100d30208097020808d022c089021c085020c014039c08002f408002ec07e038c07c02dc07a027407803440760254076038407402f4074037c07202ec072037407002e4070029c07002dc06e027406c033406a025406a01d407301c406f01b406b00400e501a00a901a00e301980bf01900a101880b701800cf01780af01780930178069019c065018c061017c00e039c05c031c05c029405c031405a028c05a038c0580284058037c05602fc056036405402e4054 0x666064a062e061205f605da05be05a20586056a050804ec04d004b40498047c046004440428040c03f003d403b8039c038003640348032c031002f402920276025a023e0222020601ea01ce01b201960134011800fc00e000c400a8008c007000540038001c0000)) (.join 153 (.blob 102 51 false 0x1c005e01b805e020805c02300520188040019003e022002001b001c014801e03400c603300c603480c403600be03400bc03700ba03480ba03780b803880b603880b403600b403500b403900b203980b003800b003780a803880a4034809a0368092039008e02d80a802d80a602e00a402e00a202f00a002d00a002c80a002f809e02c809e02f809c02d009c0318098031009802f809602f809402f00940318090031009003980e203600ce02d408c039c08a02cc08a 0x5b005940578055c05400524050804ec04d004b40498047c046004440428040c03f003d403b8039c038003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c00540038001c0000) (.blob 153 51 false 0x3b008c16c057405a041012b047c11303ec0ef040812b047c11303ec0ef040012b047c11303ec0ef03b812f04b4129048c121047410b042410503a812f04b412b04a412504b0117044c111043c10d03c010b041c105040c10103b010b0424107040c101023412e04b408a022c12c022412a021c128020c1240204075048807f01cc12001f4071047807b01bc11c01a41160194112018c110018410e017c10c0174051042805b013c108016404d04181050158057012c104040c054015404904081010148053011c100010403503e80f100a80ef00a002900740ee03b402603ac01800340110024003005400f023408101d40690174051011403900b4021020c07701ac05f014c04700ec02f008c0170210074023006a01d0064 0x8ce08a40888083407e0078c070006ac0658060405b005940578055c05400524050804de04b4048a046004440428040c03f003d403aa03800356033a031002f402ca02ae0284025a023e022201f801dc01c001b201a401960188017a016c00e000540038001c0000))) (.join 306 (.join 255 (.blob 204 51 false 0x814030081401c072c08c072c07e072c060072c05e072c03c072c030072c024072c022023408b021c08101fc07b01d407301bc065018405f017405b015c051013c04b010403d00ec03500c402f00a4025008c01d006401707181c901d81c901501c901481c901181c900e0089021408301f407901dc07101b406b01a4067018c05901540530134049011c045010c03f00e403700cc02d00ac027008401f006c1c6071407407140720714054071403a071402e071402207140180714016070c082070c060070c05e06981bb06dc1b506bc1ab06a4197064c19106381bb06dc1b506bc1ab06a4197064c19106b01bf069c19b063c18302341be02241ba02141b6020c1b401f405906b81ad015807901541aa01dc05306a01a701a0075014419a01c404d065806d012419201ac047064018f00e004500b4182057017705cc17105bc16d011402d05d804100a417200fc02705c003d009416e 0xab80a9c0a800a640a480a2c0a1009f409d809bc09a007ee07d207b6079a077e076205b005940578055c05400524050804ec04d004b40498047c03f00364031002f402d802bc02a00276025a0230020601ea01c00196016c0142012600fc00a8007e0054002a0000) (.blob 255 51 false 0x27828802702880258288031828603102860258286031828403102840258284027828202702820258282031028002c828002582800238280031827e031027e02f027e02c827e027827c027027c025827c031827a031027a025827a031827803102780258278027827602702760258276031827403102740258274087c08a087c01e087c016087405a0874056081c088081c084081c082081c01e081407e0814072081405e081404e081404a08140400814034 0x5940578055c05400524050804ec04d004b40498047c046004440428040c03f003d403b8039c038003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000)) (.join 357 (.blob 306 51 false 0x2782a802682a802382a803182a603102a602f02a602c82a602782a402702a402582a403182a203102a202582a202782a002702a002582a0031829e031029e025829e031829c031029c02f029c02c829c027829a027029a025829a0318298031029802f029802c8298031829603102960258296027829402702940258294027829202702920258292027829002702900258290027828e027028e025828e027828c027028c025828c031828a031028a025828a 0x5940578055c05400524050804ec04d004b40498047c046004440428040c03f003d403b8039c038003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000) (.blob 357 51 false 0x2e82cc02e02cc03102ca02f82ca02e02ca02e02c802d02c803102c602f82c602e02c602e02c402d02c403102c202f82c202e02c203102c002c02c003102be02c02be02e02bc02382bc03102ba02f82ba02e02ba03102b802e82b802e02b802e02b602d02b602e02b402d02b40acc2b10abc2ad0aac2a90a9c2a50a8c2a10a7c29d0a6c2990a5c2950a4c2910a3c28d0a2c2890a1c2850a0c28109fc27d09ec27909dc27507081c403182b203102b202f02b202c82b203182b003102b002f02b002c82b002782ae02702ae02582ae03182ac03102ac02582ac02782aa02702aa02582aa02f02a802c82a8 0x7540738071c070006e406c806ac069006740658063c0620060405e805cc05b005940578055c05400524050804ec04d004b40498047c046004440428040c03f0021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000)))) (.join 612 (.join 510 (.join 459 (.blob 408 51 false 0x2b82f402b02f40bcc2f10bbc2ed0bac2e90b9c2e50b8c2e10b7c2dd0b6c2d90b5c2d50b4c2d10b3c2cd0b2c2c90b1c2c50b0c2c10afc2bd0aec2b90adc2b507201ca03102f202f82f202e02f203102f002f82f002e02f003102ee02c02ee03102ec02f82ec02e02ec03102ea02c02ea03102e802f82e802e02e803102e602c02e603102e402f82e402e02e402e02e202d02e203102e002f82e002e02e003102de02e02de02402de03102dc02c02dc03102da02f82da02e02da02e02d802d02d802e02d602d02d603102d402f82d402e02d403102d202c02d203102d002c02d002e02ce02d02ce03102cc 0x7540738071c05400524050804ec04d004b40498047c046004440428040c03f003d403b8039c038003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000) (.blob 459 51 false 0x36031402c03140388312034031203183120388310031831002c0310038830e031830e02c030e038830c031830c02c030c039030a038830a031830a0388308031830802c03080388306031830602c03060360304033830402c030402b03040388302031830203003020398300038830002c030003882fe03182fe02c02fe03182fc02c02fc02b82fc02b02fc03882fa03402fa03182fa03882f803182f803002f803882f603602f602c02f603182f402c02f4 0x5940578055c05400524050804ec04d004b40498047c046004440428040c03f003d403b8039c038003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000)) (.join 561 (.blob 510 51 false 0x2f83340ccc3310cbc32d0cac3290c9c3250c8c3210c7c31d0c6c3190c5c3150c4c3110c3c30d0c2c3090c1c3050c0c3010bfc2fd0bec2f90bdc2f508102060388332031833202c03320398330038833002c0330033832e031832e02c032e02b032e039832c038832c02c032c038832a031832a02c032a0388328031832802c03280388326031832603003260388324036032402c03240388322034032203183220388320031832002c0320038831e031831e02c031e038831c034031c031831c038831a031831a02c031a036031802c031802b831802b03180338316031831602c031602b03160388314 0x7540738055c05400524050804ec04d004b40498047c046004440428040c03f003d403b8039c038003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000) (.blob 561 51 false 0x388358036035802f83580388356031835602f8356031835402c83540388352031835202f83520388350031835002f8350031834e02c834e038834c031834c02f834c038834a031834a02c034a0388348031834802c03480388346036034602f8346031834402c83440388342036034202c03420388340031834002f8340031833e02c833e038833c031833c02f833c031833a02c833a0388338036033802f83380388336031833602f833603883340360334 0x5940578055c05400524050804ec04d004b40498047c046004440428040c03f003d403b8039c038003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000))) (.join 714 (.join 663 (.blob 612 51 false 0xb7028008b01fc07501cc065017c05d016c057015404f012c04100ec03500c402f008c01d0064017029408d022c08101fc07b01d407301bc065018405f016c057013c04b010403d00ec03500c402f00940230074019005c064010403d00ec0670194061017c03a04780b602dc08d022c087020407f01d4073019405f017405b015c051013c04b010403d00ec03500c402f00a4025008c01d0064017022c0890214083016008b0224085020c06a016c057028008301dc06b017c053011c03b005c089021408301f407701c406b01a4067018c061017c05901540530134049011c045010c03f00e403300ac027007c01b020c07701ac05f014c047010c04100fc03d00ec023005c1c5020c07701ac05f014c0470dcc3710dbc36d0dac3690d9c3650d8c3610d7c35d0d6c3590d5c3550d4c3510d3c34d0d2c3490d1c3450d0c3410cfc33d0cec3390cdc335087021e0388372031837202c03720388370036037002f8370038836e031836e02f836e038836c031836c02f836c038836a031836a02f836a031836802c83680388366031836602f83660388364036036402f83640388362031836202f83620388360031836002c0360038835e031835e02f835e038835c031835c02c035c038835a036035a02c035a 0xe9a0d580bde0ba60b600b4409bc097609140896071c066606040428040c03f003d403b8039c038003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000) (.blob 663 51 false 0x3330cc432f0cb432b0ca43270c8c3210c7c31d0c6c3170c4c3110c3c30d0c2c3090c1c3030c042ff0bf42fb0be42f50acc2b10ab42a90a9c2a30a7c29d0a642970a2c2870a1428109fc27b09e42750710089021408301f407701c406b01a40670194063017c05b016405701540530134049011c045010c03f00cc02d00ac027006c2b30ac42ad0aa42a70a8c29f0a742990a5c28b0a1c2850a0427f09ec27909d41c4070809c0aa428102d0089021408301f407101ac069019c063017c05b016405701540530134045010c03300b401b022c089021408301482a90a04089021408301f407901c406d01ac069019c063017c05b016405701540530134045010c03700cc02d007c01b04ac08b0210083019405b015c32f0c643170c142fd0bd42af0aac2a90a942a10a6c2950a4c2910a3c28d0a2428309f4277081808301d4065017002f00640170a0001f006c019005c0b5020c07701ac05f014c04700bc0170ccc3310cbc32d0cac3290c9c3230c8431f0c7431b0c643170c4c3110c3c30d0c2c3090c1c3050c0c3010bfc2fd0bec2f90bd42b30ac42af0ab42ab0aa42a70a942a30a8429f0a7429b0a642970a542930a4428f0a3428b0a242870a1428309fc27d09ec27909dc275081807501c406b017801b00640170ccc3310cbc32d0cac3290c9c3230c8431f0c7431b0c643170c4c3110c3c30d0c2c3090c1c3050c0c3010bfc2fd0bec2f90bd420608100d80cbc3190c5c3050bf42f5081812b02cc08b020c075019405d016c057012c32f0c643170c142fd0bd420604ac0b3022c08301d4065017405b0160057012c12d049405d016c057014c01804b412501500180cbc3190c5c3050bf42f5081812b02cc08b020c07501cc065017405b015c04b008c01902f40a5023408b020407f01ec07501cc06f0194061017c05b015c04f012c04100ec03500c402f008c01d00640170cbc3190c5c3050bf42f508180e202cc08b020c07501cc065017405b015c053012c0230064095020c05f014c04700ec02f008c0170ccc3310cbc32d0cac3290c9c3250c8c3210c7c31d0c6c3190c5c3150c4c3110c3c30d0c2c3090c1c3050c0c3010bfc2fd0bec2f90bdc2f50bcc2f10bb42e90b942e30b842df0b6c2d90b5c2d50b3c2cd0b2c2c90b1c2c50b0c2bd0aec2b90adc2b502cc0b0020c065017405b014c051013c04100d4029007432f0c643170c142fd0bd420604ac08b020c075019405d016c057014804b00bc01704780e3023408b021c08101d4073019405d016c057014404f012c04100f403500bc02900940230074019005c2ef0bac2e70b7c2dd0b4c2d10b042bf072011e00882ef0bac2e70b7c2dd0b4c2d10b042bf08141c8047808d022c087020c08101d4073019405d016c057014404f012c04100f403500bc029009401d005c0b702d408d022c087020407f01d4073019405f017405b015c051013c04b010403d00d403100bc029009401d00640170ccc3310cbc32d0cac3290c943230c8431f0c7431b0c643170c543130c4430f0c343090c1c3050c042ff0bf42fb0bdc2f5081811e01c83330cc432f0cb432b0ca43270c943230c8431f0c7431b0c643170c543130c4430f0c3430b0c243070c143030c042ff0bf42fb0be42f70bd42f30bc42ef0bb42eb0ba42e70b942e30b842df0b742db0b642d70b542d30b442cf0b342cb0b242c70b142c30b042bf0af42bb0ae42b70ad40b3020c065017405b014c051013c04100d402900742f30bc42ef0bb42eb0ba42e70b942e30b842df0b742db0b642d70b542d30b442cf0b342cb0b242c70b142c30b042bf0af42bb0ae42b70ad408b020c05b015002f005c11303ec0ef022c08301582f30bc42ef0bb42eb0ba42e70b942e30b842df0b742db0b642d70b542d30b442cf0b342cb0b242c70b142c30b042bf0af42bb0ae42b70ad408b020c05f016c05400bc0170ccc3310cbc32d0cac3290c9c3250c8c3210c7c31d0c6c3190c5c3150c4c3110c3c30d0c2c3090c1c3050c0c3010bfc2fd0bec2f90bdc2f50bcc2f10bbc2ed0bac2e90b9c2e50b8c2e10b7c2dd0b6c2d90b5c2d50b4c2d10b3c2cd0b2c2c90b1c2c50b0c2c10afc2bd0aec2b90adc2b502cc083019405f017405b0160057014c051013c04100d40290074207022c05803880b2022c083070c069019c065018c089021408301ac0690190063016c059015c0530134045007c089021408301f407901dc06d01ac069019c063016c059015c055014c04d011404300fc03700cc02d00ac021007c01b0acc2b10abc2ad0aac2a90a9c2a50a8c2a10a7c29d0a6c2990a5c2950a4c2910a3c28d0a2c2890a1c2850a0c28109fc27d09ec27909dc2750224085020c07d01dc07101ac069019c063017c05901540530134049011c045010c03f00e403300ac027007c01b02d408b0224085020c07701ac05f00bc01701d407301bc06b01582f30bc42ef0bb42eb0ba42e70b942e30b842df0b742db0b642d70b542d30b442cf0b342cb0b242c70b142c30b042bf0af42bb0ae42b70ad408b020c075017c05b015003b00bc0170acc2b10abc2ad0aac2a90a9c2a50a8c2a10a7c29d0a6c2990a5c2950a4c2910a3c28d0a2c2890a1c2850a0c28109fc27d09ec27909dc275020c07701d407301c406d01ac0670194063017c053011c17705c415c02d408301dc05f014c047011403f00bc0170bcc2f10bbc2ed0bac2e90b9c2e50b8c2e10b7c2dd0b6c2d90b5c2d50b4c2d10b3c2cd0b2c2c90b1c2c50b0c2c10afc2bd0aec2b90adc2b505dc1710570076017c04105dc171057006a011403f00ec17705c416f0570076019c061017c0230bcc2f10bbc2ed0bac2e90b9c2e50b8c2e10b7c2dd0b6c2d90b5c2d50b4c2d10b3c2cd0b2c2c90b1c2c50b0c2c10afc2bd0aec2b90adc2b50230089021408301f407901dc07101b406b01a4067018c05b01640550134049011404300fc03700b402b008401f038808b0224085020c12f04b41290494018020c080017c03b00bc023005c11304080fb03bc0b602dc08b01fc07501cc065017c05d016c057015404f012c04100ec03500c402f008c01d0064017 0x44da40ce3fa83e583e123c983c363aa03a5a39dc362434643376327a321831e030c82f5c2e362db829f228e8278a26e22506238c21da1db21b9e1b4a192814d614ac1474142e136a11f00ec40e380df20bb4093e08880674061205940268022201dc017a01340000)) (.join 765 (.blob 714 51 false 0x8b022408301940570acc2b10ab42a70a8c29f0a742990a5c28b0a1c2850a0427f09ec27909d421c070815c034c09c022c089020c07701c406b0194055014c049011c03f00ec033009c01b05c80c705dc171057004500fc03b00a82b30ac42ad0a9c2a30a7c29d0a642970a2c2870a1428109fc27b09e427507080d3022407701c406b015c055014c049011c03f00e8033009c021006c2f30bc42ef0bb42eb0ba42e70b942e10b7c2dd0b6c2d50b4c2d10b342cb0b1c2c30b042bf0aec2b90728171057006a011403f00b4021022c089020c065017c057027408b022408301ac065015c02b007c08b0224083019405f015c03b07101c2022c089020c065015c03b00582b30ac42ad0a9c2a30a7c29d0a642970a2c2870a1428109fc27b09e4275070c17705c415c022c089020c07701c4065017c055014c049011c04500fc065018405f00e82b30ac42ad0a9c2a30a7c29d0a642970a2c2870a1428109fc27b09e427507101c305dc171057008b022408301dc07101ac065017c055014c049011c04500fc1c306ec17705c415c038c08301dc07101ac065017c055014c049011c04500fc2f30bc42ef0bb42eb0ba42e70b942e10b7c2dd0b6c2d50b4c2d10b342cb0b1c2c30b042bf0aec2b905dc1710570076011403f0acc2b10ab42a70a8c29f0a742990a5c28b0a1c2850a0427f09ec27909d415c034c08b022408301dc07101ac0650154053012404700fc03300ac027007c01b005c2b30ac42af0ab42ab0aa42a70a942a30a8429f0a7429b0a642970a542930a4428f0a3428b0a242870a142830a0427f09f427b09e427709d407101ac05e007c01b0aa017705c416d057004500fc2b30ac42ad0a9c2a30a7c29d0a642970a2c2870a1428109fc27b09e427505700d3027408b022408301dc07101ac0650154053012404700fc03300ac027007c01b005c2b30ac42ad0a9c2a30a7c29d0a642970a2c2870a1428109fc27b09e427507100d3022c089020c07901dc07101b406b0194055014c049011c04300fc03700cc02b009c021007c01b005c0d30284089021407d01e407701c406d01ac0670164055014c049011c04300fc03700cc02b009c021007c01b070c1bb038c08301dc07101b406b0194055014c049011c2b30ac42ad0a9c2a30a7c29d0a642970a2c2870a1428109fc27b09e427507100e2022c089020c07701ac053011c0170acc2b10ab42a90a9c2a30a7c29d0a642970a2c2870a1428109fc27b09e427506ec17705c415c022c08301dc07101b406b0194055014c049011c04500fc020005c1bb038c08301dc07101b406b0194061017c055014c049011c2a8011404300fc08b022408301ac065015c01f00582f30bc42ef0bb42eb0ba42e70b942e10b7c2dd0b6c2d50b4c2d10b342cb0b1c2c30b042bf0aec2b905dc1710570076011404300fc107040c101015c02a022c089020c065016c0570acc2b10ab42a70a8c29f0a742990a5c28b0a1c28509fc27b09e427507080d30274089021407d01dc07101bc06b019c0630164055014c049011c04300fc03300ac027008401f006c2b30ac42ad0a9c2a30a7c29d0a642970a2c2870a1427f09ec27909d41c20270089021407d01dc07101bc06b019c05901540530124047010c03f00ec03300ac027008401f006c1c501c406f01ac021007c01b0acc2b10ab42a70a8c29f0a742990a5c28b0a1c28509fc27b09e427507080bd022408501f407701c406f01ac0670164055014c049011c04300fc03b00cc02b009c021007c01b005c0d30274089021407d01dc07501c406f01ac067018c0590154053012404700fc03300ac027008401f006c062011404300fc03b0acc2b10ab42a70a8c29f0a742990a5c28b0a1c28509fc27b09e427507080d3022408501f407701d007101b406b019c05901540530124047010c03f00cc02b009c021007c01b0348021007c01b005c2b30ac42ad0a9c2a30a7c29d0a642970a2c2870a1427f09ec27909d41c200b0021007c01b0ccc3310cbc32d0cac3290c9c3230c8431f0c7431b0c643170c4c3110c3c30d0c2c3090c1c3050c0c3010bfc2fd0bec2f90bd420400782b30ac42af0ab42ab0a9c2a50a8c2a10a7c29d0a6c2990a5c2950a4c2910a3c28d0a2c2890a1c2850a0c28109fc27d09ec27909dc275070801607080b40224085020c07d01bc06b019c05b0164057015405300840d3022408501f407901dc07101b406b019c0630164055014c04d0124047010c03f00dc03300ac027008401f006c280007c01b0224085020c07d01ac067019405f016c059015c055014c08b0224085020c0540a04089021408301f406b019c065017c05b0164057015405306ec1b706bc197020c07701ac068017c055014c049011c2a90a04089021408301f406b01a4067019405f016c059015c055014c2b30ac42ad0a9c2a30a7c29d0a642970a2c2870a1428109fc27b09e427507101c202780a0020c07701ac05f014c047 0x37ba37743560354434e2330631543100308230202fa22dc62d8e2b962a9a290426fe24f82496228220361ed81e221ca81aa219de19a619361792174c16f814ba128a12280fea0e9a0e540c240bde0ab809060738066604fa04d0041a03d40310025a017a00620000) (.blob 765 51 false 0x31c10b014c04d011c03f00cc01b0b8c2d90b5c2cf0b242c50adc2b5013404600fc01b0bbc2eb0b9c2e30b7c2dd0b642d70b4c2d10b3c2c90b142c10afc2b70ad408c013403f006019b02d404100fc1bf06a419b065c19103100e2031807d019c0630164053013405702f40570abc2ad0aac2a50a8c2a10a7c29b0a5c2950a4c2910a3c28d0a2c2890a1c2850a0c27d09ec27909dc27507101c202c805701540b3015c055023408b02200870204075015c05100f4029009401f0178057072811f044c0fb015001d0cbc3190c5c3050bf42f508182040388058015c083015c083019005704ac07d01a4067018c05b015c054014c12c045c11103980e2016c059015c2b30ac42a90a9c29d0a6427f070808301dc06b014c047008008301680570bcc2f10bbc2ed0bac2e90b9c2e50b842df0b742db0b542d30b442cd0b2c2c70b0c2c10afc2bb0ae42b30ac42a90a9c29d0a6427f05c415c01a8069019c063011403f00b42b30ac42a90a9c29d0a6427f07101c202582b30ac42ad0aa42a70a8c29f0a742990a5c28b0a1c2850a0427f09ec27909d41ab064c0d30224085020c07d01dc07101ac069019c0630164055014c04d0124047011404300fc03300ac027007c01b0da43550d3c3450cfc33b087017705c415c00782b30ac42ad0aa42a70a8c29f0a742990a5c28b0a1c2850a0427f09ec27909d40d30224085020c07d01dc07101ac069019c0630164055014c04d012404700fc03300ac027008401f006c2b30ac42ad0aa42a70a8c29f0a742990a5c28b0a1c2850a0427f09ec27909d409c020c07701c406b01a4067018c053011c01f006c3690d5434f0d1433f0cec21e08700e2022c083015c08b0224083015c09d022408501f407701d406b019c0630168059015405300fc02b008401f028008b021408301dc07501b406b0154053011404300fc02b008401f0188045010c03f034c09d022408501f407701d407101ac067018c0590154053012404700fc03300ac027008401f006c0c7019005b015c053022c0830190052022c0830194057022c0830194057014c06a016803b022c08301ac065015c08b020c065016c057014c023022c08301ac065015c01f0bbc2eb0b9c2dd0b4c2d10b042bf022c083016c05400bc01701d407301bc06b0168021007c019005c08b020c065016c0570154053008c0b401d407301bc06b01740570084019005c3330cc432f0cb432b0ca43250c8431f0c6c3190c5c3150c4430f0c3430b0c243070c143010bfc2fd0bdc2f508180c6020c06b00bc0210064017 0x1cfc1cee1c8c1be41abe1a861a401a321a2419c219b41998181e180217d81730171416c016421626160a15e0156214f2142e140411e211560ee00e460bfa0a5609d809ae0976088807a80770062e05e805b005780532050804c20460040c034802ca025a01ce0000)))))
private def fastBank : j8.kD := .generated (fun i => match i with
  | 0 => rawBank.clause 0
  | k+1 => rawBank.clause (k+1))
private def assumptions := vF.loss.source.extra ++ vF.loss.rootLits
private theorem rowsEq : vF.loss.inner = (List.range 651).map fastBank.clause := by decide +kernel
private def ts0 : List Nat := [0xebceace9ce7c9d,0x24c1bc15ca2c9dc74,0x57c4cc1ac13c0bc73c6fc45c3fc9fcef,0x15c0dc77c76c9d,0x39c34c31c82c80c7ac63c62c5dc3dca4ca0c9bc8fc4bc2f,0x69c62ca0c80c77c39c38c5d,0x58c4dc43cf5,0x59c4ec88c7bcba,0x48c44c9fc7dc77c1dc1cc3f,0x24c22ca2c94c75c73c45c1b,0xf5cc7cc2cc0cbecbccbbcb9cb3cb2cafc62c3cc2dca8,0x63c2ec10c82c6cc31c30c2fc39c80e96c69c5bc1ec0eca4c78c77c58c4dc43cf5,0x63c5bc2ec1ec10c0ec96c8cc82c6cc32c31c30c2fc38e97ca4c58c4dc43cf5,0xbfc64e93c7ccc9,0x55c4ac31c27c83c6dc5cc5bc9d,0x66cc6ca5c7dc03cbf,0x69c62ca0c87c80c5d,0xb3cb2c3dc2ec2cca6c6cc6bc0fcefcabcf1cf0c18c07dc9cfdcb1cadc96c85c69cc3,0x294cd1ccfc45c21c10c90c6ec56c55ccc,0xccc72c22c1bcd1ccfccdc21c1ec10c0eca2c8fc6dc4bc4ac0d,0xccc87c46e9ecfbcf6cd1ccfccdc1ec10c0edc9cf4c90c6dc56c55c1d,0x9dc1dc0de9f,0xe5c47d79c7cc4dc49e8cca3c9fc3f,0x58c4de9be9ae99cfccfbcf9cf8cf7cc2cbecb7caaca7c69c62c52c45c3cc36c2dc2cc29c21c19c10c0dc08dc9cf3cc0cbdcaec8dc89c86c7ac71c70c35c34c33cf5]
private theorem ok0 : j8.bvp 10 fastBank assumptions 651 ts0 = true := by decide +kernel
private def ts24 : List Nat := [0x4fc4cca3c89c73c37c36c49,0x31c27c82c63c5dca0c69c1dc0dc9d,0xe5e8ee8cd79,0xefce2cd6cd5cd4c4fc28c26c0fc7ac6cc3dc3cc2fcdfcdecddcdccdacd9ca4cd3,0x59c46c17c05c80c71c6cc3dc3cc2fc57c55c4cc35c22c1ac13c11c0bca4c94c8dc73c6fc6ec45ea7,0xe5ce4c9fc3f,0x66c60c84c74e9c,0x10ad09d08e91,0x106d05d02cffe9be30cc2cbec69c62c5bc53c1ec1dc0ec0deabcc0cbdc88c80c78c77c67c39c38c15c02e92,0x5dc9cc82c54ea3c69c62c1dca0c86c7ac35c34c65,0x59e9cccacbfc64c60c4fcb0c89c81c75c37c36cba,0x2addc9cf3cfa,0x104eaceabc2feafeaecb7caaca7ca4c67c15c02e30,0x21cdefde3dd3c59cbac4fd05c89c52e30,0x58c4dc43c1dc0dcf5,0x1c6dc3dbedb9db4dafda7da0d97d94d8fd8ad85d81d7ecf6c4fe98e94cbac59c46c35db2da5da3d9ad92d8dd7cd7ac87c86c43eb2e9be93d06d04cffcc2cc0cbecbddc9,0x1c6dc3dbedb9db4dafda7da0d97d94d8fd8ad85d81d7ec4fcbac59db2da5da3d9ad92d8dd7cd7acf6c87c0ddc9,0x5ac16e94c99c8bc58c50c4dc43e93cbac59c46cf5,0x21cdefde3dd3eb5eb4eb3eb1e9bcc8cbecaaca7c63c5bc2ec2cc21c1ec19c10c0ec08e2de2ae23e20e1de17e15e11e0ee0ce08dfddfbdf7df4df1debde8ddeddbdd5dcedc1dbcdb7dacdaad9ed9cd88d86cf2cc2cc0cbdcb7cacc96c8cc82c6cc6bc32c31c30e30,0x1c1dbcdb7daad9ed9cd88d86eb0,0x55c4ac9d,0x1ec0ec6deb8c27eb7c10dc6dc3dbedb9db4db3dafdadda7da6da4da0d9bd97d94d93d8fd8ed8ad85d81d7ed7dd7bc71c34c33e9ae98d06d04d03d01d00cffcfec69c62c58c4dc43c2dc1de30e2fe2be24e22e1fe1ce19e16e13e10e0de0adffdfcdf9df6df3defdeddeade3ddfddddd6dd3dd0c88c87c80c15c02cf5,0x1ec0ee96,0x1c1dbcdb7daad9ed9cd88d86c27eb8c6debac5ac16e9ac99c8bc50cbac58c4dc43e93cc9caaca7c69c2cc21c1dc19c10c08dc6dc3dbedb9db4db3dafdadda7da6da4da0d9bd97d94d93d8fd8ed8ad85d81d7ed7dd7bcaec86c7ac71c70c35c34c33c2fc59c39eb9eb6cb7ca4c15c02ea3]
private theorem ok24 : j8.bvp 10 fastBank assumptions 675 ts24 = true := by decide +kernel
private def ts48 : List Nat := [0xc2cbfcbec69c66c62ca5c86c7dc7ac35c34c03cc6,0xc2cbec69c62cbfc80c77c66c39c38c2febcca5ca4c7dc03cc6,0x106d05d04d03d01d00cffcfec69c5bc58c4dc43c1ec1dc0ec0debdeb6e30e2fe2be24e22e1fe1ce19e16e13e10e0de0adffdfcdf9df6df3defdeddeade3ddfddddd6dd3dd0cc0cbdc88c80c78c77c39c38c15c02e96,0x52c0dc89c86c35c34c2febeebdeb6cc0cbdca4c15c02ebb,0x218dfedcfe30,0x49d79d26c92c08c01c0cc0aec0d04ce4ca3ca1c98c7ec40ced,0x1dc0dc9d,0xbc08d26d24ca1c01,0x52c47ea9ea2d79ec3c4cc44c0ae8cc86c77c72ec2ec1c56c4fc4bc46c30c26c05e2ee2ce25e21e1ee1be14e12e0fe0be09dfadf8df5df2deedecde9de2de0ddcdd4dd2d78d74d6dd62d5bd55d52d4bd47d35d2fd2cd22d1bd18d12c90c8fc80c7ac6cc3ec3dc3cc81,0x44ec2ea9ce4c56c4bc48c46c30c26d79d78d74d6dd62d5bd55d52d4bd47d35d2fd2cd23d22d1bd18d12ce8c90c8fc80c7dc6cc3dc3cc03ec4ebfc29c15c02e26e04e00de4dd7dcad70d6ad65d5ed58d4ed44d41d3ed3bd38d32d29d1ed15d09c9cc75c74c61c60c77,0x16ed68d5cd56d4cd42d3fd3cd39d36d30d27d1cd13c0bea7e8cc56c26c1fc12d78d74d6dd62d5bd55d52d4bd47d35d2fd2cd22d1bd18d12c90c71c6cc3dc2fea9ea8ca4d79,0x5dca0c96c82c31c63,0x57c4cc1ac0ac86c72ec6,0x16fd69d5dd57d4dd43d40d3dd3ad37d31d28d1dd14d79,0x101c1ee30e18e07dfede7dcfd07c6dc0ac09ec6c57c4cc1dc1aec9ec8ea9ca2c1b,0x1dc15c0dc02c77c76c9d,0x170d6ad65d5ed58d4ed44d41d3ed3bd38d32d29d1ed15d79,0x16ed68d5cd56d4cd42d3fd3cd39d36d30d27d1cd13c13ecac24eccea9c44c2aecbe8cc56c4fc28c26c23c1fc17c12c0fc05e2ee2ce28e25e21e1ee1be14e12e0fe0be09e02dfadf8df5df2deedecde9de2de0ddcddadd4dd2dcdd78d74d6dd62d5bd55d52d4bd47d35d2fd2cd22d1bd18d12c90c7ac71c6cc3ec3dc3cc2fca4d79,0xdacd5c57c4cc72ec2c15c02cddcd9cd8cd4c84c48ce3,0x20c1ec1cd67d64d63c24ecdeccce5c3fececd6c44c2aecbe8cc56c4fc28c26c23c1fd78d74d6dd62d5bd55d52d4bd47d35d2fd2cd22d1bd18d12c90c7ac71c6cc3dc3cc2fcdfcdecdcca4ca2c9fc1b,0x69c62ca0c86c7ac35c34c5d,0xaec3ea5c67c56c15c05c03c02d25d23c90c6cc3dc2fecfca4c86,0x3c02d25d23ec3,0xd8cd3ce3ce2cdfcdecddcdccdacd9cd6cd5cd4c5fc25c14cef]
private theorem ok48 : j8.bvp 10 fastBank assumptions 699 ts48 = true := by decide +kernel
private def ts72 : List Nat := [0x16ed68d5cd56d4cd42d3fd3cd39d36d30d27d1cd13c13cefc24d66ce7c74c02c01c08c04cd8cd3c8ec8aed3ce3ce2cd9cd6cd5cd4c56c4fc28c26c1fc12c0fed2d78d74d6dd62d5bd55d52d4bd47d35d2fd2cd22d1bd18d12cdac90c7ac71c6cc57c4cc44c3dc3cc2fc2ac22c1ac18c0ac07cdfcdecddcdcca4ca1c86c85c77c72d79,0x166ce7c02d79,0x218dfedcfd07c0ae30,0x8c04ed5d6ed68d5cd56d4cd42d3fd3cd39d36d30d27d24d1cd13ca1c8ec8ac14c13c01,0x8c04ca1c8ec8ac01,0x57c1aec9c44c2aed2d67ceec78c53ed3,0x1bca2c95c78c44c1e,0x51c49c2bed3ca3c57c4cc22c1ac8b,0x49c01cedce8d79d6fd69d64d5dd57d4dd43d40d3dd3ad37d31d28d1dd14c20c1bedbedac25ed8ed2ca3ca2ca1c53c1ec92,0x49c01ceecedce8ce7ca3ca1c92,0x167eddedced5ed2d6fd69d5dd57d4dd43d40d3dd3ad37d31d28d1dd14d79,0x2d9c4cedb,0x48c2ac84c76c02ed8edfedac57c4cc24c1aedeeccc1dedded7ed4ed2c0ced6e05de6d04ce4c98c7ec56c4fc42c41c40c28c26c23c1fc17c12c0fc05ed1e2ee2ce28e25e21e1ee1be14e12e0fe0be09e02dfadf8df5df2deedecde9de2de0ddcddadd4dd2dcdd78d74d6dd62d5bd55d52d4bd47d35d2fd2cd22d1bd18d12c90c7ac71c6cc59c46c3ec3dc3cc2fe9ce91e90ed0ec7ec5cbfca4ea7,0xb3cafc3dc2ec29ca9c90c6ec12c11cc4,0x2a0dc9db2da5da3d9ad92d8dd84d7cd7ac1dc1cc1bc21c1ecf4ca2c90c6dc56c55cfa,0x16ed68d5cd56d4cd42d3fd3cd39d36d30d27d1cd13c0bed3ee2ee1cd0ccecadcabc57c4fc4cc28c26c22c1fc1ac17c14c0fc05ed0ec9ec7ea9dc8dc5dc2dc0dbddbbdb8db6db1daedabda9da2d9fd9dd99d96d91d8cd89d87d83d80d6cd5ad54d46d34d2ed2bd1ad17d11ccbcb1c8ec79c70c6bc60c59c48c46c44c3bc3ac38c2ac24ee0eaad75d71d66d5fd4fd48d25d1fce7c84c76c74c02d79,0x20c1ec1cd67d64d63ca2c1b,0x49cdec52c4decec81c7cc47c3fcd6c44c2aecbcdcca3c9fc59c46c39c9c,0x2aaea1c87ee5ce5d79e8cc40d6ed68d5cd56d4cd42d3fd3cd39d36d30d27d1cd13c7ec0cc0bc15,0x170d6ad65d5ed58d4ed44d41d3ed3bd38d32d29d1ed15ce4c9dc60c1dc15c0deaae9cc87d79,0xe5ce4ee5,0x44c2aed3,0x2dac98c1decbc77ee9ed9c60eccec9c59c46c39ee8ee7ee4cdfc25edb,0x2dde8ceeaee6ee4cdfcd0ccec57c4cc25c22c1ac14c98]
private theorem ok72 : j8.bvp 10 fastBank assumptions 723 ts72 = true := by decide +kernel
private def ts96 : List Nat := [0x10cd1ccdc90c23c20c1ec0eee4d67d64ccf,0x2ddd79ce4c98c7ec40c0c,0x2a9c84c46c44c15ee7e8fd79ceac9deedeeccccc1dc0dd6fd69d5dd57d4dd43d40d3dd3ad37d31d28d1dd14c72eebcd0ccec25c14c48,0x1dc0dcd1ccfccdc72c22c21c1ec10c0eee2c90c6dc56c55ccc,0x15c02c84c48c0dea9c72c4cc44ee5ecbe94ce5c46c9d,0x2e7eaaef0cdfc02,0x294c87c1dc46,0x2f1e9fef2ce5e8c,0x289e83e80e7de78e72e6fe6ce69e60e5be58e53e50e4de42e3de35c21c1bc1ee86e75e66e63e4ae45e38e32c6dc0ac09ee3e9fcd0ccec22c1fc14c0fec9d6cd5ad54d46d34d2ed2bd1ad17d11d0cccbc8ec70c6bc3bc24ee0e7ae5de55e47e3fe3ad75d71d66d5fd4fd48d25d1fd0dca2c74c02e8b,0x289e83e80e7de78e72e6fe6ce69e60e5be58e53e50e4de42e3de35c21e8dc22ec9e7ae5de55e47e3fe3ad66c1ec15c0dea1e86e75e66e63e4ae45e38e32d0ec86c6dc0ac09eeeee1cb1c38c2aef4ecbe8cef3eefe9fcd0ccecadcabc4fc33c30c28c26c25c1fc17c14c0fc05dc8dc5dc2dc0dbddbbdb8db6db1daedabda9da2d9fd9dd99d96d91d8cd89d87d83d80d77d73d6cd61d5ad54d51d4ad46d34d2ed2bd26d21d1ad17d11d0cccbc8ec79c70c6bc3bc3aee0e8b,0x2e2cd0ccec4fc33c30c28c26c25c1fc17c14c0fc05dc8dc5dc2dc0dbddbbdb8db6db1daedabda9da2d9fd9dd99d96d91d8cd89d87d83d80d77d73d6cd61d5ad54d51d4ad46d34d2ed2bd26d21d1ad17d11ccbc8ec79c70c6bc3bc3aee3ee0c22eeb,0x16ed68d5cd56d4cd42d3fd3cd39d36d30d27d1cd13c0bc9ec5bc53c3dc2ecf0c9bc8fc6dc4bc4aef6ee1dc9cfbce5cb1cadcabc48c38c33c30c2ac28c26c25c14c0aef2dc8dc5dc2dc0dbddbbdb8db6db2db1daedabda9da5da3da2d9fd9dd9ad99d96d92d91d8dd8cd89d87d84d83d80d7cd7ad77d73d6cd63d61d5ad54d51d4ad46d34d2ed2bd23d21d1ad17d11cebc8ec86c7dc79c77c72c70c6bc3bc3ac1dc1cef5ee0d79,0x9ec48dc9db2da5da3d9ad92d8dd84d7cd7ac7dc5bc53c3dc2ec1dc1ce9fcd0c9bc8fc6dc4bc4acf0,0x2d3cb1c60c59c57c4cc46c44c38c2ac22c1ac0aecccebcadcabc87c86c77c72c1dee1,0xccc72c22c1bcd1ccfccdc21c1ec10c0eca2c90c6dc12c11c0d,0x21c10ccf,0x289e83e80e7de7be78e72e6fe6ce69e60e5ee5be58e56e53e50e4de48e42e40e3de3be35efbcd1ccdc1ec0ee86e75e66e63e4ae45e38e32d0ec6dc0ac09eeecccc0defaed5d6fd69d5dd57d4dd43d40d3dd3ad37d31d28d1dd14cd0ccec72c25c14e8b,0x289e83e80e7de7be78e72e6fe6ce69e60e5ee5be58e56e53e50e4de48e42e40e3de3be35efbcd1ccdcccc1ec0ec0de86e75e66e63e4ae45e38e32d0ec86c6dc0ac09ef6efcefaef9ef8eefcd0ccec33c30c28c26c25c1fc17c14c0fc0cc05dc8dc5dc2dc0dbddbbdb8db6db1daedabda9da2d9fd9dd99d96d91d8cd89d87d83d80d77d73d6cd61d5ad54d51d4ad46d34d2ed2bd26d21d1ad17d11d0ccface4ccbc99c8ec7ec79c70c6bc40c3bc3aef7ee0e8b,0xac01ec2d04cfec56c30c26c05e30e1be14e0bdfade2dd4dd2ca1c90c6cc86,0x3ac30c79c6bc4fc49c08c01c4cc38c35c0ac07ca4ca3ca1c86c85c77c72c2f,0x2b9e30e1ce16e0ddfcde3dd6dd3c39c2fc54c52c3ec03e2de2ae27e23e20e1de17e11e0ee08e06e01dfddf7df4df1df0debde8de5ddeddbdd9dcedccd0ac84c83c82c81c7dc66c65c64ee0ca4d02,0x49c01c4fc05ca3ca1c79c6bc3bc3ac92,0x1c6dc3dbedb9db4db3dafdadda7da6da4da0d9bd97d94d93d8fd8ed8ad85d81d7ed7dd7bc34eaf,0x106d04d02cffe30e1ade1dd1c06c01c2cc1ec19c0ec08e15e0cdfbdd5c8cc6bc32c30f00c69c2ec21c10c0df02f01effefec63c5cc54c52c4dc3ec1cc15c03c02e2de2ae27e23e20e1de17e11e0ee08e06e01dfddf7df4df1df0debde8de5ddeddbdd9dcedccdc1dbcdb7daad9ed9cd88d86d0ac93c84c83c82c81c7dc7cc66c65c64efdca1e92]
private theorem ok96 : j8.bvp 10 fastBank assumptions 747 ts96 = true := by decide +kernel
private def ts120 : List Nat := [0xfccfacf9cf8cf7c69c62c5cc54c52c3cc2dc2cc29c21c1cc19c15c10c08c02ebcdc9dc6dc3dc1dbedbcdb9db7db4db3dafdaddaada7da6da4da0d9ed9cd9bd97d94d93d8fd8ed8ad88d86d85d81d7ed7dd7bcf3c8dc86c84c83c82c81c7dc7cc7ac71c70c66c65c64c35c34c33f00ee0cc0cbde92,0xd0ccec25c1fc14c0fccfccbc8ec70c6bc3bc21c10f04efeccdcccc1ec1cc15c0ec0dc03c02e2de2ae27e23e20e1de17e11e0ee08e06e01dfddf7df4df1df0debde8de5ddeddbdd9dcedccd07c93c91c86c84c7dc6dc66c65c0ac09f03efdcd1,0xd0ccec25c1fc14c0fccbc8ec70c6bc3be9f,0x38c2fc0df04f02f06c3dc1cc15c02dc1dbcdb7daad9ed9cd88d86c8fc84c7dc66c65c4bf05efdca4c77,0x106d04cffc0de30e1ade1dd1c85c07c06c01c63c5bc53c52c3dc3bc2ec2cc29c21c1ec1cc19c15c10c0ec08c03c02e2de2ae27e23e20e1de17e15e11e0ee0ce08e06e01dfddfbdf7df4df1df0debde8de5ddeddbdd9dd5dcedccd0ac96c93c91c84c82c81c7dc7cc6ec6dc6cc6bc66c64c4ac32c31c30f07f05efdca1e92,0x66c1cec7e95c60c21c1ec8cc75c6cc45c32c30c7d,0x1ec1dc78c77c38c2fc35ca4c8dc45c3dc21e95,0x98ee9edbc5fc57c4cc22c1aecb,0x2dac77c44c1d,0x59c46e9ce91c64c57c2bc28c1aec9c8bc89c81c52c51c49eddc99c98ed2ce4c9dc26c17c0fc05d78d74d6dd62d5bd55d52d4bd47d35d2fd2cd22d1bd18d12c7fc71c6cc21c20c1bc1ec1dc15c0dc02f0cee4ca3ca2c78c77c76ed3,0x4fc28c26c17c0fc05c8ec79c70c6bc3bc3af0b,0xd8cd6cd5cd4c4fc28c26ea8c7ac6cc3dc3cc2ff0ecdcc59c46c2af0df0ce9ce91cdecdacd9c60c57c55c4cc4ac35c24c22c11c0bc09c9ac94c8dc75c73c6fc6ec45f09efdcdfcddca4ce3,0x301efec52c4dc4ac15c09c03c02e2de2ae27e23e20e1de17e11e0ee08e06e01dfddf7df4df1df0debde8de5ddeddbdd9dcedccd0ac9ac93c84c81c7dc7cc6ec66c65c64c45f0ff09f08f0a,0x28ae87e84e81e7ee79e76e73e70e6de6ae67e64e61e5ce59e54e51e4ee4be46e43e3ee39e36e33e8b,0x2a9e8cc45eedd6fd69d5dd57d4dd43d40d3dd3ad37d31d28d1dd14c73ec9,0x57c4cc22c1af12ed3,0x289e83e80e7de78e72e6fe6ce69e60e5be58e53e50e4de42e3de35efbcd1ccdcccc1ec1dc0ec0de86e75e66e63e4ae45e38e32d0ec86c6dc0ac09e8b,0x2a6d6ed68d5cd56d4cd42d3fd3cd39d36d30d27d1cd13cd3c0bf13ce2cdfcdecddcdccd9cd6cd4eed,0x16ed6bd68d5cd59d56d53d4cd45d42d3fd3cd39d36d33d30d2dd2ad27d24d1cd19d16d13d10d79,0xfbcfadc9cf0c9ec0bf16ea9db2da5da3d9ad92d8dd84d7cd7acebc5bc53c45c3dc2ec1dc1ce9fcd0c9bc8fc6ec6dc4bc4ae94,0xdacd5c57c4cc22f12f17ee1cb1c65c60c59c48c46c44c38c2af14f11eefe7ae5de55e47e3fe3ad66d0fcd0ccecadcabc84c83c76c74c68c67c4fc33c30c28c26c25c1fc17c14c0fc05f10dc8dc5dc2dc0dbddbbdb8db6db1daedabda9da2d9fd9dd99d96d91d8cd89d87d83d80d77d73d6cd61d5ad54d51d4ad46d34d2ed2bd26d21d1ad17d11d0cccbc8ec79c70c6bc3bc3af15,0x28cd79d6ed6bd68d5cd59d56d53d4cd45d42d3fd3cd39d36d33d30d2dd2ad27d24d1cd19d16d13d10c7ec0cc0bc40,0xb7cb4c42f0ac71c6ac35c33c2fcb5c43c3cc31ca4c88c83c80cc5,0x3fcbac43e93cc9cb7caaca7c21c19c10c08f0acaec9fc71c70c33c99]
private theorem ok120 : j8.bvp 10 fastBank assumptions 771 ts120 = true := by decide +kernel
private def ts144 : List Nat := [0x65c48c38c31c2af0cc84c83c76c68c67c60c4ac24c22c09f18f10c94c75c73c6ec45ea8,0x57c4cc1af12ed7ed6e05de6d04c42c41f19ecdc56c4fc4bc23c1fc17c12c05e2ee28e21e1ee1be14e12e0fe0be09e02dfadf8df5df2deedecde9de2ddcddadd4dd2dcdd6dd5bd55d47d35d2fd2cd1bd18d12c90c8fc7ac71c6cc3dc3cc2ff1bea9c59c46f1acbfcb8cb6c65c60c48c44c38c31c2ac27c24e2ce25de0d75d71d66d5fd4fd48d25d1fcc1c84c83c76c74c68c67f1cf18f10ca4ea7,0x229e05e03de6dd8dcbd04c42c41e96c5ac51c45c3bc2cc29c20c19c16c08c04d08c8ec8ac7fc6fc69c67c5fc5ec5bc58c53c4dc43c1ec1dc15c0ec0dc02f1de2fe2be24e22e1fe1ce19e16e13e10e0de0adffdfcdf9df6df3defdeddeade3ddfddddd6dd3dd0c88c80c78c77c76c39c38e30,0x22fe2be24e22e1fe1ce19e16e13e10e0de0adffdfcdf9df6df3defdeddeade3ddfddddd6dd3dd0e30,0x1c1dbcdb7daad9ed9cd88d86c65cbfcc9ca7c10dc6dc3dbedb9db4db3dafdadda7da6da4da0d9bd97d94d93d8fd8ed8ad85d81d7ed7dd7bcf3caec71c34c33dc9,0x21ade1dd1c06ed8c02df0c84c66cbfcc8ca7c10e2de2ae23e20e1de17e15e11e0ee0ce08dfddfbdf7df4df1debde8ddeddbdd5dcecacc91c6cc32c31c30c2ff20cbacb7caac59c45c3bc20c19c08f1fd08c97c8ec7fc6fc5fc5ec0cf1ef1de29e05e03de6dd8dcbd04cfaca4c99c7ec42c41c40e30,0x85c5ac45c3bc2cc29c20c19c16c08c07ed8c8ec8ac7fc6fc5fc5ec52c3ec15c03c02f21f10c93c84c83c81c7dc7cc66c65c64eb2,0x2b5eb4eb2e93cc8cbff22ca7c63c5bc53c2ec1ec10c0edc1dbcdb7dacdaad9ed9cd88d86cf2cacc96c91c8cc82c6cc32c31c30c2fcb7caac5ac51c45c3bc2cc29c20c19c16c08c04c97c8ec8ac7fc6fc5fc5ef21f1ef10ca4c67c15c02c87,0x292cc8ca7c68c63c5bc2ec1ec10c0ecacc96c8cc83c82c6cc32c31c30c2fceecebceace9cbfcb7caac66c5ac51c45c3bc2cc29c20c19c16c08c04ed5d79d75d71d6ed6bd68d66d5fd5cd59d56d53d4fd4cd48d45d42d3fd3cd39d36d33d30d2dd2ad27d24d1fd1cd19d16d13d10ce6c97c8ec8ac84c7fc6fc5fc5ef23f21f1ef1dca4e93,0x175d71d66d5fd4fd48d25d1fd79,0x292cb7caaca7c69c67c62c5ac51c45c3ac2dc2cc29c20c1dc19c16c15c10c0dc08c04c02f25d6ed6bd68d5cd59d56d53d4cd45d42d3fd3cd39d36d33d30d2dd2ad27d1cd19d16d13d10cecce6caec97c8ac86c7fc7ac79c71c70c6fc5fc5ec35c34c33f24f21f1dc5bc53c1ec0ee99,0x176d72d6ed6bd68d67d60d5cd59d56d53d50d4cd49d45d42d3fd3cd39d36d33d30d2dd2ad27d24d20d1cd19d16d13d10cecce6c5ef26f24f1dd79,0xefce2cdfcdecddcdacd6cd5c64c60c5ec57c4fc4cc47c28c24c1ac13c0bc09cd9cd4c89c81c75c73c6fc6ec56c4bc37c36c33c26c23c1fc17c12c0fc05f27cdcc90c8fc71c6ccd3,0x27ae5de55e47e3fe3ad0fc67e9cc64c60c5ed0bc81c75c6fc37c36f27e8ae87e84e81e7ee79e76e73e70e6de6ae67e64e61e5ce59e54e51e4ee4be46e43e3ee39e36e33e8b,0x30bc78f0cee9c64c60c57c55c4fc4cc4ac28c22c1ac11c0bc09c89c81c75c73c6fc6ec59c46c39c37c36c33c30c26c25c1fc17c0fc05f29f27c8ec70c6bc53,0xe3ce2cdfcdecddcdacd5cd2c64c60c5ec57c4cc34c28c24c13cdccdbc89c81c75c73c6fc59c39c37c36f29f27ce1,0x68c63c83c82c27cd4f2bcd9cd6c32c2ac8cc78c1ec1bc64c60c5ec55c4fc4ac24c22c89c81c75c73c6fc6ec37c36f27ce0ca2ca0c69c1dc5d,0x60c55c28c11c0bdc7dc4dbfdbadb5db0da8da1d95d90d8bd82c89c75c6fc6ec66c5fc59c57c50c4cc48c46c44c3bc38c37c36c35c25c22c1ac14c0af2af27d98d84d7fc9bc8bc8ac87c86c7dc77c72c69c04c03e9d,0x27ae5de55e47e3fe3ad0dc02c01f2dc5dc64c60c5ec0bc09e85e82e7fe7ce77e74e71e6be62e5fe5ae57e52e49e41e3ce37e34e31d0bc81c75c6fc6ec68c63c37c36c08f27e88e6ee68e65e4fe4ce44dc1dbcdb7dacdaad9ed9cd88d86ca1ca0c83c82c6bc27c26e8b,0xd3ca6f0cce2cdfcdecddcdacd9cd6cd5cd4cc3cadc64c60c5ec57c55c4fc4cc4ac47c34c28c24c22c1ac13c11c0bc09cdccb2cb1c89c81c75c73c6fc6ec59c46c3bc39c37c36c2cf2af29f27cabcef,0x2c7c83c31f2ff2ec2ac18c07db2da5da3d9ad92d8dd7cd7ac85c77f2ccd7c9ac94cb7ccacbfcbac64c60c5ec4fcb0caaca7c89c81c75c6fc59c37c36c19c08f2af29f27cb3c3dc2ec21c10c68]
private theorem ok144 : j8.bvp 10 fastBank assumptions 795 ts144 = true := by decide +kernel
private theorem closedR : j8.EU 10 fastBank 816 0x98c53c51ecbc8bc78c2bc2af28f0cc5ec55c4ac30c26c24c22c1fc75c73c71c6fc6ec6cc59c46c39c36f30f29f27ea4 assumptions = true := by decide +kernel
lemma xW : aBT vF.loss := by
  intro v hs ha
  have h0 : j8.dG v fastBank 651 := by
    intro i hi
    apply hs
    rw [rowsEq]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have h24 := j8.eug ha ts0 651 h0 ok0
  have h48 := j8.eug ha ts24 675 h24 ok24
  have h72 := j8.eug ha ts48 699 h48 ok48
  have h96 := j8.eug ha ts72 723 h72 ok72
  have h120 := j8.eug ha ts96 747 h96 ok96
  have h144 := j8.eug ha ts120 771 h120 ok120
  have h165 := j8.eug ha ts144 795 h144 ok144
  exact j8.ae5 h165 ha closedR
end bF.Recursive.abo
end
section

end
section
namespace wT
open Finset Matrix k3 bY dD eW d5
open jf
private noncomputable def joint (p: Profile 3) (a b: Fin 3): Matrix Col Col ℝ :=
  fun i j=> 6* mass p (fun q=> decide (q a= i∧ q b= j))
private lemma sum_cond (p: Profile 3) (test: Words 3→ Prop) [DecidablePred test]
    (b: Fin 3) :
    (∑ j: Col,mass p (fun q=> decide (test q∧ q b= j)))= mass p (fun q=> decide (test q)):= by
  classical
  simp only [mass,ZB,decide_eq_true_eq]
  rw [Z7]
  apply Z6 rfl
  intro q _
  by_cases h: test q
  · simp [h]
  · simp [h]
private lemma aL2 (p: Profile 3) (a b: Fin 3)
    (hu : ∀ k i,mass p (fun q=> decide (q k= i))= 1/6) :
    joint p a b ∈ doublyStochastic ℝ Col:= by
  classical
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j=> mul_nonneg (by norm_num) (sum_nonneg fun q _=> (p q).2.1), ?_, ?_⟩
  · intro i
    simp only [joint, ← mul_sum]
    rw [sum_cond,hu]
    norm_num
  · intro j
    simp only [joint, ← mul_sum]
    have flip: (∑ i: Col,mass p (fun q=> decide (q a= i∧ q b= j))) =
        ∑ i: Col,mass p (fun q=> decide (q b= j∧ q a= i)):= by
      apply Z6 rfl
      intro i _
      congr 1
      funext q
      have swap: (q a= i∧ q b= j)↔ (q b= j∧ q a= i):= and_comm
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using swap)
    rw [flip,sum_cond,hu]
    norm_num
private lemma dtA {p: Profile 3} {a b: Fin 3} {i j: Col}
    (hp: 0< joint p a b i j) : ∃ q ∈ support p,q a= i∧ q b= j:= by
  classical
  contrapose! hp
  apply le_of_eq
  unfold joint mass
  suffices (∑ q ∈ univ.filter (fun q: Words 3=> decide (q a= i∧ q b= j)),(p q: ℝ))= 0 by
    rw [this,mul_zero]
  apply Finset.sum_eq_zero
  intro q hq
  have hq:= (decide_eq_true_eq.mp (Finset.mem_filter.mp hq).2: q a= i∧ q b= j)
  exact le_antisymm (not_lt.mp (fun h=> hp q (mem_support.mpr h) hq.1 hq.2)) (p q).2.1
private lemma erD {n: Type*} [DecidableEq n] (p: Z5 n) (i j: n) :
    p.permMatrix ℝ i j= if p i= j then 1 else 0:= by
  simp [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply]
private lemma bKB {n: Type*} [Fintype n] [DecidableEq n]
    {M: Matrix n n ℝ} {v: Z5 n→ ℝ}
    (hv : ∑ σ,v σ • σ.permMatrix ℝ= M) (i j: n) :
    M i j = ∑ σ,v σ* (if σ i= j then 1 else 0):= by
  rw [← hv]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,erD]
private lemma bww {ι: Type*} [Fintype ι] (f: ι→ ℝ) (a: ι)
    (nonneg : ∀ t,0≤ f t) (positive: 0< f a): 0 < ∑ t,f t:= by
  classical
  exact lt_of_lt_of_le positive (Finset.single_le_sum (fun t _=> nonneg t) (ZC a))
private lemma b9w {n: Type*} [Fintype n] [DecidableEq n]
    {M: Matrix n n ℝ} {v: Z5 n→ ℝ}
    (nonneg : ∀ σ,0≤ v σ) (mixture : ∑ σ,v σ • σ.permMatrix ℝ= M)
    (σ: Z5 n) (hσ: 0< v σ) (i: n): 0< M i (σ i):= by
  rw [bKB mixture]
  apply bww _ σ
  · intro τ
    exact mul_nonneg (nonneg τ) (by split <;> norm_num)
  · simpa using hσ
private lemma bwx {p: Profile 3} {a b: Fin 3} {v: Z5 Col→ ℝ}
    (nonneg : ∀ σ,0≤ v σ) (mixture : ∑ σ,v σ • σ.permMatrix ℝ= joint p a b)
    (σ: Z5 Col) (hσ: 0< v σ) (i: Col) :
    ∃ q ∈ support p,q a= i∧ q b= σ i :=
  dtA (b9w nonneg mixture σ hσ i)
noncomputable def DB (w: Col→ Col→ ℝ) (σ: Z5 Col): ℝ :=
  ∑ i: Col,w i (σ i)
private lemma cXs (p: Profile 3) (a b: Fin 3) (w: Col→ Col→ ℝ) :
    (∑ i, ∑ j,joint p a b i j* w i j) = ∑ q: Words 3,(p q: ℝ)* (6* w (q a) (q b)):= by
  classical
  let term (i j: Col) (q: Words 3):= if q a= i∧ q b= j then (6* (p q: ℝ))* w i j else 0
  calc
    _ = ∑ i: Col, ∑ j: Col, ∑ q: Words 3,term i j q:= by
      simp only [joint,mass,ZB,decide_eq_true_eq,Z9,Z8]
      apply Z6 rfl
      intro i _
      apply Z6 rfl
      intro j _
      apply Z6 rfl
      intro q _
      by_cases h: q a= i∧ q b= j <;> simp [term,h]
    _ = ∑ q: Words 3, ∑ i: Col, ∑ j: Col,term i j q:= by
      calc
        _ = ∑ i: Col, ∑ q: Words 3, ∑ j: Col,term i j q:= by
          exact Z6 rfl fun i _=> Z7
        _= _:= Z7
    _= _:= by
      apply Z6 rfl
      intro q _
      have entry (i j: Col): term i j q =
          if q a= i then (if q b= j then (6* (p q: ℝ))* w i j else 0) else 0:= by
        by_cases h: q a= i <;> simp [term,h]
      simp_rw [entry]
      have inner (i: Col): (∑ j: Col,if q a= i then
          (if q b= j then (6* (p q: ℝ))* w i j else 0) else 0) =
            if q a= i then (6* (p q: ℝ))* w i (q b) else 0:= by
        by_cases h: q a= i <;> simp [h]
      rw [show (∑ i: Col, ∑ j: Col,if q a= i then
          (if q b= j then (6* (p q: ℝ))* w i j else 0) else 0) =
            ∑ i: Col,if q a= i then (6* (p q: ℝ))* w i (q b) else 0 from
        Z6 rfl fun i _=> inner i]
      simp only [Finset.sum_ite_eq,ZC,ite_true]
      ring
private lemma dSh (w: Col→ Col→ ℝ) {M: Matrix Col Col ℝ}
    {v: Z5 Col→ ℝ} (hv : ∑ σ,v σ • σ.permMatrix ℝ= M) :
    (∑ i, ∑ j,M i j* w i j) = ∑ σ,v σ* DB w σ:= by
  classical
  let term (i j: Col) (σ: Z5 Col) :=
    v σ* (if σ i= j then 1 else 0)* w i j
  calc
    _ = ∑ i: Col, ∑ j: Col, ∑ σ,term i j σ:= by
      simp only [bKB hv,Z8,term]
    _ = ∑ σ, ∑ i: Col, ∑ j: Col,term i j σ:= by
      calc
        _ = ∑ i: Col, ∑ σ, ∑ j: Col,term i j σ:= by
          exact Z6 rfl fun i _=> Z7
        _= _:= Z7
    _= _:= by
      simp only [DB,Z9]
      apply Z6 rfl
      intro σ _
      apply Z6 rfl
      intro i _
      simp only [term,mul_ite,ite_mul,mul_zero,mul_one,zero_mul]
      simp
lemma ab8 (m: Nat) (w: Col→ Col→ ℝ) (B: ℝ)
    (finite : ∀ σ τ: Z5 Col,
      (∀ i j: Fin 15,(∃ x: Col,(⟨x,σ x⟩ : Col × Col)= edge i ∨
          (⟨σ x,x⟩ : Col × Col)= edge i) →
        (∃ y: Col,(⟨y,τ y⟩ : Col × Col)= edge j ∨
          (⟨τ y,y⟩ : Col × Col)= edge j) →
        (dM.Num.je m i).testBit j.val=true) →
      DB w σ+ DB w τ≤ B)
    (p: Profile 3) (hu : ∀ k i,mass p (fun q=> decide (q k= i))= 1/6)
    (safe: sI (support p)) (hs: kT m (b9 (support p) 0 1)) :
    score (fun q=> 6* (w (q 0) (q 2)+ w (q 1) (q 2))) p≤ B:= by
  classical
  obtain ⟨v,hv,vtotal,vmixture⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (aL2 p 0 2 hu)
  obtain ⟨u,hu',utotal,umixture⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (aL2 p 1 2 hu)
  have compatible (σ τ: Z5 Col) (hσ: 0< v σ) (hτ: 0< u τ) :
      ∀ i j: Fin 15,(∃ x: Col,(⟨x,σ x⟩ : Col × Col)= edge i ∨
          (⟨σ x,x⟩ : Col × Col)= edge i) →
        (∃ y: Col,(⟨y,τ y⟩ : Col × Col)= edge j ∨
          (⟨τ y,y⟩ : Col × Col)= edge j) →
        (dM.Num.je m i).testBit j.val=true:= by
    intro i j hi hj
    have selected {a b: Fin 3} {ρ: Z5 Col} {l: Fin 15}
        (witness : ∀ x: Col, ∃ q ∈ support p,q a= x∧ q b= ρ x)
        (edgeWitness : ∃ x: Col,(⟨x,ρ x⟩ : Col × Col)= edge l ∨
          (⟨ρ x,x⟩ : Col × Col)= edge l) :
        (b9 (support p) a b).testBit l.val=true:= by
      obtain ⟨x,hx⟩ := edgeWitness
      obtain ⟨q,hq,hl,hr⟩ := witness x
      obtain ⟨hlt,hind⟩ := Bn l
      have adj: adjacent (b9 (support p) a b) (edge l).1 (edge l).2=true:= by
        apply (gP _ _ _ _ _).mpr
        refine ⟨hlt.ne, ?_⟩
        rcases hx with hx | hx
        · exact Or.inl ⟨q,hq,hl.trans (congrArg Prod.fst hx),hr.trans (congrArg Prod.snd hx)⟩
        · exact Or.inr ⟨q,hq,hl.trans (congrArg Prod.snd hx),hr.trans (congrArg Prod.fst hx)⟩
      simpa [adjacent,hlt.ne,hind] using adj
    have bit:= jf.uY safe rfl
      (selected (bwx hv vmixture σ hσ) hi) (selected (bwx hu' umixture τ hτ) hj)
    rw [djJ] at bit ⊢
    apply Nat.eq_of_testBit_eq
    intro k
    have bitk:= congrArg (fun n: Nat=> n.testBit k) bit
    simp only [Nat.testBit_and] at bitk ⊢
    cases hm: m.testBit k
    · simp
    · have hroot:= (l7 _ _).mp hs k hm
      simpa [hroot] using bitk
  have rewrite: score (fun q=> 6* (w (q 0) (q 2)+ w (q 1) (q 2))) p =
      (∑ σ,v σ* DB w σ)+ (∑ τ,u τ* DB w τ):= by
    simp only [score,mul_add,sum_add_distrib]
    rw [← cXs p 0 2 w, ← cXs p 1 2 w,dSh w vmixture,dSh w umixture]
  rw [rewrite]
  have combine: (∑ σ, ∑ τ,v σ* u τ* (DB w σ+ DB w τ)) =
      (∑ σ,v σ* DB w σ)+ (∑ τ,u τ* DB w τ):= by
    have left: (∑ σ, ∑ τ,v σ* u τ* DB w σ) = ∑ σ,v σ* DB w σ:= by
      apply Z6 rfl
      intro σ _
      calc
        _ = ∑ τ,(v σ* DB w σ)* u τ:= by
          apply Z6 rfl
          intro τ _
          ring
        _= _:= by rw [← Z9,utotal,mul_one]
    have right: (∑ σ, ∑ τ,v σ* u τ* DB w τ) = ∑ τ,u τ* DB w τ:= by
      rw [Z7]
      apply Z6 rfl
      intro τ _
      simp_rw [mul_assoc]
      rw [← Z8,vtotal,one_mul]
    simp only [mul_add,Finset.sum_add_distrib,left,right]
  rw [← combine]
  calc
    _ ≤ ∑ σ, ∑ τ,v σ* u τ* B:= by
      apply ZA
      intro σ _
      apply ZA
      intro τ _
      rcases (hv σ).eq_or_lt with hσ | hσ
      · simp [← hσ]
      rcases (hu' τ).eq_or_lt with hτ | hτ
      · simp [← hτ]
      exact mul_le_mul_of_nonneg_left (finite σ τ (compatible σ τ hσ hτ)) (mul_nonneg (hv σ) (hu' τ))
    _= B:= by
      have inner (σ: Z5 Col): (∑ τ,v σ* u τ* B)= v σ* B:= by
        rw [← Z8, ← Z9,utotal,mul_one]
      calc
        _ = ∑ σ,v σ* B:= Z6 rfl fun σ _=> inner σ
        _= B:= by rw [← Z8,vtotal,one_mul]
end wT
end
section
namespace bF.Recursive.Mh
private def cMI: List (dH plan):= dH.rows plan 24 0x130418c1068041d40e6b039a40e6803981c2a0632018d60631018d20634018c0c15019b0066b019a8066901980c240135004c4013
private lemma dVG: cMI.all dH.ok=true:= XJ
private def cML: List (dH plan):= dH.rows plan 24 0x206007a62525e527a1386112513451305119805a0c88da030e60c35830c60c38830d20c30830ca0b3602ce20b3402cc00b36820d8083
private lemma dVL: cML.all dH.ok=true:= XJ
private def cMO: List (dH plan):= dH.rows plan 24 0x36616690056a9a298a9829901a41d01201ed1a519d18d1851aa1a219a182184015d92842301807e281807ea81801e
private lemma dVO: cMO.all dH.ok=true:= XJ
private def cMR: List (dH plan):= dH.rows plan 24 0x12158b10abd8855ac42ab62154b10a9d8854ac42a372150b30a85d453ed8328d30451a008a348024690062d00385a0030b480302802c0530400a4cc927b66966
private lemma dVR: cMR.all dH.ok=true:= XJ
private def cMU: List (dH plan):= dH.rows plan 24 0x10b6d885b2c42d76516ab70b55885a6c42d162167b10b3588596c42c962163b08b1588586c42c16215fb10af5e8576e42bb6115cb10add8856ac42b365158b
private lemma dVU: cMU.all dH.ok=true:= XJ
private def cMX: List (dH plan):= dH.rows plan 24 0x10c1dd460ac430375180b10bfdd45fac42fb6217cb10bdd885eac42f362178b28bbdc85deea2ed62175ba8ba5e85cee42e762172b10b8d885c2c42df6116eb
private lemma dVX: cMX.all dH.ok=true:= XJ
private def cN0: List (dH plan):= dH.rows plan 24 0xa0f15d0786e83c1741dfb065465ac432b75194b08c9d8864ac432362190b10c7d8863ac431b6218cb08c5d8862ac431362188b08c3dd461ac430b62184b
private lemma dW0: cN0.all dH.ok=true:= XJ
private def cN3: List (dH plan):= dH.rows plan 24 0x98fd5cc7e6c83f1741f7ba0fb5d07d6e83e9741f3b20f95907c6e83e1741efba0f75907b6c83d9741ebba0f55d07a6e63d1641e7b98f35d0796e83c9741e3b
private lemma dW3: cN3.all dH.ok=true:= XJ
private def cN6: List (dH plan):= dH.rows plan 24 0x99095d0846e84217420fba1075d0836c84197420bb21055d0826c841174207ba1035cc816e640974203b9901590806c8401741ffba0ff5d07f6e83f9741fbb
private lemma dW6: cN6.all dH.ok=true:= XJ
private def cN9: List (dH plan):= dH.rows plan 24 0xa114dd08a2e844f61ca1135d0896e844974223ba1115d0886e84417421fba10f5d0876e84397421bba10d590866e843174217b990b5d0856e842974213b
private lemma dW9: cN9.all dH.ok=true:= XJ
private def c3p: List (dH plan):= dH.rows plan 24 0x591ed908f2c04797423bb991d5d08e6e847174237ba11b5d08d6e846974233bc9195908cae646364230b01185d08bee845d7422dba1165ec8aee24577422ab
private lemma dKw: c3p.all dH.ok=true:= XJ
private def c3s: List (dH plan):= dH.rows plan 24 0x2129dd094ae84a374250ba127dd093ae849b7424cba125dd092ae849374248ba123dd091ae848b74244b9921dd090ae848379240b21205d08fee847d7123db
private lemma dKz: c3s.all dH.ok=true:= XJ
private def c3v: List (dH plan):= dH.rows plan 24 0xa1325a498ec84c773262ba130dd0982e84bf7925eb212f5d0976e84b97325bba12d5ec966f24b37c259bb12cdec962c04b173257ba12b5d0956e84a979253b
private lemma dKC: c3v.all dH.ok=true:= XJ
private def Fw: List (dH plan):= dH.rows plan 12 0x16509bae84db7426cba135dd09aae64d364268b01345d099ee84cd74265b
private lemma Nq: Fw.all dH.ok=true:= XJ
def vF: tL plan :=
  ⟨.anchor ⟨1,by decide⟩ 2,cMI ++ cML ++ cMO ++ cMR ++ cMU ++ cMX ++ cN0 ++ cN3 ++ cN6 ++ cN9 ++ c3p ++ c3s ++ c3v ++ Fw,10,0x1040021c571ac6d⟩
lemma vH: vF.Fj=true:= by
  change (cMI ++ cML ++ cMO ++ cMR ++ cMU ++ cMX ++ cN0 ++ cN3 ++ cN6 ++ cN9 ++ c3p ++ c3s ++ c3v ++ Fw).all dH.ok=true
  simp only [Zz0,Z4,dVG,dVL,dVO,dVR,dVU,dVX,dW0,dW3,dW6,dW9,dKw,dKz,dKC,Nq]
lemma xW: vF.Jp=true:= XJ
end bF.Recursive.Mh
end
end
end

