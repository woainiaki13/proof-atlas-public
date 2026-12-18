import Conjectures.Erdos.P811V2.M20
import Conjectures.Erdos.P811V2.M22
import Conjectures.Erdos.P811V2.M23
import Conjectures.Erdos.P811V2.M24
import Conjectures.Erdos.P811V2.M25
import Conjectures.Erdos.P811V2.M26
open Bool renaming true_and → Z4, and_self → Z5
open List renaming all_append → Z6, all_cons → Z7, not_mem_nil → Z8, all_nil → Z9, mem_cons → ZA, range → ZB, mem_singleton → ZC
open aY renaming paletteRows → zPR

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abg
def grid:Data:= ⟨5,8850,[[0,4,1],[0,5,0],[0,5,3],[1,4,1],[1,5,0],[2,3,2],[3,2,0],[3,2,3],[4,1,4],[5,0,5]],920⟩
def groups:List GZ:= [
  ⟨1,2,1,[458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529]⟩,⟨1,2,7,[530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601]⟩]
def choices:List Choice:= [
  ⟨458,1,2,(17490,4140)⟩,⟨459,1,2,(9347,36)⟩,⟨460,1,2,(9347,2080)⟩,⟨461,1,2,(16897,4364)⟩,⟨462,1,2,(4364,16450)⟩,⟨463,1,2,(2080,9347)⟩,⟨464,1,2,(1104,4140)⟩,⟨465,1,2,(6144,24770)⟩,⟨466,1,2,(4364,17490)⟩,⟨467,1,2,(24770,260)⟩,⟨468,1,2,(2080,1744)⟩,⟨469,1,2,(16897,2344)⟩,⟨470,1,2,(24770,2304)⟩,⟨471,1,2,(17041,12)⟩,⟨472,1,2,(16963,4364)⟩,⟨473,1,2,(17041,2056)⟩,⟨474,1,2,(9297,2344)⟩,⟨475,1,2,(16450,4364)⟩,⟨476,1,2,(4100,1744)⟩,⟨477,1,2,(2304,24770)⟩,⟨478,1,2,(6432,16963)⟩,⟨479,1,2,(26113,4140)⟩,⟨480,1,2,(9297,6432)⟩,⟨481,1,2,(16963,2344)⟩,⟨482,1,2,(2344,16897)⟩,⟨483,1,2,(2304,17041)⟩,⟨484,1,2,(4140,9297)⟩,⟨485,1,2,(16963,6432)⟩,⟨486,1,2,(6432,16450)⟩,⟨487,1,2,(16450,6432)⟩,⟨488,1,2,(2344,9297)⟩,⟨489,1,2,(1744,4100)⟩,⟨490,1,2,(6432,1104)⟩,⟨491,1,2,(1744,6144)⟩,⟨492,1,2,(24770,4100)⟩,⟨493,1,2,(4140,26113)⟩,⟨494,1,2,(24770,6144)⟩,⟨495,1,2,(4364,16897)⟩,⟨496,1,2,(9297,4140)⟩,⟨497,1,2,(2344,26113)⟩,⟨498,1,2,(1744,36)⟩,⟨499,1,2,(6432,17490)⟩,⟨500,1,2,(6144,1744)⟩,⟨501,1,2,(17490,4364)⟩,⟨502,1,2,(260,24770)⟩,⟨503,1,2,(1744,2080)⟩,⟨504,1,2,(4140,9217)⟩,⟨505,1,2,(2344,9217)⟩,⟨506,1,2,(12,9347)⟩,⟨507,1,2,(36,9347)⟩,⟨508,1,2,(12,17041)⟩,⟨509,1,2,(2344,16963)⟩,⟨510,1,2,(9217,2344)⟩,⟨511,1,2,(17490,6432)⟩,⟨512,1,2,(4364,26113)⟩,⟨513,1,2,(36,1744)⟩,⟨514,1,2,(2056,9347)⟩,⟨515,1,2,(4140,1104)⟩,⟨516,1,2,(26113,4364)⟩,⟨517,1,2,(9347,12)⟩,⟨518,1,2,(4364,16963)⟩,⟨519,1,2,(4140,17490)⟩,⟨520,1,2,(9347,2056)⟩,⟨521,1,2,(1104,6432)⟩,⟨522,1,2,(2056,17041)⟩,⟨523,1,2,(4100,24770)⟩,⟨524,1,2,(17041,260)⟩,⟨525,1,2,(260,17041)⟩,⟨526,1,2,(26113,2344)⟩,⟨527,1,2,(17041,2304)⟩,⟨528,1,2,(6432,9297)⟩,⟨529,1,2,(9217,4140)⟩,⟨530,1,2,(920,5)⟩,⟨531,1,2,(12674,68)⟩,⟨532,1,2,(1093,12344)⟩,⟨533,1,2,(920,2049)⟩,⟨534,1,2,(12344,1093)⟩,⟨535,1,2,(12674,2112)⟩,⟨536,1,2,(16453,4354)⟩,⟨537,1,2,(19520,4874)⟩,⟨538,1,2,(1093,9000)⟩,⟨539,1,2,(920,16388)⟩,⟨540,1,2,(19457,8232)⟩,⟨541,1,2,(3072,8362)⟩,⟨542,1,2,(9000,19457)⟩,⟨543,1,2,(920,18432)⟩,⟨544,1,2,(2112,4784)⟩,⟨545,1,2,(4874,19520)⟩,⟨546,1,2,(12344,19520)⟩,⟨547,1,2,(4784,1028)⟩,⟨548,1,2,(16388,920)⟩,⟨549,1,2,(4784,3072)⟩,⟨550,1,2,(2049,920)⟩,⟨551,1,2,(4354,19520)⟩,⟨552,1,2,(1093,4402)⟩,⟨553,1,2,(16453,9000)⟩,⟨554,1,2,(8232,1093)⟩,⟨555,1,2,(19457,12344)⟩,⟨556,1,2,(12344,19457)⟩,⟨557,1,2,(19520,4144)⟩,⟨558,1,2,(19457,9000)⟩,⟨559,1,2,(16453,4402)⟩,⟨560,1,2,(776,16453)⟩,⟨561,1,2,(9000,1093)⟩,⟨562,1,2,(8362,1028)⟩,⟨563,1,2,(4402,1093)⟩,⟨564,1,2,(8362,3072)⟩,⟨565,1,2,(4874,16453)⟩,⟨566,1,2,(4402,19520)⟩,⟨567,1,2,(19520,4354)⟩,⟨568,1,2,(5,8362)⟩,⟨569,1,2,(16388,12674)⟩,⟨570,1,2,(4354,16453)⟩,⟨571,1,2,(1028,4784)⟩,⟨572,1,2,(18432,920)⟩,⟨573,1,2,(19520,12344)⟩,⟨574,1,2,(68,12674)⟩,⟨575,1,2,(4144,1093)⟩,⟨576,1,2,(16453,4874)⟩,⟨577,1,2,(4144,19520)⟩,⟨578,1,2,(12674,16388)⟩,⟨579,1,2,(8362,5)⟩,⟨580,1,2,(776,19457)⟩,⟨581,1,2,(1028,8362)⟩,⟨582,1,2,(19457,4874)⟩,⟨583,1,2,(4402,16453)⟩,⟨584,1,2,(4874,19457)⟩,⟨585,1,2,(19520,4402)⟩,⟨586,1,2,(68,4784)⟩,⟨587,1,2,(9000,16453)⟩,⟨588,1,2,(12674,18432)⟩,⟨589,1,2,(1093,4144)⟩,⟨590,1,2,(8362,2049)⟩,⟨591,1,2,(1093,8232)⟩,⟨592,1,2,(5,920)⟩,⟨593,1,2,(4784,68)⟩,⟨594,1,2,(16453,776)⟩,⟨595,1,2,(18432,12674)⟩,⟨596,1,2,(2049,8362)⟩,⟨597,1,2,(4784,2112)⟩,⟨598,1,2,(3072,4784)⟩,⟨599,1,2,(8232,19457)⟩,⟨600,1,2,(19457,776)⟩,⟨601,1,2,(2112,12674)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid= grid:=rfl
end bF.Recursive.abg
end
section
open cP bY
end
section

end
section

end
section
open cP bY
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abo
def grid:Data:= ⟨1025,4784,[[0,4,1],[0,5,0],[1,4,1],[1,5,0],[2,3,2],[2,3,4],[3,2,3],[4,1,2],[4,1,4],[5,0,5]],920⟩
def groups:List GZ:= [
  ⟨0,1,0,[314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345]⟩,⟨0,1,1,[346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377]⟩,⟨1,2,1,[378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409]⟩,⟨1,2,5,[410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441]⟩]
def choices:List Choice:= [
  ⟨314,0,1,(9000,2049)⟩,⟨315,0,1,(16388,4874)⟩,⟨316,0,1,(8322,19460)⟩,⟨317,0,1,(4354,1093)⟩,⟨318,0,1,(2117,8322)⟩,⟨319,0,1,(4784,1025)⟩,⟨320,0,1,(19460,8322)⟩,⟨321,0,1,(1025,4784)⟩,⟨322,0,1,(8232,19520)⟩,⟨323,0,1,(4874,1025)⟩,⟨324,0,1,(19520,4144)⟩,⟨325,0,1,(9000,16448)⟩,⟨326,0,1,(19520,8232)⟩,⟨327,0,1,(19460,4354)⟩,⟨328,0,1,(16448,4784)⟩,⟨329,0,1,(1025,4874)⟩,⟨330,0,1,(16448,9000)⟩,⟨331,0,1,(8232,2117)⟩,⟨332,0,1,(4144,1093)⟩,⟨333,0,1,(2117,8232)⟩,⟨334,0,1,(4144,19520)⟩,⟨335,0,1,(4874,16388)⟩,⟨336,0,1,(2049,9000)⟩,⟨337,0,1,(8322,2117)⟩,⟨338,0,1,(1093,4144)⟩,⟨339,0,1,(4784,16448)⟩,⟨340,0,1,(16388,8850)⟩,⟨341,0,1,(2049,8850)⟩,⟨342,0,1,(4354,19460)⟩,⟨343,0,1,(1093,4354)⟩,⟨344,0,1,(8850,2049)⟩,⟨345,0,1,(8850,16388)⟩,⟨346,0,1,(2120,28704)⟩,⟨347,0,1,(1104,4131)⟩,⟨348,0,1,(4097,1804)⟩,⟨349,0,1,(2888,8193)⟩,⟨350,0,1,(16386,2708)⟩,⟨351,0,1,(28704,2120)⟩,⟨352,0,1,(28704,1104)⟩,⟨353,0,1,(8227,2180)⟩,⟨354,0,1,(1284,4131)⟩,⟨355,0,1,(1804,16386)⟩,⟨356,0,1,(1804,4097)⟩,⟨357,0,1,(2708,16386)⟩,⟨358,0,1,(16386,1804)⟩,⟨359,0,1,(1744,4097)⟩,⟨360,0,1,(16416,1744)⟩,⟨361,0,1,(16416,2888)⟩,⟨362,0,1,(1744,16416)⟩,⟨363,0,1,(1104,28704)⟩,⟨364,0,1,(2180,28674)⟩,⟨365,0,1,(28674,1284)⟩,⟨366,0,1,(8193,2888)⟩,⟨367,0,1,(8193,2708)⟩,⟨368,0,1,(2180,8227)⟩,⟨369,0,1,(1284,28674)⟩,⟨370,0,1,(2888,16416)⟩,⟨371,0,1,(4097,1744)⟩,⟨372,0,1,(2708,8193)⟩,⟨373,0,1,(4131,1104)⟩,⟨374,0,1,(4131,1284)⟩,⟨375,0,1,(8227,2120)⟩,⟨376,0,1,(2120,8227)⟩,⟨377,0,1,(28674,2180)⟩,⟨378,1,2,(72,20532)⟩,⟨379,1,2,(8520,16897)⟩,⟨380,1,2,(2180,9226)⟩,⟨381,1,2,(20532,9216)⟩,⟨382,1,2,(1280,6193)⟩,⟨383,1,2,(66,2708)⟩,⟨384,1,2,(9226,2180)⟩,⟨385,1,2,(16420,9226)⟩,⟨386,1,2,(8514,6145)⟩,⟨387,1,2,(72,17041)⟩,⟨388,1,2,(1290,16897)⟩,⟨389,1,2,(20532,72)⟩,⟨390,1,2,(6193,66)⟩,⟨391,1,2,(1280,17041)⟩,⟨392,1,2,(6193,1280)⟩,⟨393,1,2,(2708,9216)⟩,⟨394,1,2,(8520,16420)⟩,⟨395,1,2,(1290,6145)⟩,⟨396,1,2,(9216,20532)⟩,⟨397,1,2,(17041,72)⟩,⟨398,1,2,(2180,8514)⟩,⟨399,1,2,(17041,1280)⟩,⟨400,1,2,(16897,1290)⟩,⟨401,1,2,(2708,66)⟩,⟨402,1,2,(9226,16420)⟩,⟨403,1,2,(16420,8520)⟩,⟨404,1,2,(16897,8520)⟩,⟨405,1,2,(6145,1290)⟩,⟨406,1,2,(9216,2708)⟩,⟨407,1,2,(66,6193)⟩,⟨408,1,2,(8514,2180)⟩,⟨409,1,2,(6145,8514)⟩,⟨410,1,2,(12344,16448)⟩,⟨411,1,2,(16453,8232)⟩,⟨412,1,2,(8322,19460)⟩,⟨413,1,2,(1025,4402)⟩,⟨414,1,2,(2117,8322)⟩,⟨415,1,2,(19457,4354)⟩,⟨416,1,2,(19460,8322)⟩,⟨417,1,2,(8850,2112)⟩,⟨418,1,2,(2112,4402)⟩,⟨419,1,2,(12344,1028)⟩,⟨420,1,2,(920,16448)⟩,⟨421,1,2,(776,16453)⟩,⟨422,1,2,(2112,8850)⟩,⟨423,1,2,(16448,12344)⟩,⟨424,1,2,(4402,2112)⟩,⟨425,1,2,(1025,920)⟩,⟨426,1,2,(1028,12344)⟩,⟨427,1,2,(4354,2117)⟩,⟨428,1,2,(8232,16453)⟩,⟨429,1,2,(8850,1028)⟩,⟨430,1,2,(920,1025)⟩,⟨431,1,2,(4402,1025)⟩,⟨432,1,2,(776,19457)⟩,⟨433,1,2,(19460,8232)⟩,⟨434,1,2,(8322,2117)⟩,⟨435,1,2,(1028,8850)⟩,⟨436,1,2,(2117,4354)⟩,⟨437,1,2,(16453,776)⟩,⟨438,1,2,(4354,19457)⟩,⟨439,1,2,(16448,920)⟩,⟨440,1,2,(8232,19460)⟩,⟨441,1,2,(19457,776)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid= grid:=rfl
end bF.Recursive.abo
end
section
namespace f7
open iF hiding pts
lemma d6C (l w:List Nat):tW (l ++ w)= tW l ||| tW w:=by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or,tW,Mw,Bool.or_eq_true,List.map_append,List.mem_append]
def cgl:List Nat:=dWq ++ dWs ++ dWu ++ dWw ++ dWy ++ dWA ++ dWC ++ dWE ++ dWG ++ dWI ++ dw8 ++ dw9 ++ dwa ++ dWK ++ dWM ++ dWO ++ dWQ ++ dWS ++ dWU ++ dWW ++ dWY ++ dX0 ++ dX2 ++ dwb ++ dwc ++ dwd
lemma emO:cgl.all (mO twists lefts)=true:=by
  simp only [cgl,Z6,enQ,enR,enS,enT,enU,enV,enW,enX,enY,enZ,e95,e96,e97,eo0,eo1,eo2,eo3,eo4,eo5,eo6,eo7,eo8,eo9,e98,e99,e9a,Z5]
lemma cgm:aL3 iw cgl=true:=by
  simp only [aL3,cgl,d6C,dWr,dWt,dWv,dWx,dWz,dWB,dWD,dWF,dWH,dWJ,dKH,dKI,dKJ,dWL,dWN,dWP,dWR,dWT,dWV,dWX,dWZ,dX1,dX3,dKK,dKL,dKM] <;> decide +kernel
lemma dxz {u:Nat} (hu:iw.testBit u=true) :
    ∃ a,aCh a= u∧ mO twists lefts a=true:=
  aL4 cgm emO hu
def aHr:List d9:= [dSw,dSx,dSy,dSz,dSA,dSB,dSC,dSD,dSE,dSF,dBd,dBo,dBz,dBD,dBE,dBF,dBG,dBH,dBI,dBJ,dBK,dBL,dBM,dBN,dBO,dBP,dBQ,dBR,dBS,dBT,dBU,dBV,dBW,dBX,dBY,dBZ,dC0,dC1,dC2,dC3,dC4,dC5,dC6,dC7,dC8,dC9,dCa,dCb,dCc,dCd,dCe,dCf,dCg,dCh,dCi,dCj,dCk,dCl,dCm,dCn,dCo,dCp,dCq,dCr,dCs,dCt,dCu,dCv,dCw,dCx,dCy,dCz,dCA,dCB,dCC,dCD,dCE,dCF,dCG,dCH,dCI,dCJ,dCK,dCL,dCM,dCN,dCO,dCP,dCQ,dCR,dCS,dCT,dCU,dCV,dCW,dCX,dCY,dCZ,dD0,dD1,cY8,cY9,cYa,cYb,cYc,cYd,cYe,cYf,cYg,cYh,cYi,cYj,cYk,cYl,cYm,cYn,cYo,cYp,cYq,cYr,cYs,cYt,cYu]
lemma e7S:aHr.all (g9 iw 5905 twists pairs)=true:=by
  simp only [aHr,Z7,Z9,dY6,dY7,dY8,dY9,dYa,dYb,dYc,dYd,dYe,dYf,dMD,dME,dMF,dMG,dMH,dMI,dMJ,dMK,dML,dMM,dMN,dMO,dMP,dMQ,dMR,dMS,dMT,dMU,dMV,dMW,dMX,dMY,dMZ,dN0,dN1,dN2,dN3,dN4,dN5,dN6,dN7,dN8,dN9,dNa,dNb,dNc,dNd,dNe,dNf,dNg,dNh,dNi,dNj,dNk,dNl,dNm,dNn,dNo,dNp,dNq,dNr,dNs,dNt,dNu,dNv,dNw,dNx,dNy,dNz,dNA,dNB,dNC,dND,dNE,dNF,dNG,dNH,dNI,dNJ,dNK,dNL,dNM,dNN,dNO,dNP,dNQ,dNR,dNS,dNT,dNU,dNV,dNW,dNX,dNY,dNZ,dO0,dO1,dO2,dO3,dO4,dBe,dBf,dBg,dBh,dBi,dBj,dBk,dBl,dBm,dBn,dBp,dBq,dBr,dBs,dBt,dBu,dBv,dBw,dBx,dBy,dBA,dBB,dBC,Z5]
lemma dG8: (aHr.map fun r=> r.u).toArray= lefts:=p8ok
lemma ekM {j u:Nat} (h:lefts[j]? = some u) :
    ∃ r ∈ aHr,r.u= u∧ g9 iw 5905 twists pairs r=true:=by
  rw [← dG8] at h
  have h' : (aHr.map fun r=> r.u)[j]? = some u:=by simpa using h
  have hu:u ∈ aHr.map fun r=> r.u:=List.mem_iff_getElem?.mpr ⟨j,h'⟩
  obtain ⟨r,hr,he⟩ :=List.mem_map.mp hu
  exact ⟨r,hr,he,List.all_eq_true.mp e7S r hr⟩
def bwI:List (qJ × Nat):=(dSa.zipIdx 0) ++ (dSb.zipIdx 12) ++ (dSc.zipIdx 24) ++ (dSd.zipIdx 36) ++ (eIF.zipIdx 48) ++ (eIG.zipIdx 60) ++ (eIH.zipIdx 72) ++ (eII.zipIdx 84) ++ (eIJ.zipIdx 96) ++ (eIK.zipIdx 108) ++ (eBS.zipIdx 120) ++ (eBT.zipIdx 132) ++ (eBU.zipIdx 144) ++ (eBV.zipIdx 156) ++ (eBW.zipIdx 168) ++ (eBX.zipIdx 180) ++ (eBY.zipIdx 192) ++ (eBZ.zipIdx 204) ++ (eC0.zipIdx 216) ++ (eC1.zipIdx 228) ++ (eC2.zipIdx 240) ++ (eC3.zipIdx 252) ++ (eC4.zipIdx 264) ++ (eC5.zipIdx 276) ++ (eC6.zipIdx 288) ++ (eC7.zipIdx 300) ++ (eC8.zipIdx 312) ++ (eC9.zipIdx 324) ++ (eCa.zipIdx 336) ++ (eCb.zipIdx 348) ++ (eCc.zipIdx 360) ++ (eCd.zipIdx 372) ++ (eCe.zipIdx 384) ++ (eCf.zipIdx 396) ++ (eCg.zipIdx 408) ++ (eCh.zipIdx 420) ++ (eCi.zipIdx 432) ++ (eCj.zipIdx 444) ++ (eCk.zipIdx 456) ++ (eCl.zipIdx 468) ++ (eCm.zipIdx 480) ++ (eCn.zipIdx 492) ++ (eCo.zipIdx 504) ++ (eCp.zipIdx 516) ++ (eCq.zipIdx 528) ++ (eCr.zipIdx 540)
lemma emN:bwI.all (fun t=> t.1.ok t.2)=true:=by
  simp only [bwI,Z6,dvj,dvE,dvP,dvR,eCs,eCt,eCu,eCv,eCw,eCx,ev4,ev5,ev6,ev7,ev8,ev9,eva,evb,evc,evd,evf,evg,evh,evi,evj,evk,evl,evm,evn,evo,evp,evq,evr,evs,evt,evu,evv,evw,evx,evy,evz,evA,evB,evC,evD,evE,Z5]
lemma cZT:bwI.map Prod.snd= ZB 552:=p8ok
lemma eCy {i:Nat} (hi:i< 552) : ∃ r:qJ,r.ok i=true:=by
  have h:i ∈ bwI.map Prod.snd:=cZT.symm ▸ List.mem_range.mpr hi
  obtain ⟨⟨r,t⟩,hr,he⟩ :=List.mem_map.mp h
  change t= i at he
  subst i
  exact ⟨r,List.all_eq_true.mp emN (r,t) hr⟩
lemma cOc (i:Fin 343) :
    outside (pairs[i.val]?.getD (0,0)).1 (pairs[i.val]?.getD (0,0)).2= decide (i.val< 7):=by
  decide +kernel +revert
end f7
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abj
def grid:Data:= ⟨264,17041,[[0,5,0],[0,5,4],[1,4,1],[1,4,5],[2,3,2],[3,2,3],[4,1,0],[4,1,4],[5,0,1],[5,0,5]],656⟩
def groups:List GZ:= [
  ⟨0,1,0,[314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409]⟩,⟨1,2,5,[698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729]⟩]
def choices:List Choice:= [
  ⟨314,0,1,(9347,6156)⟩,⟨315,0,1,(8850,2052)⟩,⟨316,0,1,(6156,9347)⟩,⟨317,0,1,(1098,6193)⟩,⟨318,0,1,(2117,8362)⟩,⟨319,0,1,(8514,18596)⟩,⟨320,0,1,(9000,19457)⟩,⟨321,0,1,(4784,64)⟩,⟨322,0,1,(8520,23041)⟩,⟨323,0,1,(4144,1088)⟩,⟨324,0,1,(9226,6277)⟩,⟨325,0,1,(24770,2340)⟩,⟨326,0,1,(8362,2117)⟩,⟨327,0,1,(4784,1024)⟩,⟨328,0,1,(4784,1088)⟩,⟨329,0,1,(64,4784)⟩,⟨330,0,1,(9000,16453)⟩,⟨331,0,1,(4874,19457)⟩,⟨332,0,1,(26113,4364)⟩,⟨333,0,1,(6432,9297)⟩,⟨334,0,1,(17490,4140)⟩,⟨335,0,1,(12344,1093)⟩,⟨336,0,1,(20532,1098)⟩,⟨337,0,1,(6193,1098)⟩,⟨338,0,1,(19460,8362)⟩,⟨339,0,1,(17041,256)⟩,⟨340,0,1,(4,8850)⟩,⟨341,0,1,(1093,4402)⟩,⟨342,0,1,(16963,2344)⟩,⟨343,0,1,(8520,16933)⟩,⟨344,0,1,(16933,1290)⟩,⟨345,0,1,(12674,2117)⟩,⟨346,0,1,(1290,23041)⟩,⟨347,0,1,(2340,24770)⟩,⟨348,0,1,(9297,4140)⟩,⟨349,0,1,(16933,8520)⟩,⟨350,0,1,(18596,9226)⟩,⟨351,0,1,(19520,12344)⟩,⟨352,0,1,(17490,6432)⟩,⟨353,0,1,(9347,2340)⟩,⟨354,0,1,(4140,17490)⟩,⟨355,0,1,(8514,6277)⟩,⟨356,0,1,(9536,20532)⟩,⟨357,0,1,(12344,19520)⟩,⟨358,0,1,(6277,8514)⟩,⟨359,0,1,(16963,4364)⟩,⟨360,0,1,(1088,4784)⟩,⟨361,0,1,(23041,8520)⟩,⟨362,0,1,(8850,2048)⟩,⟨363,0,1,(20532,9536)⟩,⟨364,0,1,(1024,4784)⟩,⟨365,0,1,(6193,9536)⟩,⟨366,0,1,(19457,9000)⟩,⟨367,0,1,(4402,1093)⟩,⟨368,0,1,(9226,18596)⟩,⟨369,0,1,(4874,16453)⟩,⟨370,0,1,(8,17041)⟩,⟨371,0,1,(1290,16933)⟩,⟨372,0,1,(2344,26113)⟩,⟨373,0,1,(24770,6156)⟩,⟨374,0,1,(2344,16963)⟩,⟨375,0,1,(4364,26113)⟩,⟨376,0,1,(2117,12674)⟩,⟨377,0,1,(19457,4874)⟩,⟨378,0,1,(6156,24770)⟩,⟨379,0,1,(8362,19460)⟩,⟨380,0,1,(4364,16963)⟩,⟨381,0,1,(18596,8514)⟩,⟨382,0,1,(264,17041)⟩,⟨383,0,1,(1093,12344)⟩,⟨384,0,1,(1088,4144)⟩,⟨385,0,1,(9536,6193)⟩,⟨386,0,1,(1098,20532)⟩,⟨387,0,1,(8322,2052)⟩,⟨388,0,1,(23041,1290)⟩,⟨389,0,1,(264,16897)⟩,⟨390,0,1,(16453,9000)⟩,⟨391,0,1,(8850,4)⟩,⟨392,0,1,(9297,6432)⟩,⟨393,0,1,(4140,9297)⟩,⟨394,0,1,(2048,8850)⟩,⟨395,0,1,(4402,19520)⟩,⟨396,0,1,(2052,8850)⟩,⟨397,0,1,(17041,8)⟩,⟨398,0,1,(6432,17490)⟩,⟨399,0,1,(2052,8322)⟩,⟨400,0,1,(17041,264)⟩,⟨401,0,1,(16453,4874)⟩,⟨402,0,1,(256,17041)⟩,⟨403,0,1,(6277,9226)⟩,⟨404,0,1,(19520,4402)⟩,⟨405,0,1,(12674,19460)⟩,⟨406,0,1,(19460,12674)⟩,⟨407,0,1,(2340,9347)⟩,⟨408,0,1,(16897,264)⟩,⟨409,0,1,(26113,2344)⟩,⟨698,1,2,(6156,8322)⟩,⟨699,1,2,(1104,4140)⟩,⟨700,1,2,(4352,26113)⟩,⟨701,1,2,(9217,6156)⟩,⟨702,1,2,(1744,40)⟩,⟨703,1,2,(6432,9217)⟩,⟨704,1,2,(2056,26113)⟩,⟨705,1,2,(8850,260)⟩,⟨706,1,2,(26113,2056)⟩,⟨707,1,2,(16963,260)⟩,⟨708,1,2,(6432,1104)⟩,⟨709,1,2,(40,16963)⟩,⟨710,1,2,(16963,40)⟩,⟨711,1,2,(260,16963)⟩,⟨712,1,2,(2340,16450)⟩,⟨713,1,2,(6156,9217)⟩,⟨714,1,2,(16450,4140)⟩,⟨715,1,2,(8322,2340)⟩,⟨716,1,2,(9217,6432)⟩,⟨717,1,2,(2056,8850)⟩,⟨718,1,2,(8850,2056)⟩,⟨719,1,2,(16450,2340)⟩,⟨720,1,2,(2340,8322)⟩,⟨721,1,2,(26113,4352)⟩,⟨722,1,2,(4140,16450)⟩,⟨723,1,2,(260,8850)⟩,⟨724,1,2,(4352,1744)⟩,⟨725,1,2,(4140,1104)⟩,⟨726,1,2,(1744,4352)⟩,⟨727,1,2,(1104,6432)⟩,⟨728,1,2,(8322,6156)⟩,⟨729,1,2,(40,1744)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid= grid:=rfl
end bF.Recursive.abj
end
section
namespace wT
open Finset Filter MeasureTheory k3 bY eD
open dD eW d5
lemma e0M (z:Profile 3) :
    e4 (project 2 z)= b9 (support z) 0 1:=by
  have ext:iW (support z) (support (project 2 z)):=r9 z
  rw [← gC]
  apply yI (gJ _ _ _) (gJ _ _ _)
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp only [gP,lJ ext]
lemma dxB (m:Nat) (w:Col→ Col→ ℝ) (B: ℝ)
    (gap:B< (∑ a, ∑ b,w a b) / 3)
    (upper : ∀ p:Profile 3,(∀ i j,mass p (fun q=> decide (q i= j))= 1/6) →
      sI (support p)→ kT m (b9 (support p) 0 1) →
      score (fun q=> 6* (w (q 0) (q 2)+ w (q 1) (q 2))) p≤ B)
    {ε: ℝ} {μ:Dist} (laws:Laws ε μ):c7 μ 2 {p | kT m (e4 p)}= 0:=by
  classical
  let cost:Words 3→ ℝ:=fun q=> 6*(w (q 0) (q 2)+ w (q 1) (q 2)) - B
  have score_eq (p:Profile 3) (total : ∑ q,(p q: ℝ)= 1) :
      score cost p= score (fun q=> 6* (w (q 0) (q 2)+ w (q 1) (q 2))) p - B:=by
    simp only [score,cost,mul_sub,sum_sub_distrib, ← sum_mul,total,one_mul]
  have projection (q:Words 2):projected cost q =
      (∑ i:Col,w (q 0) i)+ (∑ i:Col,w (q 1) i) - B:=by
    have h0: (0:Fin 3)= (0:Fin 2).castSucc:=rfl
    have h1: (1:Fin 3)= (1:Fin 2).castSucc:=rfl
    have h2: (2:Fin 3)= Fin.last 2:=rfl
    simp only [projected,cost,h0,h1,h2,Fin.snoc_castSucc,Fin.snoc_last,sum_sub_distrib,
      ← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have mean_pos (p:Profile 2) (uniform : ∀ i j,mass p (fun q=> decide (q i= j))= 1/6)
      (total : ∑ q,(p q: ℝ)= 1): 0< mean cost p:=by
    unfold mean
    simp only [projection,mul_sub,sum_sub_distrib,mul_add,sum_add_distrib, ← sum_mul,total,one_mul]
    have h0:=axis p 0 (fun a => ∑ i:Col,w a i) (uniform 0)
    have h1:=axis p 1 (fun a => ∑ i:Col,w a i) (uniform 1)
    rw [h0,h1]
    linarith
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [mC (c7 μ 2) support] with p live hp
  let A:Set (Profile 2):= {q | support q= support p}
  let ν:=(c7 μ 2).restrict A
  have hA:MeasurableSet A:=vN _
  have hB:MeasurableSet (project 2 ⁻¹' A):=(qo 2) hA
  have hpositive : ∀ᵐ q ∂ν,0< mean cost q:=by
    filter_upwards [ae_restrict_of_ae (laws.uniform 2),ae_restrict_of_ae (laws.total 2)] with q hu ht
    exact mean_pos q hu ht
  have hi:Integrable (mean cost) ν:=by
    apply integrable_finsetSum
    intro q _
    have he:Measurable (fun p:Profile 2=> (p q: ℝ)):=
      measurable_subtype_coe.comp (measurable_pi_apply q)
    have hh:Integrable (fun _:Profile 2=> (1: ℝ)) ν:=integrable_const _
    have hh:=hh.bdd_mul he.aestronglyMeasurable (Eventually.of_forall fun p=> by
      rw [Real.norm_of_nonneg (p q).2.1]
      exact (p q).2.2)
    simpa only [mul_one] using hh.mul_const (projected cost q)
  have lower: 0 < ∫ q in A,mean cost q ∂(c7 μ 2):=by
    apply (integral_pos_iff_support_of_nonneg_ae (hpositive.mono fun _ h=> h.le) hi).mpr
    by_contra nonpositive
    have hnull: ν (Function.support (mean cost))= 0:=nonpos_iff_eq_zero.mp (not_lt.mp nonpositive)
    have hconull: ν (Function.support (mean cost))ᶜ= 0:=
      measure_eq_zero_iff_ae_notMem.mpr (hpositive.mono fun _ h=> not_not.mpr h.ne')
    have totalNull:=measure_union_null hnull hconull
    rw [Set.union_compl_self,Measure.restrict_apply_univ] at totalNull
    exact live totalNull
  have higher : ∫ z in project 2 ⁻¹' A,score cost z ∂(c7 μ 3)≤ 0:=by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae (laws.uniform 3),ae_restrict_of_ae (laws.total 3),
      ae_restrict_of_ae laws.triangle,ae_restrict_mem hB] with z hu total ht hz
    have hrel:support (project 2 z)= support p:=hz
    have hb:kT m (b9 (support z) 0 1):=by
      rw [← e0M, ← gC,hrel,gC]
      exact hp
    rw [score_eq z total]
    exact sub_nonpos.mpr (upper z hu (tq ht) hb)
  exact (not_lt_of_ge higher) ((ayK cost laws A hA).symm ▸ lower)
end wT
end
section
open cP bY
end
section

end
section
open Finset MeasureTheory eD bY
open dD d5 eW jG cP
namespace bF
inductive abt (c:jP)
  | anchor (i:Fin c.grid.pts.length) (l:Col)
  | mixed (a:Fin 3) (j:Fin 10)
def abt.source {c:jP}:abt c→ Source
  | .anchor i l => .anchor (base i) (foot c.grid i l)
  | .mixed a j => .mixed (c.mix a j)
structure tL (c:jP) where
  origin:abt c
  hints:List (dH c)
  width:Nat
  tape:Nat
def tL.loss {c:jP} (r:tL c):QW:=
  ⟨r.origin.source,[],r.hints.map dH.clause⟩
def tL.Fj {c:jP} (r:tL c):Bool:=
  r.hints.all dH.ok
def tL.Jp {c:jP} (r:tL c):Bool:=
  kP.check r.width (r.loss.inner.map kP.qC)
    (kP.qC r.loss.source.extra) r.tape
lemma tL.refutes {c:jP} (r:tL c)
    (ht:r.Jp=true):aBT r.loss:=by
  intro v hs ha
  apply kP.nZ ht v hs
  simpa [tL.loss,holds] using ha
private lemma axq : ∀ j:Fin 10,(Dr j).card= 3:=by decide
lemma tL.models {ε: ℝ} {μ:Dist} {L:CZ} {c:jP} {s:Finset (Words 3)}
    (r:tL c) (ok:r.Fj=true) (laws:Laws ε μ)
    (valid:Valid μ keyOf (tracked jg L))
    (inputs:Recursive.b9C c s L) (live:c7 μ 3 {p | support p= s} ≠ 0) :
    Models (mJ c.grid s) r.loss:=by
  have realize (p:Profile 4) (ext:iW (support p) s)
      (good:og μ keyOf (tracked jg L) p) :
      Sat (kB c.grid (support p) c.roles) r.loss.inner:=by
    intro clause hc
    obtain ⟨h,hh,rfl⟩ :=List.mem_map.mp hc
    exact aAA inputs.shape ext good inputs.groups inputs.lookups inputs.oldMasks
      h (List.all_eq_true.mp ok h hh)
  cases origin:r.origin with
  | anchor i l =>
    intro guard
    have hr:=guard (base i,true) (by simp [tL.loss,origin,abt.source,Source.guard])
    have hc:=(w8 c.grid s i).1 hr
    obtain ⟨p,ext,hp,good⟩ :=Jh laws valid live hc l
    refine ⟨_,realize p ext good,by simp [tL.loss], ?_⟩
    intro x hx
    simp only [tL.loss,origin,abt.source,Source.extra,ZC] at hx
    rw [hx]
    change kB c.grid (support p) c.roles (foot c.grid i l)=true
    rw [BW i l (c.foot i l)]
    exact (zV c.grid (support p) i l).2 hp
  | mixed a j =>
    have kind:c.roles (c.mix a j)= some (.mixed a (Dr j)):=by
      have ha:=a.isLt
      have hj:=j.isLt
      unfold jP.roles jP.mix
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      have off:c.start+ 30* a.val+ 3* j.val - c.start= 30* a.val+ 3* j.val:=by omega
      simp only [off]
      have spec : ∀ (k:Fin 3) (n:Fin 10),
          Fin.ofNat 3 ((30* k.val+ 3* n.val) / 30)= k ∧
          Fin.ofNat 10 ((30* k.val+ 3* n.val) / 3)= n ∧
          Nat.mod (30* k.val+ 3* n.val) 3= 0:=by decide
      obtain ⟨ea,ej,es⟩ :=spec a j
      change some (if Nat.mod (30* a.val+ 3* j.val) 3= 0 then
        yD.mixed (Fin.ofNat 3 ((30* a.val+ 3* j.val) / 30))
          (Dr (Fin.ofNat 10 ((30* a.val+ 3* j.val) / 3))) else _)= _
      rw [ite_eq_left es,ea,ej]
    intro _
    obtain ⟨p,ext,yes,no,good⟩ :=Yf laws valid live a (Dr j) (axq j)
    refine ⟨_,realize p ext good,by simp [tL.loss], ?_⟩
    intro x hx
    simp only [tL.loss,origin,abt.source,Source.extra,ZC] at hx
    rw [hx]
    change kB c.grid (support p) c.roles (c.mix a j)=true
    apply (ckf kind).2
    refine ⟨?_, ?_⟩
    · obtain ⟨q,hq,he⟩ :=yes
      exact ⟨q,hq,by simp only [jW,beq_iff_eq,decide_eq_decide]; exact he⟩
    · obtain ⟨q,hq,ne⟩ :=no
      refine ⟨q,hq, ?_⟩
      cases eq:jW (Dr j) a.castSucc (Fin.last 3) q
      · rfl
      · exact False.elim (ne (by
          simpa only [jW,beq_iff_eq,decide_eq_decide] using eq))
end bF
end
section
namespace xg
open MeasureTheory eD bY eW dD cP
def aaq:List (Nat × Nat):=(776,20594)::(2180,16423)::(2248,16420)::(2248,16422)::(2248,16423)::(2248,24614)::(2252,16420)::keyTail
lemma bzC {ε: ℝ} {μ: (k:Nat)→ ProbabilityMeasure (Profile k)}
    (laws:Laws ε μ)
    {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (root:b9 s 0 1= 1884)
    (key: (b9 (support p) 0 2,b9 (support p) 1 2) ∈ aaq) :
    False:=by
  simp only [aaq,keyTail,ZA,Z8,or_false,Prod.mk.injEq] at key
  rcases key with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact cju (d:=cfk) (a:=0) (b:=1) (e:=2)
      d8n cQV (by decide) (by decide) laws entry root hu hv
  · exact cju (d:=bvz) (a:=1) (b:=2) (e:=2)
      cQz cy2 (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvA) (a:=0) (b:=1) (e:=2)
      cQB cy3 (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvB) (a:=0) (b:=1) (e:=2)
      cQC cy5 (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvC) (a:=1) (b:=2) (e:=2)
      cQD cy7 (by decide) (by decide) laws entry root hu hv
  · exact cju (d:=bvD) (a:=1) (b:=2) (e:=2)
      cQE cy9 (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvE) (a:=1) (b:=2) (e:=2)
      cQG cya (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvF) (a:=1) (b:=2) (e:=2)
      cQH cyd (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvG) (a:=1) (b:=2) (e:=2)
      cQI cyf (by decide) (by decide) laws entry root hu hv
  · exact cju (d:=bvH) (a:=1) (b:=2) (e:=2)
      cQJ cyh (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvI) (a:=0) (b:=1) (e:=2)
      cQL cyi (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvJ) (a:=1) (b:=2) (e:=2)
      cQM cyk (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvK) (a:=1) (b:=2) (e:=2)
      cQN cym (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvL) (a:=1) (b:=2) (e:=2)
      cQO cyo (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvM) (a:=1) (b:=2) (e:=2)
      cQP cyq (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvN) (a:=1) (b:=2) (e:=2)
      cQQ cys (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvO) (a:=1) (b:=2) (e:=2)
      cQR cyu (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvP) (a:=1) (b:=2) (e:=2)
      cQS cyw (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvQ) (a:=1) (b:=2) (e:=2)
      cQT cyy (by decide) (by decide) laws entry root hu hv
  · exact deny (d:=bvR) (a:=1) (b:=2) (e:=2)
      cQU cyA (by decide) (by decide) laws entry root hu hv
end xg
end
section

end
section
open cP bY
end
section
open cP bY
end
section
namespace jE
open gX
def aP4:List (Nat × List Bucket):= [(cTL,ciB),(cTM,ciC),(cTN,ciI),(cTO,ciJ),(cTP,ciK),(cTQ,ciL),(cTR,ciM),(cTS,ciN),(cTT,ciO),(cTU,ciP),(cgQ,bwK),(cgR,bwL),(cgS,bwM),(cgT,bwN),(cgU,bwO)]
def aQ5:List (Nat × List (Nat × Nat)):= [(cVA,ciW),(cVB,ciX),(cVC,ciY),(cVD,ciZ),(cVE,cj0),(cVF,cj1)]
def aC2 {α:Type} (l:List (Nat × α)):Nat:=
  l.foldl (fun z p=> z ||| p.1) 0
private lemma e8p {α:Type} (l:List (Nat × α)) (s q:Nat) :
    (l.foldl (fun z p=> z ||| p.1) s).testBit q =
      (s.testBit q || l.any (fun p=> p.1.testBit q)):=by
  induction l generalizing s with
  | nil=> simp
  | cons a l ih=> simp [List.foldl_cons,ih,Nat.testBit_or,Bool.or_assoc]
lemma cVH {α:Type} (l:List (Nat × α)) (q:Nat) :
    (aC2 l).testBit q=true ↔ ∃ p ∈ l,p.1.testBit q=true:=by
  rw [aC2,e8p]
  simp [List.any_eq_true]
lemma e8f:Dz= aC2 aP4:=p8ok
lemma euv:nT.oQ= aC2 aQ5:=p8ok
lemma ba4 {sh:Nat × List Bucket} (h:sh ∈ aP4) :
    sh.1= w6 (sh.2.map Bucket.u) ∧ ∀ b ∈ sh.2,e8 b:=by
  simp only [aP4,ZA,Z8,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨dlQ,fun b hb=> cCR hb⟩
  · exact ⟨dlR,fun b hb=> cCS hb⟩
  · exact ⟨dlS,fun b hb=> cCT hb⟩
  · exact ⟨dlT,fun b hb=> cCU hb⟩
  · exact ⟨dlU,fun b hb=> cCV hb⟩
  · exact ⟨dlV,fun b hb=> cCW hb⟩
  · exact ⟨dlW,fun b hb=> cCX hb⟩
  · exact ⟨dlX,fun b hb=> cCY hb⟩
  · exact ⟨dlY,fun b hb=> cCZ hb⟩
  · exact ⟨dlZ,fun b hb=> cD0 hb⟩
  · exact ⟨d03,fun b hb=> ciD hb⟩
  · exact ⟨d04,fun b hb=> ciE hb⟩
  · exact ⟨d05,fun b hb=> ciF hb⟩
  · exact ⟨d06,fun b hb=> ciG hb⟩
  · exact ⟨d07,fun b hb=> ciH hb⟩
lemma bfQ {sh:Nat × List (Nat × Nat)} (h:sh ∈ aQ5) :
    sh.1= w6 (sh.2.map Prod.fst)∧ sh.2.all l8=true:=by
  simp only [aQ5,ZA,Z8,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · exact ⟨dq0,cD6⟩
  · exact ⟨dq1,cD7⟩
  · exact ⟨dq2,cD8⟩
  · exact ⟨dq3,cD9⟩
  · exact ⟨dq4,cDa⟩
  · exact ⟨dq5,cDb⟩
lemma d28 {u v:Nat} (hc:Dz.testBit u=true) (he:v ∈ eligible u) :
    covered u v:=by
  rw [e8f,cVH] at hc
  obtain ⟨sh,hsh,hu⟩ :=hc
  obtain ⟨hbits,hok⟩ :=ba4 hsh
  rw [hbits,aGG] at hu
  obtain ⟨b,hb,hbu⟩ :=List.mem_map.mp hu
  have hstate:=ciT (hok b hb) (hbu.symm ▸ he)
  exact hbu ▸ hstate
lemma normalize {u:Nat} (hu:nT.jS u=true) :
    ∃ p ∈ twists,a8t p∧ Dz.testBit (a84 p u)=true:=by
  rw [nT.jS,euv,cVH] at hu
  obtain ⟨sh,hsh,hu⟩ :=hu
  obtain ⟨hbits,hok⟩ :=bfQ hsh
  rw [hbits,aGG] at hu
  obtain ⟨c,hc,heu⟩ :=List.mem_map.mp hu
  exact heu ▸ d1X (List.all_eq_true.mp hok c hc)
end jE
end
section
open cP bY
end
section
open cP bY
end
section
namespace cP.bwG
open nI
def vertex (s j:Nat):Nat:=
  (gX.lO.JH[s]?.getD [])[j]?.getD 0
def axis (w j:Nat):Nat:=if w= 1 && j< 2 then 1-j else j
def dtv (s e:Nat):Nat:=
  let p:=picked e
  sP (vertex s p.1.val) (vertex s p.2.val)
def newMask (s n:Nat):Nat:=
  (ZB 15).foldl (fun z j=> if n.testBit j then z ||| (1 <<< dtv s j) else z) 0
def eIr (s:Nat) (j:Fin 6):Fin 6:= ⟨Nat.mod (vertex s j.val) 6,Nat.mod_lt _ (by decide)⟩
def datum (d:Data) (s w:Nat):Data:=
  ⟨newMask s (if w= 0 then d.u else d.v),newMask s (if w= 0 then d.v else d.u),
    d.pts.map (fun row=> (ZB 3).map (fun j=> eIr s (row[axis w j]?.getD 0))),
    newMask s d.m⟩
def tint (s n:Nat):Nat:=
  (ZB 6).foldl (fun z j=> if n.testBit j then z ||| (1 <<< vertex s j) else z) 0
def rule (s w:Nat):Rule→ Rule
  | .project i => .project i
  | .colored l => .colored (vertex s l)
  | .anchor a b e => .anchor (min (axis w a) (axis w b)) (max (axis w a) (axis w b)) (dtv s e)
  | .linkPos i l a => .linkPos i (vertex s l) (axis w a)
  | .noRainbow a b e f =>
    if axis w a< axis w b then .noRainbow (axis w a) (axis w b) (dtv s e) (dtv s f)
    else .noRainbow (axis w b) (axis w a) (dtv s f) (dtv s e)
  | .matchPos i l a => .matchPos i (vertex s l) (axis w a)
  | .matchWitness a k l => .matchWitness (axis w a) (vertex s k) (vertex s l)
  | .balanceCut a u v k l => .balanceCut (axis w a) (tint s u) (tint s v) (vertex s k) (vertex s l)
def dFF (n s w id:Nat):Nat:=
  if id≤ n then id
  else if id< 7*n+1 then
    let j:=id-(n+1)
    n+1+6*(j/6)+vertex s (Nat.mod j 6)
  else if id< 7*n+46 then
    let j:=id-(7*n+1)
    7*n+1+15*axis w (j/15)+dtv s (Nat.mod j 15)
  else
    let j:=id-(7*n+46)
    7*n+46+36*axis w (j/36)+6*vertex s (Nat.mod (j/6) 6)+vertex s (Nat.mod j 6)
def steps (n s w:Nat):List Step→ List Step:=
  List.map (fun t=> ((dFF n s w t.1.1,t.1.2),t.2))
def trace (d:Data) (s w:Nat) (t:Trace):Trace:=
  ⟨t.i,vertex s t.l,t.rules.map (rule s w),steps d.pts.length s w t.steps,t.last⟩
def tree (n s w:Nat):Rh→ Rh
  | .leaf st last => .leaf (steps n s w st) last
  | .split v lo hi => .split (dFF n s w v) (tree n s w lo) (tree n s w hi)
def rP (d:Data) (s w:Nat) (t:El):El:=
  ⟨t.i,vertex s t.l,t.rules.map (rule s w),tree d.pts.length s w t.proof⟩
end cP.bwG
end
section

end
section

end
section

end
section
end
end
end

set_option maxRecDepth 16000 in
section
set_option maxHeartbeats 0 in
section
open cP bY
namespace bF.j9
theorem rowRupCover {f:Nat→Bool} {s n k:Nat}
    (h:(List.range' s n).all f=true)
    (tail : ∀ i, s+n≤ i→i<k→f i=true)
    (i:Nat) (lo:s≤ i) (hi:i<k):f i=true:=by
  by_cases lt:i<s+n
  · exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo, lt⟩)
  · exact tail i (by omega) hi
def r52xPagesp2:Array (Nat × Nat) := #[
  (0x1464886b17c530ee20508f07342e814a24d0fa3ec7a79a2187e1b8561383dfd7edf736cc32ac93771330f14a5855f5755b565291d8875c219159163f9525e5755c56f5855d565573c4603bced3a4e3384dd35cd5344cb324c52fcbd2e4b32c4ad29ca52849b2649522c87214832047d1dc751c46718c6116c571544f12c4910c3f0f4370cc310ac2709628454a44a4664d4ca414ac494644f102,0x4ce4ba48847446044c4384243c038e37a33e32a3163022ee29428007806405003c028014000),
  (0xcd3049d2459202c07015ec8861f86e1584e0f7f5fb7dd21229665855f5755955d1b1e90923119372031f1e87f5fb7e5f77cde12b9725855f5755955e048861f86e1584e0f7f5fb7dd271d134489031f943239243f0e1324b1265e2488fc774925d48a51c5a53432,0x33e30c2ee28a27623a2262121fe1ea1ae19a15e0fa0e60d20be0aa09606405003c028014000)]
def r52xPagesp11:Array (Nat × Nat) := #[
  (0x17d201c066220a77c43d835e519843522215861e2308723c8b2145a3a4dd344c52e4711f4952b4a72843d83611795f1199618787716c5719c8723c8b2151e38ce921c49314850f4b32b4a70c49522c7d10c2b1845509c4b0fc4f0cc371c48e5861e3fc872148b358872148b23d162fced3a4e3384dd21c7534425324c5214bd2e4b32c4ad29ca52843d2649535c8b1c4831f4773bc4319c2b1845b15c5509c4b354310fc8113c330dc9b32e0377deb18961878bf38cb329c3d35c8332cef19c5b15c9b0c4491dc635861e2fce32cca70f4d720ccb1dcef19c5b15c9b0c44918c8f850f95861e1746983df72fce938cdd21cd1314852e4b32b4a72849535c8b1c4831f47710c670ac6116c571542712cef0fc4f0cc3718c8e8785d1a4f78794986a1c,0x9108fc8f28de88e88486683478a74e71c6185fa5d25a03b638e2d02081f41cc050028014000)]
def r8xPagesp2:Array (Nat × Nat) := #[
  (0x7ea8abaa269a8982a27ba8176a077a7ab29e64a7a829e59a79a29c81a6aaa9a67a698e9a80a619a987ea5aa29665a5982967ba519294,0x1b019e18c17a16815614413212010e0fc0ea0d80c60b40a209007e06c05a048036024012000),
  (0x27d0f58499ee989f49d010e7b9a15c971c4fa4d0e7b3798cae4b1f8cc4e1b50211507c3f1e0fc70491a940605416124604e159042c4e070981e6caa206a66ba998ea680a91aaa4,0x23721c2011e61cb1b014413212010e0fc0ea0d80c60b40a209007e06c05a048036024012000),
  (0x973fd414697a222cff383999e585b27c8086378a0ac3f0851a5d167f3999cb64f218dc561f50a57a4892cf18fa4dd7104538a1a876fc5926dc8e265b3285135a4a9f69ca14ad09127d9b1c4cb2a2c9363c9f49f410e57e21ec97ac,0x2d92be2a328826d25223721c1b019517a15f14412910e0f30d80bd0a208706c05103601b000)]
def r8xPagesp3:Array (Nat × Nat) := #[
  (0x8d2ef28ea21df11473a6348b7343910e08ba51bb1d4d36a52a36bc9940d494a99a3235033a3a9a65c5d28c888a398b0b4430a52a651a813a9a4ba51228e45a2151a5fa88b2df20fe4fd810c578c1b87f005b27dd0e667b428d175c,0x2d92be2a328826d25223721c2011e61cb1b019517a15f1440d80bd0a208706c05103601b000),
  (0x41a4f2591c863aa94ef692261e7214abb630956f4a948d893a85ab2a53b4a48a167c7936cc8c255930c44b0e53a6fb08f2ff310653da17ca77853a3ec09b41d514e9ba423d073c3b9ae605f29c905e238629533d6,0x2a326d25223721c2011e61cb1b019517a15f14412910e0f30d80bd0a208706c05103601b000)]
def r8xPagesp7:Array (Nat × Nat) := #[
  (0x70a01229b53984aa7f42b6d2ea35438500914da9cc2553fa15b69751aa5c28048a6d4e612a9fd0adb4ba8d02914da9cc2553fa15b69751879229b53984aa7f42b6d2ea36c079229b53984aa7f42b6d2ea36c879229b53984aa7f42b6d2ea34507936a73095516d90f24536a730954fe856da5d461f40a4536a730954fe856da5d468a0fa0536a7309fd0adb4ba8d788a4da9d7a8a0fa0536a7309fd0adb4ba8dc0bd4507d02db4ba8dc2bd4507d029b53984fe856da5d46445ea283e814da9db69751915c2bd4520536a7309fd0adb4587d02914da9cc2553fa15b697518e1161f48984aa7f42b6d2ea31ca2c3e8148a6d4e612a9fd0adb4ba8d388b0f984fedb4ba8d3a394587d02914da9cc2553fa15b697519113a8b0fa05229b53984aa7f42b6d2ea322a74728b0fa05229b53984aa7f42b6d2ea3,0x9b49488d385e7fb79872c6c068a6155a95465224b646e3f939f33c2c72641e619e117090000)]
def r8xT20:List Nat:=[0x97e,0xd0f16010b9a34e090974302c0b0e094522e3629a908906078688fb01,0x980,0x414810cac04249242f140420423ab4d7528461eb6968233f1101004e8884046652c2534a4c5968b7b29,0x982]
def r8xT50:List Nat:=[0x342990862b535e2e2b8ea425d3a1b0ac5605870452509029a1674929a90890607868a8e8c1b01,0x99d,0x67ac52eb51312d065508b818928a10646ea9f16837aa9,0x99f,0x49a0]
def r8xT85:List Nat:=[0x9bf,0x1bdc69eff2e7b8,0x9c1,0x262a4b956ba8d450234150e0fe662c459501845b2169216820f031585a020d1402019c57080808dfa1082420218ab716060aee,0x9c3]
def r8xT105:List Nat:=[0x9d3,0xd864d059ac095661109a590792312041420b4d351843aeb,0x9d5,0xe0675737fd1,0x9d7]
def r8xHintWordsp1:Array (Nat × Nat × Nat) := #[
 (15,24,0x9166a2d545988b3896612ce059a0b5416602d4059b4a3a146c29585190a39946b28e451a8a55146228e251a4a3),
 (22,24,0x15800016000518001060002180000134b23292c8c5481f11207c10a1b0d2c5ca4b1705285ca0a1723201ca4a030a100c00d2cc050b300c2cc010b30132cc02cb3),
 (11,24,0x82d51a834c690d11a030216ccc995335662cb594b25642cd19832c650c598930a6),
 (11,24,0xe4db9b33626e2db5b4b656c2dd1b836c6d0d91b03031acd49a53556a2d35a4b456),
 (22,24,0x80841c00b66002c9800aa6002b5800a5600285800b46002c1800ac6002a1800a0600259800926002298008d600215800816002518009060023180088600201800766),
  (24,24,0x65bd47af4d078f4d07a74d07874d07474d07a34d07834d07434d0724bd0704bd0720bd0700bd0733bbc713bbc7937bc7729a475048070c1807aa0407504207141207404107342107)]
end bF.j9
end
end
