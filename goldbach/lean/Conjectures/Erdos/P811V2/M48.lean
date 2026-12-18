import Conjectures.Erdos.P811V2.DiagonalTapes5
import Conjectures.Erdos.P811V2.DiagonalTapes4
import Conjectures.Erdos.P811V2.DiagonalTapes3
import Conjectures.Erdos.P811V2.DiagonalTapes2
import Conjectures.Erdos.P811V2.DiagonalTapes1
import Conjectures.Erdos.P811V2.BranchChecks4
import Conjectures.Erdos.P811V2.BranchChecks5
import Conjectures.Erdos.P811V2.BranchChecks6
import Conjectures.Erdos.P811V2.ModelChecks
import Conjectures.Erdos.P811V2.GridChecks1
import Conjectures.Erdos.P811V2.GridChecks2
import Conjectures.Erdos.P811V2.GridChecks3
import Conjectures.Erdos.P811V2.BranchChecks3
import Conjectures.Erdos.P811V2.BranchChecks2
import Conjectures.Erdos.P811V2.BranchChecks1
import Conjectures.Erdos.P811V2.Digits03
import Conjectures.Erdos.P811V2.M47
open Bool renaming and_self → Z4, or_eq_true → Z5, and_eq_true → Z6, false_or → Z7, and_true → Z8
open Equiv renaming Perm → Z9
open List renaming all_append → ZA, not_mem_nil → ZB, mem_cons → ZC, map_append → Zz0, range → Zz1, finRange → Zz2, contains_iff_mem → Zz3
open Nat renaming add_lt_add_left → Zz4, or_assoc → Zz5, testBit_lt_two_pow → Zz6
open Or renaming inr → Zz7, inl → Zz8

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open dD gQ.Num
namespace gQ
private def cGA:List Nat:= [2176,2177,2178,2211,2256,2257,2258]
private lemma dUq:dK cD cGA=true:=XJ
private def cGB:List Nat:= [2291,2320,2321,2322,2355,2512,2513]
private lemma dUr:dK cD cGB=true:=XJ
private def cGC:List Nat:= [2514,2547,2560,2561,2562,2568,2569]
private lemma dUs:dK cD cGC=true:=XJ
private def cGD:List Nat:= [2570,2580,2581,2582,2588,2589,2590]
private lemma dUt:dK cD cGD=true:=XJ
private def cGE:List Nat:= [2595,2603,2615,2623,2644,2645,2646]
private lemma dUu:dK cD cGE=true:=XJ
private def cGF:List Nat:= [2679,2696,2697,2698,2731,2780,2781]
private lemma dUv:dK cD cGF=true:=XJ
private def cGG:List Nat:= [2782,2815,2836]
private lemma dUw:dK cD cGG=true:=XJ
lemma cJ1:dK cD a8a=true:=by
  have h:a8a=cGA ++ cGB ++ cGC ++ cGD ++ cGE ++ cGF ++ cGG:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (cGA.all (checkState cD))=true from dUq,show (cGB.all (checkState cD))=true from dUr,show (cGC.all (checkState cD))=true from dUs,show (cGD.all (checkState cD))=true from dUt,show (cGE.all (checkState cD))=true from dUu,show (cGF.all (checkState cD))=true from dUv,show (cGG.all (checkState cD))=true from dUw]
private def cGI:List Nat:= [2837,2838,2844,2845,2846,2871,2879]
private lemma dUx:dK cD cGI=true:=XJ
private def cGJ:List Nat:= [3584,3585,3586,3604,3605,3606,3619]
private lemma dUy:dK cD cGJ=true:=XJ
private def cGK:List Nat:= [3639,3668,3669,3670,3703,3720,3721]
private lemma dUz:dK cD cGK=true:=XJ
private def cGL:List Nat:= [3722,3755,3860,3861,3862,3895,4060]
private lemma dUA:dK cD cGL=true:=XJ
private def cGM:List Nat:= [4061,4062,4095,4096,4097,4098,4100]
private lemma dUB:dK cD cGM=true:=XJ
private def cGN:List Nat:= [4101,4102,4104,4105,4106,4108,4109]
private lemma dUC:dK cD cGN=true:=XJ
private def cGO:List Nat:= [4110,4112,4113]
private lemma dUD:dK cD cGO=true:=XJ
lemma cJ2:dK cD a8b=true:=by
  have h:a8b=cGI ++ cGJ ++ cGK ++ cGL ++ cGM ++ cGN ++ cGO:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (cGI.all (checkState cD))=true from dUx,show (cGJ.all (checkState cD))=true from dUy,show (cGK.all (checkState cD))=true from dUz,show (cGL.all (checkState cD))=true from dUA,show (cGM.all (checkState cD))=true from dUB,show (cGN.all (checkState cD))=true from dUC,show (cGO.all (checkState cD))=true from dUD]
private def cGP:List Nat:= [4114,4116,4117,4118,4124,4125,4126]
private lemma dUE:dK cD cGP=true:=XJ
private def cGQ:List Nat:= [4131,4135,4139,4143,4147,4151,4159]
private lemma dUF:dK cD cGQ=true:=XJ
private def cGR:List Nat:= [4160,4161,4162,4164,4165,4166,4176]
private lemma dUG:dK cD cGR=true:=XJ
private def cGS:List Nat:= [4177,4178,4180,4181,4182,4195,4199]
private lemma dUH:dK cD cGS=true:=XJ
private def cGT:List Nat:= [4211,4215,4224,4225,4226,4232,4233]
private lemma dUI:dK cD cGT=true:=XJ
private def cGU:List Nat:= [4234,4259,4267,4288,4289,4290,4300]
private lemma dUJ:dK cD cGU=true:=XJ
private def cGV:List Nat:= [4301,4302,4304]
private lemma dUK:dK cD cGV=true:=XJ
lemma cJ3:dK cD a8c=true:=by
  have h:a8c=cGP ++ cGQ ++ cGR ++ cGS ++ cGT ++ cGU ++ cGV:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (cGP.all (checkState cD))=true from dUE,show (cGQ.all (checkState cD))=true from dUF,show (cGR.all (checkState cD))=true from dUG,show (cGS.all (checkState cD))=true from dUH,show (cGT.all (checkState cD))=true from dUI,show (cGU.all (checkState cD))=true from dUJ,show (cGV.all (checkState cD))=true from dUK]
private def cGW:List Nat:= [4305,4306,4316,4317,4318,4323,4335]
private lemma dUL:dK cD cGW=true:=XJ
private def cGX:List Nat:= [4339,4351,4352,4353,4354,4356,4357]
private lemma dUM:dK cD cGX=true:=XJ
private def cGY:List Nat:= [4358,4364,4365,4366,4387,4391,4399]
private lemma dUN:dK cD cGY=true:=XJ
private def cGZ:List Nat:= [4544,4545,4546,4556,4557,4558,4579]
private lemma dUO:dK cD cGZ=true:=XJ
private def cH0:List Nat:= [4591,4608,4609,4610,4612,4613,4614]
private lemma dUP:dK cD cH0=true:=XJ
private def cH1:List Nat:= [4616,4617,4618,4620,4621,4622,4643]
private lemma dUQ:dK cD cH1=true:=XJ
private def cH2:List Nat:= [4647,4651,4655]
private lemma dUR:dK cD cH2=true:=XJ
lemma cJ4:dK cD a8d=true:=by
  have h:a8d=cGW ++ cGX ++ cGY ++ cGZ ++ cH0 ++ cH1 ++ cH2:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (cGW.all (checkState cD))=true from dUL,show (cGX.all (checkState cD))=true from dUM,show (cGY.all (checkState cD))=true from dUN,show (cGZ.all (checkState cD))=true from dUO,show (cH0.all (checkState cD))=true from dUP,show (cH1.all (checkState cD))=true from dUQ,show (cH2.all (checkState cD))=true from dUR]
end gQ
end
section
open dD gQ.Num
namespace gQ
private def c2B:List Nat:=aE.deltas 4 7 29701 0x4d11e10
private lemma dJd:dK cD c2B=true:=XJ
private def c2C:List Nat:=aE.deltas 4 7 29751 0x11e11d0
private lemma dJe:dK cD c2C=true:=XJ
private def c2D:List Nat:= [29799,29815,29832,29833,29834,29867,29900]
private lemma dJf:dK cD c2D=true:=XJ
private def c2E:List Nat:= [29901,29902,29916,29917,29918,29935,29951]
private lemma dJg:dK cD c2E=true:=XJ
private def c2F:List Nat:= [29956,29957,29958,29991,30156,30157,30158]
private lemma dJh:dK cD c2F=true:=XJ
private def c2G:List Nat:= [30191,30720,30721,30722,30736,30737,30738]
private lemma dJi:dK cD c2G=true:=XJ
private def c2H:List Nat:= [30755,30771,30800]
private lemma dJj:dK cD c2H=true:=XJ
lemma ckw:dK cD a3s=true:=by
  have h:a3s=c2B ++ c2C ++ c2D ++ c2E ++ c2F ++ c2G ++ c2H:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (c2B.all (checkState cD))=true from dJd,show (c2C.all (checkState cD))=true from dJe,show (c2D.all (checkState cD))=true from dJf,show (c2E.all (checkState cD))=true from dJg,show (c2F.all (checkState cD))=true from dJh,show (c2G.all (checkState cD))=true from dJi,show (c2H.all (checkState cD))=true from dJj]
private def c2I:List Nat:= [30801,30802,30835,30848,30849,30850,30883]
private lemma dJk:dK cD c2I=true:=XJ
private def c2J:List Nat:= [30928,30929,30930,30963,30992,30993,30994]
private lemma dJl:dK cD c2J=true:=XJ
private def c2K:List Nat:= [31027,31184,31185,31186,31219,31232,31233]
private lemma dJm:dK cD c2K=true:=XJ
private def c2L:List Nat:=aE.deltas 4 7 31234 0x11a1160
private lemma dJn:dK cD c2L=true:=XJ
private def c2M:List Nat:=aE.deltas 4 7 31260 0x8c85110
private lemma dJo:dK cD c2M=true:=XJ
private def c2N:List Nat:= [31316,31317,31318,31351,31368,31369,31370]
private lemma dJp:dK cD c2N=true:=XJ
private def c2O:List Nat:= [31403,31452,31453]
private lemma dJq:dK cD c2O=true:=XJ
lemma ckx:dK cD a3t=true:=by
  have h:a3t=c2I ++ c2J ++ c2K ++ c2L ++ c2M ++ c2N ++ c2O:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (c2I.all (checkState cD))=true from dJk,show (c2J.all (checkState cD))=true from dJl,show (c2K.all (checkState cD))=true from dJm,show (c2L.all (checkState cD))=true from dJn,show (c2M.all (checkState cD))=true from dJo,show (c2N.all (checkState cD))=true from dJp,show (c2O.all (checkState cD))=true from dJq]
private def c2P:List Nat:= [31454,31487,31508,31509,31510,31516,31517]
private lemma dJr:dK cD c2P=true:=XJ
private def c2Q:List Nat:= [31518,31543,31551,32256,32257,32258,32276]
private lemma dJs:dK cD c2Q=true:=XJ
private def c2R:List Nat:= [32277,32278,32291,32311,32340,32341,32342]
private lemma dJt:dK cD c2R=true:=XJ
private def c2S:List Nat:= [32375,32392,32393,32394,32427,32532,32533]
private lemma dJu:dK cD c2S=true:=XJ
private def c2T:List Nat:= [32534,32567,32732,32733,32734,32767]
private lemma dJv:dK cD c2T=true:=XJ
lemma cky:dK cD a3u=true:=by
  have h:a3u=c2P ++ c2Q ++ c2R ++ c2S ++ c2T:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (c2P.all (checkState cD))=true from dJr,show (c2Q.all (checkState cD))=true from dJs,show (c2R.all (checkState cD))=true from dJt,show (c2S.all (checkState cD))=true from dJu,show (c2T.all (checkState cD))=true from dJv]
end gQ
end
section
namespace wT
open dD
def eFN:Nat:=5871
def e6g:Nat:=32732
structure Pattern where
  mask:Nat
  colors:List Col
def perm (r:Pattern) (i:Col):Col:=r.colors[i.val]?.getD 0
def allowed:List Pattern:= [
  ⟨15871,[0,1,2,3,4,5]⟩,⟨16319,[0,2,1,3,4,5]⟩,⟨16351,[0,2,3,1,4,5]⟩,⟨16379,[2,0,1,3,4,5]⟩,⟨16381,[2,0,3,1,4,5]⟩,⟨16382,[2,3,0,1,4,5]⟩,⟨23551,[0,1,2,4,3,5]⟩,⟨24447,[0,2,1,4,3,5]⟩,⟨24543,[0,2,3,4,1,5]⟩,⟨24567,[2,0,1,4,3,5]⟩,⟨24573,[2,0,3,4,1,5]⟩,⟨24574,[2,3,0,4,1,5]⟩,⟨26623,[0,1,2,4,5,3]⟩,⟨28415,[0,2,1,4,5,3]⟩,⟨28639,[0,2,3,4,5,1]⟩,⟨28655,[2,0,1,4,5,3]⟩,⟨28669,[2,0,3,4,5,1]⟩,⟨28670,[2,3,0,4,5,1]⟩,⟨30591,[0,2,4,1,3,5]⟩,⟨30655,[0,2,4,3,1,5]⟩,⟨30711,[2,0,4,1,3,5]⟩,⟨30715,[2,0,4,3,1,5]⟩,⟨30718,[2,3,4,0,1,5]⟩,⟨31487,[0,2,4,1,5,3]⟩,⟨31679,[0,2,4,3,5,1]⟩,⟨31727,[2,0,4,1,5,3]⟩,⟨31739,[2,0,4,3,5,1]⟩,⟨31742,[2,3,4,0,5,1]⟩,⟨31999,[0,2,4,5,1,3]⟩,⟨32127,[0,2,4,5,3,1]⟩,⟨32239,[2,0,4,5,1,3]⟩,⟨32247,[2,0,4,5,3,1]⟩,⟨32254,[2,3,4,5,0,1]⟩,⟨32503,[2,4,0,1,3,5]⟩,⟨32507,[2,4,0,3,1,5]⟩,⟨32509,[2,4,3,0,1,5]⟩,⟨32623,[2,4,0,1,5,3]⟩,⟨32635,[2,4,0,3,5,1]⟩,⟨32637,[2,4,3,0,5,1]⟩,⟨32687,[2,4,0,5,1,3]⟩,⟨32695,[2,4,0,5,3,1]⟩,⟨32701,[2,4,3,5,0,1]⟩,⟨32719,[2,4,5,0,1,3]⟩,⟨32727,[2,4,5,0,3,1]⟩,⟨32731,[2,4,5,3,0,1]⟩]
def stars:List Pattern:= [
  ⟨5871,[0,1,2,3,4,5]⟩,⟨11127,[0,1,2,3,5,4]⟩,⟨19899,[0,1,2,5,3,4]⟩,⟨29149,[0,1,5,2,3,4]⟩,⟨32286,[0,5,1,2,3,4]⟩,⟨32736,[5,0,1,2,3,4]⟩]
def triangles:List Pattern:= [
  ⟨4095,[3,4,5,0,1,2]⟩,⟨13311,[3,4,0,5,1,2]⟩,⟨15999,[3,0,4,5,1,2]⟩,⟨16359,[0,3,4,5,1,2]⟩,⟨22015,[3,4,0,1,5,2]⟩,⟨24255,[3,0,4,1,5,2]⟩,⟨24555,[0,3,4,1,5,2]⟩,⟨27135,[3,4,0,1,2,5]⟩,⟨28479,[3,0,4,1,2,5]⟩,⟨28659,[0,3,4,1,2,5]⟩,⟨30431,[3,0,1,4,5,2]⟩,⟨30701,[0,3,1,4,5,2]⟩,⟨31583,[3,0,1,4,2,5]⟩,⟨31733,[0,3,1,4,2,5]⟩,⟨32159,[3,0,1,2,4,5]⟩,⟨32249,[0,3,1,2,4,5]⟩,⟨32494,[0,1,3,4,5,2]⟩,⟨32630,[0,1,3,4,2,5]⟩,⟨32698,[0,1,3,2,4,5]⟩,⟨32732,[0,1,2,3,4,5]⟩]
def b2P (target:Nat) (r:Pattern):Bool:=
  decide (r.mask< 32768∧Renames r.mask target (perm r))
lemma cZX:allowed.all (b2P 15871)=true:=XJ
lemma dQZ:stars.all (b2P eFN)=true:=XJ
lemma cCu:triangles.all (b2P e6g)=true:=XJ
def cT8 (m:Nat):Bool:=
  (allowed.any fun r=>m &&& r.mask == m) ||
  (stars.any fun r=>m &&& r.mask == r.mask) ||
  (triangles.any fun r=>m &&& r.mask == r.mask)
def iJ (i:Nat):Bool:=
  (Zz1 256).all (fun j=>cT8 (256*i+j))
private lemma dk5:iJ 0=true:=XJ
private lemma dk6:iJ 1=true:=XJ
private lemma dk7:iJ 2=true:=XJ
private lemma dk8:iJ 3=true:=XJ
private lemma dk9:iJ 4=true:=XJ
private lemma dka:iJ 5=true:=XJ
private lemma dkb:iJ 6=true:=XJ
private lemma dkc:iJ 7=true:=XJ
private lemma eAH:iJ 8=true:=XJ
private lemma eAI:iJ 9=true:=XJ
private lemma dkd:iJ 10=true:=XJ
private lemma dke:iJ 11=true:=XJ
private lemma dkf:iJ 12=true:=XJ
private lemma dkg:iJ 13=true:=XJ
private lemma dkh:iJ 14=true:=XJ
private lemma dki:iJ 15=true:=XJ
private lemma dkj:iJ 16=true:=XJ
private lemma dkl:iJ 17=true:=XJ
private lemma eAJ:iJ 18=true:=XJ
private lemma eAK:iJ 19=true:=XJ
private lemma dkm:iJ 20=true:=XJ
private lemma dkn:iJ 21=true:=XJ
private lemma dko:iJ 22=true:=XJ
private lemma dkp:iJ 23=true:=XJ
private lemma dkq:iJ 24=true:=XJ
private lemma dkr:iJ 25=true:=XJ
private lemma dks:iJ 26=true:=XJ
private lemma dkt:iJ 27=true:=XJ
private lemma eAL:iJ 28=true:=XJ
private lemma eAM:iJ 29=true:=XJ
private lemma dku:iJ 30=true:=XJ
private lemma dkv:iJ 31=true:=XJ
private lemma dkw:iJ 32=true:=XJ
private lemma dkx:iJ 33=true:=XJ
private lemma dky:iJ 34=true:=XJ
private lemma dkz:iJ 35=true:=XJ
private lemma dkA:iJ 36=true:=XJ
private lemma dkB:iJ 37=true:=XJ
private lemma eAN:iJ 38=true:=XJ
private lemma eAO:iJ 39=true:=XJ
private lemma dkC:iJ 40=true:=XJ
private lemma dkD:iJ 41=true:=XJ
private lemma dkE:iJ 42=true:=XJ
private lemma dkF:iJ 43=true:=XJ
private lemma dkG:iJ 44=true:=XJ
private lemma dkH:iJ 45=true:=XJ
private lemma dkI:iJ 46=true:=XJ
private lemma dkJ:iJ 47=true:=XJ
private lemma eAP:iJ 48=true:=XJ
private lemma eAQ:iJ 49=true:=XJ
private lemma dkK:iJ 50=true:=XJ
private lemma dkL:iJ 51=true:=XJ
private lemma dkM:iJ 52=true:=XJ
private lemma dkN:iJ 53=true:=XJ
private lemma dkO:iJ 54=true:=XJ
private lemma dkP:iJ 55=true:=XJ
private lemma dkQ:iJ 56=true:=XJ
private lemma dkR:iJ 57=true:=XJ
private lemma eAR:iJ 58=true:=XJ
private lemma eAS:iJ 59=true:=XJ
private lemma dkS:iJ 60=true:=XJ
private lemma dkT:iJ 61=true:=XJ
private lemma dkU:iJ 62=true:=XJ
private lemma dkV:iJ 63=true:=XJ
private lemma dkW:iJ 64=true:=XJ
private lemma dkX:iJ 65=true:=XJ
private lemma dkY:iJ 66=true:=XJ
private lemma dkZ:iJ 67=true:=XJ
private lemma eAT:iJ 68=true:=XJ
private lemma eAU:iJ 69=true:=XJ
private lemma dl0:iJ 70=true:=XJ
private lemma dl1:iJ 71=true:=XJ
private lemma dl2:iJ 72=true:=XJ
private lemma dl3:iJ 73=true:=XJ
private lemma dl4:iJ 74=true:=XJ
private lemma dl5:iJ 75=true:=XJ
private lemma dl6:iJ 76=true:=XJ
private lemma dl7:iJ 77=true:=XJ
private lemma eAV:iJ 78=true:=XJ
private lemma eAW:iJ 79=true:=XJ
private lemma dl8:iJ 80=true:=XJ
private lemma dl9:iJ 81=true:=XJ
private lemma dla:iJ 82=true:=XJ
private lemma dlb:iJ 83=true:=XJ
private lemma dlc:iJ 84=true:=XJ
private lemma dld:iJ 85=true:=XJ
private lemma dlf:iJ 86=true:=XJ
private lemma dlg:iJ 87=true:=XJ
private lemma eAX:iJ 88=true:=XJ
private lemma eAY:iJ 89=true:=XJ
private lemma dlh:iJ 90=true:=XJ
private lemma dli:iJ 91=true:=XJ
private lemma dlj:iJ 92=true:=XJ
private lemma dlk:iJ 93=true:=XJ
private lemma dlm:iJ 94=true:=XJ
private lemma dln:iJ 95=true:=XJ
private lemma dlp:iJ 96=true:=XJ
private lemma dlq:iJ 97=true:=XJ
private lemma eAZ:iJ 98=true:=XJ
private lemma eB0:iJ 99=true:=XJ
private lemma dlr:iJ 100=true:=XJ
private lemma dls:iJ 101=true:=XJ
private lemma dlt:iJ 102=true:=XJ
private lemma dlu:iJ 103=true:=XJ
private lemma dlv:iJ 104=true:=XJ
private lemma dlw:iJ 105=true:=XJ
private lemma dlx:iJ 106=true:=XJ
private lemma dly:iJ 107=true:=XJ
private lemma eB1:iJ 108=true:=XJ
private lemma eB2:iJ 109=true:=XJ
private lemma dlz:iJ 110=true:=XJ
private lemma dlA:iJ 111=true:=XJ
private lemma dlB:iJ 112=true:=XJ
private lemma dlC:iJ 113=true:=XJ
private lemma dlD:iJ 114=true:=XJ
private lemma dlE:iJ 115=true:=XJ
private lemma dlF:iJ 116=true:=XJ
private lemma dlG:iJ 117=true:=XJ
private lemma eB3:iJ 118=true:=XJ
private lemma eB4:iJ 119=true:=XJ
private lemma dlH:iJ 120=true:=XJ
private lemma dlI:iJ 121=true:=XJ
private lemma dlJ:iJ 122=true:=XJ
private lemma dlK:iJ 123=true:=XJ
private lemma dlL:iJ 124=true:=XJ
private lemma dlM:iJ 125=true:=XJ
private lemma dlN:iJ 126=true:=XJ
private lemma dlO:iJ 127=true:=XJ
private lemma cfC (i:Fin 128):iJ i.val=true:=by
  have h:=i.isLt
  interval_cases i.val
  · exact dk5
  · exact dk6
  · exact dk7
  · exact dk8
  · exact dk9
  · exact dka
  · exact dkb
  · exact dkc
  · exact eAH
  · exact eAI
  · exact dkd
  · exact dke
  · exact dkf
  · exact dkg
  · exact dkh
  · exact dki
  · exact dkj
  · exact dkl
  · exact eAJ
  · exact eAK
  · exact dkm
  · exact dkn
  · exact dko
  · exact dkp
  · exact dkq
  · exact dkr
  · exact dks
  · exact dkt
  · exact eAL
  · exact eAM
  · exact dku
  · exact dkv
  · exact dkw
  · exact dkx
  · exact dky
  · exact dkz
  · exact dkA
  · exact dkB
  · exact eAN
  · exact eAO
  · exact dkC
  · exact dkD
  · exact dkE
  · exact dkF
  · exact dkG
  · exact dkH
  · exact dkI
  · exact dkJ
  · exact eAP
  · exact eAQ
  · exact dkK
  · exact dkL
  · exact dkM
  · exact dkN
  · exact dkO
  · exact dkP
  · exact dkQ
  · exact dkR
  · exact eAR
  · exact eAS
  · exact dkS
  · exact dkT
  · exact dkU
  · exact dkV
  · exact dkW
  · exact dkX
  · exact dkY
  · exact dkZ
  · exact eAT
  · exact eAU
  · exact dl0
  · exact dl1
  · exact dl2
  · exact dl3
  · exact dl4
  · exact dl5
  · exact dl6
  · exact dl7
  · exact eAV
  · exact eAW
  · exact dl8
  · exact dl9
  · exact dla
  · exact dlb
  · exact dlc
  · exact dld
  · exact dlf
  · exact dlg
  · exact eAX
  · exact eAY
  · exact dlh
  · exact dli
  · exact dlj
  · exact dlk
  · exact dlm
  · exact dln
  · exact dlp
  · exact dlq
  · exact eAZ
  · exact eB0
  · exact dlr
  · exact dls
  · exact dlt
  · exact dlu
  · exact dlv
  · exact dlw
  · exact dlx
  · exact dly
  · exact eB1
  · exact eB2
  · exact dlz
  · exact dlA
  · exact dlB
  · exact dlC
  · exact dlD
  · exact dlE
  · exact dlF
  · exact dlG
  · exact eB3
  · exact eB4
  · exact dlH
  · exact dlI
  · exact dlJ
  · exact dlK
  · exact dlL
  · exact dlM
  · exact dlN
  · exact dlO
lemma dQX (m:Nat) (h:m< 32768):cT8 m=true:=by
  have checked:=cfC ⟨m / 256,by omega⟩
  have index:m % 256∈Zz1 256:=List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have value:=List.all_eq_true.mp checked _ index
  have eq: 256* (m/256)+ m % 256=m:=by omega
  exact eq ▸ value
end wT
end
section
namespace aY
open Finset MeasureTheory bY eD eW dD d5
open cP bF f9 g4 jG
open mD m9
structure dT3 where
  count:Nat
  tape:Nat
private def dSL (fuel tape:Nat):Nat × Nat:=
  match fuel with
  | 0=>(0,tape)
  | n+ 1=>
    let byte:=tape &&& 127
    let rest:=tape >>> 8
    if tape.testBit 7 then
      let (high,rest):=dSL n rest
      (byte+ 128* high,rest)
    else (byte,rest)
private def cVW:Nat→Nat→Nat→List Nat
  | 0,_,_=> []
  | n+ 1,previous,tape=>
    let (delta,rest):=dSL 7 tape
    let id:=previous+ delta
    id ::cVW n id rest
def dT3.values (ids:dT3):List Nat:=cVW ids.count 0 ids.tape
structure d7 where
  source:Source
  roots:List Lit
  rules:dT3
  width:Nat
  tape:Nat
private def dFf (g:Data) (i:Nat):Clause:=
  ((ays g i).map a17.clause).getD []
def d7.loss (g:Data) (r:d7):QW:=
  ⟨r.source,r.roots,r.rules.values.map (dFf g)⟩
private def readMask (xs : Gh) (j : Nat) : Option kP.Mask :=
  match j with
  | 0 => xs[0]?.map kP.qC
  | k+1 => xs[k+1]?.map kP.qC

def d7.check (g : Data) (r : d7) : Bool :=
  kP.guided (readMask (r.loss g).inner) r.width
    (kP.qC (r.source.extra ++ r.roots)) r.tape 2048 == some 0

lemma d7.refutes {g : Data} {r : d7} (h : r.check g = true) :
    aBT (r.loss g) := by
  intro v hs hx
  have hm : ∀ j c, readMask (r.loss g).inner j = some c → kP.Holds v c := by
    intro j c he
    have hu : ((r.loss g).inner[j]?).map kP.qC = some c := by
      cases j <;> exact he
    obtain ⟨ls,hl,rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨⟨i,b⟩,hi,hv⟩ := hs ls (List.mem_of_getElem? hl)
    refine ⟨i,?_⟩
    cases b
    · exact Or.inr ⟨(kP.euf ls i).mpr hi,hv⟩
    · exact Or.inl ⟨(kP.ebC ls i).mpr hi,hv⟩
  have ha : kP.Yq v (kP.qC (r.source.extra ++ r.roots)) :=
    ⟨fun i hi => hx (i,true) ((kP.ebC _ i).mp hi),
     fun i hi => hx (i,false) ((kP.euf _ i).mp hi)⟩
  unfold d7.check at h
  rw [kP.guidedSound _ _ v hm _ _ _ ha] at h
  contradiction

def d7.gd (g:Data) (d k:Col) (r:d7):Bool:=
  r.rules.values.all fun i=>((ays g i).map (fun t=>t.ok d k)).getD false
lemma d7.models {ε: ℝ} {μ:Dist} {p:Profile 3} {g:Data} {d k:Col}
    {r:d7} (laws:Laws ε μ) (hc:iE μ jg)
    (uniform : ∀ (a:Fin 3) (i:Col),mass p (fun w=>decide (w a=i))=1/6)
    (diag:Fin.snoc ![d,d] k∈support p) (shape:Shape g (support p))
    (live:c7 μ 3 {q | support q=support p} ≠ 0)
    (source_ok:j6 g r.source) (roots_ok:f8 g r.roots=true)
    (rules_ok:r.gd g d k=true):Models (mJ g (support p)) (r.loss g):=by
  have sat : ∀ q:Profile 4,iW (support q) (support p)→
      og μ keyOf (tracked jg blank) q→
      Sat (kB g (support q) (tD g).roles) (r.loss g).inner:=by
    intro q exts acc c mem
    obtain ⟨i,hi,rfl⟩ :=List.mem_map.mp mem
    have hok:=List.all_eq_true.mp rules_ok i hi
    cases he:ays g i with
    | none=>simp [he] at hok
    | some row=>
      simpa [dFf,he] using row.sound uniform diag shape exts acc (by simpa [he] using hok)
  have tags:ajm g (r.loss g):=by
    intro l hl
    have hh: 1≤l.1∧l.1≤g.pts.length:=
      of_decide_eq_true (List.all_eq_true.mp roots_ok l hl)
    let i:Fin g.pts.length:= ⟨l.1 - 1,by omega⟩
    refine ⟨i, ?_⟩
    change l.1=(l.1 - 1)+ 1
    omega
  cases hs:r.source with
  | free=>
    obtain ⟨i,hi⟩ :=shape.cells _ diag
    exact alz laws hc live tags hs (hi ▸ diag) sat
  | anchor n w=>
    rw [hs] at source_ok
    obtain ⟨i,l,hn,hw⟩ :=source_ok
    exact aUV laws hc live tags i l (hs.trans (by rw [hn,hw])) sat
  | mixed w=>
    rw [hs] at source_ok
    obtain ⟨a,j,hw,roles,card⟩ :=source_ok
    exact djH laws hc live tags a j (hs.trans (by rw [hw])) roles card sat
structure jv (g:Data) (d k:Col) where
  required:Gh
  rootIds:Digits
  pieces:List d7
  width:Nat
  tape:Nat
  complete:gN g
  required_ok:abZ g d k rootIds required
  pieces_ok : ∀ r∈pieces,
    j6 g r.source∧f8 g r.roots=true∧
      r.gd g d k=true∧r.check g=true
  outer_ok:kP.check width
    ((required ++ pieces.map (fun r=>(r.loss g).learned)).map kP.qC)
    (kP.qC []) tape=true
lemma jv.excludes {ε: ℝ} {μ:Dist} {p:Profile 3}
    {g:Data} {d k:Col} (cert:jv g d k) (laws:Laws ε μ) (hc:iE μ jg)
    (uniform : ∀ (a:Fin 3) (i:Col),mass p (fun w=>decide (w a=i))=1/6)
    (diag:Fin.snoc ![d,d] k∈support p) (shape:Shape g (support p))
    (live:c7 μ 3 {q | support q=support p} ≠ 0):False:=by
  apply kP.nZ cert.outer_ok (mJ g (support p)) _ (by simp)
  intro c mem
  rcases List.mem_append.mp mem with required | learned
  · obtain ⟨i,hi,rfl⟩ :=List.mem_iff_getElem.mp required
    exact aAz uniform diag shape (cert.required_ok ⟨i,hi⟩)
  · obtain ⟨r,hr,rfl⟩ :=List.mem_map.mp learned
    obtain ⟨hs,hh,hrules,htape⟩ :=cert.pieces_ok r hr
    exact l9 (d7.refutes htape)
      (d7.models laws hc uniform diag shape live hs hh hrules)
lemma jv.ae1 {ε: ℝ} {μ:Dist} (laws:Laws ε μ) (hc:iE μ jg)
    {s:Finset (Words 2)} {p:Profile 3} {d k:Col}
    (h:Entry (c7 μ 3) s d k (· ∈jg) p)
    {g:Data} (cert:jv g d k)
    (e:Z9 Col) (flip:Bool) (ed:e d=d) (ek:e k=k)
    (hm:Renames (b9 s 0 1) g.m e)
    (hu:Renames (b9 (support p) (kZ flip 0) (kZ flip 2)) g.u e)
    (hv:Renames (b9 (support p) (kZ flip 1) (kZ flip 2)) g.v e)
    (limits:g.m< 2^15∧g.u< 2^15∧g.v< 2^15):False:=by
  let perm:=kZ flip
  let T:=nC e perm (support p)
  have live:c7 (l6 e μ) 3 {q | support q=T} ≠ 0:=
    aLM laws e perm h.live
  have L:=yZ laws e
  obtain ⟨q,hq,unif⟩ :=Measure.exists_mem_of_measure_ne_zero_of_ae live
    (ae_restrict_of_ae (L.uniform 3))
  change support q=T at hq
  have hold:b9 (support p) (perm 0) (perm 1)=b9 s 0 1:=by
    cases flip
    · exact aaT h
    · change b9 (support p) 1 0=b9 s 0 1
      exact (a5Q _ _ _).trans (aaT h)
  have vh:b9 T 0 1=g.m:=
    EK e perm _ 0 1 _ limits.1 (hold.symm ▸ hm)
  have vu:b9 T 0 2=g.u:=EK e perm _ 0 2 _ limits.2.1 hu
  have vv:b9 T 1 2=g.v:=EK e perm _ 1 2 _ limits.2.2 hv
  have diag:Fin.snoc ![d,d] k∈T:=Finset.mem_map.mpr
    ⟨Fin.snoc ![d,d] k,h.diagonal,aHt e flip ed ek⟩
  rw [← hq] at vh vu vv diag live
  exact cert.excludes L (Eb hc e) unif diag
    (awu cert.complete vh vu vv) live
end aY
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abj
private lemma complete:Complete plan.grid:=by
  unfold Complete
  decide
private lemma QY:plan.lK ⟨0,by decide⟩ :=by
  unfold jP.lK nW
  decide
private lemma JQ:nP 1 (plan.head ⟨0,by decide⟩) =
    some ((plan.options ⟨0,by decide⟩).map Choice.cap):=by decide
private lemma QZ:plan.lK ⟨1,by decide⟩ :=by
  unfold jP.lK nW
  decide
private lemma JR:nP 1 (plan.head ⟨1,by decide⟩) =
    some ((plan.options ⟨1,by decide⟩).map Choice.cap):=by decide
private lemma xG : ∀ i:Fin plan.groups.length,plan.lK i:=by
  intro i
  have h:i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩ :=(by decide : ∀ i:Fin plan.groups.length,i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩) i
  rcases h with rfl | rfl
  · exact QY
  · exact QZ
private lemma vk : ∀ i:Fin plan.groups.length,nP 1 (plan.head i)=some ((plan.options i).map Choice.cap):=by
  intro i
  have h:i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩ :=(by decide : ∀ i:Fin plan.groups.length,i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩) i
  rcases h with rfl | rfl
  · exact JQ
  · exact JR
private def required:Gh:=ko []
private def kL:List QW:= [vF.loss]
private lemma outer:kP.check 1
    ((required ++ kL.map QW.learned).map kP.qC) (kP.qC []) 0x0=true:=by
  decide +kernel
lemma excludes {ε: ℝ} {μ:Dist} {s:Finset (Words 2)} {p:Profile 3}
    (laws:Laws ε μ) (valid:Valid μ keyOf (tracked jg (nP 1)))
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=656) (hu:b9 (support p) 0 2=264)
    (hv:b9 (support p) 1 2=17041):False:=by
  have inputs:=Bj (plan:=plan) (L:=nP 1) entry complete hm hu hv xG vk
  have hRequired:Sat (mJ plan.grid (support p)) required:=by simp [required,Sat,ko]
  apply kP.nZ outer (mJ plan.grid (support p)) _ (by simp)
  intro c hc
  rcases List.mem_append.mp hc with first | learned
  · exact hRequired c first
  · obtain ⟨l,inLosses,rfl⟩ :=List.mem_map.mp learned
    simp only [kL,ZC,ZB,or_false] at inLosses
    rcases inLosses with rfl
    · exact l9 xW
        (vF.models vH laws valid inputs entry.live)
end bF.Recursive.abj
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abp
private lemma complete:Complete plan.grid:=by
  unfold Complete
  decide
private lemma QY:plan.lK ⟨0,by decide⟩ :=by
  unfold jP.lK nW
  decide
private lemma JQ:nP 1 (plan.head ⟨0,by decide⟩) =
    some ((plan.options ⟨0,by decide⟩).map Choice.cap):=by decide
private lemma QZ:plan.lK ⟨1,by decide⟩ :=by
  unfold jP.lK nW
  decide
private lemma JR:nP 1 (plan.head ⟨1,by decide⟩) =
    some ((plan.options ⟨1,by decide⟩).map Choice.cap):=by decide
private lemma xG : ∀ i:Fin plan.groups.length,plan.lK i:=by
  intro i
  have h:i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩ :=(by decide : ∀ i:Fin plan.groups.length,i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩) i
  rcases h with rfl | rfl
  · exact QY
  · exact QZ
private lemma vk : ∀ i:Fin plan.groups.length,nP 1 (plan.head i)=some ((plan.options i).map Choice.cap):=by
  intro i
  have h:i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩ :=(by decide : ∀ i:Fin plan.groups.length,i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩) i
  rcases h with rfl | rfl
  · exact JQ
  · exact JR
private def required:Gh:=ko []
private def kL:List QW:= [vF.loss]
private lemma outer:kP.check 1
    ((required ++ kL.map QW.learned).map kP.qC) (kP.qC []) 0x0=true:=by
  decide +kernel
lemma excludes {ε: ℝ} {μ:Dist} {s:Finset (Words 2)} {p:Profile 3}
    (laws:Laws ε μ) (valid:Valid μ keyOf (tracked jg (nP 1)))
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920) (hu:b9 (support p) 0 2=1093)
    (hv:b9 (support p) 1 2=4144):False:=by
  have inputs:=Bj (plan:=plan) (L:=nP 1) entry complete hm hu hv xG vk
  have hRequired:Sat (mJ plan.grid (support p)) required:=by simp [required,Sat,ko]
  apply kP.nZ outer (mJ plan.grid (support p)) _ (by simp)
  intro c hc
  rcases List.mem_append.mp hc with first | learned
  · exact hRequired c first
  · obtain ⟨l,inLosses,rfl⟩ :=List.mem_map.mp learned
    simp only [kL,ZC,ZB,or_false] at inLosses
    rcases inLosses with rfl
    · exact l9 xW
        (vF.models vH laws valid inputs entry.live)
end bF.Recursive.abp
end
section
open dD dM dM.Num
namespace dL
private lemma cOe (a b:List Nat):dW (a ++ b)=dW a ||| dW b:=by
  induction a with
  | nil=>simp [dW]
  | cons x xs ih=>simp [dW,ih,Zz5]
lemma d77:dW a6W=(0x41000000004141410041414100414141000000000000000000000000000000000000000000000000000000000000000041000000004141410041414100414141 <<< 1):=XJ
lemma d78:dW a6X=((aF.bits 15 (0x20800020a001000000000000000001020404100000000004100000082828200008280050000000001010100000202020002020200081020404000000000404040000080808000808080)) <<< 519):=XJ
lemma d79:dW a6Y=((aF.bits 16 (0x410041000000000408100000000004100000000008200000082820104010401050000000000000200000202000400000404000000000040810000000000400000000000008000008080010000010101040000000000020800020a080)) <<< 1449):=XJ
lemma d7a:dW a6Z=((aF.bits 18 (0x1040000000000000000020a0a0800204081000000004100000000000000000082828200000000010000000000020000000202020000040004000000000000408100000000400000000000800000008080800001000101040000000002080000020a0a080)) <<< 2465):=XJ
lemma d7b:dW a70=((aF.bits 17 (0x800000800000000101010400000000020a0a0800020800000004141000000000102040000000004100000000008282820000820000000105050000000000000000000202020008102072800000000000808080)) <<< 3623):=XJ
lemma d7c:dW a71=(0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001050000000000010000000100000001000000000000000000000000000000000000000000000000000000000000000000010000000000010000000100000001000104000000000104000001040000010400000000000000000000000000000000000000000000000000000000000000000104000000000104000001040000010401000000000101010000010000000101000000000000000000000000000000000000000000000000000000000000000001000000000101 <<< 4687):=XJ
lemma d7d:dW a72=((aF.bits 25 (0x202020002000000000400040410000000000828282008200000001040104000000001020400000000010400000000020a0a0802080000000410041000000014808102040d20200000000000000820008102040800000000000002080)) <<< 7209):=XJ
lemma d7e:dW a73=(0x10400000000000100000000010000000100000001000000000000000000000000000000000000000000000000000000000000000000000100000000010000000100000001000001040000000104000001040000010400000000000000000000000000000000000000000000000000000000000000000001040000000104000001040000010400000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105000000000101010001000000010001000000000000000000000000000000000000000000000000000000000000000001 <<< 8831):=XJ
lemma d7f:dW a74=(0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000000040000000004040400000000000000000000000000000000000000000000000000000000000000000000000000000000040000000004040400000000000000000410000000041414100000000000000000000000000000000000000000000000000000000000000000000000000000000410000000041414100000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000041 <<< 11697):=XJ
lemma d7g:dW a75=(0x414100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000004040400040404000404040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000041414100414141004141410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041 <<< 15481):=XJ
lemma cOp:dW a19=(0x4100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040000000404040004000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000410000004141410041004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000040000040404000004040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000410000414141 <<< 17825):=XJ
lemma cOq:dW a1a=(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000000000410000004100000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000404040000040000000404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000004141410000410000004141000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000404040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000000000000004141 <<< 19881):=XJ
lemma cOr:dW a1b=(0x4000000010400000104000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010101000100000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000000105050401040000010401040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000100000001 <<< 22447):=XJ
lemma cOs:dW a1c=(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104000000010505040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 <<< 27135):=XJ
lemma eba:jt.primary.stateBits=dW jt.primary.states:=by
  have h:jt.primary.states=a6W ++ a6X ++ a6Y ++ a6Z ++ a70 ++ a71 ++ a72 ++ a73 ++ a74 ++ a75 ++ a19 ++ a1a ++ a1b ++ a1c:=rfl
  rw [h]
  simp only [cOe,d77,d78,d79,d7a,d7b,d7c,d7d,d7e,d7f,d7g,cOp,cOq,cOr,cOs]
  exact XJ
lemma ebb:a5q jt.primary=true:=XJ
lemma eos:v8 jt.primary=true:=by
  have ht:jt.primary.stateBits.testBit 32767=true:=XJ
  unfold v8
  rw [ht,ebb]
  simpa only [Z8,beq_iff_eq] using eba
end dL
end
section
open Finset bY dD jG d5 eW
open q9
namespace bF.Recursive
def seeds (stage:Fin 3):List Key:=(ab9 stage).map wW.key
private lemma cIp (J:Finset Col):aTr J< 2^6:=by
  let step:=fun n (c:Col)=>if c∈J then n ||| (1 <<< c.val) else n
  have bound (l:List Col) (acc:Nat) (h:acc< 2^6):l.foldl step acc< 2^6:=by
    induction l generalizing acc with
    | nil=>exact h
    | cons c cs ih=>
        apply ih
        by_cases hc:c∈J
        · simp only [step,hc,ite_true,Nat.shiftLeft_eq,Nat.one_mul]
          exact Nat.or_lt_two_pow h (Nat.pow_lt_pow_right (by decide: 1< (2:Nat)) c.isLt)
        · simpa only [step,hc,ite_false] using h
  exact bound _ _ (by decide)
private lemma dtx (J:Finset Col) (c:Col) :
    (aTr J).testBit c.val=true↔ c∈J:=by
  let step:=fun n (d:Col)=>if d∈J then n ||| (1 <<< d.val) else n
  have step_bit (a:Nat) (i:Col): (step a i).testBit c.val=true ↔
      a.testBit c.val=true∨i∈J∧i=c:=by
    by_cases h:i∈J
    · simp only [step,ite_eq_left h,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
        Z5,decide_eq_true_eq,h,true_and]
      constructor
      · rintro (old | index)
        · exact Zz8 old
        · exact Zz7 (Fin.ext index)
      · rintro (old | eq)
        · exact Zz8 old
        · exact Zz7 (congrArg Fin.val eq)
    · simp [step,h]
  have bits (l:List Col) (a:Nat): (l.foldl step a).testBit c.val=true ↔
      a.testBit c.val=true∨c∈l∧c∈J:=by
    induction l generalizing a with
    | nil=>simp
    | cons i is ih=>
      rw [List.foldl_cons,ih,step_bit,ZC]
      aesop
  change ((Zz2 6).foldl step 0).testBit c.val=true↔ _
  simpa using bits (Zz2 6) 0
private lemma e9u (e:Z9 Col) (J:Finset Col)
    (hJ:J=({0,1,2}:Finset Col).map e.toEmbedding∨
      J=Finset.univ \ ({0,1,2}:Finset Col).map e.toEmbedding) (h0: 0∈J) :
    aTr J=ad4 (vI e):=by
  have im (c:Col):c∈({0,1,2}:Finset Col).map e.toEmbedding ↔
      c=e 0∨c=e 1∨c=e 2:=by simp
  have hb (c:Col): (ad4 (vI e)).testBit c.val=true↔ c∈J:=by
    rw [cMG]
    rcases hJ with rfl | rfl
    · have h:=(im 0).mp h0
      have h' :e 0=0∨e 1=0∨e 2=0:=by
        rcases h with h | h | h
        · exact Zz8 h.symm
        · exact Zz7 (Zz8 h.symm)
        · exact Zz7 (Zz7 h.symm)
      simp only [ite_eq_left h',im]
    · have h: 0 ∉ ({0,1,2}:Finset Col).map e.toEmbedding:=(Finset.mem_sdiff.mp h0).2
      have h' : ¬(e 0=0∨e 1=0∨e 2=0):=by
        intro hm
        apply h
        apply (im 0).mpr
        rcases hm with hm | hm | hm
        · exact Zz8 hm.symm
        · exact Zz7 (Zz8 hm.symm)
        · exact Zz7 (Zz7 hm.symm)
      simp only [ite_eq_right h',Finset.mem_sdiff,Finset.mem_univ,true_and,im,not_or]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i< 6
  · let c:Col:= ⟨i,hi⟩
    exact Bool.eq_iff_iff.mpr ((dtx J c).trans (hb c).symm)
  · have hb:ad4 (vI e)< 2^6:=by
      have all : ∀ a b c:Fin 6,
          (let lower:=(1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
           if lower.testBit 0 then lower else 63 - lower)< 2^6:=by decide
      unfold ad4
      have h0:=a0W e (0:Fin 6)
      have h1:=a0W e (1:Fin 6)
      have h2:=a0W e (2:Fin 6)
      change (vI e)[0]?.getD 0=_ at h0
      change (vI e)[1]?.getD 0=_ at h1
      change (vI e)[2]?.getD 0=_ at h2
      rw [h0,h1,h2]
      exact all _ _ _
    have large: 2^6≤2^i:=Nat.pow_le_pow_right (by decide: 0< (2:Nat)) (by omega)
    rw [Zz6 ((cIp J).trans_le large),
      Zz6 (hb.trans_le large)]
private lemma a8C {m n:Nat} (e:Z9 Col) (hn:n< 2^15)
    (renames:Renames m n e):relabel (vI e) m=n:=by
  apply b9o hn (fun _ _ h=>e.injective h) e.surjective
  intro a b ne
  have ne' :e a ≠ e b:=fun h=>ne (e.injective h)
  have h:=renames.2.2 a b
  simpa only [adjacent,bne_iff_ne.mpr ne,bne_iff_ne.mpr ne',Bool.true_and,
    dD.jB,q9.jB] using h
lemma cG6 {μ:Dist} (stage:Fin 3)
    (prior:axj μ keyOf {k | aBS (seeds stage) k}):Covered μ (nP stage):=by
  filter_upwards [prior] with p hp
  intro k keyFound options lookup
  obtain ⟨src,hsrc,e,align⟩ :=hp k keyFound
  obtain ⟨raw,hraw,rfl⟩ :=List.mem_map.mp hsrc
  have h0: 0∈k.head.half:=by
    by_contra bad
    simp [nP,bad] at lookup
  have hs:k.head.same=false:=align.2.2.1
  have hhalf:=e9u e k.head.half align.2.1 h0
  have oldBound:k.head.old< 2^15:=keyFound.1 ▸ gJ (support p) 0 1
  have leftBound:k.left< 2^15:=keyFound.2.1 ▸ gJ (support p) 0 2
  have nS:k.right< 2^15:=keyFound.2.2.1 ▸ gJ (support p) 1 2
  have old:relabel (vI e) raw.old=k.head.old:=a8C e oldBound align.1
  rw [nP,hs,ite_eq_right (by simp [h0]),hhalf, ← old] at lookup
  cases found:aL1 (relabel (vI e) raw.old) (ad4 (vI e))
      (aaJ[stage.val]?.getD []) with
  | none=>simp [found] at lookup
  | some row=>
    have eq:row.choices=options:=by simpa only [found,Option.map_some,Option.some.injEq] using lookup
    obtain ⟨forward,reverse⟩ :=dtC stage raw hraw (vI e)
      (d6X e) (dDt (fun _ _ h=>e.injective h)) (dDu (f:=e)) found
    have member: (k.left,k.right)∈options:=by
      rcases align.2.2.2 with ⟨hl,hr⟩ | ⟨hr,hl⟩
      · have left:relabel (vI e) raw.u=k.left:=a8C e leftBound hl
        have right:relabel (vI e) raw.v=k.right:=a8C e nS hr
        simpa only [left,right,eq] using forward
      · have right:relabel (vI e) raw.u=k.right:=a8C e nS hr
        have left:relabel (vI e) raw.v=k.left:=a8C e leftBound hl
        simpa only [left,right,eq] using reverse
    exact ⟨(k.left,k.right),member,
      (l7 _ _).mpr (fun _ h=>h),(l7 _ _).mpr (fun _ h=>h)⟩
end bF.Recursive
end
section
open dD gQ.Num
namespace gQ
private def cH3:List Nat:= [4676,4677,4678,4711,4744,4745,4746]
private lemma dUS:dK cD cH3=true:=XJ
private def cH4:List Nat:= [4779,4812,4813,4814,4847,4868,4869]
private lemma dUT:dK cD cH4=true:=XJ
private def cH5:List Nat:= [4870,4876,4877,4878,4903,4911,5068]
private lemma dUU:dK cD cH5=true:=XJ
private def cH6:List Nat:= [5069,5070,5103,5120,5121,5122,5124]
private lemma dUV:dK cD cH6=true:=XJ
private def cH7:List Nat:= [5125,5126,5140,5141,5142,5155,5159]
private lemma dUW:dK cD cH7=true:=XJ
private def cH8:List Nat:= [5175,5188,5189,5190,5204,5205,5206]
private lemma dUX:dK cD cH8=true:=XJ
private def cH9:List Nat:= [5223,5239,5256]
private lemma dUY:dK cD cH9=true:=XJ
lemma cJ5:dK cD a8e=true:=by
  have h:a8e=cH3 ++ cH4 ++ cH5 ++ cH6 ++ cH7 ++ cH8 ++ cH9:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (cH3.all (checkState cD))=true from dUS,show (cH4.all (checkState cD))=true from dUT,show (cH5.all (checkState cD))=true from dUU,show (cH6.all (checkState cD))=true from dUV,show (cH7.all (checkState cD))=true from dUW,show (cH8.all (checkState cD))=true from dUX,show (cH9.all (checkState cD))=true from dUY]
private def cHa:List Nat:= [5257,5258,5291,5324,5325,5326,5340]
private lemma dUZ:dK cD cHa=true:=XJ
private def cHb:List Nat:= [5341,5342,5359,5375,5380,5381,5382]
private lemma dV0:dK cD cHb=true:=XJ
private def cHc:List Nat:= [5415,5580,5581,5582,5615,6144,6145]
private lemma dV1:dK cD cHc=true:=XJ
private def cHd:List Nat:= [6146,6160,6161,6162,6179,6195,6224]
private lemma dV2:dK cD cHd=true:=XJ
private def cHe:List Nat:= [6225,6226,6259,6272,6273,6274,6307]
private lemma dV3:dK cD cHe=true:=XJ
private def cHf:List Nat:= [6352,6353,6354,6387,6416,6417,6418]
private lemma dV4:dK cD cHf=true:=XJ
private def cHg:List Nat:= [6451,6608,6609]
private lemma dV5:dK cD cHg=true:=XJ
lemma cJ6:dK cD a8f=true:=by
  have h:a8f=cHa ++ cHb ++ cHc ++ cHd ++ cHe ++ cHf ++ cHg:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (cHa.all (checkState cD))=true from dUZ,show (cHb.all (checkState cD))=true from dV0,show (cHc.all (checkState cD))=true from dV1,show (cHd.all (checkState cD))=true from dV2,show (cHe.all (checkState cD))=true from dV3,show (cHf.all (checkState cD))=true from dV4,show (cHg.all (checkState cD))=true from dV5]
private def c1s:List Nat:= [6610,6643,6656,6657,6658,6664,6665]
private lemma dI5:dK cD c1s=true:=XJ
private def c1t:List Nat:= [6666,6676,6677,6678,6684,6685,6686]
private lemma dI6:dK cD c1t=true:=XJ
private def c1u:List Nat:= [6691,6699,6711,6719,6740,6741,6742]
private lemma dI7:dK cD c1u=true:=XJ
private def c1v:List Nat:= [6775,6792,6793,6794,6827,6876,6877]
private lemma dI8:dK cD c1v=true:=XJ
private def c1w:List Nat:= [6878,6911,6932,6933,6934,6940,6941]
private lemma dI9:dK cD c1w=true:=XJ
private def c1x:List Nat:= [6942,6967,6975,7680,7681,7682,7700]
private lemma dIa:dK cD c1x=true:=XJ
private def c1y:List Nat:= [7701,7702,7715]
private lemma dIb:dK cD c1y=true:=XJ
lemma ckl:dK cD a3i=true:=by
  have h:a3i=c1s ++ c1t ++ c1u ++ c1v ++ c1w ++ c1x ++ c1y:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (c1s.all (checkState cD))=true from dI5,show (c1t.all (checkState cD))=true from dI6,show (c1u.all (checkState cD))=true from dI7,show (c1v.all (checkState cD))=true from dI8,show (c1w.all (checkState cD))=true from dI9,show (c1x.all (checkState cD))=true from dIa,show (c1y.all (checkState cD))=true from dIb]
private def c1z:List Nat:= [7735,7764,7765,7766,7799,7816,7817]
private lemma dIc:dK cD c1z=true:=XJ
private def c1A:List Nat:= [7818,7851,7956,7957,7958,7991,8156]
private lemma dId:dK cD c1A=true:=XJ
private def c1B:List Nat:= [8157,8158,8191,8192,8193,8194,8196]
private lemma dIe:dK cD c1B=true:=XJ
private def c1C:List Nat:= [8197,8198,8200,8201,8202,8204,8205]
private lemma dIf:dK cD c1C=true:=XJ
private def c1D:List Nat:= [8206,8208,8209,8210,8212,8213,8214]
private lemma dIg:dK cD c1D=true:=XJ
private def c1E:List Nat:= [8220,8221,8222,8227,8231,8235,8239]
private lemma dIh:dK cD c1E=true:=XJ
private def c1F:List Nat:= [8243,8247,8255]
private lemma dIi:dK cD c1F=true:=XJ
lemma ckm:dK cD a3j=true:=by
  have h:a3j=c1z ++ c1A ++ c1B ++ c1C ++ c1D ++ c1E ++ c1F:=rfl
  rw [h]
  simp only [dK,ZA,Z4,show (c1z.all (checkState cD))=true from dIc,show (c1A.all (checkState cD))=true from dId,show (c1B.all (checkState cD))=true from dIe,show (c1C.all (checkState cD))=true from dIf,show (c1D.all (checkState cD))=true from dIg,show (c1E.all (checkState cD))=true from dIh,show (c1F.all (checkState cD))=true from dIi]
end gQ
end
section
namespace aY
open bF
def awx (r:qd) (hint:Fin r.prem→vQ r.plan)
    (i:Fin r.prem):Prop:=
  (hint i).ok=true∧(hint i).clause=r.JL.clause i
instance (r:qd) (hint:Fin r.prem→vQ r.plan) (i:Fin r.prem) :
    Decidable (awx r hint i):=by
  unfold awx
  infer_instance
def e5 (r:qd) (hint:Fin r.prem→vQ r.plan)
    (first count:Nat) (bound:first+ count≤ r.prem):Prop:=
  ∀ i:Fin count,awx r hint
    ⟨first+ i.val,(Zz4 i.isLt first).trans_le bound⟩
instance (r:qd) (hint:Fin r.prem→vQ r.plan)
    (first count:Nat) (bound:first+ count≤ r.prem) :
    Decidable (e5 r hint first count bound):=by
  unfold e5
  infer_instance
lemma e5.adjoin {r:qd} {hint:Fin r.prem→vQ r.plan}
    {first count:Nat} {prefixBound: 0+ first≤ r.prem}
    {rangeBound:first+ count≤ r.prem} {sumBound: 0+ (first+ count)≤ r.prem}
    (checkedPrefix:e5 r hint 0 first prefixBound)
    (checkedRange:e5 r hint first count rangeBound) :
    e5 r hint 0 (first+ count) sumBound:=by
  intro i
  by_cases h:i.val< first
  · exact checkedPrefix ⟨i.val,h⟩
  · have hi:=i.isLt
    let j:Fin count:= ⟨i.val - first,by omega⟩
    have same:first+ j.val=0+ i.val:=by dsimp [j]; omega
    have hIndex :
        (⟨first+ j.val,(Zz4 j.isLt first).trans_le rangeBound⟩ :Fin r.prem) =
        ⟨0+ i.val,(Zz4 i.isLt 0).trans_le sumBound⟩ :=
      Fin.ext same
    rw [← hIndex]
    exact checkedRange j
lemma e5.full {r:qd} {hint:Fin r.prem→vQ r.plan}
    {bound: 0+ r.prem≤ r.prem} (checked:e5 r hint 0 r.prem bound)
    (i:Fin r.prem):awx r hint i:=by
  have hIndex :
      (⟨0+ i.val,(Zz4 i.isLt 0).trans_le bound⟩ :Fin r.prem)=i:=
    Fin.ext (Nat.zero_add i.val)
  rw [← hIndex]
  exact checked i
end aY
end
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.Mh
private lemma complete:Complete plan.grid:=d2b
private lemma QY:plan.lK ⟨0,by decide⟩ :=by
  unfold jP.lK nW
  decide
private lemma JQ:nP 0 (plan.head ⟨0,by decide⟩) =
    some ((plan.options ⟨0,by decide⟩).map Choice.cap):=by decide
private lemma QZ:plan.lK ⟨1,by decide⟩ :=by
  unfold jP.lK nW
  decide
private lemma JR:nP 0 (plan.head ⟨1,by decide⟩) =
    some ((plan.options ⟨1,by decide⟩).map Choice.cap):=by decide
private lemma ayE:plan.lK ⟨2,by decide⟩ :=by
  unfold jP.lK nW
  decide
private lemma adS:nP 0 (plan.head ⟨2,by decide⟩) =
    some ((plan.options ⟨2,by decide⟩).map Choice.cap):=by decide
private lemma xG : ∀ i:Fin plan.groups.length,plan.lK i:=by
  intro i
  have h:i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩ ∨i= ⟨2,by decide⟩ :=(by decide : ∀ i:Fin plan.groups.length,i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩ ∨i= ⟨2,by decide⟩) i
  rcases h with rfl | rfl | rfl
  · exact QY
  · exact QZ
  · exact ayE
private lemma vk : ∀ i:Fin plan.groups.length,nP 0 (plan.head i)=some ((plan.options i).map Choice.cap):=by
  intro i
  have h:i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩ ∨i= ⟨2,by decide⟩ :=(by decide : ∀ i:Fin plan.groups.length,i= ⟨0,by decide⟩ ∨i= ⟨1,by decide⟩ ∨i= ⟨2,by decide⟩) i
  rcases h with rfl | rfl | rfl
  · exact JQ
  · exact JR
  · exact adS
private def required:Gh:=ko [[5,9],[11,13,8]]
private def kL:List QW:= [vF.loss,e9i.loss,e9k.loss]
private lemma outer:kP.check 3
    ((required ++ kL.map QW.learned).map kP.qC) (kP.qC []) 0x0=true:=
  XJ
lemma excludes {ε: ℝ} {μ:Dist} {s:Finset (Words 2)} {p:Profile 3}
    (laws:Laws ε μ) (valid:Valid μ keyOf (tracked jg (nP 0)))
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920) (hu:b9 (support p) 0 2=1093)
    (hv:b9 (support p) 1 2=12344):False:=by
  have inputs:=Bj (plan:=plan) (L:=nP 0) entry complete hm hu hv xG vk
  have hRequired:Sat (mJ plan.grid (support p)) required:=by
    intro c hc
    change c∈ [f5 [5,9],f5 [11,13,8]] at hc
    simp only [ZC,ZB,or_false] at hc
    rcases hc with rfl | rfl
    · let req:j9.ac0:=(.standard (.edge 0 2 2))
      have ok:req.ok plan.grid=true:=by decide
      obtain ⟨l,hl,sat⟩ :=req.holds entry inputs.shape ok
      have incl : ∀ l∈req.clause plan.grid,l∈f5 [5,9]:=by decide
      exact ⟨l,incl l hl,sat⟩
    · by_cases hit:triple aaQ (dKE 3)∈support p
      · rcases e8y p inputs.shape entry.uniform hit with yes | yes
        · exact ⟨(5,true),by decide,(w8 aaQ (support p) (dKE 4)).2 yes⟩
        · exact ⟨(6,true),by decide,(w8 aaQ (support p) (dKE 5)).2 yes⟩
      · refine ⟨(4,false),by decide, ?_⟩
        exact Bool.eq_false_iff.mpr (fun ev=>hit ((w8 aaQ (support p) (dKE 3)).1 ev))
  apply kP.nZ outer (mJ plan.grid (support p)) _ (by simp)
  intro c hc
  rcases List.mem_append.mp hc with first | learned
  · exact hRequired c first
  · obtain ⟨l,inLosses,rfl⟩ :=List.mem_map.mp learned
    simp only [kL,ZC,ZB,or_false] at inLosses
    rcases inLosses with rfl | rfl | rfl
    · exact l9 (vF.refutes xW)
        (vF.models vH laws valid inputs entry.live)
    · exact l9 (e9i.refutes eoh)
        (e9i.models e9j laws valid inputs entry.live)
    · exact l9 (e9k.refutes eoj)
        (e9k.models e9l laws valid inputs entry.live)
end bF.Recursive.Mh
end
section
namespace wT
open Finset jf dM.Num dD
open gX.Cover (F5 colors K6)
private lemma eoa (s:Shape) (σ:Z9 Col) (xs:List Col)
    (hx:xs=colors.map σ) :
    (∑ i:Col,(s.weights i (σ i)+ g s xs i+ h s xs i))≤ s.bound:=by
  have hv:=aWb s σ
  rw [← hx] at hv
  simp only [verify,Z6] at hv
  have hsum:=of_decide_eq_true hv.1
  change (colors.map (fun i=>s.weights i (F5 xs i)+ g s xs i+ h s xs i)).sum≤ s.bound at hsum
  have atColumn (i:Col):F5 xs i=σ i:=hx.symm ▸ K6 σ i
  simpa only [atColumn,colors,Zz2,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply] using hsum
private lemma eiL (s:Shape) (σ τ:Z9 Col) (xs:List Col)
    (hxs:xs=colors.map σ)
    (compatible : ∀ i j:Fin 15,
      (∃ x:Col,(x,σ x)=jf.edge i∨(σ x,x)=jf.edge i)→
      (∃ y:Col,(y,τ y)=jf.edge j∨(τ y,y)=jf.edge j)→
      (je s.mask i).testBit j.val=true) (x:Col) :
    s.weights x (τ x)≤g s xs x+ h s xs (τ x):=by
  have hv:=aWb s σ
  rw [← hxs] at hv
  simp only [verify,Z6] at hv
  have colMem (c:Col):c∈colors:=by simp [colors]
  have row:=List.all_eq_true.mp hv.2 x (colMem x)
  have point:=List.all_eq_true.mp row (τ x) (colMem (τ x))
  have permitted:allows (coF s xs) x (τ x)=true:=by
    by_cases same:x=τ x
    · have diagonal: (x == τ x)=true:=beq_iff_eq.mpr same
      simp only [allows,diagonal,Bool.true_or]
    · have lt:=eW.a5V x (τ x) same
      have neq: (x == τ x)=false:=Bool.eq_false_of_not_eq_true (fun he=>same (beq_iff_eq.mp he))
      simp only [allows,neq,Z7]
      let e:Fin 15:= ⟨jB x (τ x),lt⟩
      change (coF s xs).testBit e.val=true
      apply e9q
      intro f hit
      have a : ∃ t:Col,(t,σ t)=jf.edge f∨(σ t,t)=jf.edge f:=by
        obtain ⟨i,_,hi⟩ :=List.any_eq_true.mp hit
        refine ⟨i, ?_⟩
        simpa only [hxs,K6,Z5,beq_iff_eq] using hi
      have b : ∃ t:Col,(t,τ t)=jf.edge e∨(τ t,t)=jf.edge e:=by
        obtain ⟨order,idx⟩ :=Bn e
        rcases (a0R _ _ _ _ order.ne same).mp idx with eq | eq
        · exact ⟨x,Zz8 (Prod.ext eq.1.symm eq.2.symm)⟩
        · exact ⟨x,Zz7 (Prod.ext eq.1.symm eq.2.symm)⟩
      exact compatible f e a b
  simpa only [permitted,Bool.not_true,Z7,decide_eq_true_eq] using point
lemma dVi (s:Shape) (σ τ:Z9 Col) (compatible : ∀ i j:Fin 15,
    (∃ x:Col,(x,σ x)=jf.edge i∨(σ x,x)=jf.edge i)→
    (∃ y:Col,(y,τ y)=jf.edge j∨(τ y,y)=jf.edge j)→
    (je s.mask i).testBit j.val=true) :
    DB (fun i j=>(s.weights i j: ℝ)) σ+ DB (fun i j=>(s.weights i j: ℝ)) τ≤(s.bound: ℝ):=by
  let xs:=colors.map σ
  have hu: (∑ i,s.weights i (τ i))≤(∑ i,g s xs i) + ∑ j,h s xs j:=by
    have su: (∑ i,s.weights i (τ i))≤ ∑ i,(g s xs i+ h s xs (τ i)):=
      Finset.sum_le_sum fun i _=>eiL s σ τ xs rfl compatible i
    simpa only [Finset.sum_add_distrib,Equiv.sum_comp τ (h s xs)] using su
  have hv:=eoa s σ xs rfl
  simp only [Finset.sum_add_distrib] at hv
  unfold DB
  simp only [← Int.cast_sum, ← Int.cast_add]
  exact_mod_cast (show (∑ i,s.weights i (σ i))+ (∑ i,s.weights i (τ i))≤ s.bound by omega)
end wT
end
section
namespace dL

end dL
end
section
namespace dL

end dL
end
section
open bY eD eW d5
open cP bF BK
namespace mo
def a8L:Array (Nat × Nat):=(P8.net 11 11 7 0x309e13c2684f01a1382684f09a0382680e09203).toArray
lemma b9n {ε: ℝ} {μ:Dist} (laws:Laws ε μ) (hc:iE μ kC)
    {s:Finset (Words 2)} {p:Profile 3} (entry:gT (c7 μ 3) s rE true p)
    (hm:b9 s 0 1=5905) {i:Nat} (hi:i< 7)
    (hu:b9 (support p) 0 2=(a8L[i]?.getD (0,0)).1)
    (hv:b9 (support p) 1 2=(a8L[i]?.getD (0,0)).2):False:=by
  have hx:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6:=by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BK.eIz.reject laws hc entry hm hu hv
  · exact eFD laws hc entry hm hu hv
  · exact eFE laws hc entry hm hu hv
  · exact eFF laws hc entry hm hu hv
  · exact eFH laws hc entry hm hu hv
  · exact eFI laws hc entry hm hu hv
  · exact eFJ laws hc entry hm hu hv
end mo
end
section
open bY eD d5 eW
namespace bF.j9
open iF q9
def CY (m:Nat):List (Nat × Nat):=
  (a83.filter fun s=>s.old == m).map fun s=>(s.u,s.v)
lemma aCz {m u v:Nat} (h: (u,v)∈CY m) :
    ∃ r∈a83,r.old=m∧r.u=u∧r.v=v:=by
  obtain ⟨r,hr,eq⟩ :=List.mem_map.mp h
  obtain ⟨hr,old⟩ :=List.mem_filter.mp hr
  exact ⟨r,hr,beq_iff_eq.mp old,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
private lemma e8u :
    aOX.Bm.all (fun k=>decide (k∈dWo∨k∈CY 656))=true:=by
  have covered:aOX.Bm.all
      (fun k=>dWo.contains k || (CY 656).contains k)=true:=XJ
  apply List.all_eq_true.mpr
  intro k hk
  simpa only [Z5,Zz3,decide_eq_true_eq] using
    List.all_eq_true.mp covered k hk
private lemma e8v :
    aOY.Bm.all (fun k=>
      decide (k∈dWp∨k∈CY 920∨k.1∈cfi∨k.2∈cfi))=true:=by
  have covered:aOY.Bm.all (fun k=>
      dWp.contains k || ((CY 920).contains k ||
        (cfi.contains k.1 || cfi.contains k.2)))=true:=XJ
  apply List.all_eq_true.mpr
  intro k hk
  simpa only [Z5,Zz3,decide_eq_true_eq] using
    List.all_eq_true.mp covered k hk
private lemma bEj {Bm:List (Nat × Nat)} {JL:List Rejected}
    {tag:Nat} {u v:Nat}
    (h: (Bm ++ JL.map (fun r=>(r.u,r.v))).toArray[tag]? = some (u,v)) :
    (u,v)∈Bm∨ ∃ r∈JL,r.u=u∧r.v=v:=by
  have ht: (u,v)∈Bm ++ JL.map (fun r=>(r.u,r.v)):=
    List.mem_iff_getElem?.mpr ⟨tag,by simpa using h⟩
  rcases List.mem_append.mp ht with h | h
  · exact Zz8 h
  · obtain ⟨r,hr,he⟩ :=List.mem_map.mp h
    exact Zz7 ⟨r,hr,congrArg Prod.fst he,congrArg Prod.snd he⟩
lemma e0O {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3}
    {tag u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=656)
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    (lookup:aOX.pairs[tag]? = some (u,v)): (u,v)∈CY 656:=by
  rcases bEj (Bm:=aOX.Bm) (JL:=aOX.JL) lookup with Bm | rejected
  · rcases of_decide_eq_true (List.all_eq_true.mp e8u _ Bm) with now | later
    · exact False.elim (e8I laws valid entry hm hu hv now)
    · exact later
  · obtain ⟨r,hr,eu,ev⟩ :=rejected
    exact False.elim (ad0 entry hm (hu.trans eu.symm) (hv.trans ev.symm) (aOX.valid hr))
lemma e0P {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3}
    {tag u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920)
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    (capU:u∈jg) (capV:v∈jg)
    (lookup:aOY.pairs[tag]? = some (u,v)): (u,v)∈CY 920:=by
  rcases bEj (Bm:=aOY.Bm) (JL:=aOY.JL) lookup with Bm | rejected
  · rcases of_decide_eq_true (List.all_eq_true.mp e8v _ Bm) with now | later | banU | banV
    · exact False.elim (e8J laws valid entry hm hu hv now)
    · exact later
    · exact False.elim (ax1 banU capU)
    · exact False.elim (ax1 banV capV)
  · obtain ⟨r,hr,eu,ev⟩ :=rejected
    exact False.elim (ad0 entry hm (hu.trans eu.symm) (hv.trans ev.symm) (aOY.valid hr))
end bF.j9
end
section
namespace nT
open q5.zS in
def dFo:List fF:= [eGO,eGZ,eHa,eHl,eHw,eHH,eHS,eI3,eIf,eIq,eCZ,eDc,eDf,eDg,eDh,eDi,eDj,eDk,eDl,eDm,eDo,eDp,eDq,eDr,eDs,eDt,eDu,eDv,eDw,eDx,eDz,eDA,eDB,eDC,eDD,eDE,eDF,eDG,eDH,eDI,eDK,eDL,eDM,eDN,eDO,eDP,eDQ,eDR,eDS,eDT,eDV,eDW,eDX,eDY,eDZ,eE0,eE1,eE2,eE3,eE4,eE6,eE7,eE8,eE9,eEa,eEb,eEc,eEd,eEe,eEf,eEh,eEi,eEj,eEk,eEl,eEm,eEn,eEo,eEp,eEr,eEt,eEu,eEv,eEw,eEx,eEy,eEz,eEA,eEB,eEC,eEE,eEG,eEH,eEI,eEJ,eEK,eEL,eEM,eEN,eEO,evT,evU,evV,evW,evX,evY,evZ,ew0,ew1,ew2,ew4,ew5,ew6,ew7,ew8,ew9,ewa,ewb,ewc,ewd,ewf,ewg]
def a8g:List (Nat × Nat):=dFo.map fF.key
end nT
namespace tB
open nT d5
lemma dKG (m:Nat) (hm:m∈Ck):jS m=true:=
  gX.lO.cTK hm
lemma bEc:uO.survivors=a8g:=by
  decide +kernel
end tB
end
section
namespace A9
open Filter MeasureTheory bY eD dD d5
open dM C7
private lemma cxq (p:Profile 2):e4 p< 32768:=by
  rw [← gC]
  exact eW.gJ _ _ _
lemma narrow {old new bad:List Nat} {μ:Dist} {ε: ℝ}
    (laws:Laws ε μ) (valid:iE μ (m8 old))
    (bounded : ∀ m∈old,m< 32768)
    (newBounded : ∀ m∈new,m< 32768)
    (badBounded : ∀ m∈bad,m< 32768)
    (exactNull : ∀ m∈bad, ∀ ν:Dist,Laws ε ν→iE ν (m8 old)→
      c7 ν 2 {p | e4 p=m}= 0)
    (facets:List Facet) (removed:List Removed)
    (hf:facets.all (eua new)=true)
    (hr:removed.all (dSM bad)=true)
    (complete : ∀ s∈old,Bm facets removed s=true) :
    iE μ (m8 new):=by
  have avoid : ∀ᵐ p ∂(c7 μ 2),
      ∀ m: {m // m∈bad}, ¬ ∃ f,Renames (e4 p) m.val f:=by
    apply ae_all_iff.mpr
    intro m
    have each (e:Z9 Col):c7 μ 2 {p | Renames (e4 p) m.val e}= 0:=
      m9.a0I (badBounded _ m.property) e
        (exactNull _ m.property _ (m9.yZ laws e)
          (vO.aGS bounded valid e))
    have hNull:c7 μ 2 {p | ∃ f,Renames (e4 p) m.val f}= 0:=by
      apply measure_mono_null _ (measure_iUnion_null_iff.mpr each)
      rintro p ⟨f,hf⟩
      exact Set.mem_iUnion.mpr ⟨qK hf,hf⟩
    exact measure_eq_zero_iff_ae_notMem.mp hNull
  filter_upwards [valid,avoid] with p hp ha
  obtain ⟨g,hg,s,hs,f,hren⟩ :=hp
  let e:=qK hren
  let m:=e4 (j7 e 2 p)
  have he:Renames (e4 p) m e:=qA e p
  have hsmall:kT m s:=
    Rd.aAy p hg (show Renames g s e from hren)
  change m &&& s=m at hsmall
  have hcase:=List.all_eq_true.mp (complete s hs) m
    (dXe (cxq (j7 e 2 p)) hsmall)
  simp only [Z5] at hcase
  rcases hcase with hcase | hcase
  · obtain ⟨r,hm,hc⟩ :=List.any_eq_true.mp hcase
    have rel:=of_decide_eq_true (List.all_eq_true.mp hf r hm)
    have sub:kT m r.larger.val:=
      kT.trans (beq_iff_eq.mp hc) rel.1
    have embed:JX m r.seed (e0u r.permutation):=
      ⟨rel.2.2.1,rel.2.2.2.1,fun i j h=>
        rel.2.2.2.2 i j ▸ wX sub h⟩
    exact aic (cxq p) (newBounded _ rel.2.1) rel.2.1
      ((dM.Renames.into he).trans embed)
  · obtain ⟨r,hm,hc⟩ :=List.any_eq_true.mp hcase
    have rel:=of_decide_eq_true (List.all_eq_true.mp hr r hm)
    have rename:Renames m r.seed (e0u r.permutation):=(beq_iff_eq.mp hc).symm ▸ rel.2
    exact (ha ⟨r.seed,rel.1⟩ ⟨_,dD.compose he rename⟩).elim
end A9
end
section
open dD dM dM.Num
namespace dL
private lemma d6R (a b:List Nat):dW (a ++ b)=dW a ||| dW b:=by
  induction a with
  | nil=>simp [dW]
  | cons x xs ih=>simp [dW,ih,Zz5]
lemma dDw:dW abx=(0x100010000000000000000000000000000000000000000000100010000000000010001000000000000000000000000000000000000000000010001010001000011101110000000000000000000000000000000010001000011101111000100001110111000000000000000000000000000000001000100001110111 <<< 3):=XJ
lemma dDx:dW aby=(0x10000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000001000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000001000001000000001110000000000000000000000000000000000001000000001110000100000000111000000000000000000000000000000000000100000000111000010001000000000000000000000000000000000000000000010001000000000001000100000000000000000000000000000000000000000001000100000000000000000000100010000000000000000000000000000000000000000000100010000000000010001000000000000000000000000000000000000000000010001 <<< 1035):=XJ
lemma dDy:dW abz=(0x100000000111000000000000000000000000000000000000000000000000000010000000011100000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000001000100001110111000000000000000000000000000000000000000000000000100010000111011100000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000001 <<< 3647):=XJ
lemma dDz:dW abA=(0x100010100010000111011100000000000000000000000000000000100010000111011110001000011101110000000000000000000000000000000010001000011101111000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001 <<< 6871):=XJ
lemma dDA:dW abB=(0x1000000000000000000000000000000000000000000000001000001000000001110000000000000000000000000000000000001000000001110000100000000111000000000000000000000000000000000000100000000111000010001000000000000000000000000000000000000000000010001000000000001000100000000000000000000000000000000000000000001000100000000000000000000100010000000000000000000000000000000000000000000100010000000000010001000000000000000000000000000000000000000000010001000000000000100010000000000000000000000000000000000000000000100010000000000010001 <<< 8903):=XJ
lemma dDB:dW abC=(0x11000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000010001000011101110000000000000000000000000000000000000000000000001000100001110111000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000001000000000000000000000000000000000000000000000001 <<< 11031):=XJ
lemma dDC:dW abD=(0x10111000000000000000000000000000000001000100001110111100010000111011100000000000000000000000000000000100010000111011110000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000010000000011100000000000000000000000000000000000000000000000000001000000001 <<< 14555):=XJ
lemma dDD:dW abE=(0x1000000001110000100000000111000000000000000000000000000000000000100000000111000010001000000000000000000000000000000000000000000010001000000000001000100000000000000000000000000000000000000000001000100000000000000000000100010000000000000000000000000000000000000000000100010000000000010001000000000000000000000000000000000000000000010001000000000000100010000000000000000000000000000000000000000000100010000000000010001000000000000000000000000000000000000000000010001010001000011 <<< 16855):=XJ
lemma dDE:dW abF=(0x100010000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000010001000011101110000000000000000000000000000000000000000000000001000100001110111000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000100000000111 <<< 18899):=XJ
lemma dDF:dW abG=(0x10001000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000001000100001110111000000000000000000000000000000001000100001110111000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000010000000011100000000000000000000000000000000000000000000000000001000000001110000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000010001 <<< 22255):=XJ
lemma d7r:dW a7g=(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000001110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000011101110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000111000000000000000000000000000000000000100000000111000000000000000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000010001 <<< 26059):=XJ
lemma d7s:dW a7h=(0x1 <<< 32767):=XJ
lemma epE:jX.primary.stateBits=dW jX.primary.states:=by
  have h:jX.primary.states=abx ++ aby ++ abz ++ abA ++ abB ++ abC ++ abD ++ abE ++ abF ++ abG ++ a7g ++ a7h:=rfl
  rw [h]
  simp only [d6R,dDw,dDx,dDy,dDz,dDA,dDB,dDC,dDD,dDE,dDF,d7r,d7s]
  exact XJ
lemma epF:a5q jX.primary=true:=XJ
lemma evP:v8 jX.primary=true:=by
  have ht:jX.primary.stateBits.testBit 32767=true:=XJ
  unfold v8
  rw [ht,epF]
  simpa only [Z8,beq_iff_eq] using epE
end dL
end
section
namespace gX.lO
lemma dRg:axL.all i9=true:=by
  simp only [axL,ZA,dRh,dRi,dRj,
    dRk,dRl,dRm,dRn,dRo,
    dRp,dRq,dFx,Z4]
lemma dJz {p:List Nat} (hp:p∈JH)
    {d:Dual} (hd:d∈axL) (flip:Bool) :
    a66 1880 (aCb p flip d)=true:=by
  have row:=List.all_eq_true.mp dRg d hd
  have both:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp row p hp)
  cases flip
  · exact both.1
  · exact both.2
end gX.lO
end
section
namespace gQ
open dD Num
def a8O:List jL:=aaA ++ aaB ++ aaC
private lemma cf7 (a b:List Nat) :
    dW (a ++ b)=dW a ||| dW b:=by
  induction a with
  | nil=>simp [dW]
  | cons x xs ih=>simp [dW,ih,Zz5]
lemma bwr:nY=dW (a8O.map jL.u):=by
  simp only [a8O,Zz0,cf7,bE6,bE7,bE8]
  rfl
lemma ekQ:a8O.all (iO 693 n5 0 nY k9)=true:=by
  simp only [a8O,ZA,cCh,cCi,cCj,Z4]
end gQ
end
section
namespace gQ
open dD Num
def a8P:List jL:=aaD ++ aaE ++ aaF
private lemma cf8 (a b:List Nat) :
    dW (a ++ b)=dW a ||| dW b:=by
  induction a with
  | nil=>simp [dW]
  | cons x xs ih=>simp [dW,ih,Zz5]
lemma bwt:n6=dW (a8P.map jL.u):=by
  simp only [a8P,Zz0,cf8,bE9,bEa,bEb]
  rfl
lemma ekR:a8P.all (iO 922 lN 0 n6 k4)=true:=by
  simp only [a8P,ZA,cCk,cCl,cCm,Z4]
end gQ
end
section
namespace gQ
open dD Num
def a8N:List jL:=aau ++ aav ++ aaw ++ aax ++ aay ++ aaz
private lemma cf6 (a b:List Nat) :
    dW (a ++ b)=dW a ||| dW b:=by
  induction a with
  | nil=>simp [dW]
  | cons x xs ih=>simp [dW,ih,Zz5]
lemma bwq:k6=dW (a8N.map jL.u):=by
  simp only [a8N,Zz0,cf6,bDZ,bE0,bE2,bE3,bE4,bE5]
  rfl
lemma ekP:a8N.all (iO 659 jZ 0 k6 gG)=true:=by
  simp only [a8N,ZA,cCb,cCc,cCd,cCe,cCf,cCg,Z4]
end gQ
end
section
namespace tP
open A9
lemma dpY:removed.all (dSM dropped)=true:=by
  decide +kernel
end tP
end
section
namespace aY
open cP bF f9 g4
def f6:Data:= ⟨262,914,[[0,0,0],[0,0,2],[0,2,0],[0,2,2],[0,2,3],[0,3,2],[0,3,3],[0,5,0],[1,1,1],[1,1,5],[1,4,1],[2,0,0],[2,0,2],[2,2,0],[2,2,2],[2,3,2],[3,0,0],[3,2,0],[3,2,3],[3,3,3],[4,1,4],[4,4,4],[5,0,5],[5,5,1],[5,5,5]],662⟩
private def dEy:Gh:=ko [[3,5,7,9,11,13,15,17],[5,7,27,29,37]]
private def cRs:Digits:= ⟨2,21,0x2040380000b⟩
private def V9:d7:=
  ⟨.anchor 1 30,f5 [21,35],⟨301,0x2808b89809001fb85c2fff00381bff0048080809005f38181e0957fbfdff0209002ffdff020907dffdff020907f80808002bfdff07e80808020900181bfe0807ffffff0209001fabfdff0209001ffdff020907e8080807fdff0209005bc9edf7d83e1a17affaf1ed00180c0f040e0807fe0807bc3c1811040a08001babecf7010103fffc003c080018080b03ffff010107b81e091209002fabdff01a00182dfd001bd9f9065b8c1ec148d809503fe9fbf7effb020803ee08058e281920680808001ff808040800890bfe020048bffe01003f38080100cbfe02080101002ffe010100982ffff76a08101c9dff735e089049fe04680977b9e870481fe1fe010101ff02080103abe8204c1ee20801ff010208020800b3dbef701c0fe2080408040803bff8202dea34030103050101fa001bb051d90305010202a0620400b10050b1d95401001903020201df03070305b051d901001a020103edeb0201010100a061010104010303b1dd51020301060201010100b10051d8a061010301010600a06501b050b10051d9010106040101010303b1d9510501010101010303066051d952a16101020101040101010101010100b25dff420039ff0105fe0101003c08004bfe00780901005fdb12010101010501ea0101040101010401010107a061d801001a020206b101da530301070205b1db51010401001a03b051d950b0210201e020e020e020e023010100e022030101020⟩,9,DiagonalTapes.V9⟩
private lemma aDW:V9.check f6=true:=XJ
private lemma a0d :
    j6 f6 V9.source∧f8 f6 V9.roots=true∧
      V9.gd f6 5 1=true:=XJ
private def Vc:d7:=
  ⟨.anchor 8 69,f5 [20],⟨315,0x387c3e08001808480a003fbf8b89ff00493c9dff001fbecb6a09001ff888480801077fbffe010018482809002fabd9fe0048280801486c0a001f28183e0857cbfdff010028080a0807fc080800180bfdff0209001c080803fdff07bc0808020900180808003bfdff020907affdff020907fe080208003c080807affe08020807fffe08005badfbf03dff0103c9ff003e080018080801068b6a0ac148ba08520907afdef01c01ff030207ffec0200180203ffe9001a0203ffff0107cc4e0c10283fa9fbf40805081a0c20f9fffe0205f80800fa4fff01aa08009c5e08f02ffdff840a0807f9ff5101fe010101ff0101ff0101ff0103edfe0101020801fe0101ff010101fe010101fe010103edfe0201fe02040801fe02020803a9e8204bf8d062a06101010019010301b05201ee0205b201d8510106010102020502a011db54010203020301eba01d00610102b1b1d8a204001c030200effff5ff01010049ff003c0801ff01006fff010103fe01008bff00f808020029ff0059ff0203da110506040300b0510101d8010102001d06b1e855a0620104b251ec0100a06202010461dba2010205a300610301010061d8a1040107a0620201020103edde0401010101010210f2a062b1dc530101010101010101010110f201010100b05100b051d90201001b12f3b1da51010101001b10f5010101d900a0610203a063010102119064b1db5020e1010021e20022e020e020e02100f31101010101010⟩,9,DiagonalTapes.Vc⟩
private lemma aDX:Vc.check f6=true:=XJ
private lemma a0e :
    j6 f6 Vc.source∧f8 f6 Vc.roots=true∧
      Vc.gd f6 5 1=true:=XJ
private def Vt:d7:=
  ⟨.anchor 1 28,f5 [16],⟨367,0x2f8fcc0800185c2e0800984c08001fe8884808069b4dff003fc8f87c0a001f3fa808001fe8c86808001f3fa80800382c19ff001f296cca09502c080807fbfdff020907fffe0807d808080208002c080807cffe08020807fdff002808080107dc0a08001bfdff020903fdff0107cc0808003bffff07c808090208003bfdff020907affdff0209001ffdff075b8e08b08c7a08520803cfffb04fdbfc469fa809c048280900180c0800c86809004fdbfa401bffee064b881fc178d9ff5408080209002fcfedf7bc381a13fdff002bbbebf0182c0f00180808061f3a0bc188f80a53fdff01003bcbedf01bfe0805cc3e1a2029fffe02001dc808040fff01982ffff209077dfe107e0a0789fe006809078808007e0801042bff77f9ff510208020802080208033bfe407e0a003bfdc103ff010101fe010101fe0100b1fe510103edff0101ff0103ff0101ff0101ff01033bfe408befe02deb320702010702b051d9a46104020204020101b051dc010301010102010201030201010101d9010101001a04020360a1dc0101010018050200b0b0a1d8a161a0601e0200c80af100bbff01007dff0100ffff00b9fce049ddd061a16404a0610102010200b050b151d901020501a06202010302a01050b151d801050101030201020401b050b10051d9001d01010302b1010051d80100a061020101010101010101010401010101010101d80102010019a06101020102b101019c08401dfe01080a00d9ff060801005bdb11020101020101010101010113f100b05101d8010105010302010314f0b151da001e0110f201dc00a061010102a107610116f1d80100a06101010101a061010101010410f10201b051d90050b0208060218060228080e025e020e101111101040⟩,9,DiagonalTapes.Vt⟩
private lemma aDY:Vt.check f6=true:=XJ
private lemma a0f :
    j6 f6 Vt.source∧f8 f6 Vt.roots=true∧
      Vt.gd f6 5 1=true:=XJ
private def VT:d7:=
  ⟨.anchor 1 27,f5 [34,43,47],⟨436,0x7fff80800284808001c0e09001fef8bca08002fdbedff001fc86c3a0a013c3dfe003effe8080108880a001fbecb6a08001ff8883ffe02002f1f980800285ff9fe0101016cbc08001f28183bff520907cbfdff0100380a0807cc0808001c0808001ffdff0107fc0a0807d8080807fdff0209001ffdff0107dbffff001c0808020903fe0807bbffff01020807fe080208003bfdff07b80809020807fe08020807fdff002c0808020907cffdff020907effdff0209003fa9def21e0101e9001c0107fdff003e0803cc0803fdeb0102068ba81ec138bc0857fdff07b9dff01c01020907fffe03ffec001b0203fdff020907c84c0b1408080209001babfcf5fd002c0803ce0807cc5c0e13fdff01002badf9f105f8001a03fa0807bc5a0a120903fdff003fc9eef2001fee0b067f5a0b2100f808003fd809002f3ffe07880901280801002ffe02007eaffe0128080200180800184ffff7fc08101c0bff73a808901c0bdde102004c1ce2080201fe0201fe0201fe0201fe02027dfe42011ffe0203fde0180921003bfdc10101fe010101fe010101fe010101fe010101fe0203a9fe204c08e2080103ff0208020803edda5406060100a10061b050a0110051de010300a06101010101040300b1d95101a062a264040400b1010051d9030101010402010201050161d8a20101020301020303020100b15060401051d80202001b03010200b150b0fdfe41008808006fff010103ff016bff004dfce02e0b20180a03da1102a018610105b101d95103010102a061010101040101010100b05201d901020201030101030105b10101d951020506030102b15060a1d9040101020206010104a061d80102020101040601010100be09f1008808006fff010103fe00ac0800480802007fff010078080408005bdc12010110f10201050102b10051db0301010110f2020501010100b150b051d8010200a064101990610101b10050b1d851010100a0630116f301010100b1db50a06202010110f201a0601aa061d850b020e021806021e020e020f0f020e120e1002501010102010⟩,9,DiagonalTapes.VT⟩
private lemma aDZ:VT.check f6=true:=XJ
private lemma a0g :
    j6 f6 VT.source∧f8 f6 VT.roots=true∧
      VT.gd f6 5 1=true:=XJ
private def W0:d7:=
  ⟨.free,f5 [21,22,27,46],⟨490,0x7ebf9fe0207fffffe002808080802001fb89c4dff007c3e08001ecb6a08002c19ff01188c090018080808001808080806ef7bff01188c09001fafbbddff0068380906ef7c0900480c09fe001fb8cc6a0a00481fff06ef7c09001ff8883fff077fc809003febf9fe02001f296cca08502c080807cc0808002ffdff020907cc0808001bfdff0209001ffdff07d808090208002bfdff020907cffe0807ffff0209001ffdff0107dbffff0209001bfdff020903fe0807bbffff01020807fe080208003bfdff07b80a090018080800180808002bfdff020907affe080208001ffdff07e80809020803cffeb42e085209004bb9f9f3fa0900180ded068b9a1fc138b9ff520907fdff0209002ba9faf1f9002e0b07f80807bc3c181103ffff0209001babebf40f01ff001bfff903fe1800380907b8280c102fabdff01a040900182fff07ca0906080419fc079c3e1913fdff01004bdbeef3f808050c08182038080089f808002e280807c808003c080029ec08001bff001dbc09040802280900792c0807dffe02010dff003fb9ff001e0a003fddfe02090088180907da08007dfff769fe12001c08001c89ff735dfe920049ff01003c08042bff77abde710203fe001c0101ec00481de10101fe0102080101ff01ff0101033c08406a08004ffdc203fe010101fe010101fe01b051ff0103edfe010101fe010103ff0101fe010101ff0103bfef202dea3201a10102010060a06100a063a06101a160a01051a01051d900180100a164a06200a06100a0110050b1d95201050104a061a26200b151da0201010107020302020201dd070301a163b1b051d85300190306b150fe08f08808007808040801bbfae03fe831020101010303010201010301d8a1030060a060a060a060a10060a1010060a26100a060a060a060a1010010f010f01051d80102010201010301030100a06301b050b151d8010201040103030100a0610103b101db53010101020203a063020201d80102010101010201050100a06101010100b101029dff408809003808004bff01005bda20f0a0610101a0640210f10101a20110f111d8510113f10104010110f10203b10101d8510111906018010110f2010102b1da50a06110f0a063010610f20202b1db5110f0a062010101010101010112f100a260b05100b051d850b020f0f0a06021e020e020e020e022e021f0f020e12101050⟩,9,DiagonalTapes.W0⟩
private lemma aE0:W0.check f6=true:=XJ
private lemma a0h :
    j6 f6 W0.source∧f8 f6 W0.roots=true∧
      W0.gd f6 5 1=true:=XJ
private def W2:d7:=
  ⟨.anchor 1 28,f5 [46],⟨360,0x3febfa0900984c08001fb80c09ff00387c3dff001eef7c0801188c08003faf8bca090088480800180c0806ef7bff01001ff8884808077fbfff07bfe80a002c1a080038080808001f296cca08502bfdff020907fbfdff020907fffe0807d80808020807fbfe08020800181ffdff020903fe0807cc08080208003bfdff07c808090208003c080807affdff0209077b8bfeb08c7a09520803cffeb04bdbfe41001bfffe03ffea0102068ba81dc138bc095018080807abfcf107e85a091103ffff020907ebfdff003badecf01907bc5c0b13fdff01061bfffe120029fffe001dc80802021ffe01d80a01984ffef209077dff11007dfe00190e0902fe08735dfe9101007dfe042c0977f9fe51020802080208020803b9ff403bffc10103fe0101ff0101ff0100b1fe5103afee201a003dfee201fe02040801fe02020803afe8203df932010601010104030100b05100b051d90401040101010102a061020100b050a060b051db01040101020301030201db010200a2601804020360a1dba26101001db201d95201001a040200c80af100bbff01007dff0101080800a9fe0018090049dc11010404a061010201030100b051d800a06305010101010201010202b0510101d8010501070201030200b151d8a0630504a0610100a065b151d902030102010101010102a361dc0102010504a0610100a065b2ba08401a0906080049fe02007dfe001809004bdb21f201010201010101010100a06400b05100b051d8010114f102010307b201da6018f50201de010110f103070101001801d8010111f0a10061a16101010103a060a060a2010010f10011d85050b020f1f021e020e020e0210500e1012102040⟩,9,DiagonalTapes.W2⟩
private lemma aE1:W2.check f6=true:=XJ
private lemma a0i :
    j6 f6 W2.source∧f8 f6 W2.roots=true∧
      W2.gd f6 5 1=true:=XJ
private def W3:d7:=
  ⟨.anchor 8 69,f5 [42],⟨123,0x4808080a001fcf0b89ff002808080808001ff8884808077fc80800496c7e09001f28183e0857cc08080028080808001ffffdff020907dc080800180808003c0808003e9f4bfeb148bc0957afdef01c01001fffeb002ffc080807cc58289018080807f9fe510101ff02080208020803ee08020901ff02080208020803efff0203ffd9f01d071201e951fd010a29f08808007808040801fbda11020102010101010101040301010101d801002804b201de5106a1fb64a1ed601aa30061fca3edee701af101ec10f10101010101010100a20261010100b05100b051db0111fef111fef111f307a061ea0111f020e021e025001a0⟩,7,DiagonalTapes.W3⟩
private lemma aE2:W3.check f6=true:=XJ
private lemma a0j :
    j6 f6 W3.source∧f8 f6 W3.roots=true∧
      W3.gd f6 5 1=true:=XJ
private def W5:d7:=
  ⟨.free,f5 [2,4,16,42],⟨541,0x78b4bff07ebfa080098ca09072b1bfe0101004c29ff0098ca09071b180800185c2dff00988c09001fcf4b6a0801087ffe003c1e0a06ab59fe02015cae08069b4e08016cba080018080808001fbf0b89ff002f8fcbff012c9a08001fc85c2e0a06ef7bff002f8fcc09001fc8f87c08077fbfff016cba080018080808002e7f4808001f296cca0957effe080208002ffdff020907cc0808001bfdff0209001ffdff0107d80a0807fc080807fdff0209001ffdff0107dc0a08001bfdff020903fdff07bc080800180809003bffff07b80809020807fe08020800180808002bfdff020907affdff010208001ffdff020907dffe08020803cfffb42dff5209003fadfbf42ffe04080b042809c3b9fc4019fb068b8a18c138bc0957fdff020907abddf01f0103e9001c07fa08040808041dfd03ea0b064b8a0cc178d9ff540a09001babecf0180103e9001bfc0d040c1807b84e0b120903fdff01002baddff01a01002bfb03da0d0409ff003a0807da0903fbed001e0e061b4e0fc188ee09520903fdff01003bebfaf1040808001be80bc4c83fff61002ffffe07f80800bfd809003c080029ec08001ddc08021c0804080049ec0801003f2fff00fe08001fda08001f08090038080807be08012808003808005fd9ff01003dfe001fbe09020900185dfef2090769ff101c0801007dff001c0c08739fff903c0801042bff77abde7102001e0d001a08001e0fe201fe0201fe0201fe010101fe02039e0843dfe5001901fe004a0ae20901ff0101ff0101ff00b1ff5103edff0101fe010103fe0201fe010101fe0203edd9520018030202a161b10101d8510400a062a06101a06600a16100b10101d851010105010101010100a161030200b050b101d9520201010407020201df04030303010101b100b051d8510202010601a0610102010101b10100fdff408808007808040801bbfbe1003fddd062a1610100a160a0610100a0610101a06100a160b051b1d951030101010101010101020102010200b051b1d951010301010401a061010401b201d85101010203010400a06101020102b0b10051d85100a0610201010100a06101010100a064030100b1d950a0620301020202a0610102010200b051b25dfe40480802007e0800d9d9b16110f200a060a06101a160a16210f4b06101cff1010210910060a060a060a060a10060a10060a060a101709101010060a0110060a061cff101010114f20201010210f102b16101cff100a0610111f106a061010111f2021101cff100a0610111f101050415a06101d840b020806020e111f020806020e020e0220100e020806022f111020100f0a0601⟩,10,DiagonalTapes.W5⟩
private lemma aE3:W5.check f6=true:=XJ
private lemma a0k :
    j6 f6 W5.source∧f8 f6 W5.roots=true∧
      W5.gd f6 5 1=true:=XJ
private def W7:d7:=
  ⟨.free,f5 [2,4,15,16],⟨645,P8Digits.n84⟩,10,DiagonalTapes.W7⟩
private lemma aE4:W7.check f6=true:=XJ
private lemma a0l :
    j6 f6 W7.source∧f8 f6 W7.roots=true∧
      W7.gd f6 5 1=true:=XJ
private def W8:d7:=
  ⟨.mixed 371,f5 [2,4,6,8,12,21,43,47],⟨584,P8Digits.n86⟩,10,DiagonalTapes.W8⟩
private lemma aE5:W8.check f6=true:=XJ
private lemma a0m :
    j6 f6 W8.source∧f8 f6 W8.roots=true∧
      W8.gd f6 5 1=true:=XJ
private def Oz:d7:=
  ⟨.free,f5 [2,15,28,33,39,46],⟨558,0x1007c3e08074ba9fe00182c1a0a002808080800984c08001fd87c3dff040a08010018080808001eef7c08001fb89c4dff00984c0806ef7c0801042808002f8fadfe001fc8ec7a09077fc80801001ff8883fff077fbfff0107ebfa0901087ffe0088480a063b1dfe02004c2a0801087ffe001eff880a00880c08001f28e8be08540808002c080807cbfdff01002fffff020907cbfdff0209001bfdff0209001ffdff0107d808080208002c080807d8080807fdff0209001ffdff0107dbffff001c0808020903fdff0107bbffff01020807fe080208003bfdff020907affdff01020807fe08020807fdff002c0808020907affdff01001fffff0209075b8bfeb0482808004c5a0953d9feb42e085209003fabfcf1040dfc002c0803ce0807ffec060a068b9a1ec100280fff0118aa085018080807bbfff7f9fb05fb03fffa03fe1c07c84e0c140a09001babfcf5fd002c0803cc0a01fe0019fd001fedef062b781fc188ea09520903fdff01002badf9f3fe0a043bfe07affa0cc02e0854080801051fcc08103c0808002ffe01006bf809004c1fff004fb80801041c0800681bff07280800f80806d80801001ffe001809060800f809001fd9fe0101001fdfff01001e080749fe001ff80a07e80800ce08003808005fda08064ffe00299809007bfff78809102c89ff77abde7305ff001f07ef001c19001bfee10101ff020801ff010101ff03a9e925004c18e101020801fe010101fe010101fe0100b051fe010100fffe41008808026dfec201fe010103fe0101ff010101fe0100fdff42efdb1401010100180100a0610101b10101d851050201030101020101020100b050b050b1d850a0620103010101020104020200b050b050b1d95201010101001a0101e9a0601b02a06300b0f01050b1d953020301020201010200a062b0f01050b07fff404809002fff06090049fe02003bff0209006fff0103ff007e09040800f9ff007c0903db110201010203a0610102020100b05100b1d851030101010100a0610203010101010101b050b050b1d952010207a0610100a06301b101d95102010401030100a0610100a06104b0b1d8a1020201030103a062a0610101010101da00a061a0610101010204a060a060a060a06102010100b16dff40f80800480801014fdb21906202a06101109060a061010100a0610101a10010f11061cff101129100610101010111906103010100a160b10050b061cff10110f0a06712f101010103b261cff1011190620512f10101020101010100b061cff10112f0a060a060a060a060a1709060a063a061a101010010f11061cff050b020f0f0a06021e022e021f1f020e020e10121010202009010501⟩,10,DiagonalTapes.Oz⟩
private lemma aB1:Oz.check f6=true:=XJ
private lemma Vd :
    j6 f6 Oz.source∧f8 f6 Oz.roots=true∧
      Oz.gd f6 5 1=true:=XJ
private def OC:d7:=
  ⟨.free,f5 [10,15,24,33,39,46],⟨555,0x107cbe9ff07dbee0900883ffe076fbc0a00185c2e0800482808003fec0800184808001fd8883fff0106ab5a08001fd8e86fff00984c0806ef7bff010048bc5dff001fafcbea09077fc808001ff8884808001f3fa80800ac5a0900883ffe0088480a063b1e08004c29fe0201087ffe001eff88080200880c08001f28e8be08540808002c080807cbfdff0209002ffdff020907cc0808001bfdff0209001ffe0807d80a08002c080807dffdff0209001ffdff0107dbffff001c0808020903fdff0107bbffff01020807fe080208003bfdff07b80a0907fe08020807fdff002c0a0907affdff010208001ffdff075b8dffb08c7a09520803cffeb42e085209003fabfcf1040dfc002c0803ce08041e0cc3e9df468ba828c10138b9ff50180808020907abf9f40907fbff00180c0905fc07c848181103ffff0209001babfcf5fd002c0803ce08001fffec07ac5a29120903fdff002badfaf40dee042c1a001bdbee063b6e1dc0e8780900886e0854080801005bcbfdb4c848086038080807c80a002fff006bf809001de808002e3fff009bc808002f480800c809001fff00180906effe00180a0028d808001effff00380900b808001e080749fe002f7e0900692a080100385bfef209002e8808157fff737dfe942ddfe3061e002c08001bfee10101fe01020801ff010101ff039e09404ffdc10101fe010101fe010101fe010101fe0100b051fe010100ffff407fff01026dfec10101fe010103ff01ff010101ff00fdff42007ffe026fdb140101010107010100a31051b051d8010701010101020301010200b050b050b051d902a0640103070200a01150b051d9020101010101030303010601db0100a061030018a060a20060a010f060b051d8a063050104010102010200b150b07fff403fff02007fff01003e08006fff0103ff01007e08008a08007bff01003dff003e0903db1101010101010202a0610101a06300b05100b051d801030101010100a0620105010102b10050b051d80102010201030102a0610100a06400b10101d8510201050301a0610100a0610103b0b051d851020201010201010302a060a06102010160a1d80102010101010204a060a06100a0610300b050b101cbfe401e08007c0800480801001c0801006c08001808005e08001e08004bda21906202a06101010110916100a060a0610110f0b10050b1d8510112f0a06101a061010210f1010101010110f0b10050b1d8510110f1050410f1010101010111a05100b1d8510111f20711f1020210f100b051d9010111f1a06100a060a0610100a0611390610211a10050a011d85050b020f0f0a06021e022e021e020e021e020e101210100f11101010⟩,10,DiagonalTapes.OC⟩
private lemma aB2:OC.check f6=true:=XJ
private lemma Ve :
    j6 f6 OC.source∧f8 f6 OC.roots=true∧
      OC.gd f6 5 1=true:=XJ
private def OD:d7:=
  ⟨.free,f5 [4,8,29,32,36,46],⟨578,P8Digits.n87⟩,10,DiagonalTapes.OD⟩
private lemma aB3:OD.check f6=true:=XJ
private lemma Vf :
    j6 f6 OD.source∧f8 f6 OD.roots=true∧
      OD.gd f6 5 1=true:=XJ
private def OE:d7:=
  ⟨.free,f5 [4,8,12,37,46],⟨526,0x107bfdfff00283c1e0907effc08001bcffe00583808002c4c0802001fcf4ba9fe001fcfec0800196c7a08001faf8c0a0900b83a09040bff06cb8a0801002f9bcdfe0019a8d808001fafdbee09004bfa0806ab8a080107bfdffe00385c2e080148a808001fbeab5a0a0018ec79fe00884809069b1e09001fec29fe001bd808016c7c08001f1fe87c0a540a08002c080807cbfdff0209002ffdff020907cc0808001bfdff0028080807d808090208002c080807e80808001ffe0807dbffff001c0a0903fe0807bbffff01020807fe080208003bfdff07b80a0907fe08020807fdff0209002c080807affe080208001ffdff0209075b8bfeb08c7a09520803cffeb42e085209003fa9def01c0808001e180103ebef068ba81fc10138b9ff520907fdff020907a9def1ff002803e907fa08040808002a18060803ddf8001d01eb002c1d03cbeb002818064b6a0fc178da085103ffff0209001babecf3fa03fa08001d001bffeb07b85c2814080801002baddff01a03ed020c060d03e9ef020d04080e07fded061f6e1ec108880900886e08520903fe08003babdef03e1d03dffa0203e9ef060803fa0803e828c0480803dfdf460800181805fe1a1920792fff00f808001b1bfea0fc9a0860182a0a003bfef111fff02bfdfe80180a0907abdf740800481ee201fe010101fe0101ff0101ff010101ff039fe82209050019004bffe10101fe010101fe010101fe010101fe0100b051ff0100ffff41007fff01026dfdc10101fe010103fe0101ff010101fe0103edda5401a061050102a163b20051d8a0640100a1610102010101020101a21050b10051d800a0620102a061010101010101010204b05201d90401a06102a061a0620301a061dc06a461010201a060a063b050b0b05051d800a261010100a76101020200c809f100bc08007a080103fe0101017c080039dee01e18002c1923dd11010100a460a161020201b051b051d903010101020101040101010201b1010051d800a0650106a0610100a06301b101d9f0630504a0610100a06103b100b1d9a20201010100a0610101010103010201b051b051d8010301010101a50060a160a0610201b100f9ff40c80800380800ae0a05fe007e09007a0903ff005bdb20f0a06501010101a300621200a160a1d8510113f1010101010102030210f110a10060a051d8a06110f0a065010101010201031200a161d8f10110f0a0620107020104b1db51119061010101010100a160a461011200a10060a1d8a0b020f1908200e020e020e020e10020e10020808080622100f110f2011⟩,10,DiagonalTapes.OE⟩
private lemma aB4:OE.check f6=true:=XJ
private lemma Vg :
    j6 f6 OE.source∧f8 f6 OE.roots=true∧
      OE.gd f6 5 1=true:=XJ
private def OH:d7:=
  ⟨.free,f5 [2,4,8,23,32,43,46],⟨637,P8Digits.n82⟩,10,DiagonalTapes.OH⟩
private lemma aB5:OH.check f6=true:=XJ
private lemma Vh :
    j6 f6 OH.source∧f8 f6 OH.roots=true∧
      OH.gd f6 5 1=true:=XJ
private def OI:d7:=
  ⟨.anchor 7 63,f5 [10,38],⟨378,0x28295cadff001fbf0b89ff010409ff0048281808001fd82c1a09001fefafdc080100184c29fe00a8580806bb5e08008c4a08001fdbb80a002c4ffe001f2928a80950380a0907cbfdff07fc0a0900280ffdff07fc0808001c0808020907bffdff0209004bfdff07b8080801020807fe08020807fdff002c0808020907b80808001ffdff020907effdff0209004babebf1001907ffe904080802068ba81dc10148b9ff57b9fbf01809f803fffc03fe1c020807c84c0c1408080209001beffeb3bbfb4018080b07bc5a0a1209004fdff9f7a81e0d120903fdff01005faffaf63f5c0c2038080807c808003808003fd808002e48080019d80800ce0900380800b939fe02fc08720903a808903c08042bff77abe9704e1ce1040801ff020903a9e9204c1de101020801fe010101fe010101fe0100b051fe010100fffe4102edfec101ff0103ff0101ff020900f80845ff0102efda101f010400b051b1e8560101030200b10050b051d803a30060a061010502020200b150a01051d90402010302030101040201dc0400a060a060a061010400a06101a060a0105100b051da02050102020101030200b150b07ffe41003fff00380801060801008808007c08007dfe0408020802016fda1104040102050300b05101d80103010200a01861010400b151d9010104040101a063050101d9010106a06302020303605051d9010101040103010100a0630104010101d902010102020202a06101010100a06300b07bff4101ff004809003bff016c0800480801003bff01011bdd1210f100a06101010104020111a151db030111f101010101010611a10151d90102021019f10311a1da51010101021019f10311a1db5101a2701b906211a1da5050b020e020e0a081f111e0220102030200f211010⟩,9,DiagonalTapes.OI⟩
private lemma aB6:OI.check f6=true:=XJ
private lemma Vi :
    j6 f6 OI.source∧f8 f6 OI.roots=true∧
      OI.gd f6 5 1=true:=XJ
private def OJ:d7:=
  ⟨.anchor 6 57,f5 [],⟨119,0x28481fc80a001fe8183fff002fdb7c09001f280cbfff50380a0907cbfdff0100182fffff001fcc0a09001fdffe08004bffff020907bffe08020807ec0808001ffdff020907effdff005babfbf2080208003a08020807ffce080208002c08040807ffc8080018080808003e0807df6a0bc0283fff00480907e82dff210101fe0101060803effe010101fe0101060803effe010101ff01060803effe01f956b101da50a062001b0103e80202001b0401dda01d03a80d34080208003fe8301b07b10101d851002804b101dc501b01ec001c01ea03001b0301a061e8a01a631e19f03808009fdc101d06b1da502bb100c1dc901d01e901010019a061eb03001ea061e820e0202c0⟩,7,DiagonalTapes.OJ⟩
private lemma aB7:OJ.check f6=true:=XJ
private lemma Vk :
    j6 f6 OJ.source∧f8 f6 OJ.roots=true∧
      OJ.gd f6 5 1=true:=XJ
private def OL:d7:=
  ⟨.free,f5 [4,8,11,46],⟨532,0x1007c3e09074ba9fe002c1a0a00580bfe0048480a078b99ff007c6e09003fff07ffc809076fbc0800984c08001fb80c09ff001f3f9fff00293c9e0906ef7c09001fb89c4dff00984c08002bfa0806cb89ff0100193c7e08001fdfdc0e08004bfa080106ab89ff07bfdfff00299c5e080018087808001faf2b9a0900ec3e08069b89ff07ebfa0a00180808080028080808001bd808016c7c08001f1fe87e08540808002c080807cbfdff0209002ffdff020907cc0808001c0808001ffdff0107d80a08002c080807d8080807fdff0209001ffe0807dbffff001c0808020903fdff0107bbffff01020807fe080208003bfdff020907affdff01020807fe08020807fdff002c0808020907affdff010208001ffdff075b8dffb08c7a09520803cffeb42e085209003fa9faf1020a03fe03fc08040c0803fa080208001e0ac3edfd402bfa068b780fc10148ba08520907abddf02803fe07fa0804080800480803cdff01002dff03cc09004808064b4a09c178da095103ffff0209001babfbf40803fa0801fe05f902001bf80f0608001ffa060d020907b81e0b14080801002bb9fbf1ef03f8190409f807fe0f010608064f6809c158c809002e08520903fdff01003b4bfdb47df847ea0e03e809c0480803dffe4648280b202f480800e80807180905fe0028ca09005fdc080088080801ff00185e08f111fff02fa808145fff77affc704809e201fe010101ff01ff0102080208039ffd21ec05004c18e10101fe010101fe010101fe010101fe0100b051fe010188084229dee028002ff8001c0fe201fe010101fe020802080201fe03eddb52a7620402a061b201d9540101010103010103010100a21050b10051d8010200a063010101010101010302030201d8a06306a061a06402a061dc03a061001a030401b051d800a06200a06019a06200a260a060c80af1002fff060801004a08003bff0209006fff0103ff01008c08007bff01007c080019fda0180867fde608003c0b2103db110202020300a062020100a061b051b051d800a062a06101010101010101010201a061010101b050b10051d800a0620100a261030200a0610100a06302b151d800a062010019a0610100a06202b100b1d940640101020101020102a0610401da00a06201050202a060a06100a0620102b1e9ff40bc090100edff0069db20f0a0610200a100610100a061a060a060a10060a1006210a1609011d8510112f2020101030200a0630110a10060a051d90111f501040101020101011201d8f0a06110f1001a0101030101b1db5110f301a061010100a060a063a06200a172009011d8a0b020f1f025e10020e10020e020e101220100f2011⟩,10,DiagonalTapes.OL⟩
private lemma aB8:OL.check f6=true:=XJ
private lemma Vm :
    j6 f6 OL.source∧f8 f6 OL.roots=true∧
      OL.gd f6 5 1=true:=XJ
private def OO:d7:=
  ⟨.free,f5 [11,20],⟨588,P8Digits.n85⟩,10,DiagonalTapes.OO⟩
private lemma aB9:OO.check f6=true:=XJ
private lemma Vq :
    j6 f6 OO.source∧f8 f6 OO.roots=true∧
      OO.gd f6 5 1=true:=XJ
private def OP:d7:=
  ⟨.free,f5 [6,8,21,25,29,33,39,46],⟨503,0x2f8fcc0800185c2e0800984c08001fd8883ffe001808080801001eef7bff001fb89c4e0900583c1dff001fafcbea09005c2dff003c1e0906ef7c0800495cae08001faf2b9a08077fc80907ebfa0807bbde0800cc6a08001f7fc808001f2968c808520803fe080208002c080807cbfdff010208002ffdff020907cc0808001bfdff0209001ffe0807d808080208002bfdff020907d808080018080807fbfdff001c0808020907bffdff01020807fe080208003bfdff020907b8080807fe08020807fdff0209002c080807affdff0100280a08075b8bfeb0984c08042e085209003faffbf01ffbed060c002a09068b7818c10138b9ff520907fdff0209002fafdef01d002dff0103ebfb001a0807bc2a181103ffff0209001babecf3fff900182e1907dffe002a0907ac2a19120903fdff01003be9f9f01bcbef061b6c1dc108880800886e08520903fdff01004bddeef3ee0804080fc3fbf8460804ec3e1820cfc808003c080029ec09001ddbff022809007a1c08069808006fff00289809001f3fff007fff02003c080049ff07ca0900b859fe07ae0a007dfff68a0810fc08007e08074dff003e0906fffe0200ddfe004a0a045fff77abde7305ff05002a09001e0fe101ff0101ff010208020803ee080101ff02080101ff0101ff00b051ff0100ffff4088080259efe01c0ee201fe010103fe0101ff0200f9fe424c08008bf8e208002bea33010102010202050201b150b051de0106010200a30061b0f0110051d905a662020202b201d95401050201a063020361dba2010301020102030201b150b051d80102010203030301040300b07fff40480801003e08004a08003bff0209006fff0103ff01008a08007e0800f80803db11010101010104010101030102b10051d80103010103060101010100a2110050b051d801020102010102010201010100a06301b10050b1d851030503a060a0610100a064b10101d8510202010102010101010102a0610101030101d8010200a061010106a060a160a061010102b101e9fe407c0900bfff008c0a004bda219062010201010101a16100a061010210a060f0b1d95113f1010101010101010102030110a060a101d95111f501010301010101020110a061d9f10110f1020101060101010101010110a060a05101d80101119061a06100a060a0610100a060a063a0620210a060f0b051d850b020f19081e020e020e020e020e10021e020e020e020e1210200f1021⟩,9,DiagonalTapes.OP⟩
private lemma aBa:OP.check f6=true:=XJ
private lemma Vr :
    j6 f6 OP.source∧f8 f6 OP.roots=true∧
      OP.gd f6 5 1=true:=XJ
private def OQ:d7:=
  ⟨.free,f5 [2,6,10,14,21,33,46],⟨532,0x1078be809003c0808002c1a0807bbddfe07effc0a00185c2e0800280ffe00783c0802001fdf2b99fe00295cae09001faf8bca0800bc5dff06cb6a0a002f9bec08012879fe001888480801001faf4baa0800984c0806ef7c080100395c3e08006fff001fbf2b9a08077fbfff07bfe80a07dff80800284c2a08001f2968c808520803fe080208002c080807cbfe0802080038080807cc0808001bfdff020907f80808002c080807d8080807fdff0209001ffdff0107dbffff0209001bfdff020903fdff0107bbffff01020807fe080208003bfdff020907affdff01020807fe08020800180808002bfdff020907cffdff0209075b8bfeb08c7a0957ffff0209003fabfcf01bfdfe001dfc0409ff068b8a0fc10138ba08520907fdff020907a9faf60807fa08040808002ffc03de0c002e0803ebfc001a08064b5818c178d9ff51040a08001babfcf01ffdfe041bfc07ac4818120903fe08002baddff01b043c0a001bcffe00380803e9fc061b4e18c048280801489fff002e0854080801003fe9fcf7e9fa04080fc3fbf84208040804bffe18202c480807f80800c80c080029ec09005e1fff03080900bfff003ebfff004809003e0800288a09001f4808008808002fbe080289ff007e0805a8080088080800186808f01f4a08103c08018bff069e09045fff77abe9704c1ee1fe0101ff01020802080208039e0943dfe04c1de10101ff01ff010101fe010101fe0100b051fe010100ffff42edfec201ff0103ff0102080208017bfe4279db12a06400a463a064b201d95700a06401020104b10050b1d9520102a060a1610201a10061030200b10050b1d9530201010302040661d8a3a1601a040200b1506051d85300a0620301020201040200b150b0bffe410038080609004a08003e080078080408008c080129fae04de8310201010201010100a06101030200b150b1d8510301010100a16101010302020200b10050b1d851020103a0630201010100a06400b10050b1d8510200a061030104a0610100a06203b0b051d8510202010302020102a061df0102010504a060a060a060a06203b1025dfe404809014fdb21f0a060a060a060a161010101a16100a06110f110911060f0b061cff10113f101020101010101020110f111a060a050b061cff101119065020200a060a061010110f111a060a161cff10110f0a06101010105a06101010110f110f0b060a050b061cff10111f100a060a060a060a06101010103a061109170911060911061d840b020f0f100208060a1006020806020e021e021e02100806020e120f110f110f11090601⟩,10,DiagonalTapes.OQ⟩
private lemma aBb:OQ.check f6=true:=XJ
private lemma Vv :
    j6 f6 OQ.source∧f8 f6 OQ.roots=true∧
      OQ.gd f6 5 1=true:=XJ
private def OT:d7:=
  ⟨.anchor 4 47,f5 [],⟨184,0x3ff908880800180c0806ef7c08001ff9188c0800284edb6dff001f2968ca09540808001fec0808001838080807d80808002ffe0807dbffff0209001bfdff020903fdff0107bbffff00181c080807dc08080209001ffdff07e80a09005babfcf0183a080207c82808103fb9dff01c07c84e0c10182fdffdf20807b8280b103fc9edf608040805182e192188080803f808007effff0088080800290c08f209001ef9fe101d0e0977fc0852080208020803ee080408020801ffb0520803edff0208060803efde540706b1da540202010101070201b051da001f010401de0101fe0301001b01020200b151ef0103edea0301010101010101010106010101da02020101020501eb010101001b030402b1d85101001f06b1d950a065010302010302020201ef0306b3eddbf01b62010103b05101d8001e01010101020200b151d8a060a2001b6601dca01e61e903050102001ab1d95050b020e020e100201a0302a46⟩,8,DiagonalTapes.OT⟩
private lemma aBd:OT.check f6=true:=XJ
private lemma Vw :
    j6 f6 OT.source∧f8 f6 OT.roots=true∧
      OT.gd f6 5 1=true:=XJ
private def OV:d7:=
  ⟨.anchor 2 36,f5 [21,35],⟨156,0x3fe97cbdff002818281c09003f5ff80a0850280c080807f8080800180bfdff002808080107fc080807ffffff020907affe0802080028080807fbfdff07e80a0900180808005fc9edf7bc3c19103bcdeff7fe0807c83e19101fabf9f01fbc5c0e103fe9faf3dffc00180808058e28192129dffe005fde090100985ffff76a08101ffbff004a08003c08042c0877b9e8704a1ee40903abe820581ee408b053f808020804080208020803a9e8204bf93403001a01fc001901d90100180102001ab1de501a0301ea001b03efeb0204070101ec01001a0101020401d9a061010104030201010106b1da51060105010401de04040503010104b1e95601010101029e0cf03c08011bdfb061050301e8010607001801da0028010101010100b05101dba064070201e906001fb1d8a0b020e02200e3002600e022070⟩,8,DiagonalTapes.OV⟩
private lemma aBe:OV.check f6=true:=XJ
private lemma Vz :
    j6 f6 OV.source∧f8 f6 OV.roots=true∧
      OV.gd f6 5 1=true:=XJ
private def P7:d7:=
  ⟨.anchor 3 42,f5 [21],⟨83,0x7f80808001818080807f80808002bfdff020907e8080800181bfe080018080a08001fcbfdff07f80a09003fabfdf7ec5c0a17effdff0107fbffff00182fe9fef57e2a09201fdfff02007ff80800a9afff00ff080800c808004869fee03c08001819db301e050201db07001b01fc03020361faa20361faa203edeb010703010101dd001e03010301e9001d01dd001e0401de002a020803efde0601070701f90301ed010701f80101f850d5e020e027030101040⟩,7,DiagonalTapes.P7⟩
private lemma aBf:P7.check f6=true:=XJ
private lemma VA :
    j6 f6 P7.source∧f8 f6 P7.roots=true∧
      P7.gd f6 5 1=true:=XJ
private def P8:d7:=
  ⟨.anchor 2 33,f5 [33,34],⟨408,0x1fefc80fff013c9e0a0018080808001fcf8bc9ff077fbfff0048bc5e080088480a001faf4ba9ff00dc3e0806ab8a080107bfdffe001fe8c8680a077fbffe010028ec79ff001f1b580a043fff01007bc808001f28fcefff520907cbfdff0102080038080807cbfe08003bffff0107fc0a0807cffe08020807fdff0209001ffdff07dc08080209001bfdff020903fdff0107bc0808020807fe08003bffff020907bffe080208003bfdff020907cffdff020907effdff0209003fa9def1ff001f0101e903fe0d04080f03fe08068faa0ac10138ba08520907fdff07b9fcf1fe0302001bffe803fe08001c01ec001d07c84c0b140a09001bb9f9f3efed001d07cc5c0b120903fdff002badfaf103fdec020d040808001907fdfe07a85e0d105f89fdb6cc3e0a603b89fe003e0803380900f8080038080100982ffff689fe117a090018080907abff01003bff01042bff77abde7102004c1ce201fe010101fe010101ff0101fe010101ff01027dfe4129fde20a001809203bfec10101ff0101fe010101fe010101fe0100b051fe0101017ffe426dffc208010103fe02080208017e08426fdb14010102070104b05201df050101010103a06100b150b1d95101a062a062020204020200b05100b051db010101001b00a061a06361d8a30102001902010201b0f06061d94161a16018a1610200fe0cf10049fe003c0802080101006fff04080101bbfae03fdf3102001901010201a211da5103010101020101010104010101010100b050b051d801010101001a02a064b150b1d8f0610704a06101a261ea010304a063010103a061d90104010102010102a063010101010100be08f088080078080408016c09001808006c08005bdc1410f101010104020102b101da53a16111f101a061020401b1010051d801030410f105010100a06100a061b10101d95101a36117f1010103b101d950a062030110f01cb0f01050b1d8a0b020e020e1002300f0f022e10123010101040⟩,9,DiagonalTapes.P8⟩
private lemma aBg:P8.check f6=true:=XJ
private lemma VE :
    j6 f6 P8.source∧f8 f6 P8.roots=true∧
      P8.gd f6 5 1=true:=XJ
private def P9:d7:=
  ⟨.free,f5 [2,16,34],⟨649,P8Digits.n83⟩,10,DiagonalTapes.P9⟩
private lemma aBh:P9.check f6=true:=XJ
private lemma VF :
    j6 f6 P9.source∧f8 f6 P9.roots=true∧
      P9.gd f6 5 1=true:=XJ
private def Pd:d7:=
  ⟨.anchor 2 32,f5 [22,32],⟨369,0x180c0800ac59fe001fe80c0a09007c3e080038080808069b4e08016cba080018080808001fe84828080028080808001faf4baa0900dc6e08001e6b39fe001fe8c8680a077fc80807bfe80807ebf9ff0029c8ac08001f28183c08520907cbfe0800280808080208002bfdff020907d80808002ffe0807dbffff001c0808020907cffe080208003bfdff07b80809020807fe08020807fdff0209002bfdff020907b8080800280808075b8bffb08c7c08504faffbf3ffeb001c0408080107fbea010408001c01020b068b9a08c138bc0857fdff07adfef3fe001fffeb001c01064f7c09c17cda09520907ebfdff0209002fafdef01d03fbf804081900180bea07a84e28120903fdff01003bc9eef0181a080208001bda0c0105ea4c0b240803efff04080903efff01d80800280900efafff00a88a09f77dfe101c88087209027fff90ddff007e08042c0977abde704e28e101ff0101ff0101ff0101ff01033bfe407e08003bffc201ff020801020801ffb0520803d9ef201c0ee201fe010103fe0201fe0201fe0203edd95202a06101020101010301030100b050b05101ef010105b1e952010101060300b05101d80101020100a0601901020201de01010200190205b1da5101010100a01961020500dffef0180800fe0a03fe010089ff014c08a02ddb710203050201020102b1010051cfa1006101a067a36100a16100a060a1010010f011d8510103a06101020100a162010103010100a01151d90301001c010103b101d85100a0610200a06101020101010601010101da01020101010401060104a01100f9fe40aa08010a09003c090049fe007e08005bdd130311f310f6b101d95101030101010110f102011018a1db5101051500f30202b1d9f062010302150019a1d8f06200a061a37502f104b05101d85050602100e0a081e020e021f2f2131201040⟩,9,DiagonalTapes.Pd⟩
private lemma aBi:Pd.check f6=true:=XJ
private lemma VJ :
    j6 f6 Pd.source∧f8 f6 Pd.roots=true∧
      Pd.gd f6 5 1=true:=XJ
private def Pe:d7:=
  ⟨.anchor 2 32,f5 [16,20],⟨390,0x28080808076fbc09001fb9188c08004eef7c08003fb89c4e09077fbfff001ff888480900ec79ff069b4e0907bfe8080019acd9ff001e7f480800482808001f2928a80851040808002bffff07cc0808010028080808020807fbfe08020800180bfdff07ec0809003bffff07b8080900180808020807fdff002c08080209001f2b8bffb08c7a08520803cffdb04bdbee401901043dfd0103ffff0408080103d80b002c0803fc01068b6a0ac10148b9ff502bbbfaf3fe0a07cc4e0b101bebfcf4080807cc1e0c102fe9fbf40808063b2e09c188ee0954080801003bebfbf3ddfa002a0e07fbfe058dec0c20683c08018808001c4808022808019a2808f2090749ff103bff007e08001f6a08007e08002a09740a0807abde704e28e101fe0201fe0201ff0101fe02033bfe407e08003bffc101020801fe010101fe010101ff00b051fe010103edfe010101ff01040801ff01020803edd8f06202a061010201010103040100b050b05101d8010100180101010106010100b050b051da060101010104050100b05101d801010101001a020401dc0202010102010101010105030100b050605051d80100a061010019a062020500bffef1002fff0205ff010049ff003bff020900780803ff01017c090059ffa029fe610103d9b06102040702010101b05201d8a060a265040302010101b050b050b051d80101001b010205b1de510301030100a0620203b0e101d91060a061001b04010100a060a060b050605051d80102010504a0620500b050a31bff507e08005be911020101010210f113f0b10051da04010101020103011205a1dc51001b10f110f4b1d950a0610101001a0110f113f101d9a060a060a061a061010100a06101010101021200f4b1d9f0602080818080e30023e020e02100f0f1111101010100818⟩,9,DiagonalTapes.Pe⟩
private lemma aBj:Pe.check f6=true:=XJ
private lemma VK :
    j6 f6 Pe.source∧f8 f6 Pe.roots=true∧
      Pe.gd f6 5 1=true:=XJ
private def Ph:d7:=
  ⟨.mixed 371,f5 [2,12,23,32,34,36,43,47],⟨507,0x285c2e08001fd8bc5dfe001ecf6c0800185c2e0900f87bff001fbf2b9a09001f9fd808019cce08001feffc09003fce9b4dfe012c9a0806bb5e09004c2a08003c1e0900cc69fe001eff88090148a809001f282c28085208002c080807cbfdff010208002ffdff020907cc0808001bfdff0209001ffdff07d808090208002bfdff020907d8080807fdff002808080107dbffff0209001bfdff020903fdff0107bbffff01020807fe080208003bfdff020907affdff020907fe080208003bfdff020907affdff01001fffff020907dffe0807ffff0209003fabfcf103ffee001a0039fc03ce0807ffec003818068b7818c148ba085209001fabf9f0183a0a064f4e09c178da0951040a08001babfcf5fd002c0803ce0800180e08041dfc04080408080107ac2a18120903fdff01002badf9f0183a08020800180808079ff80cc02e085209003fddfef7fffe04d82c092038080807c808007a480a07e808001808003e0c08003fbbfe02280a01dbff007f4c080106080028c9ff001effff00e809001e09002fb9ff007e0803b9ff03fe0901002fff005fda09001ffe0800180800184ffff77e08101c89ff701fabde760f001a002c08001bfee2090101fe0101ff0201fe01027dff412beee20f004a0ae103ff0101ff0101ff0101ff0100fffe40880802006bfe0209ffc101ff0103ff02080101ff00f809460802afff003fdb13010601020201010400b050b1d8f06400a462a1620203b10050b1d85101001802020101010500b050b1d85102010101050201010101010401da020300a06401010302a06200a060b050a010506051d851010200a060a0640202010101a06301b050b0bffe4101002ffe0206080049ff01003dff006fff0203ff01007dfe04080208012e09003e0803db110102040103010102020100b051b1d85100a062010104010601020100b051b1d951010101a0640102a062010400a0110101d85101020018010102010103b0b0505061d9a0a06300a064a160a1630102a06201d901020101010502a060a1610103b050b1007bff4208003fff00f80a009808006808007ffe00cfde1201110100f100a06104a06113a10061cff101030101110101f1010101030112a0d0305111d8f20103110103f10201a06113a050b061d8f101010201110104f2020110f100b150b061d8f10101010101110100f0a06100a064a06112a050b050b061d840b020e020e10021e020f10101f02100e020e020e10220f21101010⟩,9,DiagonalTapes.Ph⟩
private lemma aBk:Ph.check f6=true:=XJ
private lemma VN :
    j6 f6 Ph.source∧f8 f6 Ph.roots=true∧
      Ph.gd f6 5 1=true:=XJ
private def Pk:d7:=
  ⟨.anchor 2 33,f5 [2,34,46],⟨400,0x1fefc80fff013c9e0a002fffffff01001faf8bc9ff077fc8090048bc5dfe0088480a001faf4ba9ff00dc3e0806ab89ff0107bfe809001fe8c85fff077fc808010028ec79fe001f1b580901001f297cefff520907cbfdff001838080907fc0a0807cffe08020807fdff0209001ffdff0107dbffff001c0808020903fe0807bc0808020807fe08003bffff07b8080801020807fe08020807fdff002c0808020907cffdff0209075b8bfeb09c7a085209003fa9def21e01045808c7adfc468faa0ac10138bc0957fdff07b9dff01d001c09eb03fe08001c0107c84e0b1103ffff001bbbfaf3efed001d07cc5e0c13fdff01002badf9f103fdec020d0019001bfdfe07a85e0d13fe08001b4bfdb048480806cc3e0a603fdfff01001fe9fe00681e0a00180800184ffff7fc08101c0bff7018080807abde7102004c1ce208010101fe010101ff01ff010208027bff4208012beee01900180921001c08001ffdc10101fe010101fe010101fe010101fe0100b051fe010103edfe0201fe010103fe0201fe010101fe0101017dfe426fdb140605010301b05101dea061050101010103a160b050b050b1d95302a0620101010104020200b05100b1db50a0610101060401020361dba1020019020103b0f0105061d9406200a06019a0620204b0fe08410049fe003c0802080101006fff0103ff0101bbfae03fe8301b0101020100a211da510301010102010100a060a461010101b050b050b1db53010702a064b201d8f06201050301a0610100a16101dd010401010204a062a1610102a061d9a064010106a30061010101ea09f07c08013c0a005bda21f2010110f10201050102020111da0390610111f1020102040100b0f01050b061cff10111906416f101a06100a061b20061d8f110f102a06117f201040111d8f11192610110f01cb0f061d950b021e10021e020e020f0f02503010101040⟩,9,DiagonalTapes.Pk⟩
private lemma aBl:Pk.check f6=true:=XJ
private lemma VO :
    j6 f6 Pk.source∧f8 f6 Pk.roots=true∧
      Pk.gd f6 5 1=true:=XJ
private def Pq:d7:=
  ⟨.anchor 2 33,f5 [37],⟨334,0x7afddff00180a08001fefb80dff00193c9e09001fbf7fff001bfc08002c8c0a002808481ffe001fb81fe80906ab8a0807bfe8090108880800289bde08001fceabc9ff003febfa09001bcfff001f297cf808520907cbfdff001838080807d808090208002c080807d8080807fdff0209001ffdff0107dbffff001c0a0903fe0807bc08080208004c080807affe0802080018080807fdff002c0a0907cffdff07f808080209003fa9def408001c1a180103ebef068ba81fc138bc0957fdff020907afdef01c0a08001b0203d809c02de94208001d05fc07c83e0f11040a08001fa9def01e1907cc3e0f120903fdff01002fabdef01e1907bc3e0f120903fe08003fc9edf206dc480f237dff002f8a090449ff045e0a00380800982ffff03bffff837dfe9439e8e0481ee201fe010101fe020a01fe020208039fdf22090501fa0628203bfec10101ff0101fe01020802080101ff02fe0940effdc201fe010103fe0201fe0201fe0200fdff407dff0209026fda14010103001bb201def06102010101010104a160b050b050b051d801010202a061010101010104020200b0510101da0101010101001801ec01001b001800b1d8510100a061001a0101017c0df20a006fff0103ff017bff007fdd13a062030101010105b10050b051d80103010100a062010102040101010100b050b101d8510101010307010105b101d950a061001ba0610101e904010304a063010102b0f01050b1d954010106a46201ea09f13c080608006a0a005fdc12a4660101010100b051b1da5401010402020401b0f0110051d90102001b01020201b1db51010102a066a261e80101010103001fa060b1d8a0b021e10022e027001a0⟩,9,DiagonalTapes.Pq⟩
private lemma aBm:Pq.check f6=true:=XJ
private lemma VY :
    j6 f6 Pq.source∧f8 f6 Pq.roots=true∧
      Pq.gd f6 5 1=true:=XJ
private def Pv:d7:=
  ⟨.anchor 3 38,f5 [2,4,16],⟨425,0x1007c3e08074baa08002c1a08005c2e08001f4fac0900185c2dff00984c08001fcf4baa0800393c9dff001fbf0b8a0900393c9dff001fbfdbee0806ef7c0801002f8fcbff001fc8f87c0a077fc80807bfdffe0100382c1a08001f395cca09502ffdff07cc0a09003bfdff07d808090208002c080807d8080800180c0808001bfdff020907bffdff01001808080208003bfdff020907bffe080208003c080807b80808001ffdff0209075b8bfdb2008c7a08520803cffdb42e0953de08b03bcddf401c020a0101e9001bfc1d068faa09c10148ba085209002bcbeef3fc09001e0b0103ce0a003c08064b4c08c178da08540a09002fddfcf7bc280a14080801002fabfaf1ee001c03ffef07de1ac61f8dff0188c80800380a53fdff003fc9eef5dc3e19203fc808011f5ffea06c880960185ffff209077dff107e08001c09ff733e08902a08007e08042c0877effe5101ff0201fe0201fe0201fe0201fe0203a9e8204c1de10103fe010101fe010101fe0100b051fe010100fffe40880802026dfdc101ff0103ff0101ff0101ff0103a9e921004bf832a762010202020200b1de510206040201a01050b1dc51030101030100a1610302b051b1d8f060a202610402010101040201dc0300a065020203030100b0b051d850a10061a16107a060a060a06201010100a210bfff41002ffe060a0049fe02003bfe010101fe02006ffe0203fe010100ffff00fbdab06204a16100a160a16102a06200b050b101d85202030100a161010103030200b051b1de540102a062040100b201d851040018a06101020102b1b051d85100a0610201010100a061010101010400a0610100b051da01020104a50163a3001051b25dfe418fdd110101010101010201a1610111f201b06101cff2050201010101010314a1006101cff101001b030110f102b16101cff1010101001c0113f21101cff100a2006401010101010413f100b06101d840506020806021e02201e02101e021e02100e10111110101030⟩,9,DiagonalTapes.Pv⟩
private lemma aBn:Pv.check f6=true:=XJ
private lemma VZ :
    j6 f6 Pv.source∧f8 f6 Pv.roots=true∧
      Pv.gd f6 5 1=true:=XJ
def aVZ:jv f6 5 1 where
  required:=dEy
  rootIds:=cRs
  pieces:= [V9,Vc,Vt,VT,W0,W2,W3,W5,W7,W8,Oz,OC,OD,OE,OH,OI,OJ,OL,OO,OP,OQ,OT,OV,P7,P8,P9,Pd,Pe,Ph,Pk,Pq,Pv]
  width:=5
  tape:=0x20020010028
  complete:=XJ
  required_ok:=XJ
  pieces_ok:=by
    intro r hr
    simp only [ZC,ZB,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨a0d.1,a0d.2.1,a0d.2.2,aDW⟩
    · exact ⟨a0e.1,a0e.2.1,a0e.2.2,aDX⟩
    · exact ⟨a0f.1,a0f.2.1,a0f.2.2,aDY⟩
    · exact ⟨a0g.1,a0g.2.1,a0g.2.2,aDZ⟩
    · exact ⟨a0h.1,a0h.2.1,a0h.2.2,aE0⟩
    · exact ⟨a0i.1,a0i.2.1,a0i.2.2,aE1⟩
    · exact ⟨a0j.1,a0j.2.1,a0j.2.2,aE2⟩
    · exact ⟨a0k.1,a0k.2.1,a0k.2.2,aE3⟩
    · exact ⟨a0l.1,a0l.2.1,a0l.2.2,aE4⟩
    · exact ⟨a0m.1,a0m.2.1,a0m.2.2,aE5⟩
    · exact ⟨Vd.1,Vd.2.1,Vd.2.2,aB1⟩
    · exact ⟨Ve.1,Ve.2.1,Ve.2.2,aB2⟩
    · exact ⟨Vf.1,Vf.2.1,Vf.2.2,aB3⟩
    · exact ⟨Vg.1,Vg.2.1,Vg.2.2,aB4⟩
    · exact ⟨Vh.1,Vh.2.1,Vh.2.2,aB5⟩
    · exact ⟨Vi.1,Vi.2.1,Vi.2.2,aB6⟩
    · exact ⟨Vk.1,Vk.2.1,Vk.2.2,aB7⟩
    · exact ⟨Vm.1,Vm.2.1,Vm.2.2,aB8⟩
    · exact ⟨Vq.1,Vq.2.1,Vq.2.2,aB9⟩
    · exact ⟨Vr.1,Vr.2.1,Vr.2.2,aBa⟩
    · exact ⟨Vv.1,Vv.2.1,Vv.2.2,aBb⟩
    · exact ⟨Vw.1,Vw.2.1,Vw.2.2,aBd⟩
    · exact ⟨Vz.1,Vz.2.1,Vz.2.2,aBe⟩
    · exact ⟨VA.1,VA.2.1,VA.2.2,aBf⟩
    · exact ⟨VE.1,VE.2.1,VE.2.2,aBg⟩
    · exact ⟨VF.1,VF.2.1,VF.2.2,aBh⟩
    · exact ⟨VJ.1,VJ.2.1,VJ.2.2,aBi⟩
    · exact ⟨VK.1,VK.2.1,VK.2.2,aBj⟩
    · exact ⟨VN.1,VN.2.1,VN.2.2,aBk⟩
    · exact ⟨VO.1,VO.2.1,VO.2.2,aBl⟩
    · exact ⟨VY.1,VY.2.1,VY.2.2,aBm⟩
    · exact ⟨VZ.1,VZ.2.1,VZ.2.2,aBn⟩
  outer_ok:=XJ
end aY
end
end
end

