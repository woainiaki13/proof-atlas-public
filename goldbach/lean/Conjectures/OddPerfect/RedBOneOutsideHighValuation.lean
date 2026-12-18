import Conjectures.OddPerfect.RedBEulerTopThreeProduct
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.ACFinish
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELGrid1
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreELJoin
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreEmptyFourB
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreOrbit2
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreVFirst
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelK00
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelK11
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelLateCross
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelLateSame
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.EndCases02
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.SideCases18

namespace RedBOneOutsideHighValuationAux.Empty.Grid.ZBand10
open PairBudget Interpolation Packed

def groups : List Rect.Block := [g5,g8,.fixed [(⟨2,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,9⟩),(⟨2,0,3,2,0,0,0,0⟩,⟨0,0,0,0,2,0,0,9⟩),(⟨0,2,1,1,0,0,0,0⟩,⟨2,0,0,0,1,0,0,9⟩),(⟨0,2,3,2,0,0,0,0⟩,⟨2,0,0,0,2,0,0,9⟩)],g7,g6,.fixed Wheel.Cap.rowTwo,g9,.fixed Wheel.Cap.rowOne]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,1⟩,⟨2,0,0,0,0,0,0,0⟩),weak (⟨2,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,2,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,2,0,0,0,0,1,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,7,0,0,0,0⟩,⟨0,2,0,0,2,5,0,25⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,2,0,2⟩),weak (⟨0,0,50,0,0,0,0,0⟩,⟨77,0,0,0,0,0,0,0⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨570,570,0,0,661,1425,0,37317⟩,⟨0,0,2086,2086,0,0,0,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,0,420⟩)::initialRows,p0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part []).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,0,420⟩)::initialRows) p0=true := by
  change (topNode.part []).ok=true
  exact part0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 29000000 in
theorem finish {a b q s α β i T L G j : ℕ} (d : Joint a b q s α β i T L G j)
    (h3 : 3 ∣ q-1) (hl : α ≤ β) (ht : T ≤ L)
    (hc : Wheel.Cap.Claim (params a b q α β i T L))
    (bad : ¬ (q^α)^7*(q^β)^7 ≤ 2^420*a^2*b^2*(q^i)^2*L^5) : False := by
  have u : Context a b q α β i T L 0 2 false 2 := ⟨d.h,d.ds,h3,d.hs,fun _ => d.h1⟩
  have hr : q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1 :=
    pair_cross_roots d.h.pq d.h.hq d.h.hab ((pow_dvd_pow q (min_le_left _ _)).trans d.h.hA)
      ((pow_dvd_pow q (min_le_right _ _)).trans d.h.hB)
  have hr0 : Rect.Ready (params a b q α β i T L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready]))))))))
    · exact supply5 u hl ht hr
    · exact supply8 u hl ht hr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.ob
    · exact supply7 u hl ht hr
    · exact supply6 u hl ht hr
    · exact hc.two
    · exact supply9 u hl ht hr
    · exact hc.one
  have ht0 : Terms (params a b q α β i T L) initialRows := by
    unfold initialRows
    refine rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (by simp [Terms]))))))))))))))
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.h.hab.le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.bigA
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.bigB
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.h.hi
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show 2^2 ≤ L from d.h.hl)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.size
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ b^2*T by rw [← d.equality];exact Nat.le_add_right _ _)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.pow_le_pow_right d.h.pq.pos hl)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using ht
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.v8
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (d.normB le_rfl ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.hx
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.hr
    · exact d.strong
  apply bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close d.hu hr0 ht0 p0 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.ZBand10

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Grid

open PairBudget Outside

private lemma power13 {Y G : ℕ} (hg : 0<G) (hz : 2^60 ≤ 13^3*G)
    (hy : Y^23 ≤ 13^46*G^77) :
    2^5331*Y^13 ≤ (13^3*G)^285 := by
  have hY : Y ≤ (13^3*G)^4 := by
    by_contra! h
    refine (not_le_of_gt (Nat.pow_lt_pow_left h (by decide : 23 ≠ 0))) ?_
    rw [← pow_mul,mul_pow,← pow_mul]
    exact hy.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
      (Nat.pow_le_pow_right hg (by decide)))
  have hz' : 2^5331 ≤ (13^3*G)^233 := by
    exact (Nat.pow_le_pow_right (by decide) (by decide : 5331 ≤ 60*233)).trans
      (by rw [pow_mul];exact Nat.pow_le_pow_left hz _)
  rw [show (285:ℕ)=233+4*13 by decide,pow_add,pow_mul]
  exact Nat.mul_le_mul hz' (Nat.pow_le_pow_left hY 13)

set_option maxHeartbeats 1200000 in
private lemma strongPower {a b q s α β i T L G j : ℕ}
    (d : Budget a b q s α β i L G j)
    (hu : ∀ t, 0 < val (params a b q α β i T L) t)
    (hw : 2^5331*(weight q s)^13 ≤ (q^3*G)^285) :
    cmp (params a b q α β i T L) ⟨570,570,0,0,661,1425,0,37317⟩ ⟨0,0,2086,2086,0,0,0,0⟩ := by
  let P := params a b q α β i T L
  let Q := Wheel.Cap.aux q G 1 1
  have hv : ∀ t, 0 < val Q t := by
    intro t
    have := d.hg
    have hp := d.h.pq.pos
    simp only [Q,Wheel.Cap.aux,val]
    positivity
  have hd : Valid P Q drow := by
    have hm := (lt_of_not_ge d.limit).le
    rw [mul_pow (q^3) G,← pow_mul q 3 7] at hm
    simpa only [Valid,drow,empty,val,P,Q,params,Wheel.Cap.aux,pow_zero,pow_one,one_mul,mul_one,
      show (3:ℕ)*7=21 by decide,mul_comm,mul_left_comm,mul_assoc] using hm
  have hx : Valid P Q ⟨⟨0,0,0,0,13,0,0,5331⟩,⟨0,0,13,13,0,0,0,0⟩,
      empty,⟨855,285,0,0,0,0,0,0⟩⟩ := by
    rw [mul_pow (q^3) G,← pow_mul q 3 285] at hw
    have hm := Nat.mul_le_mul_right ((q^α)^13*(q^β)^13) hw
    simpa only [Valid,empty,P,Q,params,Wheel.Cap.aux,val,pow_zero,one_mul,mul_one,d.hI,mul_pow,
      show (3:ℕ)*285=855 by decide,mul_assoc,mul_comm,mul_left_comm] using hm
  exact ((hx.byNat 7).plus (hd.byNat 285)).accept hu hv rfl

theorem noTwo {a b c q e s α β i T L G j : ℕ}
    (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s) (h3 : 3 ∣ q-1)
    (ds : Interpolation.Setup a b q α β i T L 0 2) (hd : a^2 ∣ row b) : False := by
  have bad := d.bound60 d0 h3
  have ha := d.h.ha
  have hb : 13 ≤ b := by have := odd_lt_add_two ds.oa ds.ob ds.hab;omega
  have haB : a ∣ row b := (dvd_pow_self _ (by decide)).trans hd
  have h1 : a % 3=1 := by
    have heq : sig (b^2) = row b := by
      rw [sig_pp d.h.pb]
      simp [Finset.sum_range_succ,row]
      ring
    have ha3 := (prime_index d.h.pb d.h.pa (by decide)
      (heq.symm ▸ haB : a ∣ sig (b^2))).resolve_left (by omega)
    omega
  have edge : b ∣ row a ∨ a ∣ row b := .inr haB
  have hh := Wheel.primes d0 d edge h3
  have hu : ∀ t, 0 < val (params a b q α β i T L) t := by
    intro t
    have hp := d.h.pq.pos
    have hl : 0 < L := by have := d.h.hl;omega
    have ht : 0 < T := by
      by_contra! ht
      have he := ds.he
      rw [show T=0 by omega,mul_zero] at he
      omega
    simp only [params,val]
    positivity
  have hpower : 2^5331*(weight q s)^13 ≤ (q^3*G)^285 := by
    have hz := d.large60 d0 h3
    rcases hh with rfl|rfl
    · exact power13 d.hg hz (Wheel.cost13 d0 d edge)
    exact Wheel.power61 d0 d edge hz
  have u : Joint a b q s α β i T L G j :=
    ⟨d,ds,hd,h1,hb,Wheel.tight hh d.h.hqa d.h.oa d.h.hA,
      Wheel.tight hh (d.h.hqa.trans d.h.hab) d.h.ob d.h.hB,strongPower d hu hpower⟩
  have hc : Wheel.Cap.Claim (params a b q α β i T L) := by
    rcases hh with rfl|rfl
    · exact Wheel.Cap.claim13 d (Wheel.cost13 d0 d edge) u.hu bad
    exact Wheel.Cap.claim61 d0 d edge (d.large60 d0 h3) u.hu bad
  rcases le_total β α with hl|hl <;> rcases le_total T L with ht|ht
  · exact ZBand00.finish u h3 hl ht hc bad
  · exact ZBand01.finish u h3 hl ht hc bad
  · exact ZBand10.finish u h3 hl ht hc bad
  exact ZBand11.finish u h3 hl ht hc bad

end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridOneUp01
open PairBudget Interpolation Packed

def g379 : OneCert := ⟨[0x69c16e062c340003,0x911b747db1740004,0x20e052bca804003,0x72be675b19a40083,0x1d2fdd8445640002,0x32e4070145a40082,0x39078258f3a40102,0x65fa127462140005,0x52ebea097c44004,0x3975e50978240084,0x236ab92c60c8003,0x97da79aaa404083,0x3e02ac6656a40103,0x1145c903e6a44002,0x16a32e7f55744082,0x16a32e7f55744102,0x1bd7a4d4ae440182,0x41e763e0aa440006,0x74a75a64fa44005,0x36b1336307c0001,0x7bf170899340081,0xc131adb01ec0101,0x990f84109b40181,0x53cf46ea0fc0201,0x11e3fb5865f40085,0x8afc7e93748004,0xfbd2d1b07844084,0x2865457898c003,0x8fb200cf2ac0104,0xa71e36b21348083,0xc6252b9d3344103,0xb91e16828540183,0x190ce3d8e6e40007,0x2931147f2588002,0x2931147f2588082,0x2931147f2588102,0x55d657b6ed44182,0x23b9f4c0d7c4006,0x6237b57ae040202,0x52aa66f0e7c0086,0x55b411db148005,0x41594c093f44001,0x82b298127e44081,0xc40be41bbd44101,0x82b298127e44181,0x41594c093f44201,0x104ecdb23c444085,0xe8f09c38440281,6081347897573380,5497223382565125,0xf1bc14000c8084,0x1f00c5a070744104,6249365674655744,0x429b4b7f4c0080,0x853696fe940100,0x9b6a5ad3ac0180,0x853696fe940200,0x429b4b7f4c0280,6249365674656512,0xfd2dab1ff8c083,0x2f7240ddd980184,0x6cb4677cebc0008,0x3e7644000448103],[1152,769,514,131,4,16512,16385,32768],[1152,769,514,131,16512],[16897,16644,768,49283,388,8,33027],[1152,769,131,16512],[768,49283,388,8,33027],3,3,48,11,12⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v379 : g379.check false 2 true=true := by decide +kernel

def g381 : OneCert := ⟨[0xcebf055540002,4715251010633731,0xfe6b68c240082,0x4cdfc28444002,0xc994c57bc0004,0x3f131a16c0001,0x8faf21f2c0081,0xa92c96f2c0101,0x778eababc0083,0x8a7de50944003,0x740d78b6c0005,0xc1680a0c40102,0x7408d179c4082,368912026828932,0x6a197cdc40181,2199235624962,0x696d435f44004,966795412111366,0x3938097b44001,0x5cefbed5c4081,0x5cefbed5c4101,0xcb00ad940103,0xf32c646c0000,595273442918528,923174896926976,716332373639552,388430919631360,0x8ba38f0844083,473629209395333,827095145775490,0xbdb83dc8003,753070783610885,353595947220999,0x6a032615c4102,345359049556228,448425992913409,0xecfa0c2c8082,622550992044164,0xddfb31980086,628350857789825,0xe64b83b80183,60529465623168,28428078972932,0xc883755c4006,71381375025153,71381375025281,71381375025409,0x6dd95f3c0008,0x453b0ab744103,45958054805765,0x816317744000,284525190201472,426787785163008,284525190201728,0x816317744200],[896,641,514,259,132,5,16512,16385,32768],[896,641,259,16512],[387,640,32772,16390,33025,8,16643,261,16896],[896,641,259,16512],[640,32772,33025,8,261,16896],2,2,37,10,9⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v381 : g381.check false 2 true=true := by decide +kernel

def g411 : OneCert := ⟨[7549859135491,2857488891907,0xb1b77cc0004,5078868295811,1321322414082,1473814724738,1473814724866,775932903427,3039492849668,1391289712771,0x99b63d40005,1596343992322,1941916893314,2667527291138,5647022424196,2614670655747,152492573058,641967357956,1361194549379,2064867147781,629857353730,1337164333186,2274957754626,183019782276,6382705967110,5567838175491,3477947547781,1168745185666,2447623586052,223841370113,490313367681,756785365249,575575179649,309103182337,122161463683,324011327493,821522890884,915046416390,1574937329923,11790467205,2185479061511,1645100695938,2977232077060,1467385905286,311901323265,797492674689,1283084026113,1144873320833,659281969665,2111886868867,1242771489029,823172284930,67230761348,42631185025,91995537414,281851232389,213498216455,696170873092,217729482886,492934266888,236855525763,0xee37144105,163751133319,937793716738,115510362500,432962535686,173690618497,640150159875,12300059013,85940535296,257821016192,515641737472,601581977984,515641737728,257821016704,85940536064,97561887362],[770,259,4,16896,16385,32768],[770,259,4,16896,16385],[389,33536,17026],[770,259,4,16896,16385],[389,33536,17026],2,3,28,10,7⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v411 : g411.check false 2 true=true := by decide +kernel

def groups : List Rect.Block := [g361.block,.fixed [(⟨1,0,2,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),(⟨0,0,2,0,0,0,0,0⟩,⟨3,0,0,0,0,1,0,3⟩),(⟨0,0,0,0,1,0,0,0⟩,⟨3,0,0,0,0,1,0,3⟩)],.fixed Wheel.Cap.rowOne,g326.block,g372.block,g417.block,g400.block,g393.block,g416.block,g382.block,g349.block,g352.block,g415.block,g402.block,g365.block,g351.block,g413.block,g350.block,g325.block,g425.block,g377.block,g379.block,g381.block,g411.block,g366.block,g378.block,g337.block,g330.block,g339.block,g406.block,g369.block,g306.block,g392.block,g317.block,g424.block,g309.block,g353.block,g388.block,g316.block,g373.block,g348.block,g421.block,g342.block,g327.block,g360.block,g307.block,g357.block,g418.block,g332.block,g356.block,g409.block,.fixed Wheel.Cap.rowTwo,g346.block,g354.block,g386.block,g396.block,g315.block,g321.block,g380.block,g374.block,g284.block,g398.block,g412.block,g322.block,g285.block,g311.block,g405.block,g292.block,g368.block,g308.block,g395.block,g399.block,g420.block,g312.block,g423.block,g401.block,g294.block,g403.block,g384.block,g323.block,g363.block,g367.block,g282.block,g408.block,g397.block,g291.block,g320.block,g390.block,g304.block,g362.block,g376.block,g370.block,g358.block,g341.block,g301.block,g419.block,g426.block,g324.block,g429.block,g344.block,g303.block,g404.block,g391.block,g340.block,g286.block,g430.block,g300.block,g338.block,.fixed ((Coupled.Deep.pair (Coupled.xDeep false) (Coupled.ySplit 1 3 45 1)).map Coupled.project),g318.block,g394.block,g287.block,g329.block,g385.block,g364.block,g387.block,g290.block,g305.block,g310.block,g359.block,g289.block,g345.block,g296.block,g355.block,.fixed [(⟨2,0,3,0,0,0,0,0⟩,⟨0,0,0,0,2,0,0,4⟩),(⟨0,0,3,0,0,0,0,0⟩,⟨4,0,0,0,0,2,0,8⟩),(⟨0,0,0,0,2,0,0,0⟩,⟨4,0,1,0,0,2,0,8⟩)],g293.block,.fixed ((Coupled.Deep.pair (Coupled.xDeep false) (Coupled.ySide 1 3 45)).map Coupled.project),g375.block,g414.block,g334.block,g288.block,g428.block,g431.block,g283.block,g336.block,g313.block,g328.block,g407.block,g343.block,g319.block,g383.block,g371.block,g302.block,g335.block,g422.block,g427.block,g295.block,g297.block,g299.block]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨1,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨1,2,0,0,0,0,1,0⟩),weak (⟨1,2,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,1,0,0,0,1,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,0,7,0,0,0,0⟩,⟨0,2,0,0,2,5,0,25⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,1,0,0,0,0,0,2⟩),weak (⟨0,0,50,0,0,0,0,0⟩,⟨77,0,0,0,0,0,0,0⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨570,570,0,0,661,1425,0,37317⟩,⟨0,0,2086,2086,0,0,0,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,0,420⟩)::initialRows,p7⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part [false,false,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part1 : (topNode.part [false,true,false,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part2 : (topNode.part [false,false,false,true,true,false,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part3 : (topNode.part [true,false,false,true,true,false,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part4 : (topNode.part [true,false,true,true,false,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part5 : (topNode.part [false,true,true,true,false,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part6 : (topNode.part [false,true,true,true,true,false,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part7 : (topNode.part [true,true,true,true,true,false,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part8 : (topNode.part [true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part9 : (topNode.part [true,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part10 : (topNode.part [true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part11 : (topNode.part [false,false,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part12 : (topNode.part [false,false,true,false,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part13 : (topNode.part [true,false,true,false,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part14 : (topNode.part [true,true,false,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part15 : (topNode.part [false,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part16 : (topNode.part [true,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part17 : (topNode.part [true,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,0,420⟩)::initialRows) p7=true := by
  change (topNode.part []).ok=true
  exact (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part0 (Rect.Branch.merge part1 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part2 part3) part4) (Rect.Branch.merge part5 (Rect.Branch.merge part6 part7))))) part8) part9) part10) (Rect.Branch.merge (Rect.Branch.merge part11 (Rect.Branch.merge (Rect.Branch.merge part12 part13) part14)) (Rect.Branch.merge (Rect.Branch.merge part15 part16) part17)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem finish {a b q α β i T L : ℕ} (u : Single a b q α β i T L)
    (hl : β ≤ α) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1))
    (fo : ForceOne a b q α β i L)
    (hdp : Coupled.Deep.Available (params a b q α β i T L) 1)
    (gate : Wheel.Cap.Claim (params a b q α β i T L))
    (bad : ¬ (q^α)^7*(q^β)^7 ≤ 2^420*a^2*b^2*(q^i)^2*L^5) : False := by
  have ha := u.largeA
  have hb : 13 ≤ b := ha.trans u.h.hab.le
  obtain ⟨U,d⟩ := u.side
  have hr0 : Rect.Ready (params a b q α β i T L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g361 v361
    · have hh := (d.shift 2 (by decide)).1
      simp only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul] at hh ⊢
      rcases hh with h|h|h
      · left
        linarith only [h]
      · right;left
        apply Nat.le_of_mul_le_mul_left _ u.h.pa.pos
        linarith only [h]
      · right;right
        apply Nat.le_of_mul_le_mul_left _ u.h.pa.pos
        linarith only [h]
    · exact gate.one
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g326 v326
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g372 v372
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g417 v417
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g400 v400
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g393 v393
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g416 v416
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g382 v382
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g349 v349
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g352 v352
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g415 v415
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g402 v402
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g365 v365
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g351 v351
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g413 v413
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g350 v350
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g325 v325
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g425 v425
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g377 v377
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g379 v379
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g381 v381
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g411 v411
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g366 v366
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g378 v378
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g337 v337
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g330 v330
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g339 v339
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g406 v406
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g369 v369
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g306 v306
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g392 v392
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g317 v317
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g424 v424
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g309 v309
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g353 v353
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g388 v388
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g316 v316
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g373 v373
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g348 v348
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g421 v421
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g342 v342
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g327 v327
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g360 v360
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g307 v307
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g357 v357
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g418 v418
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g332 v332
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g356 v356
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g409 v409
    · exact gate.two
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g346 v346
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g354 v354
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g386 v386
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g396 v396
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g315 v315
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g321 v321
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g380 v380
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g374 v374
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g284 v284
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g398 v398
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g412 v412
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g322 v322
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g285 v285
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g311 v311
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g405 v405
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g292 v292
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g368 v368
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g308 v308
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g395 v395
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g399 v399
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g420 v420
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g312 v312
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g423 v423
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g401 v401
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g294 v294
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g403 v403
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g384 v384
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g323 v323
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g363 v363
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g367 v367
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g282 v282
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g408 v408
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g397 v397
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g291 v291
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g320 v320
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g390 v390
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g304 v304
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g362 v362
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g376 v376
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g370 v370
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g358 v358
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g341 v341
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g301 v301
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g419 v419
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g426 v426
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g324 v324
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g429 v429
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g344 v344
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g303 v303
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g404 v404
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g391 v391
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g340 v340
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g286 v286
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g430 v430
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g300 v300
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g338 v338
    · exact (hdp.get (.extra (fun w => w.deep_gate false)) (.split 3 45 1 (by decide) (by decide)) (by decide +kernel))
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g318 v318
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g394 v394
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g287 v287
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g329 v329
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g385 v385
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g364 v364
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g387 v387
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g290 v290
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g305 v305
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g310 v310
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g359 v359
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g289 v289
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g345 v345
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g296 v296
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g355 v355
    · have hh := (d.shift 2 (by decide)).2
      simp only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul] at hh ⊢
      rcases hh with h|h|h
      · left
        apply Nat.le_of_mul_le_mul_left _ (pow_pos u.h.pq.pos α)
        linarith only [h]
      · right;left
        apply Nat.le_of_mul_le_mul_left _ (pow_pos u.h.pa.pos 4)
        apply Nat.le_of_mul_le_mul_left _ (pow_pos u.h.pq.pos α)
        linarith only [h]
      · right;right
        apply Nat.le_of_mul_le_mul_left _ (pow_pos u.h.pa.pos 4)
        linarith only [h]
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g293 v293
    · exact (hdp.get (.extra (fun w => w.deep_gate false)) (.side 3 45 (by decide)) (by decide +kernel))
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g375 v375
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g414 v414
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g334 v334
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g288 v288
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g428 v428
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g431 v431
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g283 v283
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g336 v336
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g313 v313
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g328 v328
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g407 v407
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g343 v343
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g319 v319
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g383 v383
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g371 v371
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g302 v302
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g335 v335
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g422 v422
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g427 v427
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g295 v295
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g297 v297
    · exact OneCert.useCert (lo:=false) (up:=true) u hl ht hr g299 v299
  have ht0 : Terms (params a b q α β i T L) initialRows := by
    unfold initialRows
    refine rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (by simp [Terms])))))))))))))))))))
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hab.le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hA).trans (row_bound (by omega)).le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.fullB
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hi
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ a^1*b^2*T by rw [← u.ds.he];omega)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.upper
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show 2^2 ≤ L from u.h.hl)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show 2^3 ≤ a by omega)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show 2^2 ≤ T from u.ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show 2^4*a^2*L ≤ q^i from u.h.hla)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hlb.le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.pow_le_pow_right u.h.pq.pos hl)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using ht
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareB.basic
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.smallB hl
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using fo.a50
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using fo.b50
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using fo.l3
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using fo.cost
  apply bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p7 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.GridOneUp01

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61021
open PairBudget Interpolation Packed

def groups : List Rect.Block := [g131.block,g50.block,.fixed Extension.row_gu,g88.block,g271.block,g250.block,g98.block,g240.block,g211.block,g113.block,g300.block,g140.block,g119.block,g226.block,g135.block,g26.block,.fixed Extension.row_guLink,g317.block,g320.block,g143.block,g108.block,g158.block,g19.block,g129.block,g236.block,g192.block,g224.block,g170.block,g169.block,.fixed Wheel.row13,.fixed Extension.row_gum,g207.block,.fixed Extension.row_sq3,g215.block,g213.block,g209.block,g196.block,g239.block,g173.block,.fixed Extension.row_gm,g307.block,g121.block,g180.block,g302.block,g92.block,g74.block,g205.block,g60.block,g244.block,g318.block,g132.block,g45.block,g323.block,g200.block,g286.block,g309.block,g150.block,g281.block,g89.block,g303.block,.fixed Wheel.row16,g145.block,g78.block,g156.block,.fixed Extension.row_strong,g179.block,g49.block,g299.block,g151.block,g115.block,g321.block,g172.block,g253.block,g190.block,g109.block,g203.block,g176.block,.fixed Extension.row_sq,g185.block,g248.block,g214.block,g171.block,g335.block,g22.block,g290.block,g164.block,g230.block,g154.block,g191.block,g147.block,g80.block,g21.block,g68.block,g305.block,g168.block,.fixed norm61,g325.block,g329.block,g332.block,g124.block,g216.block,g175.block,g333.block,g330.block,g247.block,g160.block,.fixed Extension.row_tur,g174.block,g235.block,g101.block,g324.block,g328.block,g297.block,g81.block,g111.block,g268.block,g275.block,g327.block,g55.block,g54.block,g159.block,g208.block,g295.block,g223.block,g202.block,g273.block,g166.block,g195.block,g75.block,.fixed Wheel.row12,g316.block,g219.block,g95.block,g149.block,g177.block,g163.block,g234.block,g284.block,g283.block,g79.block,g288.block,g249.block,g36.block,g298.block,g65.block,g118.block,g322.block,g246.block,g41.block,g238.block,g212.block,g201.block,g331.block,g29.block,g27.block,g314.block,g312.block,.fixed Wheel.row15,.fixed [(⟨1,0,2,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,2⟩),(⟨0,0,2,1,0,0,0,0⟩,⟨2,0,0,0,0,1,0,5⟩)],g184.block,g227.block,g225.block,g231.block,g267.block,g217.block,g237.block,g71.block,g294.block,g291.block,g308.block,g204.block,g206.block,g274.block,g218.block,g289.block]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,1,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,2,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,3,0,0,0,0⟩),weak (⟨2,1,0,0,0,1,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨2,1,1,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨0,0,0,0,0,0,0,250⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,13,0,0,5331⟩,⟨0,0,13,13,0,0,285,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows,p17⟩

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61021

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61021
open PairBudget Interpolation Packed


set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part [false,false,false]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part1 : (topNode.part [false,false,true,false,false]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part2 : (topNode.part [false,false,true,false,true,false,false]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part3 : (topNode.part [true,false,true,false,true,false,false]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part4 : (topNode.part [true,true,false,true,false,false]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part5 : (topNode.part [true,true,false,false]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part6 : (topNode.part [true,false]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part7 : (topNode.part [false,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part8 : (topNode.part [false,false,false,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part9 : (topNode.part [false,true,false,false,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part10 : (topNode.part [false,false,false,true,true,false,false,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part11 : (topNode.part [true,false,false,true,true,false,false,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part12 : (topNode.part [true,false,true,true,false,false,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part13 : (topNode.part [true,true,true,false,false,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part14 : (topNode.part [true,false,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part15 : (topNode.part [false,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part16 : (topNode.part [false,false,false,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part17 : (topNode.part [false,true,false,false,true,true,false,false,true,true]).ok=true := by decide +kernel

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61021

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61021
open PairBudget Interpolation Packed


set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part18 : (topNode.part [true,true,false,false,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part19 : (topNode.part [true,false,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part20 : (topNode.part [false,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part21 : (topNode.part [false,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part22 : (topNode.part [false,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part23 : (topNode.part [false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part24 : (topNode.part [true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part25 : (topNode.part [true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part26 : (topNode.part [true,false,false,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part27 : (topNode.part [false,true,false,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part28 : (topNode.part [false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part29 : (topNode.part [false,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part30 : (topNode.part [true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61021

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61021
open PairBudget Interpolation Packed


set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part31 : (topNode.part [true,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part32 : (topNode.part [true,false,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part33 : (topNode.part [false,true,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part34 : (topNode.part [false,true,true,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part35 : (topNode.part [false,false,true,true,true,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part36 : (topNode.part [true,false,true,true,true,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part37 : (topNode.part [true,true,true,true,false,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part38 : (topNode.part [false,true,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part39 : (topNode.part [true,true,true,true,true,true,true,true,false,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part40 : (topNode.part [true,false,true,true]).ok=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part41 : (topNode.part [true,true,true]).ok=true := by decide +kernel

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61021

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61021
open PairBudget Interpolation Packed

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows) p17=true := by
  change (topNode.part []).ok=true
  exact (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part0 (Rect.Branch.merge (Rect.Branch.merge part1 (Rect.Branch.merge (Rect.Branch.merge part2 part3) part4)) part5)) part6) (Rect.Branch.merge part7 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part8 (Rect.Branch.merge part9 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part10 part11) part12) part13))) part14) (Rect.Branch.merge part15 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part16 (Rect.Branch.merge part17 part18)) part19) (Rect.Branch.merge part20 (Rect.Branch.merge part21 (Rect.Branch.merge part22 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part23 part24) part25) part26) (Rect.Branch.merge part27 (Rect.Branch.merge (Rect.Branch.merge part28 (Rect.Branch.merge part29 part30)) part31))) part32) (Rect.Branch.merge part33 (Rect.Branch.merge part34 (Rect.Branch.merge (Rect.Branch.merge part35 part36) part37)))) (Rect.Branch.merge part38 part39)))))))) part40) part41)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem finish {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a)
    (hK : 2*β ≤ i) (hB : i ≤ 3*β) (hl : 2^5 ≤ L)
    (hp : Premium (params a b q α β i H L)) (hx : Extra (params a b q α β i H L))
    (h250 : 2^250 ≤ H) : False := by
  have hrow : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1) := .inl ⟨rfl,hr⟩
  have hr0 : Rect.Ready (params a b q α β i H L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact LateRow.supply u ht hrow c131
    · exact LateRow.supply u ht hrow c50
    · exact hx.gu
    · exact LateRow.supply u ht hrow c88
    · exact LateRow.supply u ht hrow c271
    · exact LateRow.supply u ht hrow c250
    · exact LateRow.supply u ht hrow c98
    · exact LateRow.supply u ht hrow c240
    · exact LateRow.supply u ht hrow c211
    · exact LateRow.supply u ht hrow c113
    · exact LateRow.supply u ht hrow c300
    · exact LateRow.supply u ht hrow c140
    · exact LateRow.supply u ht hrow c119
    · exact LateRow.supply u ht hrow c226
    · exact LateRow.supply u ht hrow c135
    · exact LateRow.supply u ht hrow c26
    · exact hx.guLink
    · exact LateRow.supply u ht hrow c317
    · exact LateRow.supply u ht hrow c320
    · exact LateRow.supply u ht hrow c143
    · exact LateRow.supply u ht hrow c108
    · exact LateRow.supply u ht hrow c158
    · exact LateRow.supply u ht hrow c19
    · exact LateRow.supply u ht hrow c129
    · exact LateRow.supply u ht hrow c236
    · exact LateRow.supply u ht hrow c192
    · exact LateRow.supply u ht hrow c224
    · exact LateRow.supply u ht hrow c170
    · exact LateRow.supply u ht hrow c169
    · exact hp.p13
    · exact hx.gum
    · exact LateRow.supply u ht hrow c207
    · exact hx.sq3
    · exact LateRow.supply u ht hrow c215
    · exact LateRow.supply u ht hrow c213
    · exact LateRow.supply u ht hrow c209
    · exact LateRow.supply u ht hrow c196
    · exact LateRow.supply u ht hrow c239
    · exact LateRow.supply u ht hrow c173
    · exact hx.gm
    · exact LateRow.supply u ht hrow c307
    · exact LateRow.supply u ht hrow c121
    · exact LateRow.supply u ht hrow c180
    · exact LateRow.supply u ht hrow c302
    · exact LateRow.supply u ht hrow c92
    · exact LateRow.supply u ht hrow c74
    · exact LateRow.supply u ht hrow c205
    · exact LateRow.supply u ht hrow c60
    · exact LateRow.supply u ht hrow c244
    · exact LateRow.supply u ht hrow c318
    · exact LateRow.supply u ht hrow c132
    · exact LateRow.supply u ht hrow c45
    · exact LateRow.supply u ht hrow c323
    · exact LateRow.supply u ht hrow c200
    · exact LateRow.supply u ht hrow c286
    · exact LateRow.supply u ht hrow c309
    · exact LateRow.supply u ht hrow c150
    · exact LateRow.supply u ht hrow c281
    · exact LateRow.supply u ht hrow c89
    · exact LateRow.supply u ht hrow c303
    · exact hp.p16
    · exact LateRow.supply u ht hrow c145
    · exact LateRow.supply u ht hrow c78
    · exact LateRow.supply u ht hrow c156
    · exact hx.strong
    · exact LateRow.supply u ht hrow c179
    · exact LateRow.supply u ht hrow c49
    · exact LateRow.supply u ht hrow c299
    · exact LateRow.supply u ht hrow c151
    · exact LateRow.supply u ht hrow c115
    · exact LateRow.supply u ht hrow c321
    · exact LateRow.supply u ht hrow c172
    · exact LateRow.supply u ht hrow c253
    · exact LateRow.supply u ht hrow c190
    · exact LateRow.supply u ht hrow c109
    · exact LateRow.supply u ht hrow c203
    · exact LateRow.supply u ht hrow c176
    · exact hx.sq
    · exact LateRow.supply u ht hrow c185
    · exact LateRow.supply u ht hrow c248
    · exact LateRow.supply u ht hrow c214
    · exact LateRow.supply u ht hrow c171
    · exact LateRow.supply u ht hrow c335
    · exact LateRow.supply u ht hrow c22
    · exact LateRow.supply u ht hrow c290
    · exact LateRow.supply u ht hrow c164
    · exact LateRow.supply u ht hrow c230
    · exact LateRow.supply u ht hrow c154
    · exact LateRow.supply u ht hrow c191
    · exact LateRow.supply u ht hrow c147
    · exact LateRow.supply u ht hrow c80
    · exact LateRow.supply u ht hrow c21
    · exact LateRow.supply u ht hrow c68
    · exact LateRow.supply u ht hrow c305
    · exact LateRow.supply u ht hrow c168
    · exact hp.norm
    · exact LateRow.supply u ht hrow c325
    · exact LateRow.supply u ht hrow c329
    · exact LateRow.supply u ht hrow c332
    · exact LateRow.supply u ht hrow c124
    · exact LateRow.supply u ht hrow c216
    · exact LateRow.supply u ht hrow c175
    · exact LateRow.supply u ht hrow c333
    · exact LateRow.supply u ht hrow c330
    · exact LateRow.supply u ht hrow c247
    · exact LateRow.supply u ht hrow c160
    · exact hx.tur
    · exact LateRow.supply u ht hrow c174
    · exact LateRow.supply u ht hrow c235
    · exact LateRow.supply u ht hrow c101
    · exact LateRow.supply u ht hrow c324
    · exact LateRow.supply u ht hrow c328
    · exact LateRow.supply u ht hrow c297
    · exact LateRow.supply u ht hrow c81
    · exact LateRow.supply u ht hrow c111
    · exact LateRow.supply u ht hrow c268
    · exact LateRow.supply u ht hrow c275
    · exact LateRow.supply u ht hrow c327
    · exact LateRow.supply u ht hrow c55
    · exact LateRow.supply u ht hrow c54
    · exact LateRow.supply u ht hrow c159
    · exact LateRow.supply u ht hrow c208
    · exact LateRow.supply u ht hrow c295
    · exact LateRow.supply u ht hrow c223
    · exact LateRow.supply u ht hrow c202
    · exact LateRow.supply u ht hrow c273
    · exact LateRow.supply u ht hrow c166
    · exact LateRow.supply u ht hrow c195
    · exact LateRow.supply u ht hrow c75
    · exact hp.p12
    · exact LateRow.supply u ht hrow c316
    · exact LateRow.supply u ht hrow c219
    · exact LateRow.supply u ht hrow c95
    · exact LateRow.supply u ht hrow c149
    · exact LateRow.supply u ht hrow c177
    · exact LateRow.supply u ht hrow c163
    · exact LateRow.supply u ht hrow c234
    · exact LateRow.supply u ht hrow c284
    · exact LateRow.supply u ht hrow c283
    · exact LateRow.supply u ht hrow c79
    · exact LateRow.supply u ht hrow c288
    · exact LateRow.supply u ht hrow c249
    · exact LateRow.supply u ht hrow c36
    · exact LateRow.supply u ht hrow c298
    · exact LateRow.supply u ht hrow c65
    · exact LateRow.supply u ht hrow c118
    · exact LateRow.supply u ht hrow c322
    · exact LateRow.supply u ht hrow c246
    · exact LateRow.supply u ht hrow c41
    · exact LateRow.supply u ht hrow c238
    · exact LateRow.supply u ht hrow c212
    · exact LateRow.supply u ht hrow c201
    · exact LateRow.supply u ht hrow c331
    · exact LateRow.supply u ht hrow c29
    · exact LateRow.supply u ht hrow c27
    · exact LateRow.supply u ht hrow c314
    · exact LateRow.supply u ht hrow c312
    · exact hp.p15
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.G2
    · exact LateRow.supply u ht hrow c184
    · exact LateRow.supply u ht hrow c227
    · exact LateRow.supply u ht hrow c225
    · exact LateRow.supply u ht hrow c231
    · exact LateRow.supply u ht hrow c267
    · exact LateRow.supply u ht hrow c217
    · exact LateRow.supply u ht hrow c237
    · exact LateRow.supply u ht hrow c71
    · exact LateRow.supply u ht hrow c294
    · exact LateRow.supply u ht hrow c291
    · exact LateRow.supply u ht hrow c308
    · exact LateRow.supply u ht hrow c204
    · exact LateRow.supply u ht hrow c206
    · exact LateRow.supply u ht hrow c274
    · exact LateRow.supply u ht hrow c218
    · exact LateRow.supply u ht hrow c289
  have ht0 : Terms (params a b q α β i H L) initialRows := by
    unfold initialRows
    refine rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (by simp [Terms]))))))))))))))))))
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.ctx.h.hab.le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.xa
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.xb
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.rb
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.xr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.yr
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.il
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.ctx.h.hl
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using (show 8 ≤ a by have := u.ctx.h.ha;omega)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.st.it
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show (q^β)^2 ≤ q^i by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.ctx.h.pq.pos hK)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ (q^β)^3 by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.ctx.h.pq.pos hB)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.up ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.sameUp ht hr)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h250
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.tight
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hl
    · exact hp.pcost
  apply u.bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p17 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61021

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
namespace Empty.Grid
variable {a b c q e s α β i T L G j : ℕ}

private theorem singleDataUp (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (ds : Interpolation.Setup a b q α β i T L 1 2) (hd : a ∣ row b)
    : Single a b q α β i T L := by
  have h1 : a % 3=1 := by
    have heq : sig (b^2) = row b := by
      rw [sig_pp d.h.pb]
      simp [Finset.sum_range_succ,row]
      ring
    have ha := d.h.ha
    have ha3 := (prime_index d.h.pb d.h.pa (by decide)
      (heq.symm ▸ hd : a ∣ sig (b^2))).resolve_left (by omega)
    omega
  exact ⟨⟨d.h,ds,h3,by simpa using hd,fun _ => h1⟩,d.bound d0 h3⟩

theorem noOne (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (ds : Interpolation.Setup a b q α β i T L 1 2) (hd : a ∣ row b) :
    False := by
  have u := singleDataUp d d0 h3 ds hd
  have bad := d.bound60 d0 h3
  have fo := force_one d d0 h3 hd
  have hr := pair_cross_roots d.h.pq d.h.hq d.h.hab
    ((pow_dvd_pow q (min_le_left α β)).trans d.h.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans d.h.hB)
  rcases le_total T L with ht|ht
  · rcases le_total α β with hl|hl
    · rcases hr with hr|hr
      · exact GridOneLow10.finish u hl ht (.inl ⟨rfl,hr⟩) fo d bad
      exact GridOneLow11.finish u hl ht (.inr ⟨rfl,hr⟩) fo d bad
    rcases hr with hr|hr
    · exact GridOneLow00.finish u hl ht (.inl ⟨rfl,hr⟩) fo d bad
    exact GridOneLow01.finish u hl ht (.inr ⟨rfl,hr⟩) fo d bad
  have hdp := Coupled.Deep.obtain_deep d d0 h3 (z:=1) (by decide) (by simpa using hd) ds
  have gate : Wheel.Cap.Claim (params a b q α β i T L) := by
    rcases Wheel.primes d0 d (.inr hd) h3 with rfl|rfl
    · exact Wheel.Cap.claim13 d (Wheel.cost13 d0 d (.inr hd)) u.hu bad
    exact Wheel.Cap.claim61 d0 d (.inr hd) (d.large60 d0 h3) u.hu bad
  rcases le_total α β with hl|hl
  · rcases hr with hr|hr
    · exact GridOneUp10.finish u hl ht (.inl ⟨rfl,hr⟩) fo hdp gate bad
    exact GridOneUp11.finish u hl ht (.inr ⟨rfl,hr⟩) fo hdp gate bad
  rcases hr with hr|hr
  · exact GridOneUp00.finish u hl ht (.inl ⟨rfl,hr⟩) fo hdp gate bad
  exact GridOneUp01.finish u hl ht (.inr ⟨rfl,hr⟩) fo hdp gate bad

end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux Interpolation PairBudget
namespace Empty.Grid

variable {a b c q e s α β i T L G j : ℕ}

lemma noReturn (d : Budget a b q s α β i L G j)
    (d0 : Data a b c q e s) (h3 : 3 ∣ q-1) (ds : Setup a b q α β i T L 2 1)
    (hf : b ∣ row a) : False := by
  have hl := lt_of_not_ge (d.h.small_return hf)
  have hi := lt_of_not_ge (d.h.four hf hl.le)
  have h2 := two_lt d d0 h3 ds hf hl.le
  have hh := Wheel.primes d0 d (.inl hf) h3
  have hr := pair_cross_roots d.h.pq d.h.hq d.h.hab
    ((pow_dvd_pow q (min_le_left α β)).trans d.h.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans d.h.hB)
  have u := later d0 d hf hl.le ds hh h3
  rcases hh with rfl|rfl
  · have hp := budget13 d0 d hf
    have hL : 2^3 ≤ L := by have := d.h.hLq;omega
    rcases le_total T L with ht|ht <;> rcases hr with hr|hr
    · exact Late13020.finish u ht hr h2.le hi.le hL hp
    · exact Late13120.finish u ht hr h2.le hi.le hL hp
    · exact Late13021.finish u ht hr h2.le hi.le hL hp
    exact Late13121.finish u ht hr h2.le hi.le hL hp
  have hp := premium d0 d hf hl.le ds
  have hL : 2^5 ≤ L := by have := d.h.hLq;omega
  rcases le_or_gt i (3*β) with hK|hK
  · rcases le_or_gt T L with ht|ht
    · rcases hr with hr|hr
      · exact Late61020.finish u ht hr h2.le hK hL hp
      exact Late61120.finish u ht hr h2.le hK hL hp
    have hx := wheelExtra d0 d hf ds
    have h250 := d.large250 d0 (.inl hf)
    rcases hr with hr|hr
    · exact Late61021.finish u ht.le hr h2.le hK hL hp hx h250
    exact Late61121.finish u ht.le hr h2.le hK hL hp hx h250
  rcases le_total T L with ht|ht <;> rcases hr with hr|hr
  · exact Late61030.finish u ht hr hK.le hi.le hL hp
  · exact Late61130.finish u ht hr hK.le hi.le hL hp
  · exact Late61031.finish u ht hr hK.le hi.le hL hp
  exact Late61131.finish u ht hr hK.le hi.le hL hp

end Empty.Grid
end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid

variable {a b c q e s α β i T L G j : ℕ}

theorem narrow (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (ds : Interpolation.Setup a b q α β i T L 2 2) :
    L < T ∧ α < β := by
  have u : Strict a b q α β i T L :=
    ⟨⟨d.h,ds,h3,by simp,by simp⟩,d.bound d0 h3⟩
  have hr := pair_cross_roots d.h.pq d.h.hq d.h.hab
    ((pow_dvd_pow q (min_le_left α β)).trans d.h.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans d.h.hB)
  have hu : L < T := by
    by_contra! ht
    rcases le_total β α with hl|hl
    · rcases hr with hr|hr
      · exact GridDown00.finish u hl ht (.inl ⟨rfl,hr⟩)
      exact GridDown01.finish u hl ht (.inr ⟨rfl,hr⟩)
    rcases hr with hr|hr
    · exact SlimDown10.finish u hl ht (.inl ⟨rfl,hr⟩)
    exact SlimDown11.finish u hl ht (.inr ⟨rfl,hr⟩)
  refine ⟨hu,?_⟩
  by_contra! hl
  have h := Outside.obtain_all d d0 h3 (z:=0) (by decide) (by simp) ds
  rcases hr with hr|hr
  · exact SlimUp00.finish u hl hu.le (.inl ⟨rfl,hr⟩) (h false) (h true)
  exact GridUp01.finish u hl hu.le (.inr ⟨rfl,hr⟩) (h false) (h true)

end Empty.Grid

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridEdge01
open PairBudget Interpolation

structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩
  v5 : cmp u ⟨2,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v12 : cmp u ⟨0,0,0,0,0,1,0,0⟩ ⟨0,0,0,0,0,0,1,0⟩
  v14 : cmp u ⟨0,0,0,7,0,0,0,0⟩ ⟨0,2,0,0,2,5,0,25⟩
  v15 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,2⟩
  v17 : cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,0,0,2,0,0,0,0⟩
  c37 : cmp u ⟨0,1,0,2,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,4⟩ ∨
    cmp u ⟨0,0,0,2,0,0,0,0⟩ ⟨0,2,0,0,0,1,0,3⟩ ∨
    cmp u ⟨0,0,0,0,1,0,0,0⟩ ⟨0,2,0,0,0,1,0,3⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma conclude {u : Exp} (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  rcases f.c37 with t0|t0|t0
  · exact e5 f.hu 0 1 f.v1 1 f.v14 6 f.v15 6 f.v17 6 t0 rfl
  · exact e6 f.hu 0 7 f.v1 6 f.v5 6 f.v12 1 f.v14 6 f.v17 6 t0 rfl
  · exact e5 f.hu 0 7 f.v1 6 f.v5 6 f.v12 1 f.v14 6 t0 rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem finish {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hI : i ≤ 2*β) : False := by
  have ha := u.largeA
  have hb : 13 ≤ b := ha.trans u.h.hab.le
  apply u.goal
  apply conclude
  refine Facts.mk u.hu ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hA).trans (row_bound (by omega)).le
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.upper
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using ht
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareB.basic
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.smallA hl
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ (q^β)^2 by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.h.pq.pos hI)
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareB.peak (k:=2) (by decide) (by decide)

end RedBOneOutsideHighValuationAux.Empty.Grid.GridEdge01

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridEdge05
open PairBudget Interpolation

private def f99 : List Term := [⟨0,0,0,4⟩,⟨1,0,0,6⟩,⟨2,0,0,3⟩,⟨1,1,0,2⟩,⟨3,0,0,2⟩,⟨0,0,1,1⟩]

abbrev group99 (u : Exp) : Prop :=
  options u (rows [⟨2,0,0⟩] [⟨0,0,1⟩,⟨1,1,0⟩,⟨3,0,0⟩] false 1 0 5)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply99 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
 :
    group99 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=true) hl f99
    [⟨0,2,0⟩,⟨1,1,0⟩,⟨2,0,0⟩,⟨0,0,1⟩] [⟨2,0,0⟩] [⟨0,0,1⟩,⟨1,1,0⟩,⟨3,0,0⟩]
    1 0 5 5 3 (by decide +kernel)

private def f100 : List Term := [⟨0,0,0,-528⟩,⟨1,0,0,-1041⟩,⟨0,1,0,-111⟩,⟨2,0,0,-636⟩,⟨1,1,0,-696⟩,⟨0,2,0,84⟩,⟨0,0,1,80⟩,⟨3,0,0,-415⟩,⟨2,1,0,-525⟩,⟨1,2,0,-45⟩,⟨0,3,0,25⟩,⟨1,0,1,51⟩,⟨4,0,0,-160⟩,⟨0,1,1,141⟩,⟨3,1,0,-132⟩,⟨2,2,0,-198⟩,⟨1,3,0,58⟩,⟨2,0,1,30⟩,⟨5,0,0,-33⟩,⟨1,1,1,258⟩,⟨4,1,0,-95⟩]

abbrev group100 (u : Exp) : Prop :=
  options u (rows [⟨4,0,0⟩,⟨0,0,1⟩] [⟨1,1,1⟩,⟨1,3,0⟩,⟨4,1,0⟩] false 1 0 13)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply100 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
 :
    group100 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=true) hl f100
    [⟨0,4,0⟩,⟨1,3,0⟩,⟨2,2,0⟩,⟨3,1,0⟩,⟨4,0,0⟩,⟨0,0,1⟩] [⟨4,0,0⟩,⟨0,0,1⟩] [⟨1,1,1⟩,⟨1,3,0⟩,⟨4,1,0⟩]
    1 0 13 7 5 (by decide +kernel)

private def f101 : List Term := [⟨0,0,0,2652595⟩,⟨1,0,0,2007037⟩,⟨0,1,0,1106549⟩,⟨2,0,0,1144921⟩,⟨1,1,0,1442723⟩,⟨3,0,0,255226⟩,⟨0,0,1,54996⟩,⟨0,2,0,237138⟩,⟨2,1,0,1996034⟩,⟨4,0,0,102994⟩,⟨1,0,1,101113⟩,⟨1,2,0,-767127⟩,⟨3,1,0,732501⟩,⟨0,1,1,180729⟩,⟨0,3,0,474537⟩,⟨5,0,0,154201⟩,⟨2,0,1,-39982⟩,⟨2,2,0,304332⟩,⟨4,1,0,-335058⟩,⟨1,1,1,838443⟩,⟨1,3,0,-297213⟩,⟨6,0,0,23836⟩,⟨3,0,1,-176794⟩,⟨3,2,0,1204554⟩,⟨0,2,1,60789⟩,⟨0,4,0,188186⟩,⟨5,1,0,29971⟩,⟨2,1,1,1092879⟩,⟨2,3,0,-988617⟩,⟨7,0,0,9967⟩,⟨4,0,1,28085⟩,⟨4,2,0,35499⟩,⟨1,2,1,836725⟩,⟨1,4,0,342830⟩,⟨6,1,0,-3105⟩]

abbrev group101 (u : Exp) : Prop :=
  options u (rows [⟨3,2,0⟩,⟨6,0,0⟩,⟨0,0,1⟩] [⟨1,2,1⟩,⟨1,4,0⟩,⟨4,0,1⟩,⟨4,2,0⟩,⟨6,1,0⟩] false 1 0 25)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply101 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
 :
    group101 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=true) hl f101
    [⟨0,5,0⟩,⟨1,4,0⟩,⟨2,3,0⟩,⟨3,2,0⟩,⟨5,1,0⟩,⟨6,0,0⟩,⟨0,0,1⟩] [⟨3,2,0⟩,⟨6,0,0⟩,⟨0,0,1⟩] [⟨1,2,1⟩,⟨1,4,0⟩,⟨4,0,1⟩,⟨4,2,0⟩,⟨6,1,0⟩]
    1 0 25 9 6 (by decide +kernel)

private def f104 : List Term := [⟨0,0,0,-1381⟩,⟨1,0,0,-2878⟩,⟨0,1,0,24⟩,⟨0,0,1,185⟩,⟨2,0,0,-2241⟩,⟨1,1,0,-772⟩,⟨1,0,1,4⟩,⟨0,2,0,-33⟩,⟨3,0,0,-2076⟩,⟨0,1,1,430⟩,⟨2,1,0,188⟩,⟨2,0,1,-139⟩,⟨1,2,0,-538⟩,⟨4,0,0,-882⟩,⟨1,1,1,896⟩,⟨0,3,0,106⟩,⟨3,1,0,100⟩,⟨0,2,1,-131⟩,⟨3,0,1,-100⟩,⟨2,2,0,-257⟩,⟨5,0,0,-306⟩]

abbrev group104 (u : Exp) : Prop :=
  options u (rows [⟨4,0,0⟩,⟨0,0,1⟩] [⟨0,2,1⟩,⟨0,3,0⟩,⟨2,2,0⟩,⟨3,0,1⟩,⟨5,0,0⟩] false 1 0 14)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply104 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
 :
    group104 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=true) hl f104
    [⟨0,4,0⟩,⟨1,3,0⟩,⟨2,2,0⟩,⟨3,1,0⟩,⟨4,0,0⟩,⟨0,0,1⟩] [⟨4,0,0⟩,⟨0,0,1⟩] [⟨0,2,1⟩,⟨0,3,0⟩,⟨2,2,0⟩,⟨3,0,1⟩,⟨5,0,0⟩]
    1 0 14 7 5 (by decide +kernel)

private def f105 : List Term := [⟨0,0,0,361⟩,⟨1,0,0,22⟩,⟨0,1,0,282⟩,⟨0,0,1,19⟩,⟨2,0,0,-207⟩,⟨1,1,0,364⟩,⟨1,0,1,98⟩,⟨0,2,0,33⟩,⟨0,1,1,-22⟩,⟨3,0,0,-66⟩,⟨2,1,0,16⟩,⟨2,0,1,37⟩,⟨1,2,0,130⟩,⟨1,1,1,226⟩,⟨4,0,0,-36⟩,⟨0,3,0,-4⟩,⟨0,2,1,-73⟩,⟨3,1,0,2⟩,⟨3,0,1,-2⟩,⟨2,2,0,53⟩,⟨2,1,1,306⟩]

abbrev group105 (u : Exp) : Prop :=
  options u (rows [⟨4,0,0⟩,⟨0,0,1⟩] [⟨0,2,1⟩,⟨0,3,0⟩,⟨2,1,1⟩,⟨2,2,0⟩] false 1 0 12)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply105 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
 :
    group105 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=true) hl f105
    [⟨0,4,0⟩,⟨1,3,0⟩,⟨2,2,0⟩,⟨3,1,0⟩,⟨4,0,0⟩,⟨0,0,1⟩] [⟨4,0,0⟩,⟨0,0,1⟩] [⟨0,2,1⟩,⟨0,3,0⟩,⟨2,1,1⟩,⟨2,2,0⟩]
    1 0 12 6 5 (by decide +kernel)

private def f108 : List Term := [⟨0,0,0,1030⟩,⟨1,0,0,1228⟩,⟨0,1,0,552⟩,⟨0,0,1,-590⟩,⟨2,0,0,630⟩,⟨1,1,0,808⟩,⟨0,2,0,6⟩,⟨1,0,1,-724⟩,⟨3,0,0,-12⟩,⟨0,1,1,-412⟩,⟨2,1,0,856⟩,⟨1,2,0,-236⟩,⟨0,0,2,-51⟩,⟨2,0,1,-392⟩,⟨0,3,0,92⟩,⟨4,0,0,-39⟩,⟨1,1,1,-812⟩,⟨3,1,0,260⟩,⟨0,2,1,-106⟩,⟨2,2,0,-46⟩,⟨3,0,1,-260⟩]

abbrev group108 (u : Exp) : Prop :=
  options u (rows [⟨4,0,0⟩,⟨0,0,1⟩] [⟨0,0,2⟩,⟨0,2,1⟩,⟨0,3,0⟩,⟨2,2,0⟩,⟨3,0,1⟩] false 2 0 14)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply108 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
 :
    group108 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=true) hl f108
    [⟨0,4,0⟩,⟨1,3,0⟩,⟨2,2,0⟩,⟨3,1,0⟩,⟨4,0,0⟩,⟨0,0,1⟩] [⟨4,0,0⟩,⟨0,0,1⟩] [⟨0,0,2⟩,⟨0,2,1⟩,⟨0,3,0⟩,⟨2,2,0⟩,⟨3,0,1⟩]
    2 0 14 8 7 (by decide +kernel)

private def f110 : List Term := [⟨0,0,0,13380⟩,⟨1,0,0,156115⟩,⟨0,1,0,142990⟩,⟨0,0,1,-98740⟩,⟨2,0,0,80420⟩,⟨1,1,0,211200⟩,⟨0,2,0,70420⟩,⟨1,0,1,-112065⟩,⟨3,0,0,-7275⟩,⟨0,1,1,-106440⟩,⟨2,1,0,165966⟩,⟨1,2,0,126591⟩,⟨0,3,0,600⟩,⟨0,0,2,-5195⟩,⟨2,0,1,-48341⟩,⟨4,0,0,-899⟩,⟨1,1,1,-246086⟩,⟨3,1,0,11796⟩,⟨0,2,1,-43091⟩,⟨2,2,0,110071⟩,⟨1,3,0,546⟩,⟨1,0,2,266⟩,⟨3,0,1,-20545⟩,⟨5,0,0,3570⟩,⟨0,4,0,2851⟩,⟨0,1,2,766⟩,⟨2,1,1,-91140⟩,⟨4,1,0,-24350⟩,⟨1,2,1,-91515⟩,⟨3,2,0,57075⟩,⟨0,3,1,-16670⟩]

abbrev group110 (u : Exp) : Prop :=
  options u (rows [⟨5,0,0⟩,⟨0,0,1⟩] [⟨0,1,2⟩,⟨0,3,1⟩,⟨0,4,0⟩,⟨3,2,0⟩] false 2 0 21)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply110 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
 :
    group110 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=true) hl f110
    [⟨0,5,0⟩,⟨1,4,0⟩,⟨2,3,0⟩,⟨3,2,0⟩,⟨4,1,0⟩,⟨5,0,0⟩,⟨0,0,1⟩] [⟨5,0,0⟩,⟨0,0,1⟩] [⟨0,1,2⟩,⟨0,3,1⟩,⟨0,4,0⟩,⟨3,2,0⟩]
    2 0 21 9 8 (by decide +kernel)

structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v0 : cmp u ⟨1,0,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,0⟩
  v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩
  v5 : cmp u ⟨2,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v11 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩
  v15 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,2⟩
  v16 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  c63 : cmp u ⟨0,30,0,0,30,75,0,0⟩ ⟨12,0,70,105,0,0,0,20⟩ ∨
    cmp u ⟨17400,18240,0,0,19969,45600,0,86736⟩ ⟨0,0,65569,65569,0,0,0,0⟩ ∨
    cmp u ⟨11284,11704,0,0,13699,29260,0,114751⟩ ⟨0,0,42959,42959,0,0,0,0⟩ ∨
    cmp u ⟨0,9120,0,0,11115,22800,0,41107⟩ ⟨344,0,33915,33915,0,0,0,0⟩
  c66 : cmp u ⟨0,30,0,0,30,75,0,0⟩ ⟨12,0,70,105,0,0,0,20⟩ ∨
    cmp u ⟨17400,18240,0,0,19969,45600,0,86736⟩ ⟨0,0,65569,65569,0,0,0,0⟩ ∨
    cmp u ⟨11284,11704,0,0,13699,29260,0,114751⟩ ⟨0,0,42959,42959,0,0,0,0⟩ ∨
    cmp u ⟨26100,27360,0,0,31084,68400,0,130104⟩ ⟨0,0,101745,101745,0,0,0,0⟩ ∨
    cmp u ⟨8012,9272,0,0,33345,68400,0,105233⟩ ⟨0,0,92701,92701,0,0,0,0⟩ ∨
    cmp u ⟨8700,9120,0,0,11115,13756,0,0⟩ ⟨0,0,33915,33915,0,0,0,58377⟩
  c99 : group99 u
  c100 : group100 u
  c101 : group101 u
  c104 : group104 u
  c105 : group105 u
  c108 : group108 u
  c110 : group110 u

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step0 {u : Exp} (f : Facts u)
    (t1 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,13⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t2 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,0,5⟩
  · by_cases t3 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨2,1,0,0,0,0,1,12⟩
    · by_cases t4 : cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨0,3,0,0,0,1,1,21⟩
      · by_cases t5 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨0,2,0,0,0,0,1,14⟩
        · rcases f.c66 with t6|t6|t6|t6|t6|t6
          · exact e6 f.hu 149 189 f.v5 441 f.v16 210 t1 112 t2 189 t5 11 t6 rfl
          · exact e6 f.hu 128642 152593 f.v5 324352 f.v16 152642 t1 200410 t2 152593 t5 11 t6 rfl
          · exact e6 f.hu 19662 16905 f.v5 36120 f.v16 17010 t1 22470 t2 16905 t5 1 t6 rfl
          · exact e6 f.hu 148874 207410 f.v5 432264 f.v16 199570 t1 266700 t2 207410 t5 11 t6 rfl
          · exact e6 f.hu 85566 214193 f.v5 323736 f.v16 91042 t1 198870 t2 214193 t5 11 t6 rfl
          · exact e6 f.hu 20954 16905 f.v5 36120 f.v16 17010 t1 22470 t2 16905 t5 1 t6 rfl
        have n5 := t5
        by_cases t6 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨3,0,0,0,0,0,1,14⟩
        · rcases f.c66 with t7|t7|t7|t7|t7|t7
          · exact e6 f.hu 134 126 f.v5 294 f.v16 189 t1 35 t4 91 t6 5 t7 rfl
          · exact e5 f.hu 66784 74347 f.v5 159068 f.v16 124488 t1 74347 t6 5 t7 rfl
          · exact e5 f.hu 20082 17157 f.v5 36708 f.v16 28728 t1 17157 t6 1 t7 rfl
          · exact e5 f.hu 18904 22078 f.v5 46816 f.v16 36442 t1 22078 t6 1 t7 rfl
          · exact e6 f.hu 212719 201656 f.v5 390509 f.v16 284739 t1 6965 t4 194691 t6 5 t7 rfl
          · exact e5 f.hu 21374 17157 f.v5 36708 f.v16 28728 t1 17157 t6 1 t7 rfl
        have n6 := t6
        rcases f.c104 with t7|t7|t7|t7|t7|t7|t7|t7|t7|t7
        · exact (n5 t7).elim
        · exact e5 f.hu 14 9 f.v5 21 f.v16 16 t2 9 t4 7 t7 rfl
        · exact e5 f.hu 9 6 f.v5 14 f.v16 6 t2 6 t4 7 t7 rfl
        · exact (n6 t7).elim
        · exact e6 f.hu 4 3 f.v5 4 f.v15 7 f.v16 1 t1 3 t4 3 t7 rfl
        · exact e5 f.hu 4 28 f.v5 7 f.v16 22 t2 3 t4 25 t7 rfl
        · exact e5 f.hu 39 38 f.v5 56 f.v16 45 t2 38 t4 14 t7 rfl
        · exact e5 f.hu 29 32 f.v5 42 f.v16 25 t2 32 t4 14 t7 rfl
        · exact e6 f.hu 4 41 f.v0 20 f.v1 20 f.v5 7 f.v16 3 t4 17 t7 rfl
        · exact e4 f.hu 14 25 f.v5 21 f.v16 25 t4 16 t7 rfl
      have n4 := t4
      have t4 : cmp u ⟨0,3,0,0,0,1,1,21⟩ ⟨0,0,5,0,0,0,0,0⟩ := le_of_not_ge t4
      rcases f.c110 with t5|t5|t5|t5|t5|t5|t5|t5
      · exact e6 f.hu 24 15 f.v5 35 f.v16 35 t1 15 t2 13 t4 14 t5 rfl
      · exact (n4 t5).elim
      · exact e6 f.hu 9 6 f.v5 14 f.v16 6 t2 7 t3 1 t4 7 t5 rfl
      · exact e5 f.hu 34 21 f.v5 49 f.v16 19 t1 21 t3 17 t5 rfl
      · exact e6 f.hu 39 41 f.v5 56 f.v16 46 t1 34 t2 7 t3 17 t5 rfl
      · exact e6 f.hu 9 23 f.v5 14 f.v16 3 t1 17 t2 6 t3 17 t5 rfl
      · exact e6 f.hu 29 35 f.v5 42 f.v16 9 t1 17 t2 35 t3 17 t5 rfl
      · exact e5 f.hu 39 41 f.v5 56 f.v16 29 t1 41 t3 17 t5 rfl
    have n3 := t3
    have t3 : cmp u ⟨2,1,0,0,0,0,1,12⟩ ⟨0,0,4,0,0,0,0,0⟩ := le_of_not_ge t3
    rcases f.c105 with t4|t4|t4|t4|t4|t4|t4|t4
    · exact e6 f.hu 9 6 f.v5 14 f.v16 3 t1 17 t2 11 t3 17 t4 rfl
    · exact e4 f.hu 2 9 f.v11 6 f.v16 2 t2 2 t4 rfl
    · exact (n3 t4).elim
    · exact e3 f.hu 0 3 f.v11 2 f.v16 1 t4 rfl
    · exact e6 f.hu 2 1 f.v5 9 f.v11 6 f.v16 2 t1 2 t2 1 t4 rfl
    · exact e5 f.hu 14 65 f.v11 34 f.v16 6 t1 8 t2 4 t4 rfl
    · exact e6 f.hu 4 2 f.v5 15 f.v11 10 f.v16 4 t1 2 t2 2 t4 rfl
    · exact e5 f.hu 12 59 f.v11 30 f.v16 6 t1 4 t2 4 t4 rfl
  have n2 := t2
  by_cases t3 : cmp u ⟨0,0,2,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,5⟩
  · rcases f.c66 with t4|t4|t4|t4|t4|t4
    · exact e6 f.hu 14 11 f.v1 18 f.v5 42 f.v16 32 t1 18 t3 1 t4 rfl
    · exact e6 f.hu 2082 12452 f.v1 8105 f.v5 16030 f.v16 12872 t1 8105 t3 1 t4 rfl
    · exact e6 f.hu 7662 15270 f.v1 9705 f.v5 19320 f.v16 15480 t1 9705 t3 1 t4 rfl
    · exact e6 f.hu 1024 16740 f.v1 11350 f.v5 21784 f.v16 17370 t1 11350 t3 1 t4 rfl
    · exact e6 f.hu 2316 14802 f.v1 16195 f.v5 21784 f.v16 15432 t1 16195 t3 1 t4 rfl
    · exact e6 f.hu 8954 15270 f.v1 9705 f.v5 19320 f.v16 15480 t1 9705 t3 1 t4 rfl
  have n3 := t3
  rcases f.c99 with t4|t4|t4
  · exact (n3 t4).elim
  · exact e3 f.hu 0 3 f.v11 2 f.v16 2 t4 rfl
  · exact (n2 t4).elim

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma step1 {u : Exp} (f : Facts u)
    (n0 : ¬ cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,13⟩)
    (n1 : ¬ cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,13⟩)
    (t1 : cmp u ⟨1,3,0,0,0,1,0,13⟩ ⟨0,0,4,0,0,0,0,0⟩) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t2 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨4,1,0,0,0,1,0,13⟩
  · by_cases t3 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨3,0,0,0,0,1,1,14⟩
    · by_cases t4 : cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨0,3,0,0,0,1,1,21⟩
      · rcases f.c66 with t5|t5|t5|t5|t5|t5
        · exact e6 f.hu 4 21 f.v5 42 f.v15 49 f.v16 7 t2 21 t4 2 t5 rfl
        · exact e6 f.hu 67578 55524 f.v0 95389 f.v5 199521 f.v16 130165 t2 95389 t4 8 t5 rfl
        · exact e5 f.hu 20376 32655 f.v5 62895 f.v16 37800 t2 32655 t4 4 t5 rfl
        · exact e6 f.hu 41074 34860 f.v0 67585 f.v5 138901 f.v16 89145 t2 67585 t4 4 t5 rfl
        · exact e6 f.hu 75262 104377 f.v5 179529 f.v16 94913 t2 3892 t3 100485 t4 4 t5 rfl
        · exact e5 f.hu 25544 32655 f.v5 62895 f.v16 37800 t2 32655 t4 4 t5 rfl
      have n4 := t4
      by_cases t5 : cmp u ⟨0,0,5,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,2,21⟩
      · rcases f.c66 with t6|t6|t6|t6|t6|t6
        · exact e6 f.hu 9 42 f.v5 189 f.v15 98 f.v16 14 t2 21 t5 4 t6 rfl
        · exact e6 f.hu 34245 34258 f.v5 113407 f.v15 74172 f.v16 42952 t2 17129 t5 2 t6 rfl
        · exact e6 f.hu 26487 21000 f.v5 69615 f.v15 45675 f.v16 26565 t2 10500 t5 1 t6 rfl
        · exact e6 f.hu 84649 93730 f.v5 304045 f.v15 199906 f.v16 115290 t2 46865 t5 4 t6 rfl
        · exact e6 f.hu 20031 26824 f.v5 64141 f.v15 46585 f.v16 25431 t2 13412 t5 1 t6 rfl
        · exact e6 f.hu 27779 21000 f.v5 69615 f.v15 45675 f.v16 26565 t2 10500 t5 1 t6 rfl
      have n5 := t5
      rcases f.c110 with t6|t6|t6|t6|t6|t6|t6|t6
      · exact (n5 t6).elim
      · exact (n4 t6).elim
      · exact e6 f.hu 19 12 f.v5 29 f.v15 28 f.v16 7 t2 12 t3 7 t6 rfl
      · exact e5 f.hu 14 9 f.v5 34 f.v15 21 f.v16 9 t3 7 t6 rfl
      · exact e6 f.hu 14 16 f.v5 41 f.v15 21 f.v16 14 t2 2 t3 7 t6 rfl
      · exact e6 f.hu 9 13 f.v5 18 f.v15 14 f.v16 7 t2 6 t3 7 t6 rfl
      · exact e6 f.hu 24 22 f.v5 59 f.v15 35 f.v16 7 t2 22 t3 7 t6 rfl
      · exact e5 f.hu 19 19 f.v5 64 f.v15 28 f.v16 19 t3 7 t6 rfl
    have n3 := t3
    have t3 : cmp u ⟨3,0,0,0,0,1,1,14⟩ ⟨0,0,4,0,0,0,0,0⟩ := le_of_not_ge t3
    rcases f.c108 with t4|t4|t4|t4|t4|t4|t4|t4|t4|t4
    · exact e6 f.hu 9 6 f.v5 18 f.v15 14 f.v16 14 t2 8 t3 7 t4 rfl
    · exact (n3 (e3 f.hu 0 1 t1 1 t2 1 t4 rfl)).elim
    · exact e4 f.hu 1 6 f.v11 4 f.v16 1 t2 1 t4 rfl
    · exact e3 f.hu 0 3 f.v11 2 f.v16 1 t4 rfl
    · exact (n3 t4).elim
    · exact e6 f.hu 3 2 f.v5 7 f.v11 9 f.v15 7 f.v16 3 t2 1 t4 rfl
    · exact e6 f.hu 2 1 f.v5 9 f.v11 4 f.v15 6 f.v16 2 t2 1 t4 rfl
    · exact e5 f.hu 3 17 f.v11 3 f.v15 9 f.v16 2 t2 1 t4 rfl
    · exact e5 f.hu 2 14 f.v11 3 f.v15 7 f.v16 1 t2 1 t4 rfl
    · exact e6 f.hu 4 2 f.v5 15 f.v11 12 f.v15 10 f.v16 2 t2 2 t4 rfl
  have n2 := t2
  rcases f.c100 with t3|t3|t3|t3|t3|t3
  · exact (n0 t3).elim
  · exact (n1 t3).elim
  · exact (n2 t3).elim
  · exact e6 f.hu 2 4 f.v1 2 f.v5 9 f.v11 8 f.v15 6 f.v16 2 t3 rfl
  · exact e4 f.hu 2 2 f.v1 19 f.v11 8 f.v16 2 t3 rfl
  · exact e4 f.hu 1 11 f.v11 3 f.v15 5 f.v16 1 t3 rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma conclude {u : Exp} (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t0 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,13⟩
  · by_cases t1 : cmp u ⟨0,0,3,2,0,0,0,0⟩ ⟨1,2,0,0,0,0,1,25⟩
    · rcases f.c66 with t2|t2|t2|t2|t2|t2
      · exact e6 f.hu 12 21 f.v1 28 f.v5 56 f.v15 28 f.v16 28 t1 1 t2 rfl
      · exact e6 f.hu 8157 55475 f.v1 42434 f.v5 71036 f.v15 33789 f.v16 42434 t1 3 t2 rfl
      · exact e6 f.hu 8357 22435 f.v1 16870 f.v5 28420 f.v15 13545 f.v16 16870 t1 1 t2 rfl
      · exact e6 f.hu 7714 77560 f.v1 61390 f.v5 97510 f.v15 47292 f.v16 61390 t1 3 t2 rfl
      · exact e6 f.hu 41629 111475 f.v1 115654 f.v5 111076 f.v15 67641 f.v16 115654 t1 3 t2 rfl
      · exact e6 f.hu 9649 22435 f.v1 16870 f.v5 28420 f.v15 13545 f.v16 16870 t1 1 t2 rfl
    have n1 := t1
    have t1 : cmp u ⟨1,2,0,0,0,0,1,25⟩ ⟨0,0,3,2,0,0,0,0⟩ := le_of_not_ge t1
    by_cases t2 : cmp u ⟨0,0,3,2,0,0,0,0⟩ ⟨1,4,0,0,0,1,0,25⟩
    · rcases f.c63 with t3|t3|t3|t3
      · exact e6 f.hu 56 57 f.v1 64 f.v5 80 f.v16 64 t0 52 t2 1 t3 rfl
      · exact e6 f.hu 20335 32067 f.v1 27720 f.v5 32921 f.v16 27720 t0 21658 t2 1 t3 rfl
      · exact e6 f.hu 29547 38805 f.v1 33240 f.v5 39555 f.v16 33240 t0 26010 t2 1 t3 rfl
      · exact e6 f.hu 7583 9089 f.v1 12568 f.v5 13715 f.v16 12568 t0 9214 t2 1 t3 rfl
    have n2 := t2
    by_cases t3 : cmp u ⟨0,0,3,2,0,0,0,0⟩ ⟨6,1,0,0,0,1,0,25⟩
    · rcases f.c66 with t4|t4|t4|t4|t4|t4
      · exact e6 f.hu 79 98 f.v5 343 f.v15 182 f.v16 98 t0 35 t3 4 t4 rfl
      · exact e6 f.hu 119619 128338 f.v5 367675 f.v15 190778 f.v16 128338 t0 72863 t3 4 t4 rfl
      · exact e6 f.hu 167691 156870 f.v5 449505 f.v15 233310 f.v16 156870 t0 89565 t3 4 t4 rfl
      · exact e6 f.hu 39204 44170 f.v5 125160 f.v15 65324 f.v16 44170 t0 24780 t3 1 t4 rfl
      · exact e6 f.hu 192995 217378 f.v5 534555 f.v15 301994 f.v16 217378 t0 105903 t3 4 t4 rfl
      · exact e6 f.hu 172859 156870 f.v5 449505 f.v15 233310 f.v16 156870 t0 89565 t3 4 t4 rfl
    have n3 := t3
    rcases f.c101 with t4|t4|t4|t4|t4|t4|t4|t4|t4|t4|t4|t4|t4|t4|t4
    · exact (n1 t4).elim
    · exact (n2 t4).elim
    · exact e4 f.hu 0 1 f.v5 4 f.v15 1 f.v16 1 t4 rfl
    · exact e6 f.hu 11 3 f.v1 10 f.v5 20 f.v15 14 f.v16 10 t0 7 t4 rfl
    · exact (n3 t4).elim
    · exact e6 f.hu 3 5 f.v1 2 f.v5 8 f.v15 6 f.v16 1 t1 3 t4 rfl
    · exact e6 f.hu 14 16 f.v1 9 f.v5 11 f.v15 21 f.v16 9 t0 7 t4 rfl
    · exact e6 f.hu 14 9 f.v1 9 f.v5 46 f.v15 21 f.v16 2 t0 7 t4 rfl
    · exact e6 f.hu 19 12 f.v1 12 f.v5 38 f.v15 28 f.v16 12 t0 7 t4 rfl
    · exact e6 f.hu 19 5 f.v1 12 f.v5 45 f.v15 28 f.v16 12 t0 7 t4 rfl
    · exact e6 f.hu 4 10 f.v1 10 f.v5 13 f.v15 7 f.v16 3 t0 7 t4 rfl
    · exact e6 f.hu 9 13 f.v1 13 f.v5 5 f.v15 14 f.v16 13 t0 7 t4 rfl
    · exact e6 f.hu 9 6 f.v1 13 f.v5 40 f.v15 14 f.v16 6 t0 7 t4 rfl
    · exact e6 f.hu 14 9 f.v1 16 f.v5 32 f.v15 21 f.v16 16 t0 7 t4 rfl
    · exact e6 f.hu 14 2 f.v1 16 f.v5 39 f.v15 21 f.v16 16 t0 7 t4 rfl
  have n0 := t0
  by_cases t1 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨1,3,0,0,0,1,0,13⟩
  · exact step0 f t1
  have n1 := t1
  have t1 : cmp u ⟨1,3,0,0,0,1,0,13⟩ ⟨0,0,4,0,0,0,0,0⟩ := le_of_not_ge t1
  exact step1 f n0 n1 t1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem finish {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
    (hK : 5*β ≤ i)
    (P0 : Outside.All (params a b q α β i T L) false 0)
    (_P1 : Outside.All (params a b q α β i T L) true 0) : False := by
  have ha := u.largeA
  have hb : 13 ≤ b := ha.trans u.h.hab.le
  apply u.goal
  apply conclude
  refine Facts.mk u.hu ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hab.le
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hA).trans (row_bound (by omega)).le
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.upper
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.pow_le_pow_right u.h.pq.pos hl)
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.smallA hl
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show (q^β)^5 ≤ q^i by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.h.pq.pos hK)
  · rcases P0 with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    exact .inr (.inr (.inr h.high))
  · rcases P0 with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    exact .inr (.inr (.inr (h.cost 3 45 (by decide) (by decide))))
  · exact supply99 u hl ht hr
  · exact supply100 u hl ht hr
  · exact supply101 u hl ht hr
  · exact supply104 u hl ht hr
  · exact supply105 u hl ht hr
  · exact supply108 u hl ht hr
  · exact supply110 u hl ht hr

end RedBOneOutsideHighValuationAux.Empty.Grid.GridEdge05

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridEdge15
open PairBudget Interpolation

private def f99 : List Term := [⟨0,0,0,6⟩,⟨0,0,1,1⟩,⟨1,1,0,-4⟩,⟨1,1,1,-4⟩,⟨2,2,0,1⟩]

abbrev group99 (u : Exp) : Prop :=
  options u (rows [⟨4,0,0⟩,⟨0,0,1⟩] [⟨1,1,1⟩,⟨2,2,0⟩] false 1 0 4)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply99 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1))
 :
    group99 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=true) hl f99
    [⟨0,4,0⟩,⟨1,3,0⟩,⟨2,2,0⟩,⟨3,1,0⟩,⟨4,0,0⟩,⟨0,0,1⟩] [⟨4,0,0⟩,⟨0,0,1⟩] [⟨1,1,1⟩,⟨2,2,0⟩]
    1 0 4 4 4 (by decide +kernel)

private def f100 : List Term := [⟨0,0,0,-3⟩,⟨1,0,0,9⟩,⟨0,1,0,6⟩,⟨2,0,0,12⟩,⟨1,1,0,20⟩,⟨3,0,0,9⟩,⟨0,2,0,3⟩,⟨2,1,0,12⟩,⟨4,0,0,3⟩,⟨0,0,1,1⟩,⟨1,2,0,3⟩,⟨3,1,0,6⟩]

abbrev group100 (u : Exp) : Prop :=
  options u (rows [⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,0,1⟩,⟨1,2,0⟩,⟨3,1,0⟩] false 1 0 7)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
lemma supply100 {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1))
 :
    group100 (params a b q α β i T L) := by
  exact shorter u.toPlain hr (up:=true) ht (lo:=true) hl f100
    [⟨0,3,0⟩,⟨1,2,0⟩,⟨2,1,0⟩,⟨3,0,0⟩,⟨0,0,1⟩] [⟨3,0,0⟩,⟨0,0,1⟩] [⟨0,0,1⟩,⟨1,2,0⟩,⟨3,1,0⟩]
    1 0 7 6 4 (by decide +kernel)

structure Facts (u : Exp) : Prop where
  hu : ∀ r, 0 < val u r
  v1 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨2,0,0,0,0,0,0,1⟩
  v5 : cmp u ⟨2,2,0,0,0,0,1,0⟩ ⟨0,0,0,0,1,0,0,1⟩
  v11 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,0,0,1,0,0,0,0⟩
  v15 : cmp u ⟨0,0,1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0,2⟩
  v16 : cmp u ⟨0,0,0,5,0,0,0,0⟩ ⟨0,0,0,0,1,0,0,0⟩
  c63 : cmp u ⟨0,30,0,0,30,75,0,0⟩ ⟨12,0,70,105,0,0,0,20⟩ ∨
    cmp u ⟨17400,18240,0,0,19969,45600,0,86736⟩ ⟨0,0,65569,65569,0,0,0,0⟩ ∨
    cmp u ⟨11284,11704,0,0,13699,29260,0,114751⟩ ⟨0,0,42959,42959,0,0,0,0⟩ ∨
    cmp u ⟨0,9120,0,0,11115,22800,0,41107⟩ ⟨344,0,33915,33915,0,0,0,0⟩
  c66 : cmp u ⟨0,30,0,0,30,75,0,0⟩ ⟨12,0,70,105,0,0,0,20⟩ ∨
    cmp u ⟨17400,18240,0,0,19969,45600,0,86736⟩ ⟨0,0,65569,65569,0,0,0,0⟩ ∨
    cmp u ⟨11284,11704,0,0,13699,29260,0,114751⟩ ⟨0,0,42959,42959,0,0,0,0⟩ ∨
    cmp u ⟨26100,27360,0,0,31084,68400,0,130104⟩ ⟨0,0,101745,101745,0,0,0,0⟩ ∨
    cmp u ⟨8012,9272,0,0,33345,68400,0,105233⟩ ⟨0,0,92701,92701,0,0,0,0⟩ ∨
    cmp u ⟨8700,9120,0,0,11115,13756,0,0⟩ ⟨0,0,33915,33915,0,0,0,58377⟩
  c99 : group99 u
  c100 : group100 u

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma conclude {u : Exp} (f : Facts u) :
    cmp u ⟨0,0,7,7,0,0,0,0⟩ ⟨2,2,0,0,2,5,0,210⟩ := by
  by_cases t0 : cmp u ⟨0,0,4,0,0,0,0,0⟩ ⟨1,1,0,0,0,0,1,4⟩
  · by_cases t1 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨0,0,0,0,0,0,1,7⟩
    · rcases f.c63 with t2|t2|t2|t2
      · exact e6 f.hu 19 35 f.v1 21 f.v5 112 f.v15 49 f.v16 21 t1 1 t2 rfl
      · exact e6 f.hu 12510 51128 f.v1 21217 f.v5 103936 f.v15 43743 f.v16 21217 t1 2 t2 rfl
      · exact e6 f.hu 25150 61740 f.v1 25305 f.v5 124320 f.v15 52395 f.v16 25305 t1 2 t2 rfl
      · exact e6 f.hu 5124 16520 f.v1 11739 f.v5 51968 f.v15 20741 f.v16 11739 t1 2 t2 rfl
    have n1 := t1
    by_cases t2 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨3,1,0,0,0,1,0,7⟩
    · rcases f.c66 with t3|t3|t3|t3|t3|t3
      · exact e6 f.hu 44 63 f.v5 238 f.v15 147 f.v16 63 t0 35 t2 4 t3 rfl
      · exact e6 f.hu 46756 55475 f.v5 149086 f.v15 117915 f.v16 55475 t0 72863 t2 4 t3 rfl
      · exact e6 f.hu 78126 67305 f.v5 180810 f.v15 143745 f.v16 67305 t0 89565 t2 4 t3 rfl
      · exact e6 f.hu 14424 19390 f.v5 50820 f.v15 40544 f.v16 19390 t0 24780 t2 1 t3 rfl
      · exact e6 f.hu 87092 111475 f.v5 216846 f.v15 196091 f.v16 111475 t0 105903 t2 4 t3 rfl
      · exact e6 f.hu 83294 67305 f.v5 180810 f.v15 143745 f.v16 67305 t0 89565 t2 4 t3 rfl
    have n2 := t2
    by_cases t3 : cmp u ⟨0,0,3,0,0,0,0,0⟩ ⟨1,2,0,0,0,1,0,7⟩
    · rcases f.c63 with t4|t4|t4|t4
      · exact e6 f.hu 264 161 f.v1 168 f.v5 392 f.v16 168 t0 364 t3 1 t4 rfl
      · exact e6 f.hu 106967 75383 f.v1 71036 f.v5 162869 f.v16 71036 t0 151606 t3 1 t4 rfl
      · exact e6 f.hu 133587 90825 f.v1 85260 f.v5 195615 f.v16 85260 t0 182070 t3 1 t4 rfl
      · exact e6 f.hu 44439 27517 f.v1 30996 f.v5 68999 f.v16 30996 t0 64498 t3 1 t4 rfl
    have n3 := t3
    rcases f.c100 with t4|t4|t4|t4|t4|t4
    · exact (n1 t4).elim
    · exact (n3 t4).elim
    · exact (n2 t4).elim
    · exact e6 f.hu 29 46 f.v1 25 f.v5 92 f.v15 42 f.v16 18 t0 7 t4 rfl
    · exact e6 f.hu 29 39 f.v1 25 f.v5 71 f.v15 42 f.v16 25 t0 7 t4 rfl
    · exact e6 f.hu 29 32 f.v1 25 f.v5 78 f.v15 42 f.v16 25 t0 7 t4 rfl
  have n0 := t0
  rcases f.c99 with t1|t1|t1|t1
  · exact (n0 t1).elim
  · exact e3 f.hu 0 3 f.v11 2 f.v16 1 t1 rfl
  · exact e6 f.hu 2 4 f.v1 2 f.v5 9 f.v11 8 f.v15 6 f.v16 2 t1 rfl
  · exact e5 f.hu 1 1 f.v1 11 f.v11 2 f.v15 5 f.v16 1 t1 rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem finish {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1))
    (hK : 5*β ≤ i)
    (P0 : Outside.All (params a b q α β i T L) false 0)
    (_P1 : Outside.All (params a b q α β i T L) true 0) : False := by
  have ha := u.largeA
  have hb : 13 ≤ b := ha.trans u.h.hab.le
  apply u.goal
  apply conclude
  refine Facts.mk u.hu ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hA).trans (row_bound (by omega)).le
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.upper
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.pow_le_pow_right u.h.pq.pos hl)
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.smallA hl
  · simpa only [PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show (q^β)^5 ≤ q^i by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.h.pq.pos hK)
  · rcases P0 with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    exact .inr (.inr (.inr h.high))
  · rcases P0 with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    exact .inr (.inr (.inr (h.cost 3 45 (by decide) (by decide))))
  · exact supply99 u hl ht hr
  · exact supply100 u hl ht hr

end RedBOneOutsideHighValuationAux.Empty.Grid.GridEdge15

namespace RedBOneOutsideHighValuationAux.Empty.Grid

theorem edges {a b c q e s α β i T L G j : ℕ}
    (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (ds : Interpolation.Setup a b q α β i T L 2 2) :
    L < T ∧ α < β ∧ 2*β < i ∧ i < 5*β := by
  obtain ⟨ht,hl⟩ := narrow d d0 h3 ds
  have u : Strict a b q α β i T L :=
    ⟨⟨d.h,ds,h3,by simp,by simp⟩,d.bound d0 h3⟩
  refine ⟨ht,hl,lt_of_not_ge (GridEdge01.finish u hl.le ht.le),?_⟩
  by_contra! h5
  have hr := pair_cross_roots d.h.pq d.h.hq d.h.hab
    ((pow_dvd_pow q (min_le_left α β)).trans d.h.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans d.h.hB)
  have h := Outside.obtain_all d d0 h3 (z:=0) (by decide) (by simp) ds
  rcases hr with hr|hr
  · exact GridEdge05.finish u hl.le ht.le (.inl ⟨rfl,hr⟩) h5 (h false) (h true)
  exact GridEdge15.finish u hl.le ht.le (.inr ⟨rfl,hr⟩) h5 (h false) (h true)

end RedBOneOutsideHighValuationAux.Empty.Grid

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid
variable {a b c q e s α β i T L G j : ℕ}

theorem zones (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (ds : Interpolation.Setup a b q α β i T L 2 2) :
    L < T ∧ α < β ∧ 3*β < i ∧ i < 4*β := by
  obtain ⟨ht,hl,h2,h5⟩ := edges d d0 h3 ds
  have u : Strict a b q α β i T L :=
    ⟨⟨d.h,ds,h3,by simp,by simp⟩,d.bound d0 h3⟩
  have hr := pair_cross_roots d.h.pq d.h.hq d.h.hab
    ((pow_dvd_pow q (min_le_left α β)).trans d.h.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans d.h.hB)
  have h := Outside.obtain_all d d0 h3 (z:=0) (by decide) (by simp) ds
  have h0 := h false
  have h1 := h true
  have hbad := d.bound60 d0 h3
  refine ⟨ht,hl,?_,?_⟩
  · by_contra! h3'
    rcases hr with hr|hr
    · exact GridZone02.finish u hl.le ht.le (.inl ⟨rfl,hr⟩) h2.le h3' h0 h1 hbad
    exact GridZone12.finish u hl.le ht.le (.inr ⟨rfl,hr⟩) h2.le h3' h0 h1 hbad
  by_contra! h4
  rcases hr with hr|hr
  · exact GridZone04.finish u hl.le ht.le (.inl ⟨rfl,hr⟩) h4 h5.le h0 h1 hbad
  exact GridZone14.finish u hl.le ht.le (.inr ⟨rfl,hr⟩) h4 h5.le h0 h1 hbad

end Empty.Grid

end RedBOneOutsideHighValuationAux

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux

namespace Empty.Grid
variable {a b c q e s α β i T L G j : ℕ}

theorem noZero (d : Budget a b q s α β i L G j) (d0 : Data a b c q e s)
    (h3 : 3 ∣ q-1) (ds : Interpolation.Setup a b q α β i T L 2 2) :
    False := by
  obtain ⟨ht,hl,h3',h4⟩ := zones d d0 h3 ds
  have u : Strict a b q α β i T L :=
    ⟨⟨d.h,ds,h3,by simp,by simp⟩,d.bound d0 h3⟩
  have hr := pair_cross_roots d.h.pq d.h.hq d.h.hab
    ((pow_dvd_pow q (min_le_left α β)).trans d.h.hA)
    ((pow_dvd_pow q (min_le_right α β)).trans d.h.hB)
  have h := Outside.obtain_all d d0 h3 (z:=0) (by decide) (by simp) ds
  have h0 := h false
  have h1 := h true
  have hbad := d.bound60 d0 h3
  have hp := Coupled.Deep.obtain_deep d d0 h3 (z:=0) (by decide) (by simp) ds
  rcases hr with hr|hr
  · exact GridZone03.finish u hl.le ht.le (.inl ⟨rfl,hr⟩) h3'.le h4.le hp h0 h1 hbad
  exact GridZone13.finish u hl.le ht.le (.inr ⟨rfl,hr⟩) h3'.le h4.le hp h0 h1 hbad

end Empty.Grid
end RedBOneOutsideHighValuationAux

/-!
# The fourth-power cap with one high outside exponent

Write the outside factor as q^e s, so the capped product is q^4 s.
For a counterexample, c divides the geometric sum for q, and neither
a nor b divides the divisor sum of s. The remaining cases depend
on the valuations of a and b in the two quadratic sums.
-/

namespace RedBOneOutsideHighValuationAux
open RedBEulerTopThreeProductAux
variable {a b c q e s : ℕ}

theorem Data.close (d : Data a b c q e s)
    (bad : ¬Bound a b c q s) : False := by
  rcases (d.obstruction bad).1 with h|h
  · have ha := d.tail_no_a bad h.1
    have hb := d.tail_no_b bad h.1
    obtain ⟨α,β,i,L,G,j,u⟩ := d.empty_budget bad h.1 ha hb
    have h3 := d.q_mod_three bad
    rcases u.h.split with ⟨hf,T,ds⟩ | ⟨_,hz⟩
    · exact Empty.Grid.noReturn u d h3 ds hf
    rcases hz with ⟨_,T,ds⟩ | ⟨h1,_,T,ds⟩ | ⟨h2,T,ds⟩
    · exact Empty.Grid.noZero u d h3 ds
    · exact Empty.Grid.noOne u d h3 ds h1
    exact Empty.Grid.noTwo u d h3 ds h2
  obtain ⟨m,V,E,H,P,x,U,j,hm,hs,p⟩ := d.middle_data bad h.1
  exact d.middle_long bad hm hs p

end RedBOneOutsideHighValuationAux

open RedBOneOutsideHighValuationAux

theorem Conjectures.OddPerfect.RedBOneOutsideHighValuation : (by
  classical
  exact
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      let t := n / (a^2*b^2*c)
      let u := ∏ q ∈ t.primeFactors, q^(min 4 (t.factorization q))
      (t.primeFactors.filter (fun q => 6 ≤ t.factorization q)).card = 1 →
      c^5 < 2^7*a^2*b^2*u^7) := by
  intro n a b c ho hp ha hb hc hab hbc hmax hfa hfb hfc t u hcard
  obtain ⟨q,e,s,d,hu,_,_,_⟩ := extract_data ho hp ha hb hc hab hbc hmax hfa hfb hfc hcard
  change c^5 < 2^7*a^2*b^2*(capped (n / (a^2*b^2*c)))^7
  rw [hu]
  by_contra bad
  exact d.close bad
