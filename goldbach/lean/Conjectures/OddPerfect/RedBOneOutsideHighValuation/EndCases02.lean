import Conjectures.OddPerfect.RedBOneOutsideHighValuation.EndCases01
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.SideCases17
import Conjectures.OddPerfect.RedBOneOutsideHighValuation.UpperCases18

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61121
open PairBudget Interpolation Packed

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows) p16=true := by
  change (topNode.part []).ok=true
  exact (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part0 (Rect.Branch.merge (Rect.Branch.merge part1 (Rect.Branch.merge part2 (Rect.Branch.merge part3 (Rect.Branch.merge part4 (Rect.Branch.merge part5 (Rect.Branch.merge part6 (Rect.Branch.merge part7 part8))))))) part9)) part10) (Rect.Branch.merge part11 (Rect.Branch.merge part12 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part13 (Rect.Branch.merge part14 part15)) part16) part17) (Rect.Branch.merge part18 (Rect.Branch.merge part19 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part20 part21) part22) part23) (Rect.Branch.merge part24 (Rect.Branch.merge part25 (Rect.Branch.merge part26 (Rect.Branch.merge (Rect.Branch.merge part27 part28) (Rect.Branch.merge part29 (Rect.Branch.merge part30 part31)))))))))) (Rect.Branch.merge part32 (Rect.Branch.merge (Rect.Branch.merge part33 part34) part35))) part36) (Rect.Branch.merge part37 (Rect.Branch.merge part38 part39))) part40) (Rect.Branch.merge part41 part42))))) part43) part44)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 29000000 in
theorem finish {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ a+b+1)
    (hK : 2*β ≤ i) (hB : i ≤ 3*β) (hl : 2^5 ≤ L)
    (hp : Premium (params a b q α β i H L)) (hx : Extra (params a b q α β i H L)) (h250 : 2^250 ≤ H) : False := by
  have hrow : (2=1 ∧ q^(min α β) ∣ b-a) ∨ (2=2 ∧ q^(min α β) ∣ a+b+1) := .inr ⟨rfl,hr⟩
  have hr0 : Rect.Ready (params a b q α β i H L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact LateRow.supply u ht hrow c102
    · exact LateRow.supply u ht hrow c281
    · exact LateRow.supply u ht hrow c86
    · exact LateRow.supply u ht hrow c457
    · exact LateRow.supply u ht hrow c458
    · exact LateRow.supply u ht hrow c286
    · exact hx.sq
    · exact LateRow.supply u ht hrow c198
    · exact LateRow.supply u ht hrow c509
    · exact hx.gum
    · exact LateRow.supply u ht hrow c514
    · exact LateRow.supply u ht hrow c280
    · exact LateRow.supply u ht hrow c246
    · exact LateRow.supply u ht hrow c323
    · exact LateRow.supply u ht hrow c200
    · exact hx.sq3
    · exact LateRow.supply u ht hrow c427
    · exact LateRow.supply u ht hrow c170
    · exact LateRow.supply u ht hrow c126
    · exact LateRow.supply u ht hrow c389
    · exact LateRow.supply u ht hrow c319
    · exact LateRow.supply u ht hrow c78
    · exact LateRow.supply u ht hrow c315
    · exact LateRow.supply u ht hrow c357
    · exact LateRow.supply u ht hrow c502
    · exact LateRow.supply u ht hrow c488
    · exact hx.gu
    · exact LateRow.supply u ht hrow c340
    · exact LateRow.supply u ht hrow c363
    · exact LateRow.supply u ht hrow c344
    · exact LateRow.supply u ht hrow c44
    · exact LateRow.supply u ht hrow c512
    · exact LateRow.supply u ht hrow c316
    · exact hp.p13
    · exact LateRow.supply u ht hrow c333
    · exact LateRow.supply u ht hrow c331
    · exact LateRow.supply u ht hrow c434
    · exact hx.gm
    · exact LateRow.supply u ht hrow c268
    · exact LateRow.supply u ht hrow c330
    · exact LateRow.supply u ht hrow c306
    · exact LateRow.supply u ht hrow c517
    · exact LateRow.supply u ht hrow c338
    · exact LateRow.supply u ht hrow c307
    · exact LateRow.supply u ht hrow c508
    · exact LateRow.supply u ht hrow c519
    · exact LateRow.supply u ht hrow c439
    · exact hx.guLink
    · exact LateRow.supply u ht hrow c432
    · exact LateRow.supply u ht hrow c178
    · exact LateRow.supply u ht hrow c295
    · exact LateRow.supply u ht hrow c175
    · exact LateRow.supply u ht hrow c303
    · exact LateRow.supply u ht hrow c435
    · exact hx.strong
    · exact LateRow.supply u ht hrow c183
    · exact LateRow.supply u ht hrow c32
    · exact LateRow.supply u ht hrow c377
    · exact LateRow.supply u ht hrow c326
    · exact LateRow.supply u ht hrow c437
    · exact LateRow.supply u ht hrow c403
    · exact LateRow.supply u ht hrow c317
    · exact LateRow.supply u ht hrow c327
    · exact LateRow.supply u ht hrow c325
    · exact LateRow.supply u ht hrow c318
    · exact LateRow.supply u ht hrow c516
    · exact LateRow.supply u ht hrow c199
    · exact LateRow.supply u ht hrow c436
    · exact LateRow.supply u ht hrow c539
    · exact hp.norm
    · exact LateRow.supply u ht hrow c396
    · exact LateRow.supply u ht hrow c486
    · exact LateRow.supply u ht hrow c201
    · exact LateRow.supply u ht hrow c156
    · exact LateRow.supply u ht hrow c23
    · exact LateRow.supply u ht hrow c383
    · exact LateRow.supply u ht hrow c111
    · exact LateRow.supply u ht hrow c471
    · exact LateRow.supply u ht hrow c230
    · exact LateRow.supply u ht hrow c324
    · exact LateRow.supply u ht hrow c394
    · exact LateRow.supply u ht hrow c234
    · exact LateRow.supply u ht hrow c77
    · exact LateRow.supply u ht hrow c84
    · exact LateRow.supply u ht hrow c470
    · exact LateRow.supply u ht hrow c468
    · exact LateRow.supply u ht hrow c308
    · exact LateRow.supply u ht hrow c513
    · exact LateRow.supply u ht hrow c535
    · exact LateRow.supply u ht hrow c533
    · exact LateRow.supply u ht hrow c431
    · exact LateRow.supply u ht hrow c402
    · exact LateRow.supply u ht hrow c190
    · exact LateRow.supply u ht hrow c302
    · exact LateRow.supply u ht hrow c367
    · exact LateRow.supply u ht hrow c515
    · exact LateRow.supply u ht hrow c49
    · exact LateRow.supply u ht hrow c92
    · exact LateRow.supply u ht hrow c368
    · exact LateRow.supply u ht hrow c378
    · exact LateRow.supply u ht hrow c380
    · exact LateRow.supply u ht hrow c469
    · exact LateRow.supply u ht hrow c523
    · exact LateRow.supply u ht hrow c521
    · exact LateRow.supply u ht hrow c446
    · exact LateRow.supply u ht hrow c345
    · exact LateRow.supply u ht hrow c193
    · exact LateRow.supply u ht hrow c216
    · exact LateRow.supply u ht hrow c95
    · exact LateRow.supply u ht hrow c47
    · exact LateRow.supply u ht hrow c507
    · exact LateRow.supply u ht hrow c273
    · exact LateRow.supply u ht hrow c536
    · exact LateRow.supply u ht hrow c546
    · exact hx.tur
    · exact LateRow.supply u ht hrow c440
    · exact LateRow.supply u ht hrow c522
    · exact LateRow.supply u ht hrow c444
    · exact LateRow.supply u ht hrow c433
    · exact LateRow.supply u ht hrow c551
    · exact LateRow.supply u ht hrow c547
    · exact LateRow.supply u ht hrow c379
    · exact LateRow.supply u ht hrow c459
    · exact LateRow.supply u ht hrow c266
    · exact LateRow.supply u ht hrow c510
    · exact LateRow.supply u ht hrow c159
    · exact hp.p15
    · exact hp.p12
    · exact LateRow.supply u ht hrow c552
    · exact LateRow.supply u ht hrow c390
    · exact LateRow.supply u ht hrow c461
    · exact LateRow.supply u ht hrow c291
    · exact LateRow.supply u ht hrow c311
    · exact LateRow.supply u ht hrow c248
    · exact LateRow.supply u ht hrow c231
    · exact LateRow.supply u ht hrow c443
    · exact LateRow.supply u ht hrow c236
    · exact LateRow.supply u ht hrow c417
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.G2
    · exact LateRow.supply u ht hrow c40
    · exact LateRow.supply u ht hrow c538
    · exact LateRow.supply u ht hrow c524
    · exact LateRow.supply u ht hrow c537
    · exact LateRow.supply u ht hrow c398
    · exact LateRow.supply u ht hrow c428
    · exact LateRow.supply u ht hrow c462
    · exact LateRow.supply u ht hrow c125
    · exact LateRow.supply u ht hrow c108
    · exact LateRow.supply u ht hrow c136
    · exact LateRow.supply u ht hrow c203
    · exact LateRow.supply u ht hrow c218
    · exact LateRow.supply u ht hrow c548
    · exact LateRow.supply u ht hrow c528
    · exact LateRow.supply u ht hrow c110
    · exact LateRow.supply u ht hrow c35
    · exact LateRow.supply u ht hrow c39
    · exact LateRow.supply u ht hrow c101
    · exact LateRow.supply u ht hrow c250
    · exact LateRow.supply u ht hrow c466
    · exact LateRow.supply u ht hrow c467
    · exact LateRow.supply u ht hrow c365
    · exact LateRow.supply u ht hrow c169
    · exact LateRow.supply u ht hrow c109
    · exact LateRow.supply u ht hrow c429
    · exact LateRow.supply u ht hrow c474
    · exact LateRow.supply u ht hrow c518
    · exact LateRow.supply u ht hrow c441
    · exact LateRow.supply u ht hrow c322
    · exact LateRow.supply u ht hrow c520
    · exact LateRow.supply u ht hrow c335
    · exact LateRow.supply u ht hrow c393
    · exact LateRow.supply u ht hrow c76
    · exact LateRow.supply u ht hrow c346
    · exact LateRow.supply u ht hrow c460
    · exact LateRow.supply u ht hrow c465
    · exact LateRow.supply u ht hrow c272
    · exact LateRow.supply u ht hrow c498
    · exact LateRow.supply u ht hrow c310
    · exact LateRow.supply u ht hrow c511
    · exact LateRow.supply u ht hrow c91
    · exact LateRow.supply u ht hrow c506
    · exact LateRow.supply u ht hrow c270
    · exact hp.p16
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
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.crossUp ht hr)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using h250
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.tight
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hl
    · exact hp.pcost
  apply u.bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p16 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61121

namespace RedBOneOutsideHighValuationAux.Empty.Grid.GridZone03
open PairBudget Interpolation Packed

def g205 : C03 := ⟨[0x1b82b70e8bc04000,0x33f2d01d80b004001,0x60d8af0b53c04800,0x2bec0d81502400040,0x2bcdd96e2fec04002,0x1fd71a740c6c04801,0x6c8d211ada800041,0x13765a12a23c04003,0x6ffdb203ca45000,0x6815f3cc54000840,0x16d14785c72800080,0x16414ddc733584802,0x26f98f4620000042,0x359db79167c44004,78448120284844033,0x15cbac33834004841,0x92f7d1c1d1004081,0x5c2c952221c04803,0xd07561a5a0004043,0x43cd7a3e204005,0xaf0d4ade0c1800,0x40e97adcee81040,0x40e04db2bb600880,0x339296dd5a441002,0xdac6f0a3510000c0,0x3034ec88e3b904842,0x9db4b2f38ae00082,0x3de7faf33cd40804,0x72e721210c584044,0xdab4a138a44006,0x1776fd6bf981801,0x212b630365e05041,0x85fcee26e0400881,0x208bb1a9eb85003,0x63b2acdf820040c1,0x3f729352b2cc04843,0x612eb64fa7400083,0x4964cba31280805,0xd45ba1258e04045,0x31af7757f80007,0xb0afe3485a000,0x922dc4e70a1840,0x1e20207a8581080,0xb8c2bd1f121802,0x17948b353ee008c0,0x59d1103663e1042,0x4055b0b002e00100,0x1b84391287e700882,0x274f09a489a75004,0x3b1d8a7e17a040c2,0xefa690b19f7a4844,0x7ed3d59ade84084,0x6fa2e0fe63e4806,0x33713d722ce4046,6189957388615688],[256,194,133,72,11,2112,2049,4096],[256,194,133,72,11,2049],[8192,6208,4224,2240,256,6146,4162,2178,194,4100,2116,132,2054,70,8],[256,194,72,11,2049],[8192,4224,256,4100,132,8],4,55,16,12⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v205 : g205.ok=true := by decide +kernel

def g216 : C03 := ⟨[0x39c11a2737be8a0504000,0x295b56176e8fa329884001,0x13447b558f400d40200800,0x37e3692e486776e600040,0x310aa41f61e38239d04002,0xc9948fdcabab279000801,0x137cacde2a072e44600041,0x2935e20d4aab70a7404003,0xe44d462a154101575000,0x29f2ec59d17f1805a00840,0x2a9a64a18c1d73c3604080,0x22d44b858908418e1a4802,0x3347273590d6c693600042,0xc9c17a67680aeae2f4004,0x9f8d748c00f5921cc5001,0x6a381cb7a0ec281ff00841,0x59d661eca72b6973f04081,0x1ef962ee04bed631784803,0x65ce40aedb4f9f695800,0x9f928cd1fb1fbf8b00043,0x7457f4b512e55f4f21040,0x1a2554ef88f950ea780880,0x1babc60a2ae58f77000c0,0x19cfc780d33747e8c4005,0x141d69d3e28644f46b5002,0x139155bc09f57bf1f40842,0xe06ea87a1404d47784082,0x183261410dfa33e5f4804,0x19d5a5c4f075fb2c45801,0x983666cddd48400464044,0x7ab33c786dd4579041041,0x63145216b367b620100881,0x267c2fba9e3dcf8c6040c1,0x3c0111aac5165bfd4006,0x1f7d84259338d3bb45003,0x5c9ec355905e66f1a84843,0x3395c7418a97535cd840,0x1587d3b65b3cc3f4900083,0x15e214a717288f08a1080,0xa0c764815d01076e008c0,0x61067e0812448a8400100,0x301840943e1912de40805,0x1c415b96ef4202a21802,0x3205e9ae0df7edd1c4045,0x1650e9e29d7eb83eddd042,0x790a72e40cfca5674c0882,0x1d6288deba519fda4040c2,0xc5975fb318f464c4007,0x5f7de74bcb32a3a81004,0x3cd389f645651f6ae7c844,0x3633bb07d2b3d30d85841,0x726df394d440a0fba0084,0x7cb4ec8229be988a01081,0xaf840d77c87f0103008c1,0x3b0e9b54e23f0d7a84101,0x33b05320863fa7aa0806,0x3254c337eb898c7801803,0x3f3bdb431479e87ec046,0xf99a6de88108aff705043,0x3bfd6dfe5b0eef0c500883,0x4675e656356fb405880,0x8bd24571f10ae31d040c3,0xcfa79ec5ad8e823810c0,0x400be75a9b85df44008,0x43e0b0e3258606c400900,0x15abb0cb1d27171285005,0x349bd430ba98629a80140,0xa5634126d53755a784845,0x64f7311078d63c9285842],[320,257,196,134,73,11,2112,2051,4096],[257,196,134,73,11,2112,2051],[6272,4288,2304,320,6210,4163,2179,195,4101,2117,70,8],[257,134,11,2112],[6272,2304,320,6210,4101,2117,70,8],3,76,14,11⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v216 : g216.ok=true := by decide +kernel

def g369 : C03 := ⟨[0x17491e5f3425713a6f33264000,0x4eeca9a34e4aaea38b5d40001,0x2788448bb512cd1f5f70ce4040,0xde21f80686228c379c94c4002,0x431a8b98364a29a106b3a0800,0x176179e11969e11d66113c0041,0x1473dea49129f7a97f62624003,0x340a6b6da2e8cb58eff8384080,0x10604a2e3b07b86b58e36e0801,0x19daf6be777c1f622320160042,0x91b9dbdcb65de9b4a318c4004,0x465d511680d38032fb8e60840,0x378df11d0f0495e8921c40081,0x76ec902fc22e752c740b44802,0xcb43046f9f33d1550aa4043,0x1cb951c1bfeb8a8a3206ac005,0x2642f155c0d7d362a8513040c0,0x277f4cfe4a99f93583c85000,0x24252e3a8de0cb9e7301a60841,0xb8bfd92e9896f414001dc0082,0xa1bc49679e0e1e6897c534803,0x3ebc7f70a9460d3d312d44044,0x2a3f6d2d2e511ce2f480880,0x4e509834cab94b4b9f40006,0x3429359ce07403005a52840c1,0x12835a39bc76d04808386d001,0xb127f54ef63fecbf041f40842,0xe71841e0415ed38a08320083,0x83d3a5ad653cef81d3c624804,0x3039d0a87fb79fcfb7b834045,0x10aa9bc7122f8a3e9100fa4100,0xe1ace5f9d7e014e95b45040,0x14762d07f899e8db3501f20881,0xd081256b221ff71faa10007,0x64db73ed38a3d2a112a2e00c2,0xbdf82a16af7bf139b0c25002,0x41b4b6f4ef97bffaae4ae0843,0x28dee87f4d3b48c06ac6a0084,0x21baaf9528d34c565a1304805,0xe03b11bf7331564cef7248c0,0xbbe2356c379327e5dfb04046,0x273496bfc38d6dba2f6784101,0x2d485966ff818616d01800,0xf6a91346b9e73865477f5041,0x12a1daa2b092fbd9715da40882,0x2931f8cdb8dc07a6a100008,0x2023e1643fd53aa516e7e40c3,0x274186bddb445efb42a231003,0x16285e1885a8a384285d064844,0x96c7fa0874140a3f25e18085,0x532b45730dfe26c9680fa4140,0x877909f3a549cbac23a5080,0x6e5c6b1a1a020565a83e0806,0x75bf8afe71ad4ad34280a08c1,0x7f7bbe18b5c20cb72ef4047,0x2fd6f5923b0eb18c0bda40102,0x7af6bb48a2fa6292885801,0x2fe7bfde7ef6a6e8bcb4a5042,0x25b0ef0eea3236b6c413550883,0xe25c4b4a0adb3b1c078009,0x128841baa65de9375783640c4,0x1071bcdf5ab24f29ee41e1004,0x10f81ed4816b5ce095da244845,0xbba3cbb6dadfcc7959664900,0x401b384e9610379c198a4086,0x1445accc9e13c3fc0e2744141,0xd90481301670c0305c1840,0x8a281c6a54980451e5e19081,0xe32370bd35f45a40b234807,0x5d607ccedac1fa33d985c48c2,0x3a8ea55ea5651bb543a4048,0x13f36b202660bc63b57a00103,0xf0eff591264a6df34ca1802,0x33fde6e76b7bc3f0996971043,0x1559e6cb03b554c4a393ba0884,0xdc6fa2aea98c2321a000a,0x3cdc3e17b258058c6b4400c5,0x73554f489c1f1a9669304180,0x34616a00b2b42f34b70cd005,0x1248cff147c53478e0ee50c0,0x218c6aa469cca49f0c0a44846],[320,258,197,135,74,12,2176,2113,2051,4096],[320,258,197,135,74,12,2113,2051],[6208,4288,2304,384,6146,2242,4163,259,2180,4101,197,2118,72,10],[320,258,74,12,2113,2051],[6208,4288,384,6146,4101,197,2118,72,10],3,91,16,12⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v369 : g369.ok=true := by decide +kernel

def g291 : C03 := ⟨[1759727976448,5625445367809,336246753280,8585953148992,3676856795138,3880457488385,1481498968129,10913353728,930951610371,222954129472,1995787552770,8280262836352,1936268869698,117136363521,223632670724,4371827935297,843549919235,1500794323073,27500597312,597486485571,563655610370,508699084928,68329488389,3373889833026,3542378086592,303798159364,361133523074,113579446337,59883588,10586116099,1902848002177,6590185478,6317765249091,950921068737,1133269120,173690718213,535301996675,581133668418,232944175296,35385294917,356289761284,2016686377090,0xfe4ae20100,2372091911,1820113782852,659891814594,207240319105],[256,194,132,71,9,2112,2049,4096],[256,194,132,71,9,2049],[2240,256,4225,2178,194,4100,2116,69,7],[256,132,9,2049],[256,4225,194,4100,7],2,32,11,8⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v291 : g291.ok=true := by decide +kernel

def g377 : C03 := ⟨[0x6d022e5bb04e7c76db84000,0xb424bb7953c6b9699700001,0x17a665bf56ca8b32c7884040,0x591bb69c3b4d6a0bb240002,0x5f29922147eab9361fc4800,0x12bc81b2af531ce569780041,0x2abb1e3b8d6119384f04003,0x29d6a57e886a406494504080,0x64a045acb98f226cb004801,0x1d536cd5a4f9874650400042,0x4f4860260dd36f32e904840,0xb7fe69cd80d27c4534004,0x7dba091c99be8a0d3704081,0xb139ebd00d68fa2c56a4802,0x26251a20b50adb35e35000,0xe752a06129b9974ad00043,0x229961f108da3171dc0040c0,0x27cc15195d5434394a04841,0x635ea5329074c4d2510005,0x1cf6a77aae5e95f5cf1c0082,0x285b9bdf913d58d6560803,0x494abb65af517abc2b44880,0x2a07ba6183523f380291001,0x28c34a65667e3200ddb4044,0x146737c57d749430841040c1,0x1d8fb3da4320934c57524842,0x832bd560a9c354a65b5040,0x495299024b5234fb18006,0xbfffb722d29e5345af80083,0x1478244e67f695d718304100,0x14aa2494876baae78348804,0xccf7a0c065c09c629880881,0x3f0c22af84105e4a8569002,0x13a5fa280d2600d04d800,0x15c1a2d9b2cbd1b7d20045,0x5f3cbd17b09bf76e5c800c2,0x7fc783a792f9b6259dc4843,0x1736b8bb41bab09db3848c0,0x403e83c4914e72d61a1041,0x94198428ddab88bba4007,0x2937549dfd2cfeb1060084,0xfa543cf2d288a9680004101,0x4daa98854a1899a9b04805,0xabd35d08e2b84d239cc4882,0x22444cb54b0fcb96bbe1003,0x4290712f1a27c613825080,0x2a8a446f119463f545801,0x5e3677ead6fa68683e8046,0x59727c3e04c9091d68800c3,0x5520311d5d4a70384b04140,0x2d1b3e843673340c8d78844,0x7f8e1c49bec6958d56808c1,0x16f873574bcb93445159042,0x518ca9dcadbb4c054008,0xaa4683e04fad3c2bd840,0x1152358502ee9b1e47a4085,0xbcbfe5058c095565c04102,0x11b6bce75c56baef474806,0x99f6a4b1b30748034044883,0x9b5d1075c3c6e56e604900,0x4a3a03029b92a72fa35004,0x3d76f8f983b058d2fe1081,0x59ed8914c1b55099615802,0xc65f0a7356867ce1c047,0x26618a1c9e3f662b78700c4,0x597ada555682f1d2a804141,0x12edd53fdb21752398845,0x1de38068c59444f4e8648c2,0x59121197af0bb4d04e19043,0x24d09b1fab10a7aa5150c0,0x73f8b1d4afdf6dbf4009,0x12592df903217d2e969841,0xfebe0f5a6e4d976580086,0x3d6ec9c77b469193680103,0x63a287dbf4c51846f0807,0xda48f7d928342ba5c04180,0x2fa01f1cbaae79483e0884,0x539f45a191ab2cf80480901,0x18fecf78c77abcc7d15005,0x2776fd0611569bd37845082,0x6a790a5d6597f9603f5803,0x1d4f865a38f0547780048,0x2070a990f21f4a5725880,0x1165a86934634c312800c5,0x1e0ca4b16e9ab1309404142],[320,259,197,135,74,12,2176,2113,2052,4096],[320,259,197,135,74,12,2113,2052],[6272,4288,384,2305,4226,322,6147,2180,4101,197,2055,72],[320,135,74,12,2113],[6272,384,2305,322,6147,2055,72],3,82,15,12⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v377 : g377.ok=true := by decide +kernel

def g230 : C03 := ⟨[0x121bb02be158327b200000,0x568482464b8923bbe00001,0x4dbf52b331cea9e9804040,0x1942af7d462379e9e00800,0x18b317761fe7059b600002,0x6fbccd4899d11ed6200041,0x98d3f7985ba4fe4ee04080,0x2231413918d6eeddd00801,0xd7c67ca162e259b900003,0x2379b556b3dab44e300840,0x361e739ed1399de8f00042,0x15745af9795259e801000,0x1766c43efa46c090000081,0xe5bddc927aa39eee00802,0x189a70c51729239004004,0x8188b1d17ae294930040c0,0x497e6b1a8d03b449800841,0x182dd37054a78e2d800043,0x31a4e1de1fc31c65e00880,0x35193c5f5654667585001,0x1fec9aa444ce02fb600082,0x15ef7d1ee6c08db7b00803,0xb936456483656e680005,0x6c12038f41f3fb241040,0x1631b54e60acc7c36040c1,0x6deb23f5554f990d80842,0x74907e2c12ecd77fc4044,0x176228a03e4f566a5800,0x44eb06fd6a786258004100,0x806cfc97b221753d100881,0x531e7c845b4e6cc8e5002,0x2bd23d2770c82f70d00083,0x987c14cd886e450da0804,0x2b38620dfd1ef2de0006,0x119e20ecb1804b545008c0,0x76607bc7b4cccf2b05041,0x1ebb6a64d12a0a137040c2,0x2a7a7119eb58c016800843,0xf4036d6a5979a3b04045,0x58827056c6ee43341080,0x4678d00834c209585801,0x2778caa47fcd24c800101,0x357158505420355f80882,0x1a799c121e17f3be85003,0xdc97670201b30c940084,0x14f2a6053c9a366980805,0x3bd148786f84dd84007,0xffff33cfda605025840,0x1a83d11dc7861b73c04140,0x407952afaf564e788008c1,0x1f9ab16197ac30b065042,0x11cc097fc0fd04898000c3,0x1bb67708ad32e270820844,0x5c1a346334c884a60046,0x6923a2af3e699de000,0x589752e195b960e400900,0xb7ca021c34f77c9ec5081,0x6261bc9689cbd1da1802,0x17972f83442ef3eac04102,0x10d552d49ce31c3ba84883,0x1adcb38a7e0d0f2415004,0x23f18db662ccad84c4085,0x10107c6400e090d364806,0x268eab076366aba8008,0x7509d4ec46a6aae410c0,0x76c8f33d6421fe3a5841,0x8f2cf41c709c660800141,0x2ad03abc936d1a4a5808c2,0x7ac43e71d6becf6321043,0x6a95a27e297d2524400c4,0xd2044e30ddd0ce80a0845,0xf99248ef18df8424047,0x1e7dca8b75bc4ec1880,0x858e7980d5f08e8804180,0x47c7735d0d9dd02001,0x6270b68b9c17319900901,0x16cd7ace5646c645bc5082,0xdf1e9955abc3e4041803,0x4f5d5b03932bf27b04103,0x198e4d2e043f5822c4884,0xde4125f128291d985005,0x2052674c7f3598bc0086,0x23d40bd4f9f8793c4807],[320,258,197,135,74,13,2176,2113,2051,4096],[320,258,197,135,74,13,2113,2051],[6272,4288,384,8193,2305,4226,6147,259,2180,4101,134,2055],[320,258,135,13,2113,2051],[6272,384,8193,4226,4101,134,2055],4,76,16,14⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v230 : g230.ok=true := by decide +kernel

def g325 : C03 := ⟨[0x1643a1afa9b0b6684000,0x1ae21f849767cdd04001,0x160ec062b66a24604040,0x18c0766934ef93044002,0x170df78c98913efc0800,0xf06cef990b355584041,0x1fb26fb64f456b44003,0x299944b1dc83ca9c0801,0x20b949e207407e484080,0x25b9e133b8fc92dc4042,0x1617be7f89a875840840,0x7eb4ae52c37e5b04004,0x88800d2dd6e39784802,0xd716c5a0de48fa84081,0xa1dcfdd287f1981000,0x1981a2ea775e86800043,0x55937231c9b226d00841,0x14e9bdffaf5fd60840c0,0x1a0500f794d55d24005,0x107ddb98965424544803,0x4ad356d4b59b00804082,0x365dec1c6e1b8925001,0xd8cceb874e3ea300880,0x117b6e60cf56e190044,0x2302b7ebeca910160842,0x999cbef0545275000c1,0x1b539a9d1b87b8006,0x18a2363eb3107091040,0x6e04d0a33bb85abc804,0x37076e63142223c0083,0x1902246badb79fbd002,0x2f1952bae04fb92c0881,0x12561ab623a9d800100,0x1e65908f02527184045,0x5ccc1a4a57d04d800,0xbd5ea1b7b3cf7484843,0x28b2c5a88b4d5b7440c2,0x3d773f19565b78007,0x38560be0f8f3781041,0x51336c1be79917c08c0,0x2ffe2153d6df36e8805,0x2c941d85fddf2e60084,0x3ea54fc62353ce49003,0x27cb1eb120e2d70c0882,0xfdb681a52eb02600101,0x7d97bafd4c59f5c046,0x212dc278e8008ad801,0xa127d5783be15e1080,0x26b2b968670b7b3cc844,0xa11f6474e5875c40c3,0x1a56a2d9a3a0b4008,0x1a6bc848537b2b6d042,0x158feb990e6d891408c1,0x2d1b23580b65f0806,0x5c66957cea04f04140,0x1534615aa1256620085,0x12eaca3640337d840,0xa8e43abce6cb031004,0x3c8970eb837033a40883,0x128dc45ce8f9a2dc4102,0x6dffc6f4f3f948047,0x54dbda54bdc6f91802,0x1da09ed2b0fb9aa1081,0xd3cb2251513a140900,0x32ff184d5735ee0c845,0x277de60bea3e66640c4,0x3c5b26366a0b4009,0x7d191d9fa89135f9043,0x14c8f32e3f731d7c48c2,0x508502df88f5424807,0xb85f97a4bd2c6900141,0x20691a59a0ddc04086,0x40164bc71905cbd841,0x2819d4b92dd25210c0,0xa634e12c729e535005],[320,258,196,135,73,12,2112,2051,4096],[320,258,196,135,73,12,2112,2051],[4288,2304,6209,321,2242,4163,196,4101,2117,134,2055,9],[196,73,12,2112,2051],[4288,6209,321,196,4101,134,9],3,67,15,11⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v325 : g325.ok=true := by decide +kernel

def g379 : C03 := ⟨[0x4e0f8414033c59022b0a00000,0x12e09b64d7f0cfae79c9400001,0x1c6e08f8e3002b45fe97604040,0x2316401a7935a53cf8e600800,0x1fee3eab6058aba60322e00002,0x2d8b1c5f0bd6586a205d804041,0xad2300cd73706ef8b3000801,0x242e4abd1139b9f3c9a1800003,0x28b69a7529a5ca4613ec04080,0x7bf1628b789df1df1bc04840,0x305cb94a0e069f1c397e404042,0x132f3f14bbac83edaed2c1000,0x17945e200ea175da7f384802,0x8950cec1261b64a731fcc0004,0xe83ac6f41ad4ecad1d800081,0x50830132cfe2220b981804841,0x9efb292ce8ba3db5fdd000043,0x1f6320cc7be7dad2095685001,0x824001ad716b97cc30ac040c0,0xac1995b4ce117540d2bf00803,0x1db2cf143b3f4434981780005,0xacf93a6ffb17cf4d99c500880,0x1c2ff857283d2397ed7ef04082,0x135942bc90b1a9113d6b41040,0x144f6cdeb79e47c0f500084842,0x16debbf8ce069a2e9a2e1800,0x3c310dd9051b45c2767740044,0x339477c48e51d22f34c265002,0x1f62af7037d705fa9c80040c1,0xa2018d32db9e27dff06920804,0xdc458b732e964b53e460006,0x2e61f670b155d2bd420c00881,0x28ae4b5e7767a6135d2c00083,0xd1b11bdc01bb769ddea05041,0x344f1cbf31386131874c00100,0x674f876333ddb990ad4800843,0x23ecbfa4a531400127405801,0x31a9a44d8a89130bd88a00045,0x574b0cd99fb9d0aebb82008c0,0x7e7a817d1967a4ba83705003,0x109e2f559688adfc06256040c2,0x25ce4159370040091a2200805,0x12f986f3d4f9990d13ee81080,0xdddcf3a76453067e8900007,0x349cfc218c992d2e7392304882,0x17f45641ab3bcbcf763e1840,0x4e9242a6dc8bb9bd839184084,0x4f4b90ebf2cd61c03e5a65042,0x6153d25adbe523bb3e6000101,0x28bae19d20849a70f3a000,0x1e0a25b75b5054d1c88b120844,0x31a98ac1ae8b9bccdd2a1802,0x3976311c84ce6ef90c160046,0x11720b1daff1d364ebf9c008c1,0xa1fd484d2583ccf5c8f35004,0x8938e5057b1fc939d0fc000c3,0xdd62f02e6047aff64f664806,0x293c0437be3352d7129f05081,0x182cca864489748c8c400140,0xc2ba27bb6725ba367b8008,0x3f00191ae59aa15b2f2b604883,0x5164a15043312837aa05841,0x562aa9608a87d622e7900085,0x14690dead70ec63caa3e00900,0x258b2b37e3a3540a702485043,0xc7843c7bec82370028da04102,0x39c17609b0d387775dd6001,0x152f6c46ff0e23929a7d900845,0x7b55e4e442cb88c232bc10c0,0x41724f4f21fd77caf96c1803,0xe31b5460d2176784a580047,0xe4c9ad42786aa4f69da2808c2,0xe47405b75b7bacf704e65005,0x1158b50d7245bd492ef81880,0x6fd9a347d50b0bbf67a440c4,0x2e25e93bf3592aaa4b3c0807,0x3d65a4ae15dfd2b3f82205082,0x5cadb8cbb9f8929b189000141,0xa0cdbd428a73ef021b0009,0xce9c78b7678e5bace02040,0x1e5963026671adc17aa3384884],[320,258,197,135,74,12,2176,2113,2051,4096],[320,258,197,135,74,12,2113,2051],[8256,6272,4288,2304,321,4226,2242,6147,2180,196,4101,2055,71,9],[320,258,74,12,2113,2051],[8256,4288,321,2180,196,4101,9],4,91,17,13⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v379 : g379.ok=true := by decide +kernel

def g229 : C03 := ⟨[0x7a3eb1b18d156200000,0x2311eee6ca3b27e04001,0x18fd876c87e65b200040,0xc3d3fc9274d3fc00800,0x1c46de791debd8c04002,0xa9211fde18a25004041,0xbfe81f29d6dd7800801,0x14b2260b1a8415c04003,0x9789a9ef737b8600080,0x128934bb873704900840,0x71efdbc063551100042,0x1ec04dd1c6235645000,0xad8c3b3e283be80802,0x86daa5d606f2ee44004,0x2cd9cd762f2989404081,0x37d2ba709ff73ea00841,0x592574fb0266ba00043,0x70b80d6b7da04c05001,0x160f4566526639a04803,0x30bdf8a82681204005,0x111a2134b1a0396000c0,0x23188ce0b078ca00880,0x165c009c2434abe04082,0x4ce1decb8d7f985040,0x399a58326ff209300842,0x9418cf8e37d6d584044,0x1420b7b46e14281800,0x9199568f63f21585002,0x7eb92c90e4f17784804,0x69b290435b88080006,0xbe3cc707559fc8040c1,0x1cdee68b36897ce00881,0xc541e39594a3c200083,0x5151869210ac6185041,0x1f8d7ce909d986504843,0x406b763519925584045,0x6b611043bcde1400100,0x4945d6fa64eb401801,0x194942721d683f05003,0x1dca77fe2b52c04805,0xe7d493bc5fcf00007,0x9a8c4b90251ed008c0,0x14355958e64252b040c2,0x2942fd287a61285080,0x47901742a12090d00882,0x567044384671d580084,0xfc77f8ee225521840,0xf7d14339f9e86525042,0x214b82b9eff787424844,0x498a139b2be8de4046,0x165a5c7ec6503a00101,0xa26fde063272a000,0x820a2aa690d7a61802,0x35f847b9365a5171004,0xe14dd5f83701ea4806,0x49e2313ffb4fa8008,0x20ec55e2acefde048c1,0x6741163899d6aa040c3,0x3b11faa33e69e081081,0x28720b74e71c9ff00883,0x5d1693d14d7f784085,0x1e8cfa52b1035600140,0x35bce31f29c5101841,0xeaf9781e7b40a285043,0x581ddf82d9163204845,0x12d83a913baa084047,0x2b4d6131c824504900,0x45477203de2e300102,0x15aa68f9a33c2001,0x97b61813f4349c1803,0x128ee7cbfe940541005,0x52f4e44ec0f08c4807,0x3a86cb153c544050c0],[320,257,196,135,73,12,2112,2051,4096],[257,196,135,73,12,2112,2051],[4288,2304,320,8193,6209,258,6147,4163,2179,4101,2117,133,2055,71],[257,135,73,12,2112,2051],[4288,320,8193,258,4101,133,2055,71],4,67,16,13⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v229 : g229.ok=true := by decide +kernel

def g376 : C03 := ⟨[0x11e25d6b710af92bba04000,0x11b9768b34025388b404001,0x1622c3e21b3004fad204040,0x6a341c32d4a7163fa04002,0x3021c490d4814675e00800,0x19e542f366185d5a4004041,0x16db520163325f3d004003,0x585cc72247c358ff000801,0x178995d5ac2fd8214004080,0xeb629ffd7500687e204042,0x39ae793144db4258600840,0xe89892494099607a04004,0x5f133a34a8165fcf004802,0xb6414f8400a311ea05000,0x138bae4952d5adb5e804081,0x28556aa6e1a89f70800043,0x11d790d254979ea26800841,0x67fd4ae833bc49ab04005,0x778a874acdc2e540a04803,0x245f922fd16287df305001,0xc8afbf6ee95b59f28040c0,0x1654238b8ff8ed96b204082,0x1deca264dc8a1506a04880,0x1dc4db418baca4f2380044,0x2ea6a0f1c97ef77e100842,0x381f6a0347f61b1085040,0x8ccaae23ed68f6ec4006,0x2b793585610c6676a44804,0x210c01a6cd83c2a6145002,0x5e967777f82c71c5800,0x38b14d68986cb1610040c1,0x555202a9cd54ad63004083,0x2172f19aeba9fa81000881,0x2e5e641e4c62ae6804045,0x89cfcd7f896aa033004843,0x2181a44998e55c1e805041,0x5041546b502222d6004100,0x3173c0ed99d6a900007,0x64c9fcdfed02eb5300805,0xc4d49f6a03aba4b701003,0x10d84b91c252ce5d01801,0x76125b5297b2247a0040c2,0xa208334aed2f6540048c0,0x11c59fe066647c7a380084,0x4a5ff6e56e168639300882,0x12463fdec0a3d2d085080,0x1ddea51f27736c8cc4046,0xb5a2a1a1e2b933aec44844,0x5468adc67c0e12f5b45042,0x164421c444266b841840,0x1aa4b27f563a337c04101,0x895298d783395e3c008,0x2e3d72d0d06e992e60806,0xead9a0ee4793df2031004,0x25d6d30e58dcc09d61802,0x3dddcd36dab6d4da8040c3,0x125757843c97e24a000,0x28d32502a93384788048c1,0x828ca8d3ebb5de7000085,0xe17cf51a657bc39b000883,0x10d1534862e6749d001081,0x1780b7cb84c3549ac04140,0x209db8421fc29ba80047,0x25c2b389717d5376c84845,0x1ffc5ec21fcc1b10685043,0x2dfbd0e09834be881841,0xc56435d142c5387804102,0xab0e7b1eade1b64009,0x59da64b67650787804900,0x368d35c406c54fc84807,0x2154dab11398375245005,0x155a06811420826f81803,0x1003cbc6cadb8fa16840c4,0x71525c60a3cc1ea2001,0xddfaeb0d6d4a21b65048c2,0xde511fd75d29f3a850c0,0x5f9fd25ebdff67004086],[320,257,196,135,74,13,2112,2051,4096],[257,196,135,74,13,2112,2051],[4288,2304,320,8193,6209,2242,258,6147,4163,196,4101,2117,134,2055,9],[257,135,13,2112,2051],[4288,320,8193,196,4101,134,9],4,78,17,13⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v376 : g376.ok=true := by decide +kernel

def g228 : C03 := ⟨[0x95a2e560ba84000,0x32b38ea83204001,0xcff54052ad84040,0x387547d1a5c4800,0x47622a1bdac4002,0x303700799c04041,0xfb3cbd1b804801,0xa6218efb8f84080,81046598771015683,92307456473712704,0x6e6520bc24c4042,0xac52e44eaf5000,0x535b68ac92a4802,0xd3fe7342e00081,5825604577869828,0x2f841e5a3e80841,0x7192f0af42840c0,0x1cc2fb008d80043,0x47ef9bea305001,0x286922c26d04880,0x394de78ac604803,0x65cf11eb5e04082,74874772771131456,0xf880fd4304005,0x50a8b55724e4842,0x1cb86105d4000c1,0x4248f2e019800,0x8074d3e06f0044,7732265096564738,79372398741162113,0x369852cd9604100,89597209984485380,6837715715768451,0x227d8a226dc5041,0x3b3e9ef50c006,0x165557a6a2c48c0,0x50bf3338d084843,0x24ccfddc43c40c2,5638623807870977,0x673381d5f65080,5926841298976837,74109358025150467,84104782123108482,74531647246041345,719742807382080,0x6a4c1f056d0805,0xe3906baa64084,0x2f54933281f5042,0xedf16f834007,0x9ed552bd8048c1,81230706487869760,0x52ef456b2894844,0x46e0b2da4000c3,6844468039407618,0x9e06aec0485081,0x3eeb06e4b0046,0x951594b1dc4900,0x79606d43741004,0x231ba7ee7480883,0xb8ab89846c4102,0x29de3d0ac01841,0xf6740d5260806,0x2da4cab35850c0],[320,257,195,134,72,11,2112,2050,4096],[257,195,134,72,11,2112,2050],[4288,2304,320,6209,258,2179,4100,2054,70],[257,195,72,11,2112,2050],[4288,320,6209,258,2054,70],3,49,13,11⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v228 : g228.ok=true := by decide +kernel

def g222 : C03 := ⟨[0x3f73fe389233c02fe00000,0x229e1ef82e89583fe00001,0x4d8918c41cb601f8480040,0xb99e3769507402aa00800,0x1edfadfa31b65100100002,0x233f1bd1f50b41bce00041,0x777db88cdfb3620a00801,0x3b8921cf93faaee1b80080,0xd1cef8b2caa7ca6444840,0x4b534d6f4b305cd541000,0x239fb543dd8db79800003,0x15bb6ec5e990db067c0042,0x26e4711c9f21517ab80802,0x24ac7d7cdcab0e86e00081,0x2796e49191750f4fe84841,0x776acb8f59578ca701001,0x180c3b47966f6fbf40004,0x18ab66b42d972345f000c0,0x39a05b9e03027648c0880,0x43868149068933bf71040,0x6db1ea291aadeefb84043,0x10ff8b477df7cc939800,0x152cb3db6f8478ecf00803,0x222bc41a686a9e773c0082,0x2a9a2474ab695ad6520842,0x222f0ff6f640e85b89002,0x27ea2f4b9c0caea00005,0x215207dfe7a04e2a000c1,0x198a7203051499e9a04881,0x116df33d94f0d7cfac1041,0x4e2319dd5591b0970044,0xad185ce1f19c705400100,0x5901fd9f5e21356b5801,0x3e97d244ea7fc80348804,0x2f5f702724bec4d7c08c0,0x19b96c5c39b1f73c31080,0x38f85380a2b0e84a04083,0x73a6ad079cda4c1840,0x35167466f568a118180843,0x2e6d44287143f36000,0x677c54013064118235003,0xa7e55cbe7e0c410c006,0x12580a3e05ced8ab0c00c2,0x1e47c8e27523261a3e4882,0x17790678d77783a7801042,0xab917fd64cf832bc0045,0x5438fba6b9a732a204101,0x1e779af1b7c333225802,0x15fa606efd2b313d94805,0x62dca7754eb24f53008c1,0x2531ece42dd1f86f81081,0x2a39adf62deb7558d4084,0x35263795e2d3e27f00140,0x37d797cbebf737605841,0x1a984745358e4847440844,0x192d58c29f78312000900,0x3df10115ac106406001,0x1ef347bbbe495ce1b5004,0x74c1ffbdac1ce70007,0xa9e00f1755a8501010c0,0x4617bd241832afcb000c3,0x29ba6e2bf2323e01880,0x52d45477332ca3a384883],[320,257,195,134,72,11,2112,2050,4096],[257,195,134,72,11,2112,2050],[6272,4288,2304,320,8193,2179,195,4100,7],[257,195,72,11,2112,2050],[6272,2304,320,8193,2179,195,7],4,75,15,13⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v222 : g222.ok=true := by decide +kernel

def g161 : C03 := ⟨[13189120,37371905,30738432,4341824,41107458,29689857,1675264,15990849,9256963,12978240,14944258,3231745,7815296,9060418,4243460,40503361,16582659],[192,129,67,4,2048],[129,4,2048],[128,4097,2113,66,2051,4],[129,4],[128,4097,2113,2051,4],2,14,8,6⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v161 : g161.ok=true := by decide +kernel

def g175 : C03 := ⟨[3261230759936,1331736676352,79126843392,814585741313,4570884212737,412803846145,5980246261824,517024254016,88984080448,525946257410,1116589475842,189176451074,922800767041,6725467637825,943582367809,152716066819,4349966958720,18530371587,985236965504,1466575491075,81129525376,520847097922,1928794753090,766716039234,69668552708,749326844033,469809891332,4352898500737,52100878340,819727192193,89171427395,1980079030464,528099854403,564958070976,3328495849539,6079168517,15936409792,262605832322,129678051333,1484358043778,421445783557,1459324342402,14956183620,952882970817,247308372036,2506462333121,1254431264836,1548206086,461635735745],[256,194,132,71,9,2112,2050,4096],[256,194,132,71,9,2112,2050],[4289,4164,6],[256,132,9],[4289,4164,6],2,31,10,7⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v175 : g175.ok=true := by decide +kernel

def g269 : C03 := ⟨[28296626176,11888510976,3896381440,106035429377,165982373889,3681980417,1238646786,176501295106,47979515906,9290514435,18260510723,7475822656,9767899139,52048185408,1287012356,3408400448,25265326084,75979046977,37477945348,11346659393,221888517,30019162177,2308573189,29407854658,39594496005,124765341762,143998982],[192,129,68,8,2048],[129,68,8,2048],[4161,2114,4101,6],[129,68,8],[4161,2114,4101,6],2,25,10,5⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v269 : g269.ok=true := by decide +kernel

def g413 : C03 := ⟨[0x375362849f84000,0xa445b470f084001,0x98b05db99800040,0x1c31488680c4800,0x4fcddb66240002,0x17e9ffe683204041,0x1d24523c3d900080,0x4fa3c52d880801,0x5eac9d1c4844840,0x2d9013192a80003,0x122f39edd4744042,0x2d87410fdb80081,0x17763ca25af000c0,0x302e8b61ad9000,0x1cbba36e2750802,0x948c116b3404841,0x4fc3f93c898004,0x66560f5eb084880,0x202be5a50000043,0x13b7b9128da84082,0xea26553e46800c1,0xd51cf2b1efc0100,6953101894881281,0x3b9c1a5da41040,0x2668ee223f84803,0x88220de27380842,0x6c2d0709184005,0x18c4b29dc6f84881,0x41bd6e6d9440044,0x2a9b4924bbc48c0,0xb4cc10892d84083,0x3903d64711800,0x38a5a880ef400c2,0x58c35f0b5800101,0x59b257c7315002,0x458424c9ca00140,0x1ee79aa59781041,0x16b658a4f414804,8934636756111488,0x1be35c90cc00843,4593586880331782,0x3c16572fe8b4882,0x44bf7d7bb80045,0xa76d9624eb448c1,0xdfc8d774878084,0xefe43261304900,921065581811713,0x51c3f5452c440c3,728499292215360,0x41717322e300102,0x272341c43fd003,0xc111ba6c700141,0xd5ff0526c61042,0x39a9008df28805,93059840498729344,97742063974551681,0x338d89bd8764844,751066240258240,0x94413fcfb8007,0x565ef23bd7e0883,0x6ec9ff2fdc4046,0x75e0a09861848c2,0x1f155b40f890085,0x2984bd6ace44901,0x90bac1ee99802,0x3d983a6907c40c4,6261355227007296,0xc337518981841,0x2d98800354c0103,0x515de067391004,0xf87c388c1880,0x504e295fa64142,0x1be248cd8245043,0x2902002bf58806,7275514392740225,0x46589d18c4c1082,0xeca2af19ac4845],[320,258,197,135,73,11,2176,2113,2051,4096],[320,258,197,135,73,11,2113,2051],[6272,4288,2368,385,4226,2117],[320,258,73,11,2113,2051],[6272,2368,385,4226,2117],3,50,13,12⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v413 : g413.ok=true := by decide +kernel

def g344 : C03 := ⟨[432093003776,39568539649,1122659991616,507581171712,129405698050,78158757953,1484204015744,689302538241,367299280899,20182353984,1099927519298,37159030784,1150453563521,661222787074,179852394500,1589964701888,185905465409,420980981827,108418304128,129978945537,42944708738,109778700291,71996133440,73809723397,320065257665,1203734251586,7974508544,697948291140,721200611584,1234452891777,68138323970,1922000486531,6664570884,286519331008,152819519553,14625947654,2127409594562,496524920899,30284451968,13402396673,29282762821,0xed84500101,284499921026],[256,194,132,70,8,2112,2049,4096],[256,194,132,70,8,2049],[4224,2240,6145,257,2178,69],[256,132,8,2049],[4224,6145,257,2178,69],3,30,12,10⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v344 : g344.ok=true := by decide +kernel

def g311 : C03 := ⟨[0x45c5e0e8cbe2c2bd5f65e9f34000,0x20b7cf0a74c96c79d22df8e338001,0x38418d090ee6fdb25a353842a0002,0x12e891d411255fa83de3e19b8c040,0x28da27c16dbc7bde963fa1b4003,0x18b5e153f10cd7c2095a3c5a44041,0x2571229d57f5e981efddbd513c004,0x2fa69f02d2d507e7d07472154800,0x5d2c48275fe5cbe8343be3adc0042,0xd48b45bb1baa462b18d558810080,0x1b473580345a9ea43e615cec64005,0x441ecf31607dddcabaa2a4864801,0x6ef91b9938eb845ae97e56b9a0043,0x2af5f54b8e861a85daa956d114081,0x29cc7dd2962c5568e6e936ad4006,0x5d577e302e0fc991d7cba50f4802,0x27f93ea7b961a687e91ab24430044,0x4e3b2c8ffb56c2753550a9e84840,0x1b7fdfcb8d45ce21f8ba317f84082,0x1dab4340ea088ed338b610f8f00c0,0x114b309ea8894f6b167d99650007,0x15388073d9cd8fe34efec6054803,0x1efd6c9003811473c0ff99cb1c045,0xd3f19e82e82719cf3bf726724841,0xfa2af57e2336667dfa8bb52c0083,0x18e90d221a3623f0ba254cbde00c1,0x218b6e733e3f0c9d9539fcdc008,0x648ace09b29d71235e8315300804,0x16d6ddaecbc7491a8da57ad9000,0x12bc293270aac25fc979424424046,0xefff402b391097a5d04b13a64842,0x4967e2c6da88928aeead086440084,0x39cd942d6e74df8b4a32cdfa4880,0x131999e461979bbe12656062400c2,0x69330698f9f3bda0e52ae28009,0x1a97ff46f87426c2b44480ec0805,0xa23fa9bbc25c77917b1804d10100,0x619321eedf0172ff95d250a1001,0x22956faaca95a0ea29be4e964047,0xa038d320efdad3b13211ca4d4843,0x1d9d23fce9ca072bfdba2ef300085,0xf27e5a57f7e0b25c0c1cd6024881,0x27ecdbcc7533504a2e1aba1b040c3,0x9b163b543aa840fbbc67d4400a,0x1e8dd34a26f770876b1a14564806,0x5c8b35b25739bd5c781c08418101,0x1f998e59028e36b849092795002,0x1059986cb0bd6722b6763274c048,0x8d383ae661707ca665529b820844,0xa306ce961ff8f1ab6939201040,0x15cff67d2f31e971eec1e77f4086,0x99e851d3b8d5ec4d020699424882,0x11a1148b6e44395c18858321540c4,0x180fc1e525e4215fd7cfcb400b,0x169cee8db207146fee23476a48c0,0x346f144c4048a17d95424b9d4807,0x1ca86cfd02532d7007faab7f80102,0x7e66329213cbb20b880edd91003,0x1cc91e9acc34aa5385a0e0a4049,0x1198a21abbf4a0ccb5b746e24845,0x4f30a63fb33b27ff605ad5018140,0xaea676056fdff3a9bd8145a9041,0x8eb6769aa5112e6f8826d0c0087,0x18d45a5bbfe1432791523f0174883,0x478fc5c9e7a90e9f4db503e400c5,0xb0988dd85dbd9572d574b400c,0xc76ddb43519f87d2082807a448c1,0x14072adf493cee349d980a344808,0xe685035b4c024c2434f214350103,0x75e03658a208340c66f8de29004,0x6d5ed6e947c7fc7a1d287a404a],[320,257,196,135,73,12,2112,2050,4096],[257,196,135,73,12,2112,2050],[320,4161,2241,2179,259,4100,2117,197,135,2056,74,12],[257,135,73,12,2112,2050],[320,4161,2241,259,4100,74,12],2,104,16,9⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v311 : g311.ok=true := by decide +kernel

def g170 : C03 := ⟨[0xb7a3671feb2ef914000,0x25bcbe3732118d00001,0x1625b5f357032644800,0x223fc6354a871844002,0xecd642bb30c17b84040,0x43b9ebcc6ac5c684801,0x2403b995d2e7e91000,0x481b066fae3ec84003,0x2d3e8d3ee1bb3d00041,0xc747555a293ca944802,0x3c0580b0cee9b900840,0x412e0c4a5151465001,0x7de481efbafc174004,0x336b6050cfd12280042,0xac4bef7a6e71fe24080,0x3cac2cc32a2c39800,0xadf4e57b3b4c444803,0xd940945275ed380841,0x39abf08a19e673f9002,0x6e594cd73521905040,0x13edb01d605aa0005,0x1b74dc9392973b80043,0x1771c585b6f0e404081,0x1f80cf227e067d1801,0x1ad0aaea3fb031e8804,0x16abd5aa208be2904842,0x219d8df11ce25b40880,0x32b2928c1efcadf1003,0x36ef0e6485fd1685041,0x24d24dc6a6b068006,0x84c5a793bbe3384044,0x16a8346fad99d40082,0x3da5d3028b04e2440c0,0x1d4841b096b4d69802,0x12c5367a7dd389840,0x669ec58c28ff6b0805,0x87d7f543919a7d04843,0x42c09c06c8472480881,0x7dc717696b6ca3d004,0x602bd75fb0ca7a9042,0x7b2a7de9470c95080,0x13966bfcc3f90007,0x20795d1e6140b84045,0x1ad30d4e21c86480083,0x33a7148ab2f52000c1,0x934daab6bcfe9e5803,0x35450eae757b681841,0x26b4309936dbcec806,0x7fda423d07c6aac844,0x3747ace9f03253c4882,0x61ca5310de1eac08c0,0x9960813609a1045005,0x4cb5389e9ebdc401043,0x1bd0a0ec0b086605081,0x71b851576b5c008,0x13c5797f98a30c046,0x3fc97ac9445bbb0084,0xad2b6487ef899440c2,0x137a85c6ba5ccb14100,0x401c4af87e4f205804,0xd97a26700776341842,0xacc49cc1f3905880,0x400a36f4a87fe4807,0x1527f1aa4c740d80845,0x4bc9398f6bfe8404883],[256,195,134,73,12,2112,2050,4096],[256,195,134,73,12,2112,2050],[6272,2240,256,4225,6210,194,4163,2179,6148,132,4101,2117,70,2055,8],[256,134,12,2050],[6272,256,2179,6148,132,2055,8],3,65,14,10⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v170 : g170.ok=true := by decide +kernel

def g283 : C03 := ⟨[0xa1c4c8238fb24000,0x8f922920e1400001,0x1e6af83246144800,0x6c1a032b71e44002,0x281de2d4b47f84040,0x16f89513ff904801,0xe8db78ff01704003,0x27363482783600041,0x1afedd8a85f21000,0x456d6475e8800802,0x9e7b1d96533e4004,0xda5d75498440840,0x291c2957be2d40042,0x46e28463053ec4080,0x9bc56f68e641001,0xe7b43a4583984803,0x10438c30da140005,0x1dfe98f4cf904841,0x101f12f2667300043,0x130ab759890804081,8628008183683072,0x750359097b8c5002,0x91e90397f6244804,0x1687fe205a261040,0xff3fb4ae6f00006,0x1ef32e0ba6d44842,0xbda7ae3ab01a4044,0x3b52e91511440880,0x81bab95ca7f40082,0x313f02300225801,0x1bf86cc36204840c0,0x4704e573710a5003,0x457ce56b38c64805,0x2f177de115581041,0x1b6807e1b320007,0x9109c8cc7e04843,0x43031de798984045,0x130722ab937200881,0x18c8d219d7be00083,0x1e86835e6df1802,0x489011f434e040c1,0x8cb5c4dfbc441004,6270958317967424,0x363f4ff86af14806,0x3817e9ffd50bd042,0x422e18afb40008,0x6dfa0c2e4091c844,0x87f8b9501c11080,0x215d9d4d46cc046,0x5704cf16606e4882,0x4dae93a49f590084,0x4021fc8477448c0,0xc5f9a8a38fc1803,0xbcaabaa969a440c2,0x20d1e92398881005,0x26d157a15705841,0xde669ba8533a4100,0x1226fb6a7ba44807,0x125b750ceec905043],[256,195,133,72,11,2112,2050,4096],[256,195,133,72,11,2112,2050],[4224,2240,256,6209,2178,194,6147,4163,2116,132,4101,70,2055,8],[256,133,11,2050],[2240,256,6209,6147,4163,132,2055,8],3,55,14,10⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v283 : g283.ok=true := by decide +kernel

def g280 : C03 := ⟨[0x1736f0114d9613f68bbb704000,0x35680bcaed9b803df802800001,0x3f904434a8326054e53300800,0x4e094b91c95a4d3876f8700002,0x46350bf9f8e4544a1e0c804040,0x294b535e015cb840749c904801,0x1235093197d5d3703ccd900003,0x4607e62b1fdefa683c13804041,0x909a35c4d2d67d18dc221000,0x5710e32aaa58ebd938f6544802,0x6bb751d24241abdf5335e4004,0x19074736f4d7445ce4bcd80840,0x3545f0953dc6ab718e33380042,0x12207bdc323a49ae45c6304080,0x861449cc46740fbea2c785001,0x2c4f7f6fe09e079fa70c404803,0x5624c47b7dbafee4f06084005,0xbc7eef44dbadca04eedf00841,0x27e0987dd6ff2edd4611d00043,0x2f8ae5d4721a9247847e404081,0x3e76c5b85cc9a549a13a1800,0x619549124f524cdf46a3a1002,0x3d4ff7e7095b7633315b24804,0x13483ae00f70f5c0e84c24006,0x283e6a2d24c7823ff04fe5040,0x3b38ced686938b656ab3044842,0x11b21b80b5dc725ac8dee20044,0xaadec57826628894c8f200880,0x8431bc914917416f939600082,0x12c141a4b9ea03e92dd4c1801,0x7e39e74700d1f4e05194040c0,0x35c8f017a9e87fc28a52c1003,0x28c38ee91ae63afa72e340805,0x2325e5d87c18118f94ec4007,0x163af0a03d08ef7a4a57485041,0x2a43ad6964526d9ff430104843,0x14e9845f0e926e7998a980045,0x77774bb02451a79f45fd04881,0x3483901606a229979a9704083,0x6f22e4d5b91943e3592000,0x198ff870a165689ff2b021802,0xf5dcbe318257e4c209c8040c1,0x33e3fa67a72ee9f4dfbc5004,0x198ef10cbfaa71b1d99ae0806,0xe0f34351cc23e3e098d4008,0x1c6b7eea52bd37b7216f1840,0x10c5785c5f784c6cdf7d635042,0x8ef72609f087a117c8ef4844,0x9a34e64e027e5702074d4046,0x39a973241debd836596c1080,0x1e990f6ff5d83113d436e84882,0x360bfdfbbe152899a2a5c0084,0x96814f262414eec196001,0x3c01ab6c64b40a6bb39b808c0,0x2757a101eb2cfe0b457205803,0x1182bfea8f498489abfc3800c2,0x12260b1045aec5b1556325005,0x2addecef88bda8ddc5d80807,0x1e5c13cb07ccf50b0ed4009,0x1db712d119150d48c1a681841,0x11f2f60c4c72974b5b5c04100,0x159e1bd68e0e706b6c3c305043,0xcf46a81831f313c2161684845,0x78f6595f39cc87d97700047,0x7705732772c0f5801b6905081,0x3d78212d5b701c9345d3504883,0x1c67e7aaf834e84aa38e00085,0x12f5ea70b5e868c9214a002,0x4ca69238bbb3b777960d048c1,0xa1cfe1acc400f55c9a815804,0x323f1fcb047b691d11fd000c3,0x36ba6eb9d5a7e8524fc425006,0x2bb1c86302182500c6eb4808,0x493c199825f5e99fe6c00a,0x466448b94332ba05246040,0x5e92138cb182abb71fe4a1842,0xaa73e3c2fdca0aa8808404101,0x167110ec6e9b7612246ed85044,0x43a6562b898b4c1fc028e4846],[320,257,196,135,74,14,2112,2051,4096],[257,196,135,74,14,2112,2051],[8256,4225,2241,257,8194,6210,2179,195,6148,4164,133,4102,2118,71,2056,10],[257,135,74,14,2112,2051],[8256,2241,257,8194,4164,133,4102,2118,10],4,92,18,12⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v280 : g280.ok=true := by decide +kernel

def g319 : C03 := ⟨[0x619e7187b04fc04000,0xa88951c14cb204001,0xbe0001af2281c84040,0x45c97387ac6fa00002,0x3d47dc4a5b8104800,0xcb929d2fd8be604041,0x134a5442a3e8400003,0x1d31927ce57fe00801,0x7c9668553795684080,0x8364352d484bc0042,0x1281dd862acd644840,0x84a5f068e0b960004,0x5b67a81c368fc4802,0x94a8b5aafd77204081,0x1a6775d54d7fa5000,0x2a45595a4cd184043,0x1a8d299da4a8b80841,0x4f4ab45e9e2cd040c0,0xb8f4e1398e180005,0x6f31892f0a800803,0xb97e26bdebbdc0082,0x7985ceaf3eed85001,0xc47c542ec1b744880,0xaed4103defbe30044,0x2160b86ceb5ad64842,0x6dc88690f47e6040c1,0xb283542f5c78c006,0xc9430b84ce6d5040,0x674eeb56402288804,0x179ea8727609404083,0x874387c5bd577d002,0xcb0ef38c069404881,0xe534720ff79800,0x11ee799af950c04100,0x836244b2510640045,0x1c1e4cee88f080843,0x1a747cdef86fbc00c2,0x2cf0bc521dbd4007,0x38b539b3e7a6c5041,0x59549f3ba2a1448c0,0x30cc39e30a3754805,0x11b8d8bb5c428d4084,0x2730ecab799c11003,0x40ada622d5534e4882,0x3481eb5f27711801,0x38018a0d3b9f604101,0x12ecdf42a37e30046,0x7eb5a5b8ffed5080,0x2b6f5f48d1c3710844,0x17c81a35f57d7000c3,0x8c921a2fcdb4008,0x120c69203608235042,0x580d59b5e58f008c1,0x4c991cd6d9d60806,0x2b19f926f015840,0x14360ff4467b00140,0xdeb26f8425d84085,0x20008952be2bd1004,0x4f8d71d8f900884883,0xc0e7daf51ad81802,0x15a36677eb6c804102,0x2561823faee00047,0x5cfe890e83605081],[320,257,195,134,72,11,2112,2050,4096],[257,195,134,72,11,2112,2050],[6208,320,4225,2241,6146,258,2179,4100,133,2054,71],[257,195,72,11,2112,2050],[6208,320,4225,6146,258,133,2054,71],3,60,14,11⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v319 : g319.ok=true := by decide +kernel

def g333 : C03 := ⟨[0xf985302c1d22c7af04000,0x781f4019e639bdd384001,0x132f3b127130b403e04040,0x7f13024bf2e4f22cc4800,0x1c4e6ea272601b37c4002,0x48d2f811a080bf6284041,0x2da875dc18c9261444801,0x2f390e5769e814e544003,0x19b3da686bfcea35a84080,0xbfc8b1922b5eaa34c4840,0x770a8ddd293b228640042,0x40d77893c67695dd1000,0x3190b26a8ac7a6f24802,0xcd21ef161f2eaa5d0004,0x9e23873ee1f6903804081,0x155f1000475799c9e84841,0x897511ebf2046ca184043,0x40ea79d66d533d50a1001,0x12a9b0cb5d086a448040c0,0x2fffeeecfbe7da2440803,0x82f0d27e5ab99b420005,0x752dd9bb421f8c0c84880,0x17711ef86cce371a880082,0xf61bb58a40ea76a5040,0x1e0fcb3bea11585b5c4842,0x3b7ef9fed3e062a3a4044,0x3427878917ea220d800,0x4361cb61cf95f8c569002,0x1652c4b40eb6d8338840c1,0x1bdb82bbf559b5f4c8804,0xdb73521e795bcad8006,0x7fb4ebf0a494fcae44881,0x698be91ef36afc64c0083,0x42ace5771daea47f81041,0x7d4c34d7ba1a221a04100,0x8a250ac103711a2f84843,0xb3541eac740af084045,0x19097ade0adc59cc5801,0x38cb80aca8d87549448c0,0x1ec11658b49e497081003,0x21ea823edd1ca437c00c2,0x8ceb5a6632e8aa5c4805,0x4ac487ce73ee1804007,0x337b533d0d8b226f5080,0x11ef0311616f4c83a24882,0x18d9d5280c2e826d74084,0x1b3ceb1643fef635840,0x6e89e3d08f755d2511042,0xa104dacdd7359a8e04101,0x5bc69de7a9e82397b0844,0x4f2c61a201996eaf0046,0x7126f5ad147ceba95802,0x107a19bcfa3d176b048c1,0x4f48ae932f68d025004,0x49ec74f8feae05ab000c3,0xb60fcc38a9ae6a94806,0xd5259cdeb3fad40008,0xf2f6384eb03be25b1081,0x1cf258cf83fa651f04140,0x1300289f020a986e9e4883,0x1883a4e78230925854085,0x8b0bf551c353c85d841,0x10ad5a2267a5a72e04900,0x881afc5231f562a039043,0x1cb541d9e7199d1604102,0x896f51d1106e9e318845,0x40c87099adad5dfc047,0x234d688bf1be4a9550c0,0x413cbad6fe89495c5803,0x2924dee9b6a0f4d5a08c2,0x1bbc8fe72cbe633d5005,0x3124d87ba523d236b00c4,0xaa34724956612d60807,0x22e1340fdbc3607d880,0x580c858ace2c30009,0x13ed3d0d7ee48f34f9082,0x339c97876bc3c1f204141,0x1eea20ed5640275ecc884,0x64395def8962fec8086,0x61b29b0faedbb0f85842,0x1504bf26eaf9de7244901,0x2c4d950d87d6841181044,0x215cffb016d3956f44103],[320,258,197,135,74,12,2176,2113,2052,4096],[320,258,197,135,74,12,2113,2052],[6272,4288,2305,321,6210,4226,259,4164,2180,134,2055,9],[320,258,74,12,2113,2052],[6272,2305,321,6210,259,4164,9],3,74,15,11⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v333 : g333.ok=true := by decide +kernel

def g203 : C03 := ⟨[0x1df0605a0675354000,0x78da8399a3b9704001,0x18d668eae5818e0800,0x39429ad98d79940040,0x3f9d1f88b8672e4002,0x5c33ce106a3f9c4801,0x595a9b2e372fa5000,0x7919f53c690d704041,0x5426c8b59c420e0840,0x94cede6da5b644003,0x67e43f763254b20080,0x938b79bb3bb5c04802,0xe2eb77618e5375001,0x11e799f5204f764042,0xf512a146d078d800,0x62b97da8e07f080841,0x3c60db847a7b84004,0x42ea2a9e594a99040,0x5aa16b4516b2004081,0x55db16549996e64803,0x142d605dfd2e680880,0x1e79bf46d4bfc19002,0xa523dd39976880043,0x198d3305db4a35801,0x3eefe7f09b36cc00c0,0x5227b1187a2daf4842,0x2b7660614aa000,0x2fad9ae3a3e34005,0x1e9a0655f0d7475041,0x1d799b155f148c4082,0x3c261b5e310cdc804,0x2479160a8eae5840,0x2aab787e1628f40881,0x1ad682fef976ae1003,0x1bb7626a3cb2ac044,0x278987991fb1a1080,0x821dc2f52f075802,0x19cf8c248a887840c1,0xe4ed9d304c34b64843,0x9d454951e502001,0xd6aedc334416808c0,0x13440e35860fc006,0x28517705f8e1925042,0x6562862ea33640083,0x62dd7590b57b50805,0x35a95627e87585841,0x1e937a8a27fda70100,0x8e469d44e572b80882,0x24d15930e84c39004,0x464848391c02040,0x167c5b3523850045,0xe725475ebc2281081,0x5e1c3367871485803,0xcac95f71d272440c2,0x4d2626938d5c384844],[256,194,133,72,11,2112,2049,4096],[256,194,133,72,11,2049],[8256,2240,256,6209,4225,2178,194,6147,4100,2116,69],[256,194,72,11,2049],[8256,256,4225,194,6147,2116,69],4,61,14,12⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v203 : g203.ok=true := by decide +kernel

def g403 : C03 := ⟨[20458628153344,52888773787649,44506262044674,20550495731776,22702130790403,52831710806081,4513526087684,41664797933634,19889035640960,975926476805,42382538833987,53542804586625,381513615360,0xf2a94c0006,26275149742148,0xa0847eb0082,4737655013568,4513057032193,195675832327,680921727045,9772785221763,28344530436289,0x9632602c802,118102982664,586731849792,2006019047494,0x95d5dd98084,25998666203330,7289255577603],[192,130,69,7,2048],[192,130,69,7,2048],[2112,194,2051,132,70,8],[192,130,7],[2112,194,2051,70,8],1,34,10,5⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v403 : g403.ok=true := by decide +kernel

def g259 : C03 := ⟨[9103736832,3129475073,11335499840,7947700224,3115073538,18779996225,5692211328,9721890817,3842525248,63868928,880820227,2257059906,6102712449,1346324482,3064348864,9484912705,2871412864,1404571649,87314496,705593348,4731191363,10605691010,1058539523,5774000321,7193905218,71713024,5236066433,1606684674,882395328],[256,193,131,68,6,2048],[193,68,6,2048],[4160,2240,256,4098],[193,68,6,2048],[4160,2240,256,4098],2,23,8,8⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v259 : g259.ok=true := by decide +kernel

def g249 : C03 := ⟨[836399284224,412107145217,2156616761408,922467958786,268366252032,1754704920641,1392264102016,43306319875,476673869825,1137430888514,825232066624,3194324795521,26083606532,151458414784,198353373186,37753737216,489581707331,2033867819073,680142061698,206114392192,5090705413,956711321793,80189605891,142231097345,18412748868,148590559488,704745310274,21281656896,275643105411,921902516353,183844870,603644772546,101011032068,103142656192,90572148738,4762615877,103025754369,170410985539,245617119297,78539292804,83735085376,1515693475970,905445383,9773895808,166501040323,12339922949,514805483713,63203184643,2131378246,23870832898,259447851076,49473915136,374347026498],[320,257,195,133,71,9,2112,2049,4096],[257,195,133,71,9,2049],[4224,2304,320,4162,258,2116,70],[133,9,2049],[4224,2304,320,4162,258,70],2,30,11,9⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v249 : g249.ok=true := by decide +kernel

def g199 : C03 := ⟨[0x243c35532c20000,0x19f67aa215c04001,0x6accfefdcac0800,0x1f13c99cb3900040,0x14bdf54362144002,0xa860c304d404801,0x119f769a78a04041,0x2b0ae252b504003,0x48aa1a18bc1000,0x4c472c115a80840,0xe024145f3b04802,0x28ec5b17e7d40080,0x11db727de6784042,81004160970932228,78950245156671489,0x6aeb6eb53a04841,0xb8e644c16ac4803,0x77b1d1d37c00081,0x55f8a1012d800,0x555059f0a04043,0x65efe788591040,0x53bf950e664005,0x2410ff7f3269002,0x3114d4029980880,0x8e88c6344424842,0x109c1bd8ed5800c0,0xcd9a2abad1c804,0x99c5f571af84082,4647471056902145,0xc093e08a810044,0xea8ca771e5041,0x658456abac006,0x172519447411003,0xab8eb7b37804881,0x23f5d81e1e2c4843,0x7ec0dca81a000c1,950423109326912,0x189025261170805,0x42562b00de04083,0x4b4c624c901802,7714847341416576,8481255664795717,0x245698a68021042,90872294102010048,461232608198663,0x7dd05e53765004,0xcb6cd242cb40882,0x549aefe886a0100,0x10f135ac49094844,0x39f5e71bcd000c2,0x2be69b4cb05841],[256,194,133,71,10,2112,2049,4096],[256,194,133,71,10,2049],[4224,2240,256,6209,4162,2178,194,4100,2116,69,7],[256,194,71,10,2049],[2240,256,6209,194,4100,2116,7],3,50,13,10⟩
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma v199 : g199.ok=true := by decide +kernel

def groups : List Rect.Block := [.fixed ((Coupled.Deep.pair (Coupled.xClipped true) (Coupled.ySplit 0 2 37 1)).map Coupled.project),g288.block,.fixed ((Coupled.Deep.pair (Coupled.xClip true) (Coupled.ySplit 0 3 45 1)).map Coupled.project),.fixed ((Coupled.Deep.pair (Coupled.xClipped true) (Coupled.ySide 0 3 45)).map Coupled.project),.fixed ((Coupled.Deep.pair (Coupled.xClip true) (Coupled.ySplit 0 2 37 1)).map Coupled.project),g202.block,.fixed ((Coupled.Deep.pair (Coupled.xClipped false) (Coupled.yCap)).map Coupled.project),g215.block,g276.block,g356.block,g188.block,g255.block,g219.block,g179.block,g243.block,.fixed [(⟨0,6,0,6,0,0,0,0⟩,⟨0,0,0,0,3,0,0,14⟩),(⟨0,1,0,6,0,0,0,0⟩,⟨0,0,0,0,2,1,0,14⟩),(⟨0,0,0,6,0,0,0,0⟩,⟨0,7,0,0,0,3,0,14⟩)],g303.block,g353.block,g154.block,g191.block,g258.block,g200.block,g162.block,g147.block,.fixed [(⟨0,0,3,0,0,0,0,0⟩,⟨4,0,0,0,0,0,0,4⟩),(⟨0,0,3,0,0,0,0,0⟩,⟨0,2,0,0,0,0,0,4⟩),(⟨0,0,1,1,0,0,0,0⟩,⟨4,0,0,0,0,0,0,4⟩),(⟨0,0,1,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,4⟩)],g245.block,g292.block,.fixed ((Coupled.Deep.pair (Coupled.xClip true) (Coupled.ySide 0 3 45)).map Coupled.project),g287.block,g248.block,g275.block,g268.block,g146.block,g416.block,g273.block,g298.block,g334.block,g328.block,g289.block,g182.block,g150.block,g271.block,.fixed [(⟨0,5,0,6,0,0,0,0⟩,⟨0,0,0,0,3,0,0,10⟩),(⟨0,0,0,6,0,0,0,0⟩,⟨0,3,0,0,1,2,0,10⟩),(⟨0,0,0,6,0,0,0,0⟩,⟨0,6,0,0,0,3,0,10⟩)],g300.block,g149.block,g299.block,g181.block,g345.block,g366.block,g295.block,g348.block,.fixed ((Coupled.Deep.pair (Coupled.xClipped true) (Coupled.yCap)).map Coupled.project),g239.block,g371.block,g304.block,g285.block,g196.block,g194.block,g260.block,g204.block,g352.block,g346.block,g210.block,.fixed ((Coupled.Deep.pair (Coupled.xClip true) (Coupled.ySplit 0 3 45 0)).map Coupled.project),g302.block,g314.block,g163.block,g142.block,g312.block,g278.block,g290.block,g214.block,g144.block,g387.block,g385.block,g158.block,g272.block,g251.block,g236.block,g238.block,g201.block,.fixed ((Coupled.Deep.pair (Coupled.xDual true) (Coupled.ySplit 0 3 45 0)).map Coupled.project),.fixed ((Coupled.Deep.pair (Coupled.xClip true) (Coupled.yCap)).map Coupled.project),g337.block,g383.block,g212.block,g359.block,.fixed ((Coupled.Deep.pair (Coupled.xDual true) (Coupled.ySide 0 3 45)).map Coupled.project),g231.block,g412.block,g252.block,g140.block,.fixed ((Coupled.Deep.pair (Coupled.xDual true) (Coupled.yCap)).map Coupled.project),g321.block,g277.block,g284.block,g306.block,.fixed [(⟨0,1,0,3,0,0,0,0⟩,⟨0,0,0,0,1,0,0,4⟩),(⟨0,0,0,3,0,0,0,0⟩,⟨0,4,0,0,0,1,0,4⟩),(⟨0,0,0,0,1,0,0,0⟩,⟨0,4,0,0,0,1,0,4⟩)],g358.block,.fixed [(⟨0,4,0,3,0,0,0,0⟩,⟨0,0,0,0,2,0,0,7⟩),(⟨0,0,0,3,0,0,0,0⟩,⟨0,3,0,0,0,2,0,7⟩)],g206.block,g171.block,g166.block,g148.block,g350.block,g360.block,g160.block,g250.block,g294.block,g322.block,g374.block,.fixed ((Coupled.Deep.pair (Coupled.xClipped false) (Coupled.ySide 0 3 45)).map Coupled.project),g145.block,g173.block,.fixed ((Coupled.Deep.pair (Coupled.xDual true) (Coupled.ySplit 0 4 49 0)).map Coupled.project),g190.block,g274.block,g267.block,g208.block,g386.block,g316.block,g342.block,g211.block,g180.block,.fixed [(⟨0,7,0,6,0,0,0,0⟩,⟨0,0,0,0,4,0,0,10⟩),(⟨0,0,0,6,0,0,0,0⟩,⟨0,2,0,0,1,3,0,10⟩)],g296.block,g293.block,g261.block,g184.block,g151.block,g286.block,g373.block,g396.block,g305.block,g253.block,g414.block,g309.block,g198.block,g257.block,g178.block,g195.block,g137.block,.fixed ((Coupled.Deep.pair (Coupled.xDual true) (Coupled.ySplit 0 4 49 1)).map Coupled.project),g247.block,g365.block,g380.block,g168.block,g363.block,g391.block,g143.block,g138.block,g415.block,g246.block,.fixed [(⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,3,0,0,0,0⟩),(⟨0,2,0,5,0,0,0,0⟩,⟨0,0,0,0,2,0,0,9⟩),(⟨0,0,0,5,0,0,0,0⟩,⟨0,6,0,0,0,2,0,7⟩)],g177.block,g344.block,g311.block,g170.block,g283.block,g280.block,g319.block,g333.block,g218.block,g281.block,.fixed [(⟨30,0,0,0,30,75,0,0⟩,⟨0,12,105,70,0,0,0,20⟩),(⟨18240,17400,0,0,19969,45600,0,86736⟩,⟨0,0,65569,65569,0,0,0,0⟩),(⟨11704,11284,0,0,13699,29260,0,114751⟩,⟨0,0,42959,42959,0,0,0,0⟩),(⟨152,17400,0,0,22230,45600,0,73170⟩,⟨0,0,58786,67830,0,0,0,0⟩),(⟨18240,0,0,0,22230,45600,0,73170⟩,⟨0,688,67830,58786,0,0,0,0⟩),(⟨18240,17400,0,0,22230,45600,0,73170⟩,⟨0,0,67830,67830,0,0,9044,0⟩)],g395.block,g402.block,g203.block,g403.block,g259.block,.fixed ((Coupled.Deep.pair (Coupled.xDual true) (Coupled.ySplit 0 3 45 1)).map Coupled.project),g409.block,g152.block,g327.block,g165.block,g159.block,g265.block,g172.block,g155.block,g361.block,g318.block,g370.block,g266.block,g375.block,g169.block,g307.block,g141.block,g139.block,g389.block,.fixed ((Coupled.Deep.pair (Coupled.xClipped false) (Coupled.ySplit 0 2 37 0)).map Coupled.project),g351.block,g167.block,g341.block,g354.block,g205.block,g216.block,g369.block,g291.block,g381.block,g264.block,g174.block,g164.block,.fixed ((Coupled.Deep.pair (Coupled.xClipped true) (Coupled.ySplit 0 3 45 1)).map Coupled.project),g410.block,g225.block,g270.block,g192.block,g338.block,g224.block,g226.block,.fixed ((Coupled.Deep.pair (Coupled.xClip true) (Coupled.ySplit 0 2 37 0)).map Coupled.project),g240.block,g399.block,g404.block,g244.block,g411.block,g213.block,g189.block,g279.block,g176.block,g324.block,g301.block,g157.block,g153.block,g263.block,g417.block,g256.block,g282.block,g297.block,g207.block,g323.block,g367.block,g156.block,g320.block,g394.block,g313.block,g406.block,g193.block,g331.block,g397.block,g234.block,g232.block,g217.block,g390.block,g384.block,g357.block,g254.block,g249.block,g199.block,g235.block,g228.block,g222.block,.fixed ((Coupled.Deep.pair (Coupled.xClipped true) (Coupled.ySplit 0 4 49 1)).map Coupled.project),g161.block,g175.block,g269.block,g413.block,g315.block,g237.block,g241.block,g227.block,g186.block,g378.block,g220.block,g187.block,g332.block,g372.block,g362.block,g393.block,g317.block,.fixed [(⟨0,30,0,0,30,75,0,0⟩,⟨12,0,70,105,0,0,0,20⟩),(⟨17400,18240,0,0,19969,45600,0,86736⟩,⟨0,0,65569,65569,0,0,0,0⟩),(⟨11284,11704,0,0,13699,29260,0,114751⟩,⟨0,0,42959,42959,0,0,0,0⟩),(⟨0,9120,0,0,11115,22800,0,32063⟩,⟨9388,0,24871,33915,0,0,0,0⟩),(⟨17400,152,0,0,22230,45600,0,73170⟩,⟨0,0,67830,58786,0,0,0,0⟩),(⟨26100,27360,0,0,33345,68400,0,114277⟩,⟨0,0,101745,101745,0,0,9044,0⟩)],g364.block,.fixed [(⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,3,0,0,0,0⟩),(⟨0,1,0,3,0,0,0,0⟩,⟨0,0,0,0,1,0,0,4⟩),(⟨0,0,0,3,0,0,0,0⟩,⟨0,4,0,0,0,1,0,4⟩)],.fixed [(⟨0,2,0,5,0,0,0,0⟩,⟨0,0,0,0,2,0,0,9⟩),(⟨0,0,0,5,0,0,0,0⟩,⟨0,6,0,0,0,2,0,7⟩),(⟨0,0,0,0,1,0,0,0⟩,⟨0,4,0,0,0,1,0,4⟩)],g407.block,g262.block,g242.block,g197.block,g388.block,g343.block,g233.block,g349.block,g330.block,.fixed [(⟨1,0,5,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,4⟩),(⟨0,0,5,0,0,0,0,0⟩,⟨8,0,0,0,0,1,0,6⟩),(⟨0,0,0,0,1,0,0,0⟩,⟨8,0,0,0,0,1,0,6⟩)],.fixed [(⟨0,1,0,4,0,0,0,0⟩,⟨0,0,0,0,1,0,0,4⟩),(⟨0,0,0,4,0,0,0,0⟩,⟨0,6,0,0,0,1,0,5⟩),(⟨0,0,0,0,1,0,0,0⟩,⟨0,6,0,0,0,1,0,5⟩)],g408.block,g400.block,g405.block,g185.block,.fixed ((Coupled.Deep.pair (Coupled.xClipped true) (Coupled.ySplit 0 2 37 0)).map Coupled.project),g398.block,.fixed ((Coupled.Deep.pair (Coupled.xDual true) (Coupled.ySplit 0 2 37 0)).map Coupled.project),g310.block,g183.block,g379.block,g229.block,g376.block,g326.block,g340.block,g355.block,g339.block,g223.block,g335.block,g368.block,g347.block,.fixed ((Coupled.Deep.pair (Coupled.xClipped false) (Coupled.ySplit 0 3 45 0)).map Coupled.project),.fixed [(⟨30,0,0,0,30,75,0,0⟩,⟨0,12,105,70,0,0,0,20⟩),(⟨18240,17400,0,0,19969,45600,0,86736⟩,⟨0,0,65569,65569,0,0,0,0⟩),(⟨11704,11284,0,0,13699,29260,0,114751⟩,⟨0,0,42959,42959,0,0,0,0⟩),(⟨152,17400,0,0,22230,45600,0,73170⟩,⟨0,0,58786,67830,0,0,0,0⟩),(⟨9120,0,0,0,11115,22800,0,32063⟩,⟨0,9388,33915,24871,0,0,0,0⟩),(⟨27360,26100,0,0,33345,68400,0,114277⟩,⟨0,0,101745,101745,0,0,9044,0⟩)],.fixed [(⟨1,0,4,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,4⟩),(⟨0,0,4,0,0,0,0,0⟩,⟨6,0,0,0,0,1,0,5⟩),(⟨0,0,0,0,1,0,0,0⟩,⟨6,0,0,0,0,1,0,5⟩)],g136.block,g308.block,g221.block,g209.block,g329.block,g377.block,g230.block,g325.block,g401.block,g336.block,g392.block,g382.block,.fixed [(⟨0,0,0,0,1,0,0,0⟩,⟨0,0,5,0,0,0,0,0⟩),(⟨1,0,5,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,4⟩),(⟨0,0,5,0,0,0,0,0⟩,⟨8,0,0,0,0,1,0,6⟩)],.fixed [(⟨0,30,0,0,30,75,0,0⟩,⟨12,0,70,105,0,0,0,20⟩),(⟨17400,18240,0,0,19969,45600,0,86736⟩,⟨0,0,65569,65569,0,0,0,0⟩),(⟨11284,11704,0,0,13699,29260,0,114751⟩,⟨0,0,42959,42959,0,0,0,0⟩),(⟨0,9120,0,0,11115,22800,0,32063⟩,⟨9388,0,24871,33915,0,0,0,0⟩),(⟨8700,0,0,0,11115,22800,0,32063⟩,⟨0,8968,33915,24871,0,0,0,0⟩),(⟨34800,36480,0,0,44460,91200,0,155384⟩,⟨0,0,135660,135660,0,0,9044,0⟩)],.fixed [(⟨30,0,0,0,30,75,0,0⟩,⟨0,12,105,70,0,0,0,20⟩),(⟨18240,17400,0,0,19969,45600,0,86736⟩,⟨0,0,65569,65569,0,0,0,0⟩),(⟨11704,11284,0,0,13699,29260,0,114751⟩,⟨0,0,42959,42959,0,0,0,0⟩),(⟨9272,26100,0,0,33345,68400,0,114277⟩,⟨0,0,92701,101745,0,0,0,0⟩),(⟨18240,0,0,0,22230,45600,0,73170⟩,⟨0,688,67830,58786,0,0,0,0⟩),(⟨9120,8700,0,0,11115,22800,0,32063⟩,⟨0,0,33915,33915,0,0,9044,0⟩)]]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨2,2,0,0,0,0,1,0⟩),weak (⟨2,2,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,1,0,0,0,1,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨0,0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,7,0,0,0,0,0⟩,⟨2,0,0,0,2,5,0,25⟩),weak (⟨0,0,0,7,0,0,0,0⟩,⟨0,2,0,0,2,5,0,25⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,2⟩),weak (⟨0,0,0,3,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,4,0,0,0,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,0,420⟩)::initialRows,p36⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part [false,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part1 : (topNode.part [false,true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part2 : (topNode.part [false,false,false,true,true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part3 : (topNode.part [false,true,false,false,true,true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part4 : (topNode.part [false,false,true,true,false,false,true,true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part5 : (topNode.part [true,false,true,true,false,false,true,true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part6 : (topNode.part [true,true,true,false,false,true,true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part7 : (topNode.part [true,false,true,true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part8 : (topNode.part [false,true,true,true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part9 : (topNode.part [true,true,true,true,false,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part10 : (topNode.part [true,false,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part11 : (topNode.part [false,false,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part12 : (topNode.part [false,true,false,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part13 : (topNode.part [false,true,true,false,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part14 : (topNode.part [false,true,true,true,false,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part15 : (topNode.part [false,false,true,true,true,true,false,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part16 : (topNode.part [true,false,true,true,true,true,false,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part17 : (topNode.part [false,true,true,true,true,true,false,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part18 : (topNode.part [true,true,true,true,true,true,false,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part19 : (topNode.part [false,true,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part20 : (topNode.part [false,true,true,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part21 : (topNode.part [false,true,true,true,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part22 : (topNode.part [true,true,true,true,false,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part23 : (topNode.part [false,false,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part24 : (topNode.part [true,false,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part25 : (topNode.part [false,false,false,false,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part26 : (topNode.part [false,true,false,false,false,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part27 : (topNode.part [false,true,true,false,false,false,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part28 : (topNode.part [true,true,true,false,false,false,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part29 : (topNode.part [true,false,false,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part30 : (topNode.part [false,false,false,true,false,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part31 : (topNode.part [true,false,false,true,false,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part32 : (topNode.part [true,false,true,false,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part33 : (topNode.part [true,true,false,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part34 : (topNode.part [false,false,true,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part35 : (topNode.part [false,false,false,true,false,true,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part36 : (topNode.part [false,true,false,false,true,false,true,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part37 : (topNode.part [false,true,true,false,false,true,false,true,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part38 : (topNode.part [true,true,true,false,false,true,false,true,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part39 : (topNode.part [true,false,true,false,true,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part40 : (topNode.part [true,true,false,true,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part41 : (topNode.part [true,true,false,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part42 : (topNode.part [false,true,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part43 : (topNode.part [false,true,true,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part44 : (topNode.part [false,true,true,true,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part45 : (topNode.part [false,true,true,true,true,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part46 : (topNode.part [true,true,true,true,true,true,false,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part47 : (topNode.part [false,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part48 : (topNode.part [false,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part49 : (topNode.part [false,false,false,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part50 : (topNode.part [false,false,true,false,false,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part51 : (topNode.part [false,false,true,false,true,false,false,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part52 : (topNode.part [true,false,true,false,true,false,false,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part53 : (topNode.part [true,true,false,true,false,false,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part54 : (topNode.part [true,true,false,false,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part55 : (topNode.part [true,false,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part56 : (topNode.part [false,true,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part57 : (topNode.part [false,false,false,false,true,true,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part58 : (topNode.part [true,false,false,false,true,true,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part59 : (topNode.part [true,false,false,true,true,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part60 : (topNode.part [true,false,true,true,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part61 : (topNode.part [true,true,true,false,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part62 : (topNode.part [false,true,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part63 : (topNode.part [false,false,true,true,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part64 : (topNode.part [false,false,false,true,false,true,true,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part65 : (topNode.part [true,false,false,true,false,true,true,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part66 : (topNode.part [true,false,true,false,true,true,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part67 : (topNode.part [true,true,false,true,true,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part68 : (topNode.part [false,true,true,true,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part69 : (topNode.part [false,true,true,true,true,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part70 : (topNode.part [true,true,true,true,true,true,true,true,true,false,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part71 : (topNode.part [true,true,false]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part72 : (topNode.part [false,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part73 : (topNode.part [false,false,false,false,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part74 : (topNode.part [true,false,false,false,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part75 : (topNode.part [true,false,false,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part76 : (topNode.part [true,false,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part77 : (topNode.part [false,false,true,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part78 : (topNode.part [true,false,true,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part79 : (topNode.part [false,true,true,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part80 : (topNode.part [false,true,true,true,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part81 : (topNode.part [false,false,true,true,true,true,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part82 : (topNode.part [true,false,true,true,true,true,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part83 : (topNode.part [false,true,true,true,true,true,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part84 : (topNode.part [true,true,true,true,true,true,false,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part85 : (topNode.part [false,true,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part86 : (topNode.part [true,true,true,true]).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,0,420⟩)::initialRows) p36=true := by
  change (topNode.part []).ok=true
  exact (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part0 (Rect.Branch.merge part1 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part2 (Rect.Branch.merge part3 (Rect.Branch.merge (Rect.Branch.merge part4 part5) part6))) part7) (Rect.Branch.merge part8 part9)))) part10) (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part11 (Rect.Branch.merge part12 (Rect.Branch.merge part13 (Rect.Branch.merge part14 (Rect.Branch.merge (Rect.Branch.merge part15 part16) (Rect.Branch.merge part17 part18)))))) (Rect.Branch.merge part19 (Rect.Branch.merge part20 (Rect.Branch.merge part21 part22)))) (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part23 part24) (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part25 (Rect.Branch.merge part26 (Rect.Branch.merge part27 part28))) part29) (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part30 part31) part32) part33)) (Rect.Branch.merge (Rect.Branch.merge part34 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part35 (Rect.Branch.merge part36 (Rect.Branch.merge part37 part38))) part39) part40)) part41)) (Rect.Branch.merge part42 (Rect.Branch.merge part43 (Rect.Branch.merge part44 (Rect.Branch.merge part45 part46)))))) (Rect.Branch.merge part47 (Rect.Branch.merge part48 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part49 (Rect.Branch.merge (Rect.Branch.merge part50 (Rect.Branch.merge (Rect.Branch.merge part51 part52) part53)) part54)) part55) (Rect.Branch.merge part56 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part57 part58) part59) part60) part61))) (Rect.Branch.merge part62 (Rect.Branch.merge (Rect.Branch.merge part63 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part64 part65) part66) part67)) (Rect.Branch.merge part68 (Rect.Branch.merge part69 part70))))))))) part71)) (Rect.Branch.merge part72 (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge (Rect.Branch.merge part73 part74) part75) part76) (Rect.Branch.merge (Rect.Branch.merge part77 part78) (Rect.Branch.merge part79 (Rect.Branch.merge part80 (Rect.Branch.merge (Rect.Branch.merge part81 part82) (Rect.Branch.merge part83 part84)))))) (Rect.Branch.merge part85 part86))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem finish {a b q α β i T L : ℕ} (u : Strict a b q α β i T L)
    (hl : α ≤ β) (ht : L ≤ T)
    (hr : (1=1 ∧ q^(min α β) ∣ b-a) ∨ (1=2 ∧ q^(min α β) ∣ a+b+1))
    (hK : 3*β ≤ i) (hI : i ≤ 4*β)
    (hdp : Coupled.Deep.Available (params a b q α β i T L) 0)
    (P0 : Outside.All (params a b q α β i T L) false 0)
    (P1 : Outside.All (params a b q α β i T L) true 0)
    (bad : ¬ (q^α)^7*(q^β)^7 ≤ 2^420*a^2*b^2*(q^i)^2*L^5) : False := by
  have ha := u.largeA
  have hb : 13 ≤ b := ha.trans u.h.hab.le
  have hc := (u.interp ht).third u.h.pq.pos hK hI
  have hr0 : Rect.Ready (params a b q α β i T L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact (hdp.get (.basic (.clipped true)) (.split 2 37 1 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g288 v288
    · exact (hdp.get (.basic (.clip true)) (.split 3 45 1 (by decide) (by decide)) (by decide +kernel))
    · exact (hdp.get (.basic (.clipped true)) (.side 3 45 (by decide)) (by decide +kernel))
    · exact (hdp.get (.basic (.clip true)) (.split 2 37 1 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g202 v202
    · exact (hdp.get (.basic (.clipped false)) .cap (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g215 v215
    · exact C03.feed u hl ht hr hK hI g276 v276
    · exact C03.feed u hl ht hr hK hI g356 v356
    · exact C03.feed u hl ht hr hK hI g188 v188
    · exact C03.feed u hl ht hr hK hI g255 v255
    · exact C03.feed u hl ht hr hK hI g219 v219
    · exact C03.feed u hl ht hr hK hI g179 v179
    · exact C03.feed u hl ht hr hK hI g243 v243
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hc.c16
    · exact C03.feed u hl ht hr hK hI g303 v303
    · exact C03.feed u hl ht hr hK hI g353 v353
    · exact C03.feed u hl ht hr hK hI g154 v154
    · exact C03.feed u hl ht hr hK hI g191 v191
    · exact C03.feed u hl ht hr hK hI g258 v258
    · exact C03.feed u hl ht hr hK hI g200 v200
    · exact C03.feed u hl ht hr hK hI g162 v162
    · exact C03.feed u hl ht hr hK hI g147 v147
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.cross
    · exact C03.feed u hl ht hr hK hI g245 v245
    · exact C03.feed u hl ht hr hK hI g292 v292
    · exact (hdp.get (.basic (.clip true)) (.side 3 45 (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g287 v287
    · exact C03.feed u hl ht hr hK hI g248 v248
    · exact C03.feed u hl ht hr hK hI g275 v275
    · exact C03.feed u hl ht hr hK hI g268 v268
    · exact C03.feed u hl ht hr hK hI g146 v146
    · exact C03.feed u hl ht hr hK hI g416 v416
    · exact C03.feed u hl ht hr hK hI g273 v273
    · exact C03.feed u hl ht hr hK hI g298 v298
    · exact C03.feed u hl ht hr hK hI g334 v334
    · exact C03.feed u hl ht hr hK hI g328 v328
    · exact C03.feed u hl ht hr hK hI g289 v289
    · exact C03.feed u hl ht hr hK hI g182 v182
    · exact C03.feed u hl ht hr hK hI g150 v150
    · exact C03.feed u hl ht hr hK hI g271 v271
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hc.c19
    · exact C03.feed u hl ht hr hK hI g300 v300
    · exact C03.feed u hl ht hr hK hI g149 v149
    · exact C03.feed u hl ht hr hK hI g299 v299
    · exact C03.feed u hl ht hr hK hI g181 v181
    · exact C03.feed u hl ht hr hK hI g345 v345
    · exact C03.feed u hl ht hr hK hI g366 v366
    · exact C03.feed u hl ht hr hK hI g295 v295
    · exact C03.feed u hl ht hr hK hI g348 v348
    · exact (hdp.get (.basic (.clipped true)) .cap (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g239 v239
    · exact C03.feed u hl ht hr hK hI g371 v371
    · exact C03.feed u hl ht hr hK hI g304 v304
    · exact C03.feed u hl ht hr hK hI g285 v285
    · exact C03.feed u hl ht hr hK hI g196 v196
    · exact C03.feed u hl ht hr hK hI g194 v194
    · exact C03.feed u hl ht hr hK hI g260 v260
    · exact C03.feed u hl ht hr hK hI g204 v204
    · exact C03.feed u hl ht hr hK hI g352 v352
    · exact C03.feed u hl ht hr hK hI g346 v346
    · exact C03.feed u hl ht hr hK hI g210 v210
    · exact (hdp.get (.basic (.clip true)) (.split 3 45 0 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g302 v302
    · exact C03.feed u hl ht hr hK hI g314 v314
    · exact C03.feed u hl ht hr hK hI g163 v163
    · exact C03.feed u hl ht hr hK hI g142 v142
    · exact C03.feed u hl ht hr hK hI g312 v312
    · exact C03.feed u hl ht hr hK hI g278 v278
    · exact C03.feed u hl ht hr hK hI g290 v290
    · exact C03.feed u hl ht hr hK hI g214 v214
    · exact C03.feed u hl ht hr hK hI g144 v144
    · exact C03.feed u hl ht hr hK hI g387 v387
    · exact C03.feed u hl ht hr hK hI g385 v385
    · exact C03.feed u hl ht hr hK hI g158 v158
    · exact C03.feed u hl ht hr hK hI g272 v272
    · exact C03.feed u hl ht hr hK hI g251 v251
    · exact C03.feed u hl ht hr hK hI g236 v236
    · exact C03.feed u hl ht hr hK hI g238 v238
    · exact C03.feed u hl ht hr hK hI g201 v201
    · exact (hdp.get (.basic (.dual true)) (.split 3 45 0 (by decide) (by decide)) (by decide +kernel))
    · exact (hdp.get (.basic (.clip true)) .cap (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g337 v337
    · exact C03.feed u hl ht hr hK hI g383 v383
    · exact C03.feed u hl ht hr hK hI g212 v212
    · exact C03.feed u hl ht hr hK hI g359 v359
    · exact (hdp.get (.basic (.dual true)) (.side 3 45 (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g231 v231
    · exact C03.feed u hl ht hr hK hI g412 v412
    · exact C03.feed u hl ht hr hK hI g252 v252
    · exact C03.feed u hl ht hr hK hI g140 v140
    · exact (hdp.get (.basic (.dual true)) .cap (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g321 v321
    · exact C03.feed u hl ht hr hK hI g277 v277
    · exact C03.feed u hl ht hr hK hI g284 v284
    · exact C03.feed u hl ht hr hK hI g306 v306
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareB.peak (k:=3) (by decide) (by decide)
    · exact C03.feed u hl ht hr hK hI g358 v358
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hc.c17
    · exact C03.feed u hl ht hr hK hI g206 v206
    · exact C03.feed u hl ht hr hK hI g171 v171
    · exact C03.feed u hl ht hr hK hI g166 v166
    · exact C03.feed u hl ht hr hK hI g148 v148
    · exact C03.feed u hl ht hr hK hI g350 v350
    · exact C03.feed u hl ht hr hK hI g360 v360
    · exact C03.feed u hl ht hr hK hI g160 v160
    · exact C03.feed u hl ht hr hK hI g250 v250
    · exact C03.feed u hl ht hr hK hI g294 v294
    · exact C03.feed u hl ht hr hK hI g322 v322
    · exact C03.feed u hl ht hr hK hI g374 v374
    · exact (hdp.get (.basic (.clipped false)) (.side 3 45 (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g145 v145
    · exact C03.feed u hl ht hr hK hI g173 v173
    · exact (hdp.get (.basic (.dual true)) (.split 4 49 0 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g190 v190
    · exact C03.feed u hl ht hr hK hI g274 v274
    · exact C03.feed u hl ht hr hK hI g267 v267
    · exact C03.feed u hl ht hr hK hI g208 v208
    · exact C03.feed u hl ht hr hK hI g386 v386
    · exact C03.feed u hl ht hr hK hI g316 v316
    · exact C03.feed u hl ht hr hK hI g342 v342
    · exact C03.feed u hl ht hr hK hI g211 v211
    · exact C03.feed u hl ht hr hK hI g180 v180
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hc.c20
    · exact C03.feed u hl ht hr hK hI g296 v296
    · exact C03.feed u hl ht hr hK hI g293 v293
    · exact C03.feed u hl ht hr hK hI g261 v261
    · exact C03.feed u hl ht hr hK hI g184 v184
    · exact C03.feed u hl ht hr hK hI g151 v151
    · exact C03.feed u hl ht hr hK hI g286 v286
    · exact C03.feed u hl ht hr hK hI g373 v373
    · exact C03.feed u hl ht hr hK hI g396 v396
    · exact C03.feed u hl ht hr hK hI g305 v305
    · exact C03.feed u hl ht hr hK hI g253 v253
    · exact C03.feed u hl ht hr hK hI g414 v414
    · exact C03.feed u hl ht hr hK hI g309 v309
    · exact C03.feed u hl ht hr hK hI g198 v198
    · exact C03.feed u hl ht hr hK hI g257 v257
    · exact C03.feed u hl ht hr hK hI g178 v178
    · exact C03.feed u hl ht hr hK hI g195 v195
    · exact C03.feed u hl ht hr hK hI g137 v137
    · exact (hdp.get (.basic (.dual true)) (.split 4 49 1 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g247 v247
    · exact C03.feed u hl ht hr hK hI g365 v365
    · exact C03.feed u hl ht hr hK hI g380 v380
    · exact C03.feed u hl ht hr hK hI g168 v168
    · exact C03.feed u hl ht hr hK hI g363 v363
    · exact C03.feed u hl ht hr hK hI g391 v391
    · exact C03.feed u hl ht hr hK hI g143 v143
    · exact C03.feed u hl ht hr hK hI g138 v138
    · exact C03.feed u hl ht hr hK hI g415 v415
    · exact C03.feed u hl ht hr hK hI g246 v246
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareB.norm (k:=3) (by decide) (by decide)
    · exact C03.feed u hl ht hr hK hI g177 v177
    · exact C03.feed u hl ht hr hK hI g344 v344
    · exact C03.feed u hl ht hr hK hI g311 v311
    · exact C03.feed u hl ht hr hK hI g170 v170
    · exact C03.feed u hl ht hr hK hI g283 v283
    · exact C03.feed u hl ht hr hK hI g280 v280
    · exact C03.feed u hl ht hr hK hI g319 v319
    · exact C03.feed u hl ht hr hK hI g333 v333
    · exact C03.feed u hl ht hr hK hI g218 v218
    · exact C03.feed u hl ht hr hK hI g281 v281
    · rcases P1 with h|h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      exact .inr (.inr (.inr (h.split 1 1 1 (by decide))))
    · exact C03.feed u hl ht hr hK hI g395 v395
    · exact C03.feed u hl ht hr hK hI g402 v402
    · exact C03.feed u hl ht hr hK hI g203 v203
    · exact C03.feed u hl ht hr hK hI g403 v403
    · exact C03.feed u hl ht hr hK hI g259 v259
    · exact (hdp.get (.basic (.dual true)) (.split 3 45 1 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g409 v409
    · exact C03.feed u hl ht hr hK hI g152 v152
    · exact C03.feed u hl ht hr hK hI g327 v327
    · exact C03.feed u hl ht hr hK hI g165 v165
    · exact C03.feed u hl ht hr hK hI g159 v159
    · exact C03.feed u hl ht hr hK hI g265 v265
    · exact C03.feed u hl ht hr hK hI g172 v172
    · exact C03.feed u hl ht hr hK hI g155 v155
    · exact C03.feed u hl ht hr hK hI g361 v361
    · exact C03.feed u hl ht hr hK hI g318 v318
    · exact C03.feed u hl ht hr hK hI g370 v370
    · exact C03.feed u hl ht hr hK hI g266 v266
    · exact C03.feed u hl ht hr hK hI g375 v375
    · exact C03.feed u hl ht hr hK hI g169 v169
    · exact C03.feed u hl ht hr hK hI g307 v307
    · exact C03.feed u hl ht hr hK hI g141 v141
    · exact C03.feed u hl ht hr hK hI g139 v139
    · exact C03.feed u hl ht hr hK hI g389 v389
    · exact (hdp.get (.basic (.clipped false)) (.split 2 37 0 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g351 v351
    · exact C03.feed u hl ht hr hK hI g167 v167
    · exact C03.feed u hl ht hr hK hI g341 v341
    · exact C03.feed u hl ht hr hK hI g354 v354
    · exact C03.feed u hl ht hr hK hI g205 v205
    · exact C03.feed u hl ht hr hK hI g216 v216
    · exact C03.feed u hl ht hr hK hI g369 v369
    · exact C03.feed u hl ht hr hK hI g291 v291
    · exact C03.feed u hl ht hr hK hI g381 v381
    · exact C03.feed u hl ht hr hK hI g264 v264
    · exact C03.feed u hl ht hr hK hI g174 v174
    · exact C03.feed u hl ht hr hK hI g164 v164
    · exact (hdp.get (.basic (.clipped true)) (.split 3 45 1 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g410 v410
    · exact C03.feed u hl ht hr hK hI g225 v225
    · exact C03.feed u hl ht hr hK hI g270 v270
    · exact C03.feed u hl ht hr hK hI g192 v192
    · exact C03.feed u hl ht hr hK hI g338 v338
    · exact C03.feed u hl ht hr hK hI g224 v224
    · exact C03.feed u hl ht hr hK hI g226 v226
    · exact (hdp.get (.basic (.clip true)) (.split 2 37 0 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g240 v240
    · exact C03.feed u hl ht hr hK hI g399 v399
    · exact C03.feed u hl ht hr hK hI g404 v404
    · exact C03.feed u hl ht hr hK hI g244 v244
    · exact C03.feed u hl ht hr hK hI g411 v411
    · exact C03.feed u hl ht hr hK hI g213 v213
    · exact C03.feed u hl ht hr hK hI g189 v189
    · exact C03.feed u hl ht hr hK hI g279 v279
    · exact C03.feed u hl ht hr hK hI g176 v176
    · exact C03.feed u hl ht hr hK hI g324 v324
    · exact C03.feed u hl ht hr hK hI g301 v301
    · exact C03.feed u hl ht hr hK hI g157 v157
    · exact C03.feed u hl ht hr hK hI g153 v153
    · exact C03.feed u hl ht hr hK hI g263 v263
    · exact C03.feed u hl ht hr hK hI g417 v417
    · exact C03.feed u hl ht hr hK hI g256 v256
    · exact C03.feed u hl ht hr hK hI g282 v282
    · exact C03.feed u hl ht hr hK hI g297 v297
    · exact C03.feed u hl ht hr hK hI g207 v207
    · exact C03.feed u hl ht hr hK hI g323 v323
    · exact C03.feed u hl ht hr hK hI g367 v367
    · exact C03.feed u hl ht hr hK hI g156 v156
    · exact C03.feed u hl ht hr hK hI g320 v320
    · exact C03.feed u hl ht hr hK hI g394 v394
    · exact C03.feed u hl ht hr hK hI g313 v313
    · exact C03.feed u hl ht hr hK hI g406 v406
    · exact C03.feed u hl ht hr hK hI g193 v193
    · exact C03.feed u hl ht hr hK hI g331 v331
    · exact C03.feed u hl ht hr hK hI g397 v397
    · exact C03.feed u hl ht hr hK hI g234 v234
    · exact C03.feed u hl ht hr hK hI g232 v232
    · exact C03.feed u hl ht hr hK hI g217 v217
    · exact C03.feed u hl ht hr hK hI g390 v390
    · exact C03.feed u hl ht hr hK hI g384 v384
    · exact C03.feed u hl ht hr hK hI g357 v357
    · exact C03.feed u hl ht hr hK hI g254 v254
    · exact C03.feed u hl ht hr hK hI g249 v249
    · exact C03.feed u hl ht hr hK hI g199 v199
    · exact C03.feed u hl ht hr hK hI g235 v235
    · exact C03.feed u hl ht hr hK hI g228 v228
    · exact C03.feed u hl ht hr hK hI g222 v222
    · exact (hdp.get (.basic (.clipped true)) (.split 4 49 1 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g161 v161
    · exact C03.feed u hl ht hr hK hI g175 v175
    · exact C03.feed u hl ht hr hK hI g269 v269
    · exact C03.feed u hl ht hr hK hI g413 v413
    · exact C03.feed u hl ht hr hK hI g315 v315
    · exact C03.feed u hl ht hr hK hI g237 v237
    · exact C03.feed u hl ht hr hK hI g241 v241
    · exact C03.feed u hl ht hr hK hI g227 v227
    · exact C03.feed u hl ht hr hK hI g186 v186
    · exact C03.feed u hl ht hr hK hI g378 v378
    · exact C03.feed u hl ht hr hK hI g220 v220
    · exact C03.feed u hl ht hr hK hI g187 v187
    · exact C03.feed u hl ht hr hK hI g332 v332
    · exact C03.feed u hl ht hr hK hI g372 v372
    · exact C03.feed u hl ht hr hK hI g362 v362
    · exact C03.feed u hl ht hr hK hI g393 v393
    · exact C03.feed u hl ht hr hK hI g317 v317
    · rcases P0 with h|h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      exact .inr (.inr (.inr (h.split 0 1 2 (by decide))))
    · exact C03.feed u hl ht hr hK hI g364 v364
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareB.forward (k:=3) (by decide) (by decide)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareB.peak_norm (k:=3) (by decide) (by decide)
    · exact C03.feed u hl ht hr hK hI g407 v407
    · exact C03.feed u hl ht hr hK hI g262 v262
    · exact C03.feed u hl ht hr hK hI g242 v242
    · exact C03.feed u hl ht hr hK hI g197 v197
    · exact C03.feed u hl ht hr hK hI g388 v388
    · exact C03.feed u hl ht hr hK hI g343 v343
    · exact C03.feed u hl ht hr hK hI g233 v233
    · exact C03.feed u hl ht hr hK hI g349 v349
    · exact C03.feed u hl ht hr hK hI g330 v330
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareA.peak (k:=5) (by decide) (by decide)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareB.peak (k:=4) (by decide) (by decide)
    · exact C03.feed u hl ht hr hK hI g408 v408
    · exact C03.feed u hl ht hr hK hI g400 v400
    · exact C03.feed u hl ht hr hK hI g405 v405
    · exact C03.feed u hl ht hr hK hI g185 v185
    · exact (hdp.get (.basic (.clipped true)) (.split 2 37 0 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g398 v398
    · exact (hdp.get (.basic (.dual true)) (.split 2 37 0 (by decide) (by decide)) (by decide +kernel))
    · exact C03.feed u hl ht hr hK hI g310 v310
    · exact C03.feed u hl ht hr hK hI g183 v183
    · exact C03.feed u hl ht hr hK hI g379 v379
    · exact C03.feed u hl ht hr hK hI g229 v229
    · exact C03.feed u hl ht hr hK hI g376 v376
    · exact C03.feed u hl ht hr hK hI g326 v326
    · exact C03.feed u hl ht hr hK hI g340 v340
    · exact C03.feed u hl ht hr hK hI g355 v355
    · exact C03.feed u hl ht hr hK hI g339 v339
    · exact C03.feed u hl ht hr hK hI g223 v223
    · exact C03.feed u hl ht hr hK hI g335 v335
    · exact C03.feed u hl ht hr hK hI g368 v368
    · exact C03.feed u hl ht hr hK hI g347 v347
    · exact (hdp.get (.basic (.clipped false)) (.split 3 45 0 (by decide) (by decide)) (by decide +kernel))
    · rcases P1 with h|h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      exact .inr (.inr (.inr (h.split 1 0 2 (by decide))))
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareA.peak (k:=4) (by decide) (by decide)
    · exact C03.feed u hl ht hr hK hI g136 v136
    · exact C03.feed u hl ht hr hK hI g308 v308
    · exact C03.feed u hl ht hr hK hI g221 v221
    · exact C03.feed u hl ht hr hK hI g209 v209
    · exact C03.feed u hl ht hr hK hI g329 v329
    · exact C03.feed u hl ht hr hK hI g377 v377
    · exact C03.feed u hl ht hr hK hI g230 v230
    · exact C03.feed u hl ht hr hK hI g325 v325
    · exact C03.feed u hl ht hr hK hI g401 v401
    · exact C03.feed u hl ht hr hK hI g336 v336
    · exact C03.feed u hl ht hr hK hI g392 v392
    · exact C03.feed u hl ht hr hK hI g382 v382
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareA.forward (k:=5) (by decide) (by decide)
    · rcases P0 with h|h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      exact .inr (.inr (.inr (h.split 0 0 3 (by decide))))
    · rcases P1 with h|h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      exact .inr (.inr (.inr (h.split 2 1 0 (by decide))))
  have ht0 : Terms (params a b q α β i T L) initialRows := by
    unfold initialRows
    refine rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (rowCons ?_ (by simp [Terms]))))))))))))))))))
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hab.le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hA).trans (row_bound (by omega)).le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.le_of_dvd (by unfold row;omega) u.h.hB).trans (row_bound (by omega)).le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hi
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ a^2*b^2*T by rw [← u.ds.he];omega)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.upper
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show 2^2 ≤ L from u.h.hl)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show 2^3 ≤ a by omega)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show 2^2 ≤ T from u.ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show 2^4*a^2*L ≤ q^i from u.h.hla)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.h.hlb.le
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Nat.pow_le_pow_right u.h.pq.pos hl)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using ht
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareA.basic
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.squareB.basic
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.smallA hl
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show (q^β)^3 ≤ q^i by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.h.pq.pos hK)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ (q^β)^4 by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.h.pq.pos hI)
  apply bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p36 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.GridZone03

namespace RedBOneOutsideHighValuationAux.Empty.Grid.ZBand00
open PairBudget Interpolation Packed

def groups : List Rect.Block := [.fixed Wheel.Cap.rowOne,.fixed [(⟨2,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,8⟩),(⟨2,0,4,2,0,0,0,0⟩,⟨0,1,0,0,2,0,0,8⟩),(⟨0,1,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,8⟩),(⟨0,1,4,2,0,0,0,0⟩,⟨1,0,0,0,2,0,0,8⟩),(⟨0,0,0,0,1,0,0,0⟩,⟨1,1,0,0,0,1,0,8⟩),(⟨0,0,4,2,0,0,0,0⟩,⟨1,1,0,0,1,1,0,8⟩)],.fixed [(⟨2,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,9⟩),(⟨2,0,3,2,0,0,0,0⟩,⟨0,0,0,0,2,0,0,9⟩),(⟨0,2,1,1,0,0,0,0⟩,⟨2,0,0,0,1,0,0,9⟩),(⟨0,2,3,2,0,0,0,0⟩,⟨2,0,0,0,2,0,0,9⟩)],g5]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,1⟩,⟨2,0,0,0,0,0,0,0⟩),weak (⟨2,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,2,0,0,0,0,1,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,2,0,0,0,0,1,0⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,0,1,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,7,0,0,0,0⟩,⟨0,2,0,0,2,5,0,25⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,2,0,2⟩),weak (⟨0,0,50,0,0,0,0,0⟩,⟨77,0,0,0,0,0,0,0⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨570,570,0,0,661,1425,0,37317⟩,⟨0,0,2086,2086,0,0,0,0⟩)]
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
    (h3 : 3 ∣ q-1) (hl : β ≤ α) (ht : T ≤ L)
    (hc : Wheel.Cap.Claim (params a b q α β i T L))
    (bad : ¬ (q^α)^7*(q^β)^7 ≤ 2^420*a^2*b^2*(q^i)^2*L^5) : False := by
  have u : Context a b q α β i T L 0 2 false 2 := ⟨d.h,d.ds,h3,d.hs,fun _ => d.h1⟩
  have hr : q^(min α β) ∣ b-a ∨ q^(min α β) ∣ a+b+1 :=
    pair_cross_roots d.h.pq d.h.hq d.h.hab ((pow_dvd_pow q (min_le_left _ _)).trans d.h.hA)
      ((pow_dvd_pow q (min_le_right _ _)).trans d.h.hB)
  have hr0 : Rect.Ready (params a b q α β i T L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready]))))
    · exact hc.one
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.off
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using d.ob
    · exact supply5 u hl ht hr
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

end RedBOneOutsideHighValuationAux.Empty.Grid.ZBand00
