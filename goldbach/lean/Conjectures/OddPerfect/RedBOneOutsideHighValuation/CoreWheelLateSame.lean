import Conjectures.OddPerfect.RedBOneOutsideHighValuation.CoreWheelK01

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61020
open PairBudget Interpolation Packed

def g15 := onWheel (Rect.idx [192,131,2112,2051]) (Rect.idx [320,6528,2243,4417]) 3 3 21

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply15 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g15.list := by
  exact moveWheel u.ctx (Rect.idx [192,131,2112,2051]) (Rect.idx [320,6528,2243,4417])
    3 3 21 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [2612613312,1584269504,207044800,615422080,730962049,346626178,598595777,2574536832,3408318593,3852947586,279238912,1720209601,266406016,417958017,602114178,2430914816,1530726593,138117248,138117249,138117250,2403797248,189907137,531372096,704485441,877598786,12048451,185161796,613433600,268818563,314757184,504811585,694865986,255447107,65392708,247470272,905304258,1278431363,625072385,46041152,92080193,138119234,92080195,46041156,454250690,363288896,335710339,1096765697,53594306,275239232,1783630081,226007040,678008833,1356011522,1582012419,1356011524,678008837,226007046,92078274,602114368,358275141,295420161,46059520,138137601,276254722,322293763,276254724,138137605,46059526,384358532,306725184,124686405,1152768195,444649604,617994498,1537872067,651548993,184158340,552194306,221337984,360630467,1108709697])
      (Rect.idx [192,131,2112,2051,4096]) (Rect.idx [192,131,2112,2051]) (Rect.idx [320,6528,2243,4417])
      3 3 21 8 8 (by decide +kernel))

def g13 := onWheel (Rect.idx [256,196,2176,2116,4096]) (Rect.idx [2310,576]) 3 5 44

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply13 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g13.list := by
  exact moveWheel u.ctx (Rect.idx [256,196,2176,2116,4096]) (Rect.idx [2310,576])
    3 5 44 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [623191385014592,0xd10a2e6e60940,9318931282907456,0x4bd6e80a94100,0x45585ebe94101,0x42191a1894102,0x6c3277df28900,4571677704259841,0x688b5a5e98902,6829265360212224,9018648030368001,7786386212180226,0x6d7bce339900,0xf530bd0265901,8286929416804610,0x4a77781730141,6733498210191681,7089266882793793,0xd8edc066b5941,0xc2f34dc72c180,8716644679387520,0x249ee3e866d180,0x8cafe25699980,0x726b4079548c0,0xe4913b3a248c1,6048159219271874,0xe630dd8d248c3,0x751ff9ae548c4,0x997264349d0c0,0xfd4f47ea750c1,7950216780402882,6030950502256835,5997003334176964,502689758271680,0xcdafecbb758c1,7553418660075714,0x248c7a03c958c3,7795474861250756,0x9bdcdf200103,0xd650ae6f0903,720930748174595,0x26b404c9da5903,760212825653570,0x7ac41d6b70942,0x65c529f545142,0x5789250a89940,5806595979925826,599966759600513,0x2a6f4e76860981,7544836774515073,0x68aa9faa65981,57124312860800,0x9bdcdf204881,342745877072002,399870189914243,342745877072004,0x9bdcdf204885,57124312860806,0x3c44a63555080,0xbca6d88675081,6870850675822722,8535665023340675,7899088306983044,4675498962538629,0x74480664d5086,412835460405376,0x5a9d571455881,0xd150057a15882,5438799582943363,5796902003398788,0xf6c553c295885,0x83537e0665886,0xa89a645eac1c0,5952392065354176,7278801532867008,0x89eb445f299c0,33322515843269,0x8d7877a6d50c5,0xd056a35e758c5,57124312842500,0x85f2cc4b5c904,0x57b89066b9104,5196250006542596,0x639439380143,301886272178499,5657487009517891,7346540677257539,19041437634624,76165750476865,0xad2e4d405042,304663001845827,361787314688068,304663001845829,0xad2e4d405046,76165750476871,19041437634632,0x6364b7cc5840,451418004150337,0x415e378585842,0x6b82e36b05843,0x8304acda45844,0x72d13de085845,0x4b1c057785846,579947708045383,0x9759022c5848,400198211256706,0xf2d0512c0982,414081288966530,0x7e40bf22b5982,423671986933895,770937880860807,0x6734d99001c1,4998878343399873,0xa534259c851c1,599740069665217,19041437632710,0x611f137e0d0c6,428302489082054,0x7ff1fc578c200,0xd0c8430ef0a00,0xd50b8919e5200,0x4a7b1caa91a00,376068392880389,310941513814277,0x45816efc95905,19041437620224,95207188076545,285621564217346,571243128428547,856864692639748,971113318324229,856864692639750,571243128428551,285621564217352,95207188076553,19041437620234,38082875228484,0x4bb36012ac944,0x3bb70056b9144,0x467d587d45944,0xcfd12985849,47603594051971,465563002358147,0xf19611ccf1183,0xae743e4815983,95207188091016,0x7dea40b8d888,0xb1e97ba501c2,0xcad248f409c2,487692785668546,51965847099842,0xcfd129810c7,0xb1baafb318c7,303413664760321,0x8bd2d57720a01,0x5a8dd97d15201,45766499572225,76165750458630,0x4db611f10d106,0x47d86efb31906,750278919701056,0x3be53ec328a40,0x3fa7d8e10d240,446046803696192])
      (Rect.idx [256,196,2176,2116,4096]) (Rect.idx [256,196,2176,2116,4096]) (Rect.idx [2310,576])
      3 5 44 10 12 (by decide +kernel))

def g14 := onWheel (Rect.idx [129,2049]) (Rect.idx [2368,257,4354,2243]) 2 3 9

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply14 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g14.list := by
  exact moveWheel u.ctx (Rect.idx [129,2049]) (Rect.idx [2368,257,4354,2243])
    2 3 9 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [510144,508096,299136,299137,903296,968833,1099906,233728,837825,114816,114817,114818,772352,262337,168000,200769,233538,86083,118852,315523,51264,84033,116802,84035,51268,364736,200897,200898,215171,102657,706754,102720,542977,82114,36864,102401,200706,233475,200708,102405,36870,313664,295169,151621,315524,184515,149636,545026,428227])
      (Rect.idx [129,2112,2049,4096]) (Rect.idx [129,2049]) (Rect.idx [2368,257,4354,2243])
      2 3 9 6 6 (by decide +kernel))

def g17 := onWheel (Rect.idx [64,5]) (Rect.idx [193,6,131]) 1 3 17

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply17 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g17.list := by
  exact moveWheel u.ctx (Rect.idx [64,5]) (Rect.idx [193,6,131])
    1 3 17 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [148635840,148654272,20054144,123863169,123863170,109725824,109725825,109725826,29311040,58605633,87900226,58605635,29311044,150030400,300042305,450054210,300042307,150030404,141557953,141576385,2932736,8765441,17514498,20430851,17514500,8765445,2932742,4179968,12503041,24987650,29149187,24987652,12503045,4179974,103809155])
      (Rect.idx [64,5,2048]) (Rect.idx [64,5]) (Rect.idx [193,6,131])
      1 3 17 8 4 (by decide +kernel))

def g16 := onWheel (Rect.idx [64,2]) (Rect.idx [64,2176]) 1 1 4

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply16 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g16.list := by
  exact moveWheel u.ctx (Rect.idx [64,2]) (Rect.idx [64,2176])
    1 1 4 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [51264,32832,83968,83969,83970,149632,133185])
      (Rect.idx [64,2,2048]) (Rect.idx [64,2]) (Rect.idx [64,2176])
      1 1 4 2 2 (by decide +kernel))

def g10 := onWheel (Rect.idx [128,69,2048]) (Rect.idx [256]) 2 2 15

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply10 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g10.list := by
  exact moveWheel u.ctx (Rect.idx [128,69,2048]) (Rect.idx [256])
    2 2 15 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [104415360,1198208,118912,37111872,37963841,37963842,1855552,15749185,15749186,1065089,35801217,15749249,64897216,10782912,987328,526336,1050625,1574914,1050627,526340,1101824,2183169,3264514,2183171,1101828,870467,13914179,540802,68438146,15831170,852161,25118913,13586625,33341696,16845056,1741056])
      (Rect.idx [128,69,2048]) (Rect.idx [128,69,2048]) (Rect.idx [256])
      2 2 15 6 6 (by decide +kernel))

def g11 := onWheel (Rect.idx [128,70,2048]) (Rect.idx [320,4165]) 2 3 18

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply11 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g11.list := by
  exact moveWheel u.ctx (Rect.idx [128,70,2048]) (Rect.idx [320,4165])
    2 3 18 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [921698496,13830336,58511552,3031168,3031169,3031170,406521984,414451841,414451842,36327552,45224065,45224066,14483649,363727041,54268097,533397760,46844160,42029312,2689088,5376065,8063042,5376067,2689092,19517504,16142401,12767298,29626435,26251332,7932035,81531011,5718210,694094018,266719426,3035136,9064449,18108418,21123075,18108420,9064453,3035142,20971777,306448641,61346049,212435264,120670528,25219392,22876229])
      (Rect.idx [128,70,2048]) (Rect.idx [128,70,2048]) (Rect.idx [320,4165])
      2 3 18 6 7 (by decide +kernel))

set_option maxRecDepth 20000 in
def p0 : Rect.Tree :=
  (.fork 0 0
(.fork 1 1
(.fork 2 2
(.done 6 [0x3421010a4a4798c0271c5b2d0d2981961,0] [0xa4340385861,0] [0x92a0a0423c5b0415e604f5067cc0f800ca])
(.fork 2 5
(.done 7 [0x18284438e809b48a0032a013bc9e502121,0,0x18284438e80a0032a012a08bbc9e502121] [0] [0xc14264cd810ec050019a05318449])
(.done 2 [0,0,296961,296962] [0x1a143a123b0c40432c805ef20f791e902142,0,0,0] [0xa050770e30418a341955824fe033fc10c,8384,0xe0a284086e431b9835d7030dc10c,8320,0x28140e823041929814e0455584ab21cb,0xc1474290019161d50115045ee0bb6049])))
(.fork 1 0
(.fork 3 3
(.fork 4 2
(.fork 5 5
(.done 8 [0,0x6c3880085680a03108549dd107f54a961,301057] [0,0x5dc382360c73f84297a0332dc21e1] [0x1a1d3a113e093e4e0222500e742e8e049])
(.done 5 [0,0] [84838209697,0x140e1d053ec33042217076c04c880941,0] [0x1a1d042d5e160222400e7a129e049,8320]))
(.done 4 [0,299009] [0xc18800e5d853b423ca45e525a001e645141,0x60c20039e522794934002e6453fc0b0b82161,0,34613249] [8320]))
(.fork 3 1
(.done 4 [0,0xc18371240076641cb22a70033802fa42141] [0x408c498a707606c2081,827454136385,0,34613249] [0x36188a814061d3d9550809db849ea28b])
(.done 3 [0,0,299009,299010,823329] [0,0] [0xa0623c2cc107318050c0555655f094d7e10b,8320,0xcc4807d86059e507d00b200e3c911874dfa15bb601e21e20f,8384])))
(.done 1 [] [] [8320,8384])))
(.fork 0 1
(.done 9 [] [] [0x2ca020d7e10aea03437e21aff87bcfe28f])
(.fork 0 2
(.done 9 [] [] [0x378425808c1053ee26cb12d0020b])
(.done 0 [] [] [8448,8384,8320,0x768100a2a100352101c072154d04088b4f8493]))))

def groups : List Rect.Block := [.fixed Wheel.row13,.fixed [(⟨1,0,2,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,2⟩),(⟨0,0,2,1,0,0,0,0⟩,⟨2,0,0,0,0,1,0,5⟩)],g15,g13,g14,g17,g16,g10,g11]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,1,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,2,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,3,0,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨2,1,0,0,0,1,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,60⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,13,0,0,5331⟩,⟨0,0,13,13,0,0,285,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows,p0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part []).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows) p0=true := by
  change (topNode.part []).ok=true
  exact part0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem finish {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a)
    (hK : 2*β ≤ i) (hB : i ≤ 3*β) (hl : 2^5 ≤ L)
    (hp : Premium (params a b q α β i H L)) : False := by
  have hr0 : Rect.Ready (params a b q α β i H L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready])))))))))
    · exact hp.p13
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.G2
    · exact supply15 u ht hr
    · exact supply13 u ht hr
    · exact supply14 u ht hr
    · exact supply17 u ht hr
    · exact supply16 u ht hr
    · exact supply10 u ht hr
    · exact supply11 u ht hr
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
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.down ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.sameDown ht hr)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.bound
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.tight
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hl
    · exact hp.pcost
  apply u.bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p0 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61020

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61120
open PairBudget Interpolation Packed

def g9 := onWheel (Rect.idx [128,69,2048]) (Rect.idx [256]) 2 2 13

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply9 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ a+b+1) :
    options (params a b q α β i H L) g9.list := by
  exact moveWheel u.ctx (Rect.idx [128,69,2048]) (Rect.idx [256])
    2 2 13 H (by decide) (by decide)
    (shorter u.ctx (s:=2) (.inr ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [7573632,6883456,20840576,5443648,8458305,8458306,8458369,5247168,8128576,8063041,8063042,3410049,5540032,262273,12386496,2330624,4657153,6983682,4657155,2330628,3018819,2855042,3805377,2134272,149504,280577,411650,280579,149508,84035,9570434,5310657,2885888,131202,65729,8552704])
      (Rect.idx [128,69,2048]) (Rect.idx [128,69,2048]) (Rect.idx [256])
      2 2 13 6 6 (by decide +kernel))

def g13 := onWheel (Rect.idx [128,2048]) (Rect.idx [320,2180]) 2 3 11

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply13 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ a+b+1) :
    options (params a b q α β i H L) g13.list := by
  exact moveWheel u.ctx (Rect.idx [128,2048]) (Rect.idx [320,2180])
    2 3 11 H (by decide) (by decide)
    (shorter u.ctx (s:=2) (.inr ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [2769088,2181312,802944,802945,802946,2443392,3819649,4868226,1511552,2363521,2560130,475329,3164353,1577153,82176,2214144,987392,280640,542785,804930,542787,280644,888896,1577025,2265154,1183811,495684,2443395,1052803,540866,3033282,1609920,1609922,655617,2509057,790785,266240,790529,1576962,1839107,1576964,790533,266246,49472,674112,364864,217157,1067140,200836])
      (Rect.idx [128,2048]) (Rect.idx [128,2048]) (Rect.idx [320,2180])
      2 3 11 6 7 (by decide +kernel))

def g12 := onWheel (Rect.idx [129,70,2049]) (Rect.idx [384,4104,196]) 2 4 24

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply12 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ a+b+1) :
    options (params a b q α β i H L) g12.list := by
  exact moveWheel u.ctx (Rect.idx [129,70,2049]) (Rect.idx [384,4104,196])
    2 4 24 H (by decide) (by decide)
    (shorter u.ctx (s:=2) (.inr ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [10421670144,5394270464,1386873088,10412724416,15776452801,20239126722,4795533504,3806300353,1367345346,193282240,140542145,283476162,10421670145,1697908993,3097346305,5709140288,4484204864,6433542272,13487411329,20541280386,14728073347,7674204292,2012791104,1500743808,3097364609,4693985410,3289122947,1692502148,47956096,95895681,143835266,95895683,47956100,9826406595,3428206787,476741827,9750745346,3967912194,1721012288,5163028545,10326052930,12047061059,10326052932,5163028549,1721012294,2074886402,190892096,572639297,1145260098,1336133699,1145260100,572639301,190892102,2097287489,3696625985,620335237,2214216001,95881349,1777897856,872352128,4462678212,670941568,2438973636,47960064,191778817,479416322,767053827,910872580,767053829,479416326,191778823,47960072,142934212])
      (Rect.idx [192,129,70,2112,2049,4096]) (Rect.idx [129,70,2049]) (Rect.idx [384,4104,196])
      2 4 24 8 8 (by decide +kernel))

def g10 := onWheel (Rect.idx [129,69,2049]) (Rect.idx [320,4291]) 2 3 20

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply10 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ a+b+1) :
    options (params a b q α β i H L) g10.list := by
  exact moveWheel u.ctx (Rect.idx [129,69,2049]) (Rect.idx [320,4291])
    2 3 20 H (by decide) (by decide)
    (shorter u.ctx (s:=2) (.inr ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [733253824,221579456,282919104,644288640,1170313345,1350406274,1010766017,444207360,223840384,400689281,400689282,112052417,167840000,53182592,53182593,53182594,115081409,110608640,342233152,843812929,1345392706,1162514499,660934724,706121859,973902018,48728128,97454145,146180162,97454147,48728132,326504705,142152000,176851075,68077762,246909185,50137408,4456642,123879681,53186560,159551489,319098882,372281347,319098884,159551493,53186566,36880704,159354949,180097156,277516483])
      (Rect.idx [192,129,69,2112,2049,4096]) (Rect.idx [129,69,2049]) (Rect.idx [320,4291])
      2 3 20 6 7 (by decide +kernel))

def g11 := onWheel (Rect.idx [128,70,2048]) (Rect.idx [257,4228,2368]) 2 3 16

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply11 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ a+b+1) :
    options (params a b q α β i H L) g11.list := by
  exact moveWheel u.ctx (Rect.idx [128,70,2048]) (Rect.idx [257,4228,2368])
    2 3 16 H (by decide) (by decide)
    (shorter u.ctx (s:=2) (.inr ⟨rfl,hr⟩) (up:=false) ht (lo:=true) u.hl (Rect.poly [10342592,242321600,81100992,9097344,45437057,32542850,134219904,122685569,122685570,1982592,1982593,1982594,39538881,138807489,5259457,8868096,3461184,14569537,25677890,29904963,18796612,186321152,2213952,4409409,6604866,4409411,2213956,41582848,41619587,11552899,31264962,1986560,5918721,11816962,13783043,11816964,5918725,1986566,173213890,229570,30888193,7688261,71698689,7799041,3232064,77959300,62982464])
      (Rect.idx [128,70,2048]) (Rect.idx [128,70,2048]) (Rect.idx [257,4228,2368])
      2 3 16 6 6 (by decide +kernel))

set_option maxRecDepth 20000 in
def p0 : Rect.Tree :=
  (.fork 3 1
(.fork 4 0
(.fork 0 0
(.done 6 [0,0,294913] [0,0] [0x360c8a8f22a41018551c05db8b9ea10b,0x1c193008a90a76817f4343e10a,0xdc1929812c7166aa3cd781203855a92118210c,0x104830347209806002cb0bc805e4108])
(.fork 0 1
(.done 1 [0,296961] [0,0] [0x361068012a240ed8240619aa8592244b,0x11040c64c3a8a50819c3917fa0a178787004b])
(.done 0 [0,0,296961] [0] [8384,8320])))
(.fork 4 1
(.done 8 [] [] [0x63010b980c6bf0a6bf8686fc250fe2ce])
(.done 4 [] [] [8384,8320,0xd40c2f00489214f9a1aae210d,0x6045ce18dcc155ca4af3810d])))
(.fork 3 0
(.fork 2 0
(.fork 0 1
(.fork 1 0
(.fork 5 3
(.done 7 [0,0,301057] [35141633,0x1a149d127b823dc620221150ced819e81941,0] [0xd85276189e8227a4d018842c0db481c162cb,0x6851dc91da050110c5937e81cce2ca])
(.done 5 [0,0,301057] [0,0x308535726a36314e80b678670d110e6139a41981,0x1f42885460b349938c22444429d40c7201decc31a1] [0x14120300a3a208e1844610b9ce0344a18c,8320]))
(.done 1 [0,299009] [0,0] [8320,0xc102650ce2d001d0a193249e406020c9]))
(.fork 0 0
(.done 5 [0,34084865,299009] [0,0,0] [0x18040ec124b80ce183c1b8a9ff0349c14c,0xc1068048829001d6451d00b82149,0x68409ca15009010ee381944463214a])
(.done 0 [0,0,299009] [0] [8320,8384])))
(.fork 2 1
(.done 8 [] [] [0x2ca020d7e18aea03437e29aff89bcfe10f])
(.fork 2 3
(.done 1 [0,299009] [0,0xae060ad01079710401c3928f038adca1e1] [0x4c101a0220e151f876ee51f181d7e28b])
(.done 2 [] [] [8448,8384,0x2340612b808401c398f581502717007e290,8320]))))
(.done 3 [] [] [8320,8384])))

def groups : List Rect.Block := [g9,g13,.fixed Wheel.row12,.fixed [(⟨1,0,2,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,2⟩),(⟨0,0,2,1,0,0,0,0⟩,⟨2,0,0,0,0,1,0,5⟩)],.fixed Wheel.row13,g12,g10,g11]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,1,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,2,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,3,0,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨2,1,0,0,0,1,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,2,0,2⟩),weak (⟨0,0,0,0,0,0,0,60⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,13,0,0,5331⟩,⟨0,0,13,13,0,0,285,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows,p0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part []).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows) p0=true := by
  change (topNode.part []).ok=true
  exact part0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem finish {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ a+b+1)
    (hK : 2*β ≤ i) (hB : i ≤ 3*β) (hl : 2^5 ≤ L)
    (hp : Premium (params a b q α β i H L)) : False := by
  have hr0 : Rect.Ready (params a b q α β i H L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready]))))))))
    · exact supply9 u ht hr
    · exact supply13 u ht hr
    · exact hp.p12
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.G2
    · exact hp.p13
    · exact supply12 u ht hr
    · exact supply10 u ht hr
    · exact supply11 u ht hr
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
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.down ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.crossDown ht hr)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.bound
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.tight
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hl
    · exact hp.pcost
  apply u.bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p0 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61120

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61030
open PairBudget Interpolation Packed

set_option maxRecDepth 20000 in
def p0 : Rect.Tree :=
  (.done 0 [] [] [0x1e08b1018a18804904486d6406])

def groups : List Rect.Block := []
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,1,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,3,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,4,0,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨2,1,0,0,0,1,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,60⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,13,0,0,5331⟩,⟨0,0,13,13,0,0,285,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows,p0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part []).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows) p0=true := by
  change (topNode.part []).ok=true
  exact part0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem finish {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ b-a)
    (hK : 3*β ≤ i) (hB : i ≤ 4*β) (hl : 2^5 ≤ L)
    (hp : Premium (params a b q α β i H L)) : False := by
  have hr0 : Rect.Ready (params a b q α β i H L) groups := by
    unfold groups
    refine by simp [Rect.Ready]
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
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show (q^β)^3 ≤ q^i by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.ctx.h.pq.pos hK)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ (q^β)^4 by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.ctx.h.pq.pos hB)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.down ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.sameDown ht hr)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.bound
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.tight
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hl
    · exact hp.pcost
  apply u.bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p0 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61030

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61130
open PairBudget Interpolation Packed

set_option maxRecDepth 20000 in
def p0 : Rect.Tree :=
  (.done 0 [] [] [0x24221d851dc5256096720d18da4c7e8e04a,0x81127187608ec8278d9f0766048])

def groups : List Rect.Block := [.fixed [(⟨1,0,2,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,2⟩),(⟨0,0,2,1,0,0,0,0⟩,⟨2,0,0,0,0,1,0,5⟩)]]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,1,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,3,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,4,0,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨2,1,0,0,0,1,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,2,0,2⟩),weak (⟨0,0,0,0,0,0,0,60⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,13,0,0,5331⟩,⟨0,0,13,13,0,0,285,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows,p0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part []).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows) p0=true := by
  change (topNode.part []).ok=true
  exact part0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem finish {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : T ≤ L) (hr : q^(min α β) ∣ a+b+1)
    (hK : 3*β ≤ i) (hB : i ≤ 4*β) (hl : 2^5 ≤ L)
    (hp : Premium (params a b q α β i H L)) : False := by
  have hr0 : Rect.Ready (params a b q α β i H L) groups := by
    unfold groups
    refine Rect.cons ?_ (by simp [Rect.Ready])
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc,Nat.reducePow] using u.st.G2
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
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show (q^β)^3 ≤ q^i by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.ctx.h.pq.pos hK)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ (q^β)^4 by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.ctx.h.pq.pos hB)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.down ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.crossDown ht hr)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.bound
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.tight
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hl
    · exact hp.pcost
  apply u.bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p0 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61130

namespace RedBOneOutsideHighValuationAux.Empty.Grid.Late61031
open PairBudget Interpolation Packed

def g32 := onWheel (Rect.idx [192,131,69,8,2048]) (Rect.idx [2432,449]) 1 4 25

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply32 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g32.list := by
  exact moveWheel u.ctx (Rect.idx [192,131,69,8,2048]) (Rect.idx [2432,449])
    1 4 25 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [29080682752,10198204608,13466943681,2076311746,1378828545,17254515008,6825871616,3269460096,7885062273,4676812930,5070372995,17509826692,36237312195,49526849794,34799518017,2154922368,2972518592,2756544705,2756544706,7980747009,4609870144,1001373760,1689763905,2065186882,876445763,3192127556,4881875013,2941616198,14301577349,39506051268,65758314755,61901144386,32407011713,13165167040,1693288576,3386574977,5079861378,3386574979,1693288580,215992515,11759454466,11213637953,2406877568,67977216,271859713,679624706,1087389699,1291272196,1087389701,679624710,271859719,67977224,1314324551,7823868038,23962812613,42749575428,46240039235,31690670466,12541428161])
      (Rect.idx [192,131,69,8,2048]) (Rect.idx [192,131,69,8,2048]) (Rect.idx [2432,449])
      1 4 25 10 8 (by decide +kernel))

def g31 := onWheel (Rect.idx [192,130,68,6,2048]) (Rect.idx [384,2368]) 1 3 17

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply31 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g31.list := by
  exact moveWheel u.ctx (Rect.idx [192,130,68,6,2048]) (Rect.idx [384,2368])
    1 3 17 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [227918016,35487872,201654401,203325570,117326017,80920832,4966592,60407872,149176385,237944898,205930563,117162052,167837827,157008066,71631105,58802496,13912192,65685633,65685634,24922305,11979008,12189696,36569089,73138178,85327875,73138180,36569093,12189702,28393541,1671300,50856131,57327874,16318785,12108160,7260224,14501953,21743682,14501955,7260228,51792003,33884354,148654337,23824704])
      (Rect.idx [192,130,68,6,2048]) (Rect.idx [192,130,68,6,2048]) (Rect.idx [384,2368])
      1 3 17 8 7 (by decide +kernel))

def g26 := onWheel (Rect.idx [192,130,69,7,2048]) (Rect.idx [448,197,2432]) 1 4 31

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply26 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g26.list := by
  exact moveWheel u.ctx (Rect.idx [192,130,69,7,2048]) (Rect.idx [448,197,2432])
    1 4 31 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [1374738891008,1419677696192,2837858025665,5339197014210,3082094166273,677785338176,108723783936,223216812160,1384306917505,2965210611842,4099680714883,3358404198532,4290714894531,1918118871298,232655388993,108493701504,118564473024,349051078849,349051078850,130563866688,579674308673,1347331326018,2041843318851,2099262160964,1519587852357,694511992902,357699700993,1777500504197,64423741760,2872534565060,3335889928451,3876262576450,2700525420929,817183162816,71857883264,143715747969,215573612674,143715747971,71857883268,34635431936,138541678593,346354171906,554166665219,658072911876,554166665221,346354171910,138541678599,34635431944,230486624451,187982708807,466193402114,419813605510,902917933377,371195576517,119648848256])
      (Rect.idx [192,130,69,7,2048]) (Rect.idx [192,130,69,7,2048]) (Rect.idx [448,197,2432])
      1 4 31 10 8 (by decide +kernel))

def g20 := onWheel (Rect.idx [65,3]) (Rect.idx [192,2177,67]) 1 2 9

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply20 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g20.list := by
  exact moveWheel u.ctx (Rect.idx [65,3]) (Rect.idx [192,2177,67])
    1 2 9 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [688192,1081409,1081410,802945,393408,100416,100417,100418,475136,933889,1392642,933891,475140,395393,393283])
      (Rect.idx [128,65,3,2048]) (Rect.idx [65,3]) (Rect.idx [192,2177,67])
      1 2 9 6 4 (by decide +kernel))

def g15 := onWheel (Rect.idx [192,131,71,10,2048]) (Rect.idx [2496,576,2245,262]) 1 5 44

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply15 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g15.list := by
  exact moveWheel u.ctx (Rect.idx [192,131,71,10,2048]) (Rect.idx [2496,576,2245,262])
    1 5 44 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [0x32b7709a4ec140,0x82fad56cac100,6941271719870721,0x3f8ee341c50102,0x39e1a453f6c141,5210018570715520,0x4e7caa057c0c0,8613331706298561,0x31f6b07c4440c2,0x3c7c6a2b00c0c3,8283442399428804,0x2943abe8778103,0x46a0c746dec142,0x93a9623e4940,0x4a723206518181,0x463e05023841c0,0x4e34370728080,0xf7a2489ef8081,9176420494344322,0x2998c32cec8083,0x2805a7bb4d0084,7143285600977029,0xc53eda6b08086,0xb093c51fec0c5,0x97354b8518104,0x72368b320900,0x3a49451ae4901,0x3a49451ae4902,762989901054275,0xe9aa9f32cc941,7730420278411650,45377964050816,0x28803dfc6c81c1,0x26730899b54200,0x655960b54040,555565178372161,0x5850a202e4042,0xa3c74ea164043,0xdc3d391df4044,0xdbf70b2954045,0xa33af2b824046,0x57c44619a4047,550742478897224,932557639319687,0x46447fd1580c6,0x96ff44c108c0,0x4eda269a8c8c1,0xa7244181248c2,4825637617256643,0xba042a19448c4,8288676027875589,0x416cadce04903,0x45a586e7580144,0x52e8030b8c942,0x50271eaff4c183,566515106630017,9788714416374210,0x60635f4ac9c0,4785882639335937,6877600089162304,24246873030656,0x6e4313450001,363703095459842,727406190919683,0x3e05bad6d0004,0x464ac2af30005,0x3e05bad6d0006,727406190919687,363703095459848,0x6e4313450009,24246873030666,0x63e316474049,0xd54497690088,75858708170880,0xcefab20f8881,455152249014402,531010957183107,455152249014404,0xcefab20f8885,75858708170886,0xf86603d740c7,0x61ba0f32ac8c5,290695898956038])
      (Rect.idx [192,131,71,10,2048]) (Rect.idx [192,131,71,10,2048]) (Rect.idx [2496,576,2245,262])
      1 5 44 12 10 (by decide +kernel))

def g36 := onWheel (Rect.idx [65,3]) (Rect.idx [256]) 1 2 6

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply36 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g36.list := by
  exact moveWheel u.ctx (Rect.idx [65,3]) (Rect.idx [256])
    1 2 6 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [114816,114817,49152,81921,114690,81923,49156,213122,114944,98369,98370,98371,196801])
      (Rect.idx [128,65,3]) (Rect.idx [65,3]) (Rect.idx [256])
      1 2 6 6 5 (by decide +kernel))

def g27 := onWheel (Rect.idx [192,130,69,8,2048]) (Rect.idx [448,2432,323]) 1 4 27

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply27 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g27.list := by
  exact moveWheel u.ctx (Rect.idx [192,130,69,8,2048]) (Rect.idx [448,2432,323])
    1 4 27 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [202733912320,53187068096,90251673793,52717945026,49754226945,150491431232,33308117248,33002553472,60784214145,55384572034,16020193411,76983156868,198538985667,288001540354,262064800065,16625680768,10698426560,11891148993,11891148994,4768710720,9042116673,12820234306,1796980803,8235712580,17277812805,11023253574,33601259777,71583514757,22740273472,235603591364,426842276099,437824291138,214868476289,71720534464,8517355648,17034709121,25552062594,17034709123,8517355652,10551296,42205185,105512962,168820739,200474628,168820741,105512966,42205191,10551304,1192724675,5263982663,50226923778,33181319302,84857293121,92633989317,11354311040,126253318404,73050685763])
      (Rect.idx [192,130,69,8,2048]) (Rect.idx [192,130,69,8,2048]) (Rect.idx [448,2432,323])
      1 4 27 10 8 (by decide +kernel))

def g12 := onWheel (Rect.idx [192,131,70,9,2048]) (Rect.idx [512,2432,135]) 1 4 37

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply12 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g12.list := by
  exact moveWheel u.ctx (Rect.idx [192,131,70,9,2048]) (Rect.idx [512,2432,135])
    1 4 37 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [0xd250f760200,6828116132160,28832455966976,19740721545600,19655587840448,0x80c4130540c5,33057906245826,3975031963905,0x88a649378084,8406037659777,60456864153730,8984348885120,95789659127939,0xd24f6fe90102,33319961493696,3520892551361,0xbd22e03f40c3,0x7f9cf8cdc141,9988617652480,31195915337798,6006310699072,25308869312579,52468071153733,2753086980162,7185169612865,44499411779652,99447614079109,0x9ba1323ac0c4,0xc5f2667a0103,3358840080578,4454154160320,3358840080577,0x90c0afb34142,2118773243912,0xb3a81480002,20637630726147,1136347971584,4790998204417,25520312549380,22848087588869,0xde8b89c0006,7001455067143,0xe1f6e95c901,64072076820865,7692155308352,0xbfdb173c047,55130470219910,1179734722692,2359469426817,3539204130946,1179734722688,2359469426819,0xec2bfb130104,0xff05ce88c3,311126747791683,24624025848066,245606318089,0xdae976298182,18175548967233,783489777736,0x6008755241c1,3784551156096,1250666250375])
      (Rect.idx [192,131,70,9,2048]) (Rect.idx [192,131,70,9,2048]) (Rect.idx [512,2432,135])
      1 4 37 11 9 (by decide +kernel))

def g25 := onWheel (Rect.idx [129,68,7,2048]) (Rect.idx [2432,2307,198,10,449]) 1 5 26

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply25 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g25.list := by
  exact moveWheel u.ctx (Rect.idx [129,68,7,2048]) (Rect.idx [2432,2307,198,10,449])
    1 5 26 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [5091967296,6893584640,14684569857,85722087682,62067769665,38283428224,12959137984,214696129,13274874050,52253294787,38965838020,1428867392,78828519683,88503681346,6640550016,21829894273,45568049282,57933414531,53201158276,31371280517,12365381766,61643112833,178424064,1658898689,1658898690,25905660101,7786561984,7786563905,71037534468,720076864,2880307265,7200768066,11521228867,13681459268,11521228869,7200768070,2880307271,720076872,3076229504,97882177859,6156896448,12313774273,18470652098,12313774275,6156896452,1908293767,65929658754,1837320451,113656006,71630848,358154241,1074462722,2148925443,3223388164,3653173253,3223388166,2148925447,1074462728,358154249,71630858,9215410625])
      (Rect.idx [192,129,68,7,2048]) (Rect.idx [129,68,7,2048]) (Rect.idx [2432,2307,198,10,449])
      1 5 26 12 8 (by decide +kernel))

def g29 := onWheel (Rect.idx [193,132,71,10,2049]) (Rect.idx [576,4480,2497,136]) 2 5 56

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply29 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g29.list := by
  exact moveWheel u.ctx (Rect.idx [193,132,71,10,2049]) (Rect.idx [576,4480,2497,136])
    2 5 56 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [0x5b866612b173c140,0x29b41eb1e7bc8100,0xba6b07da9a758101,0xec653d0266328102,0x41b5f50369adb4141,0x3b08387f659c08180,0x8c8f532a2163c940,0x19fc436463f4c0c0,0xd7ac31fdd7ec40c1,0xba9e7826d2eec0c2,0x69983787060840c3,0x12ed55f82e6e480c4,0x26fd3b1518f1f4103,0x22c2f9eb383908142,0x285813b8587024181,0x28983dc0223ad81c0,0x6e1669290af24900,0xee89c22642574901,0x1a61a4f42c1544902,0xb819d59e62eb4941,0x158ad0f786454980,0x2eeaeae2f8fe8080,0x76ac289970280081,0xdb018a27d5060082,0xcf2a4ee53c9d0083,0x95643f0017678084,0x2275e76b16c90085,0x32008cf25bd0086,0x111c7a5abe1e700c5,0x3008a9a7a41d84104,0x5453f43ead15d0143,0x64b3e488b3eb2c182,0x3ed09e5e802d701c1,0x581144a05e72c200,0x340f764655f9140,0x429c2724db80c8c0,0x742583ab2a0848c1,0xa5aee031788fc8c2,0x51ffee6e101648c3,0x207691e7c18ec8c4,0x13803e619b6624903,0xaf9c5bcadde0c942,0x30d4d4847b524981,0xc4d05926c74040,0x5b000cb22f94041,0x12232115a33a4042,0x266c7f93bb124043,0x38676d065e954044,0x3def3a2e81d74045,0x317c19e401964046,0x1d32bb65e9be4047,0xb37cdf3463b4048,0x1c2e30446be189c0,0xadb25022c374087,0xdabda87078f500c6,0x33284cfa20d954105,0x72e4353943d4c8144,0xa12f4686e0b814183,0x8835410f4700c81c2,0x3ff918fbadc0e4201,0x100ad6e56197c0240,0x2970db65f611100,0x2970db65f611101,0x2970db65f611102,0x2504563daff1141,0x2608de1a2f09180,0x8816507f5444880,0x19842f17dfcc4881,0x33085e2fbf984882,0x3b89c337b4dc4883,0x33085e2fbf984884,0x19842f17dfcc4885,0x8816507f5444886,0x1112ca9e8cf908c5,0xb7908d1c7efd4904,0x88222ad2b06dc943,0xada911c87b0000,0x3644d58ea670001,0xa2ce80abf350002,0x1459d0157e6a0003,0x1e86b8203d9f0004,0x2298ae8af0810005,0x1e86b8203d9f0006,0x1459d0157e6a0007,0xa2ce80abf350008,0x3644d58ea670009,0xada911c87b000a,0x17a9334cd3da44982,0x29cbf6687dd4049,0x1c47fc3f6576509c1,0x3bdd1046f898088])
      (Rect.idx [256,193,132,71,10,2112,2049,4096]) (Rect.idx [193,132,71,10,2049]) (Rect.idx [576,4480,2497,136])
      2 5 56 14 11 (by decide +kernel))

def g22 := onWheel (Rect.idx [128,66,4,2048]) (Rect.idx [2240,256]) 1 2 13

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply22 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g22.list := by
  exact moveWheel u.ctx (Rect.idx [128,66,4,2048]) (Rect.idx [2240,256])
    1 2 13 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [6062208,2834496,12337217,12337218,1378432,12058753,5324992,3112960,6225921,9338882,6225923,3112964,2820160,2820161,2820162,9519171,17662082,3950721,4622528,19087553,8847616])
      (Rect.idx [128,66,4,2048]) (Rect.idx [128,66,4,2048]) (Rect.idx [2240,256])
      1 2 13 6 5 (by decide +kernel))

def g19 := onWheel (Rect.idx [3,2048]) (Rect.idx [2240,256]) 1 2 8

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply19 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g19.list := by
  exact moveWheel u.ctx (Rect.idx [3,2048]) (Rect.idx [2240,256])
    1 2 8 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [32896,149632,84032,84033,84034,245760,475137,704514,475139,245764,35008,376962,147712,149633,262209,262210,262211,393409])
      (Rect.idx [192,129,66,3,2048]) (Rect.idx [3,2048]) (Rect.idx [2240,256])
      1 2 8 6 5 (by decide +kernel))

def g34 := onWheel (Rect.idx [129,68,7,2048]) (Rect.idx [384,2368]) 1 3 18

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply34 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g34.list := by
  exact moveWheel u.ctx (Rect.idx [129,68,7,2048]) (Rect.idx [384,2368])
    1 3 18 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [406913216,2113664,49281,175800450,79184065,316735744,16779456,13402176,11616321,36618306,88424515,63422532,177897603,282476738,343015681,6473856,17598593,17598594,9355584,83527873,18909440,4227072,12681217,25362434,29589507,25362436,12681221,4227078,38420549,175833220,451068099,10963008,21907521,32852034,21907523,10963012,668860674,24053891,485638465,92866754,184123776,194185473,1739072])
      (Rect.idx [192,129,68,7,2048]) (Rect.idx [129,68,7,2048]) (Rect.idx [384,2368])
      1 3 18 8 7 (by decide +kernel))

def g35 := onWheel (Rect.idx [129,4,2048]) (Rect.idx [320,2304,195]) 1 3 13

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply35 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g35.list := by
  exact moveWheel u.ctx (Rect.idx [129,4,2048]) (Rect.idx [320,2304,195])
    1 3 13 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [622784,6373504,6635649,10436738,3276993,1788096,2932800,6242369,9551938,7028803,3719236,4079747,3064002,5308673,1786176,395392,395393,395394,1788097,1034496,3211264,9633793,19267586,22478851,19267588,9633797,3211270,409669,3817604,1638595])
      (Rect.idx [192,129,67,4,2048]) (Rect.idx [129,4,2048]) (Rect.idx [320,2304,195])
      1 3 13 8 6 (by decide +kernel))

def g16 := onWheel (Rect.idx [192,132,71,11,2048]) (Rect.idx [2496,576,2371,388]) 1 5 33

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply16 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g16.list := by
  exact moveWheel u.ctx (Rect.idx [192,132,71,11,2048]) (Rect.idx [2496,576,2371,388])
    1 5 33 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [803779821888,5123745169664,7998013063425,9507421274370,5541604835649,4492170559872,687797371072,1956515250369,4524663111874,5315211133123,4943918137540,6742663938307,1302710747458,1757302442304,8964357439873,9605879267776,26632667264,488740372609,1303444635778,2390847504515,2524421767300,1952802914437,755888898182,1973765177541,2941639835908,1505041402112,4180197755137,6999246391554,3339080761667,4009054521665,7261476929922,0xe9d978c980,2104484069825,3461348229632,60995403840,243115622465,606490067010,967266533443,1145056788548,959472599109,596098154566,235321688135,57531433032,160206930055,495419785414,829151398080,1397359528129,1965567658178,875473029315,307264899268,1432231624965,5494205008131,3966862655812,2475292117314,7385326305667,2964958464385,6197163983298,318990240192,4115734381057,2881613464128,1438302208,7191445505,21574303746,43148591107,64722878468,73352593413,64722878470,43148591111,21574303752,7191445513,1438302218,866009161,82878496904,83416336512,250248972417,500497926274,583914244227,500497926276,250248972421,83416336518,402005115079,260943251653,926756208902,2819048655108,989051601221,3600639183171,285774512516])
      (Rect.idx [192,132,71,11,2048]) (Rect.idx [192,132,71,11,2048]) (Rect.idx [2496,576,2371,388])
      1 5 33 12 10 (by decide +kernel))

def g14 := onWheel (Rect.idx [192,130,69,8,2048]) (Rect.idx [2432,513,136]) 1 5 33

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply14 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g14.list := by
  exact moveWheel u.ctx (Rect.idx [192,130,69,8,2048]) (Rect.idx [2432,513,136])
    1 5 33 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [1664774422848,2973298671872,4053067055361,0x950d880c102,6378405101889,4875747377536,329888579776,2363474903233,4519470956738,7335244136643,4104513257668,3082276913411,777272443202,34433925505,1418606068160,596847050880,2195076137089,4856249761922,6789826822275,6782202265732,4648688631941,2179827024006,1948517204165,2002508529924,7784794432,2253457391939,4110141079938,2741538521537,176722411584,793516867649,2113733001282,3693830799427,4743761363012,4473475792965,3153259659334,1573161861191,523231297608,1389309805056,589222494343,537367429318,30100490496,30100490497,30100490498,4187258781957,132695361857,9789787586884,21770406272,0xade90c80183,30149787648,150748872705,452246585346,904493154307,1356739723268,1537638350853,1356739723270,904493154311,452246585352,150748872713,30149787658,8194062107074,86627221577,2214253560321,61562503304])
      (Rect.idx [192,130,69,8,2048]) (Rect.idx [192,130,69,8,2048]) (Rect.idx [2432,513,136])
      1 5 33 12 9 (by decide +kernel))

def g28 := onWheel (Rect.idx [192,130,68,7,2048]) (Rect.idx [2432,10,512,2244,324]) 1 5 32

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply28 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g28.list := by
  exact moveWheel u.ctx (Rect.idx [192,130,68,7,2048]) (Rect.idx [2432,10,512,2244,324])
    1 5 32 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [614680953152,1562780287232,3782060916993,7390965416194,4049754784065,1372175122816,612560240832,2864883695809,6412026544322,8734048911555,7776544850116,7020024217859,3332668686658,196771496064,1226689331329,3089753522306,5195649630339,5635253026948,4408563712133,2105896124550,232901460353,194241153344,379757904320,4229402001605,4800743588100,142841708608,571366834241,1428417085506,2285467336771,2713992462404,2285467336773,1428417085510,571366834247,142841708616,3991160881475,116450740480,116450740481,116450740482,2886974095746,636374892679,379757906241,1294819393734,1885832479169,38021351808,20193968128,100969840641,302909521922,605819043843,908728565764,0xefca5e8005,908728565766,605819043847,302909521928,100969840649,20193968138,690449760768,1191839088901,97864501440,195728984257,293593467074,195728984259,97864501444,460208898372])
      (Rect.idx [192,130,68,7,2048]) (Rect.idx [192,130,68,7,2048]) (Rect.idx [2432,10,512,2244,324])
      1 5 32 12 9 (by decide +kernel))

def g33 := onWheel (Rect.idx [193,131,70,8,2048]) (Rect.idx [2432,2244,512]) 1 4 23

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply33 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g33.list := by
  exact moveWheel u.ctx (Rect.idx [193,131,70,8,2048]) (Rect.idx [2432,2244,512])
    1 4 23 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [1030455552,291913920,4709826753,8167571650,2808971521,1046184256,1228687616,1140523136,3522855041,7983759490,10163617923,9859858564,14122860739,15603925250,10656727361,4521099648,1181239488,1566197953,2642626754,1116621057,984697152,281854016,1388396609,3319644226,5230084163,5491114052,4102733893,1910456390,5398954117,9704947908,12366119171,8980087106,3166863745,466765952,457885825,449005698,493389955,484509828,338559424,1461405891,1567246594,853133633,354732416,90341376,361365505,903413762,1445462019,1716486148,1445462021,903413766,361365511,90341384,542883911,2078572678,6247203013,13968736516,20732756291,230213696,690604097,1381189698,1611384899,1381189700,690604101,230213702,19786924418,475629701,10928275905,1076447428,2844721664])
      (Rect.idx [256,193,131,70,8,2048]) (Rect.idx [193,131,70,8,2048]) (Rect.idx [2432,2244,512])
      1 4 23 10 9 (by decide +kernel))

def g24 := onWheel (Rect.idx [129,68,6,2048]) (Rect.idx [448,2432,135,386,2307,10]) 1 5 23

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply24 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g24.list := by
  exact moveWheel u.ctx (Rect.idx [129,68,6,2048]) (Rect.idx [448,2432,135,386,2307,10])
    1 5 23 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [2499494208,3936207104,2580201729,17482989826,16166093121,4185309376,4162601153,4139892930,4253417667,4230709444,887408960,13546799363,14688387394,147767424,352829569,615202946,491634819,253444228,99385477,123568262,8199160193,496355584,2307705089,2307705090,4208001221,887407040,887408961,14902804740,311214144,1244807233,3111993410,4979179587,5912772676,4979179589,3111993414,1244807239,311214152,1184467328,19850035523,1900333248,3800647873,5700962498,3800647875,1900333252,90439815,10861330816,10861330818,1811368195,196149248,980746241,2942238722,5884477443,8826716164,10003611653,8826716166,5884477447,2942238728,980746249,196149258])
      (Rect.idx [192,129,68,6,2048]) (Rect.idx [129,68,6,2048]) (Rect.idx [448,2432,135,386,2307,10])
      1 5 23 12 8 (by decide +kernel))

def g9 := onWheel (Rect.idx [192,131,71,11,2048]) (Rect.idx [136,512,324,2118,2369]) 1 4 38

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply9 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g9.list := by
  exact moveWheel u.ctx (Rect.idx [192,131,71,11,2048]) (Rect.idx [136,512,324,2118,2369])
    1 4 38 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [8304173383816,0xcf787ec4c082,314201482051715,0xe87e0408080,0x827f3a614081,41109474295940,431282045567234,530996336247041,0x80533249c100,391769368068290,75900156444865,0xa1f4189700c3,0xa81b0b5b0141,0x81fa9675c180,82330094174341,0xd664f980046,61359293956160,481146698727491,0xa000b5d40045,400704038895682,0xb39239ed0041,398680388239428,0x68cd56d180c4,29996755910848,6931422920712,95428796956674,0x8da742c14003,9076388151296,37660944809985,0xa9af791e4004,0x907d631dc005,98073742360582,37753020301319,309163935514883,21430659811584,82318166556992,44806915571783,0x669388668142,41761853981057,0x9231cc070086,0xb67ab15640c5,42362599162304,68247788619970,43320350050496,68247788619969,1671221444617,309542812942596,20863996348673,25314858811464,372094491443523,0xd5b88e38940,47110263898247,0x7456162c8182,30304781699204,60609563396225,90914345093250,30304781699200,60609563396227,0xf6709e3c0c6,63473210819009,24927438571715,756653424650,0xe9e06b38105,74147952640512,4505725520130,5924974772297,22771631964484,21162698770502,21162698770496,0x86bb45ff8843,63488096307269,0x737bf2db0842,63488096307265,0x737bf2db0844,397972474177])
      (Rect.idx [192,131,71,11,2048]) (Rect.idx [192,131,71,11,2048]) (Rect.idx [136,512,324,2118,2369])
      1 4 38 12 9 (by decide +kernel))

def g21 := onWheel (Rect.idx [128,3,2048]) (Rect.idx [130,2240]) 1 2 8

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
lemma supply21 {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a) :
    options (params a b q α β i H L) g21.list := by
  exact moveWheel u.ctx (Rect.idx [128,3,2048]) (Rect.idx [130,2240])
    1 2 8 H (by decide) (by decide)
    (shorter u.ctx (s:=1) (.inl ⟨rfl,hr⟩) (up:=true) ht (lo:=true) u.hl (Rect.poly [409664,540737,540738,524417,409792,98304,196609,294914,196611,98308,67648,67649,67650,147523,49280,49282,411777,231616])
      (Rect.idx [128,66,3,2048]) (Rect.idx [128,3,2048]) (Rect.idx [130,2240])
      1 2 8 6 4 (by decide +kernel))

set_option maxRecDepth 20000 in
def p0 : Rect.Tree :=
  (.fork 13 0
(.fork 9 0
(.fork 5 0
(.fork 1 7
(.fork 0 1
(.fork 6 5
(.fork 2 10
(.done 14 [0,0x1a21c2f0011a7304497913378c06d8e4a201,0x68c385e0411a734224bcc4a6f180db1cca221,0x840e05d102436e18609c4c05327601ec1bac527e99c0a81] [0x4e838085440adfc11566c2964a009b8d84c4b34a221,0] [0x441c1fc0cac01148e0987c259745234604d])
(.fork 2 4
(.done 23 [] [] [0x1c880d1814b2b0a57ac0db3586927608f])
(.done 2 [0x3440a9021394513f86b094340a867d6409a1,0,0x3440a9021394513f86b094340a867d6409a2,0,0x2090e381110cd46b52b1c08e1] [0,0,0] [0x602083e1175019b68062482ad3a37db654d,8320,0x28201760ceb02928211b083647004d,0x2988309c31aa034db40296884758c5797654e,8384,0xa0830906bf435bf80bac0aaa30967254c])))
(.done 6 [0x3430a9019394429205ab8053094272d009a1,0,0x88307d05a3401af08530f8467d40f97899a1,0x88307d05a3401af08530f8433e80f97899a1,0x381930a5c22404e09c7174008e1] [0x60c139081848997500d17004a2381d4cc59c2,0,0] [0x2818c560ceb02247006c142cd,8320]))
(.fork 0 5
(.fork 2 11
(.fork 6 10
(.done 7 [0,0,0,0,305153] [0,0xd1051c1caf80a5a0d4e514bbe12598a981,0x280411d40450c00b0c016def42385415e77ca9e1] [0x1f082330091aa10b7304b050a744c6d66c54e,0x46c2011aa40b6cc092bc8058cc42a4c68370f8a551,0x148810d8108d41c8cf027588a4ba06c07454e,0x68806c042f01cbbc0a728a5521b77054c])
(.fork 6 7
(.done 7 [0,34084865,202643489,807934017,307201] [0,0x6c489cb1670dc33ac806f61c4531403819c29e1,0x7d123d2618b054598198184440767c823c6681201] [0x44241788d11a00461f0b458e0d4920e824c08f])
(.fork 6 4
(.done 7 [0,34084865,202643489,807934017,309249] [0,0x18509c8636101b610349444ce5c09a1,0x7d142ddc0c7a4c3960a8c30330308880acf904a01] [0x6c505480c758024e58c6bc01442e3ce])
(.done 6 [0x3874d0aa20af80901,0,0,0,0x10f0505ee806087eb490b05708261b0c43048ec7d8a1f0bf885b40aa1] [72271099552888962,0,0] [8320,0x340a0cb8689cc499dc0b25e0cb1b40f8b05ce,8384,0x36284441867a14ff40539632a1a5cd,8448,0x1402870e052d183cff681592a25c2a0cfb2e5cf]))))
(.fork 2 10
(.fork 14 1
(.done 11 [0,270796833,34086913,69527412801,307201] [35172353,295771859069025,0,0] [0xe9e42447354052f348011475a70b5703620da5812018b1ce0097,0x32090fc80cb2b0532b80533b0bbbc808f])
(.done 14 [0,0x37124684113971671a042d420308e4b1e1,0xde248d0c113978b2d420271a22211ccb201,0x4309320f65b80881] [0x3e12582859cff0eadfc348ca0389d4b1e1,0] [8320]))
(.done 2 [1103279695969,34613249,283747813473,0,0x1d108145be145775014f4b782250c8956f0b60cf55b4361a9a40a81] [0x41104702e5602882,0,0] [8320,8384])))
(.fork 0 6
(.done 4 [0,0,0xd0e139448c25283b9069a41189cc00aab7070cd431e2,0x60e4e424a34195f013b918c24520903182,303105] [0,0,0,0] [0x11070a2c1104018c3e12b110c6f480d1ea2ce,0x1d8394d10939780c7fca2d9d081461101a66f078854310,0x1b81ca40c0cc33008d35c252dc6072c84191,0x101072248824e255814f61409d14a03c55e8193,0x1ba1cc6902529b20dd7b60732d41b3322311,0x1241c18da1466dc24e6400a09800622a21b00143334320d1,0x1010716cbc088922093895604eef403c55e8193,0x21c6b093b02901814060a4403d6e18b])
(.fork 0 4
(.done 7 [0,34084865,202643489,807934017,305153] [0,0,0x6020449050b8f012a840455081200f43a01] [0x44201788c11a00461f0a458e0d4920d824c08f,0x282051608ac41ceb029c9835f5806d1230d])
(.fork 0 7
(.done 7 [807938113,202647585,34088961,0,286960134209] [0,0x18489c85b610136102494444e5c09a1,0x3712063880fac08cf831238049cb8bc25cb1c1] [0x28245dc04bbe0ceb02d6e815ccc0b03058d])
(.done 0 [0,0x6124e42ca90420e8d6120ecec3beb00982,0,0,307201] [0,0] [0x28245161ceb02cfdc218b235f58066c838d,8576,8384,8512,8448,8320]))))))
(.fork 1 5
(.done 23 [] [] [0x3052720e548110744b3b0a99907f5808c])
(.fork 1 1
(.done 15 [0,0,0xfb0c160ac4059ed16a68d81ab0410eb7f6c0ba47c05dc62c5261] [4801024773871714,0,0] [0x6860c88107d40c4e5102a48533b40c42e28e,0x16189bc14c1608fc8217821e24204d,0xc18a2813222939087d4166602f782cb,0x2862021cec0355e230581e7008b])
(.fork 1 6
(.fork 2 4
(.fork 8 3
(.done 11 [0,0xc4598772d032c0881,0xc45987502e5a06081,0xc4598130ee5a06081,307201] [0x4504142287e80996046ad16df65a81c1981,0x6c7040b53052969c5b133a11d1410394f106ece0c1a41,0x45820ab82855c18d5b169ce81b98419c1,0] [0x70903b810e321cda302e068b8ad425c3e58e])
(.done 8 [] [] [0x14702092804af7882bde2ebdf8aaf7e58f,0x18602068808803c410078b803f15007e590,0x4820a4c0a650293282ca048b61941c07820e,8320]))
(.fork 2 3
(.fork 3 4
(.done 20 [0,0x6a85003f70801fc4b84daf282559860f4f102a85281aa93a1104f3c1261,0x2018112f0184041,0xd385058472e31b340907731e4a16861330328e3d384496c207b733c1261] [554186600513,0x7102829006843a9034c70e1,34349057,0,6765298278482017,0x371412d8425a00a72e3184b04c25979cc419c1] [0x841432be10827cb97440c52c8052cf4050])
(.done 3 [0,0] [2205064656962,0,0] [0xd1451609394657c03af81fd6204c,0x14142d0971bd040eb030d450874c034e2c5c6d204e,8320,0x16852b4c2dfd61908e038ea00f29e5ce]))
(.fork 2 1
(.done 23 [] [] [0x228a30fa30d9105797a2e87584e60608f])
(.fork 2 0
(.done 3 [0,34086913] [0x82208a0608082,0,0] [0x282c51618eb0353fc1d6ea425d00b86e04d,0x148b1c4b1a63080cfe9421fd28c712a051af6050])
(.done 2 [1080559681,0,1080559682,0,553247096897] [0,0,35145729] [8448,8512,0x1a2c41c1c57a105ac209ca34f460621660d,0x2f22c054420677204d494190882369548611])))))
(.fork 1 3
(.done 23 [] [] [0x282041c0c8ce14eb029c361ed400b32234d])
(.fork 1 4
(.done 3 [0,34086913] [1237770072130,0,0] [0x309272166a80cf4474360496703f2608c,0x21235a2cec409ee0a6360912008c])
(.fork 1 2
(.done 3 [0,34084865] [36312344197250,0,0] [0x30a145064e430d5021e88f86c052ce04c,0x10a35a31d8817b80dee0bc6c08b])
(.fork 1 0
(.done 3 [0,34084865] [0x82206a0608082,0,0] [0x282c4b41ceb034f46319de060b80a63240d,0x85b040dad1bd881f7017b830a])
(.done 1 [0,0,0,0,311297] [0,0] [8320,8640,8384,8512,8448,8704,8576,8768])))))))))
(.fork 5 1
(.fork 1 7
(.fork 0 4
(.done 4 [0,0,0x2830c0190983658061c2a620e15316b684018bb4c9a42,0x4660c06b51812b9062da10058a5210c5290bf47c89a42,301057] [0,0,0,0x990c0d541cd784430328262f20ad142061cc89a03] [0xc180c0c4e42152047722b0901d502cb,0x110ca1205adc439c0293c27be02cc,0x7ae860834661735b04ac0ea2326c902e1044053,0x1418600c84c183944cd9601870a9885b4200c9cb82d2,0x1090c232a0e1744440cd362ca07c26bd6d01995542d77a8412,0x64818341c623350223d681664e80b1026051])
(.fork 0 6
(.done 7 [807934017,202643489,34084865,0,285886388289] [0,0,0xb014022e1c1648c9b21015b9904c3ee265d74a201] [0xfa1c0710208d434f6d01582a2567c0cd8e450f,0x687354189ca25d606d2401bd907b6c50c])
(.fork 0 7
(.done 23 [] [] [0x6880ea1a2140cbb83a728a5df05a6054c])
(.done 0 [0,35141634,0,0,305153] [0,0] [0x28200300ceb02904019722324a20679034d,0x30101468304490515420558700312281d0,8448,0x1a203ea149ca292080945e561501ed7804d,8384,8320]))))
(.done 1 [808984641,203169825,34349057,0,284813697089] [849442131943489,0] [8320]))
(.done 5 [0,0] [0] [8384,8320])))
(.fork 9 1
(.fork 5 1
(.fork 0 6
(.fork 4 5
(.fork 10 11
(.done 16 [0,0x1cd9b03e8c2125e624e48406a297829aa340a42,0,0x549b0440cb6bc25b5e1959b01fd7ca1c2,303105] [0x36cc0b31300a5a079c60e1,0,0xa3626c61c62881c4ad7032e01961,0] [0x3cc180bf06e060e0a813e26b73e5309ee07191e311,0x40805c18cf81a76827e31394404c,0xb41804e86cd06604fc4625490e320e7e511,0x18026c580d060536262c509])
(.done 10 [0,0,0,0x3929838091b103032b94c48908aa458ac6b1418f919c4115451640c3e6d4c6321] [0x20838037c0c180bc48947f282dfbc130ac703b143c6261,0,0x4360e0668060911c1850fe103377044823899f77c0a41,0x1440e074d061691c23617e51dd7702f077898fffc1a41,0] [0x6fc6c06200620bf609409f896c5e606075383cfc5e313,0x2dc0e03e34180f65c21f8fb899fbb7038a22e314,0x6fc6c0620065027e260753838d1de0b3f178cd8bce053,0x3f81c06e5418ca49e090280e252dbee51e6bce075d0be315,8320,0xf306017e0d903de09409f12c27b816323c65c12e512]))
(.fork 4 1
(.done 10 [0,34084865,202643489,0x2d060e7812572830b68409acd047dc5173ad00e888c1201] [0x4120685c0346061,0,0x530c356c4a56f02b32c25331055ed819e1,0xc30c7cac4a56f02da6c252fe07c40411e1,0x810188281841] [0x9686c038d061571e10d823813c1de256553829677e313])
(.fork 4 12
(.done 21 [0x133428986158c511b864ac7048158d874c09c1,0,0x549c0440d36bc29b5e1b59b01fd7ca9c1,0x153380884d2b3602daf4536bd1bfafca9e1,0x70c80500e3394520f90491b87407d25402c6d6e12bc2e809e1] [0,0,0,0x2e1c1008d1f6009bfa155d58db3f409c3,0] [0x2102070258e43806747a68c3107c09e92ba826a10ed154c91be558,0x2d01c0a9d1c26716096cb581733962ab2d18dd81ae553,0x2d2268046c41c06384708147209b15822a082be062d4be555,0x5f047022cc668cb5ac11d62542b9dcc237f97f8055])
(.fork 4 13
(.done 16 [34088961,2217296005249,0,0x3440298788e458b44120841a56cb417809a1,4363431937] [0x20900284035e1435f06b63818dbc71c2,0,0,0x1bc40077c36052e4e9c676029ce24135dad17ebbf4b261] [0x36208e62cf30391540d63c59dde16a7404d,0x5482009811d5fdee0d905b816818e09b8db8be399e593])
(.done 4 [0,0,0x2804005a0d8666859213c6206b81a3f24b59ef40a22,0,307201] [0,0,0,0] [0x150e81366c7d10c7d18b6f180e67838e,8448,0x1c38401ad68742ce7337355a586ab78ec5f0afce056,0x1f8d8154215e40cf530bc8740e6a630e,0x1023a03f46c50a01996a0b86f9034b4a390,8512,0x13830401262c74310433660d55869deecc5f0afce056,0xc4c200fec6c53b018c046598b6e31f4f82ebfc2051,8384,8320,0x23dc100554787418bc54da94a9a817234fd17586bde598,0x3c81d028984044e66c9707052ef981b459c5f5c5e592])))))
(.fork 0 4
(.fork 17 4
(.done 10 [0,34349057,203169825,0x298604ba041ab62499a0615c98164e908ebd42e5f641a01] [0x3160e0125018180bc48f0778424e9f16f5a2e072e37c6281,0,0x3703811083180bc4b017c24ae1c0e02fc1a21,0x1e3600f8621501133004a0412bea84beac19c1,0] [0x49e0c04d606cb609c1b71b789b8847057aa1e054,0x441855010b2024b720d92a0623430d])
(.done 17 [0x10c2cc24814112b8359918c2016c380981,0,34349057,203169825,0x1f430a04891a852871443573f42321891667a03406032cff01a01] [0x44d8238c8ed028f6c4a2840c33861a1,0,0] [8320,0x148d80ce64bd40272f096f80279aa0ce]))
(.fork 0 5
(.fork 11 2
(.done 10 [0,0x1e040025383808c04685429c5061cdc188e474a94303c11b75942c16ec40aa1,0x1e04004a707023011a2a14e2861cdc191c8e9550c0f04dbaca160b7600a81,0x13cec10064bfc1c5dcd1c53005c081600b810aea80ce0f433c946b01] [0x82002838d78c35f08f2e06f3c6981,0,0x5a100960718bc20fbe08a1f068038ad91c09c1,0x1950e23882b4de0302445426f07854c11e1,0] [0x41c6008f829a211d206480c9,0x68727208ab0c4722a2b01ae634b])
(.done 11 [0,0,0,0,305153] [0,34349058,0,0x20b0401b0a0e2777c1170b71472a1c0a513f0b14e3c1a62] [0x9008011f41c18ad842110628dc6d8194216353,8320,0x87b08013f60382648e0c6c35f143dcdf8531c9ac0c0400e356,0x1781c1984482138343c1c28436c0c51f0550074158ad20a5a74051,0x2642008d01c0d5a549046295a5a055c5216ec8a351,0x3e8714e234a048a2cf20cdf89540480ab0e85cab404f,0x2642008d01c80ce549046295a5a05cfc6167916351,0xd020046361c4b81834ae16c28c4bdc0cfd95056674c0070dd64155]))
(.fork 0 7
(.done 4 [34084865,0,0x10400a0e35c60d71a86c735f0b5ec0961,0x18384d04470529c1cfa42c862b4040961,4362905601] [4363409409,0,34088962,0] [0x996c200170152a01841d070d1e99410c1386a295f25c106b7078b9267ea5440c7ad58e35a,0x11d06813301ca4b0158b6e0a5336570d842b3eba051])
(.fork 0 1
(.done 18 [0,0,0,1077413955,0xe4d50480b91301025abcc458bba99308869573c0aa1bfef0521392bc7361] [0x29840263c2877f438cc485924e009b61c1453747222,0,37420984201346,0xac3a029421409c5abdf875ccf03490e0b995c7202,0] [0x120c240b448211b9ae05393de0965b262e54d8e1d5,0x83828e8d561d58ba4047,0x946120bafe223735c0dcfe60bd832905b06521d4,0x9f890218c207238821c8e21d1d8e0b8dcd6053,0x21c24158421dc561df82e06aeaa2fd486091,0x138240c24207b520d7bd20980be2f1042051])
(.fork 0 0
(.done 18 [0,0,0,271845411,0x42448a934610fdc7149d0319a4841fe4c0ba558143dac7a21] [72164292844615810,0,72164292844615811,0,0] [0x45ce1e0194ff38041d9c2554b5cc0b0d3858269fce319a264fe218,0x9b74f002df48901ed9738271a686ce7f17c630618b8180e5a71142106e518,0x9d0923fe0913283643032e5888da2e04f,0x2f721e0225a84815ac671c647b03279378cbc2b5c174a95e216,0xe921202cf47822f64e42ed28c91adb11d0752054,0x1e24eb884e609888cc4404b,0x94d90901adc03c04f6ae7154b5cc0b9d8dd8c8cc99f11713406098,0x7b9e074e7060a883d700986c8c9f2404f,0x5ca244d5a10b864191f0a2133bc31c9dc0a6ef8051])
(.done 0 [0,0,0,0,309249] [0,0] [8320,8384,0x3030198449c094c86a3404b,0xc361180398047,8576,8512,8640,8448])))))))
(.fork 5 0
(.fork 19 1
(.done 15 [0x40e03051e0092e091c11b983df45941,0,0x370a11ce202884109848348cb0ec24006f98c5201] [0xf8282810404a2414c0bc24f22c3d26400a21,0,0x40301c02a29413014435fc0c52c5f54419a1] [0x1a1a0120286be0540910b48827e8c5f4da0ce])
(.done 19 [0,34349057,203169825,0x21041404b150849418c2,0] [34902659105,0,0] [8320,0x270300c241418ad08602f885027c0ea0c62d2,0x6201803cbc143efa410783be20bcef029a1f5806592be0d5,0x14180501455620be604d4e10ece0e7ee2cd]))
(.done 5 [0,0] [0] [8320,8384])))
(.done 9 [] [] [8384,8320])))
(.fork 13 1
(.fork 9 0
(.fork 12 1
(.fork 8 3
(.fork 3 1
(.done 22 [0,0,0x12c0a34a808370ac3c19a012266d0330a48ad1bfc1241] [0xd06554415b0c82422ae0307c1161,0] [0xc14e1014e421458689e0a9e84cba2cb,8640])
(.done 3 [0,0] [1933944838210,0,0] [8320,0x1b83119269fa594e432ab888ae0984604c,0x200c5e00862e21732118701e7e804d,0x34190e195510c293740246604a]))
(.done 8 [] [] [0x1880205f6022ef6288c0c3b0178562db2b11ee490,0x3f80404b408b0561cdde654e4a629919e1627ce491,0x7c440ba084a8054081e4102a6501725648d,8320]))
(.fork 12 3
(.done 3 [34084865,0] [1658530058305,30838204157985,0] [0xc106f864e41d449557a063412a2c08b])
(.fork 12 5
(.fork 8 3
(.done 3 [34349057,0] [565157300035649,120464891937,0] [0x118060145810e69e21030702a04f897088c1dcfce512])
(.done 8 [] [] [0x2081004e82620130a0f58509,0x4100404aa12c7048e41ce450a,0xda020ade0491f09552411e688385cc50f,8320]))
(.done 12 [0,0,0,1889273889] [35141633,0] [8448,8384,8320]))))
(.done 9 [] [] [8320,0x18b0201250043017830c05e14f077849047e1d3]))
(.done 13 [0,4498673665] [0,0] [8384,8320])))

def groups : List Rect.Block := [g32,g31,g26,g20,g15,g36,g27,g12,.fixed Wheel.row12,.fixed norm61,g25,g29,g22,g19,g34,g35,g16,g14,g28,g33,g24,g9,g21]
def initialRows : List Test := [weak (⟨1,0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0,0⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨0,1,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0,1⟩),weak (⟨0,0,0,1,0,0,0,0⟩,⟨0,2,0,0,0,0,0,1⟩),weak (⟨0,0,1,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩),weak (⟨1,0,1,1,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨2,0,0,0,0,1,0,4⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,0,0,0,3⟩,⟨1,0,0,0,0,0,0,0⟩),weak (⟨2,1,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,3,0,0,0,0⟩,⟨0,0,0,0,1,0,0,0⟩),weak (⟨0,0,0,0,1,0,0,0⟩,⟨0,0,0,4,0,0,0,0⟩),weak (⟨2,1,0,0,0,1,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨2,1,1,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0,1⟩),weak (⟨0,0,0,0,0,0,0,60⟩,⟨0,0,0,0,0,0,1,0⟩),weak (⟨0,0,0,50,0,0,0,0⟩,⟨0,77,0,0,0,0,0,0⟩),weak (⟨0,0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,1,0,0⟩),weak (⟨0,0,0,0,13,0,0,5331⟩,⟨0,0,13,13,0,0,285,0⟩)]
def topNode : Rect.Branch := ⟨groups,rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows,p0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
lemma part0 : (topNode.part []).ok=true := by decide +kernel

set_option maxRecDepth 30000 in
lemma check : Rect.run groups (rev (⟨0,0,7,7,0,0,0,0⟩,⟨2,2,0,0,2,5,7,0⟩)::initialRows) p0=true := by
  change (topNode.part []).ok=true
  exact part0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem finish {a b q α β i T L H : ℕ} (u : Later a b q α β i T L H)
    (ht : L ≤ T) (hr : q^(min α β) ∣ b-a)
    (hK : 3*β ≤ i) (hB : i ≤ 4*β) (hl : 2^5 ≤ L)
    (hp : Premium (params a b q α β i H L)) : False := by
  have hr0 : Rect.Ready (params a b q α β i H L) groups := by
    unfold groups
    refine Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (Rect.cons ?_ (by simp [Rect.Ready])))))))))))))))))))))))
    · exact supply32 u ht hr
    · exact supply31 u ht hr
    · exact supply26 u ht hr
    · exact supply20 u ht hr
    · exact supply15 u ht hr
    · exact supply36 u ht hr
    · exact supply27 u ht hr
    · exact supply12 u ht hr
    · exact hp.p12
    · exact hp.norm
    · exact supply25 u ht hr
    · exact supply29 u ht hr
    · exact supply22 u ht hr
    · exact supply19 u ht hr
    · exact supply34 u ht hr
    · exact supply35 u ht hr
    · exact supply16 u ht hr
    · exact supply14 u ht hr
    · exact supply28 u ht hr
    · exact supply33 u ht hr
    · exact supply24 u ht hr
    · exact supply9 u ht hr
    · exact supply21 u ht hr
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
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show (q^β)^3 ≤ q^i by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.ctx.h.pq.pos hK)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (show q^i ≤ (q^β)^4 by rw [← pow_mul,mul_comm β];exact Nat.pow_le_pow_right u.ctx.h.pq.pos hB)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.up ht)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (u.sameUp ht hr)
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.bound
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using u.tight
    · simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using hl
    · exact hp.pcost
  apply u.bad
  simpa only [Rect.Block.list,options,PairBudget.cmp,PairBudget.val,params,pow_zero,pow_one,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc] using (Rect.close u.hu hr0 ht0 p0 check)

end RedBOneOutsideHighValuationAux.Empty.Grid.Late61031
