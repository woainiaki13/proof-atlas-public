import Conjectures.Erdos.P811V2.M04
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section

namespace bT
open d6
structure Packet where
  root : Nat
  witness : Nat
  width : Nat
  globalPack : Nat
  mask : Nat
  actions : Nat
  actionBits : Nat
  templates : Nat
  blocks : Array Nat
  count : Nat
  records : Nat
def row (c : Packet) (i : Nat) : Nat := (c.mask >>> (15*i)) &&& 32767
def orbit (c : Packet) (i : Nat) : Nat × Nat × Nat :=
  let w := 30 + 18*c.width
  let t := (c.blocks[i/16]?.getD 0 >>> (w * Nat.mod i 16)) &&& ((1 <<< w)-1)
  (t &&& 32767,(t >>> 15) &&& 32767,t >>> 30)
def perm (c : Packet) (i : Nat) : Nat × Bool :=
  let x := c.actionBits >>> (17*i)
  ((x >>> 1) &&& 65535,x.testBit 0)
def fromLists (c : Packet) (states inputs : List Nat) : d6.Data :=
  { root:=c.root, witness:=c.witness, width:=c.width, globalPack:=c.globalPack,
    coeff:=aCB, compat:=row c, actionSize:=c.actions, actions:=perm c,
    templateSize:=c.templates, templates:=orbit c, inputs, states,
    stateBits:=qI states, keyBits:=qI (inputs.map b8b) }
def toData (c : Packet) : d6.Data :=
  fromLists c (D4.closure ((List.range 15).map (row c))) (P8.words 36 c.count c.records)
private lemma b9K {α:Type} (xs:List α) (f: α→Bool) :
    xs.toArray.all f=xs.all f:=by
  apply Bool.eq_iff_iff.mpr
  rw [Array.all_eq_true_iff_forall_mem,List.all_eq_true]
  simp only [List.mem_toArray]
private def aCH {α:Type} (n:Nat) (f:Nat→α): α:=
  match n with
  | 0=>f 0
  | k+ 1=>f (k+ 1)
private lemma aVs {α:Type} (n:Nat) (f:Nat→α) :
    aCH n f=f n:=by cases n <;> rfl
def aoU (d:Data):Bool:=
  aCH d.keyBits fun keys=>
    d.states.all fun u=>keys.testBit u || !a0A d u (paired d u)
lemma b7I (d:Data) (h:aoU d=true)
    (u:Nat) (hu:u∈d.states):ready d u=true:=by
  unfold aoU at h
  rw [aVs] at h
  simpa only [ready,Bool.or_comm] using List.all_eq_true.mp h u hu
def cD3 (d:Data):Bool:=
  d.inputs.toArray.all (a0S d)
lemma bxZ (d:Data):cD3 d=d.inputs.all (a0S d):=
  b9K _ _
def check (d:Data):Bool:=
  (decide (d.root< 32768∧d.witness< 15) && positive d) &&
  ((List.range d.actionSize).all (Dl d) &&
    (List.range d.templateSize).all (sW d)) &&
  (d.inputs.all (a0S d) && aoU d) &&
  d.states.contains 32767
def jw (d:Data):Bool:=
  aCH d.width fun width=>
  aCH d.globalPack fun globalPack=>
    check { d with width,globalPack }
lemma gO (d:Data):jw d=check d:=by
  unfold jw
  simp only [aVs]

def valid (c : Packet) : Bool :=
  decide (∀ i : Fin 15, row c i.val = dM.Num.je c.root i) && jw (toData c)
end bT
end
end
