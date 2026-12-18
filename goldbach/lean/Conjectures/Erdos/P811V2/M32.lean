import Conjectures.Erdos.P811V2.Certificates
import Conjectures.Erdos.P811V2.M19
import Conjectures.Erdos.P811V2.M21
import Conjectures.Erdos.P811V2.RejectChecks
import Conjectures.Erdos.P811V2.ReplayBase
import Conjectures.Erdos.P811V2.M30
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
section
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section

namespace bT
open MeasureTheory bY dD eD d6
lemma check_sound (d:Data) (h:check d=true)
    (cl : ∀ u, u ∈ d.states → d6.closed d u = true)
    (sp:d.stateBits=qI d.states)
    (kp:d.keyBits=qI (d.inputs.map b8b)):aBR d:=by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rb,wb⟩,p⟩,acts,ts⟩,ins,ss⟩,top⟩ :=h
  exact {
    root_bound:=rb
    witness_bound:=wb
    positive:=p
    all_actions:=fun i hi=>List.all_eq_true.mp acts i (List.mem_range.mpr hi)
    all_templates:=fun i hi=>List.all_eq_true.mp ts i (List.mem_range.mpr hi)
    all_inputs:=fun i hi=>List.all_eq_true.mp ins i hi
    all_states:=fun i hi=>⟨cl i hi,b7I d ss i hi⟩
    FU:=sp
    a5Y:=kp
    base:=by
      rw [sp,tA.zL]
      exact List.contains_iff_mem.mp top
  }
lemma g6 (d:Data) (checked:check d=true)
    (cl : ∀ u, u ∈ d.states → d6.closed d u = true)
    (sp:d.stateBits=qI d.states)
    (kp:d.keyBits=qI (d.inputs.map b8b))
    (compat : ∀ i:Fin 15,d.compat i.val=dM.Num.je d.root i)
    {ε: ℝ} {μ:d5.Dist} (laws:Laws ε μ) :
    c7 μ 2 {p | ∃ f,Renames (e4 p) d.root f}= 0:=
  k3.aww.g6 d (check_sound d checked cl sp kp) compat laws


private lemma state_ok (d : Data)
    (packedStates : d.stateBits = qI d.states)
    (keeps : ∀ u ∈ d.states, ∀ i ∈ List.range 15, u &&& d.compat i ∈ d.states) :
    ∀ u, u ∈ d.states → d6.closed d u = true := by
  intro u hu
  unfold d6.closed
  apply List.all_eq_true.mpr
  intro i hi
  rw [packedStates,tA.zL]
  exact keeps u hu i hi

private theorem verifiedData (c : Packet) (ss xs : List Nat)
    (keeps : ∀ u ∈ ss, ∀ i ∈ List.range 15, u &&& row c i ∈ ss)
    (hv : jw (fromLists c ss xs) = true)
    (hc : ∀ i : Fin 15, row c i.val = dM.Num.je c.root i)
    {ε : ℝ} {μ : d5.Dist} (laws : Laws ε μ) :
    c7 μ 2 {p | ∃ f, Renames (e4 p) c.root f} = 0 :=
  g6 (fromLists c ss xs) ((gO (fromLists c ss xs)).symm.trans hv)
    (state_ok (fromLists c ss xs) rfl keeps) rfl rfl hc laws

private lemma closure_ok (rowAt : Nat → Nat) :
    ∀ u ∈ D4.closure ((List.range 15).map rowAt),
      ∀ i ∈ List.range 15, u &&& rowAt i ∈ D4.closure ((List.range 15).map rowAt) :=
  fun u hu i hi => D4.dt9 ((List.range 15).map rowAt) u hu (rowAt i)
    (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem packetExcludes (c : Packet) (h : valid c = true)
    {ε : ℝ} {μ : d5.Dist} (laws : Laws ε μ) :
    c7 μ 2 {p | ∃ f, Renames (e4 p) c.root f} = 0 := by
  unfold valid at h
  have hh := Bool.and_eq_true_iff.mp h
  have he : ∀ i : Fin 15, row c i.val = dM.Num.je c.root i := of_decide_eq_true hh.1
  exact verifiedData c (D4.closure ((List.range 15).map (row c))) (P8.words 36 c.count c.records)
    (closure_ok (row c)) hh.2 he laws
end bT
end
end

end
section

section
set_option maxRecDepth 16000 in
section
set_option maxHeartbeats 0 in
section
open cP bY
namespace bF.j9
theorem r52xC0:j8.bvp 10 r52xBank r52xA 563 r52xT0=true:=XJ
theorem r52xC40:j8.bvp 10 r52xBank r52xA 603 r52xT40=true:=XJ
theorem r52xC45:j8.bvp 10 r52xBank r52xA 608 r52xT45=true:=XJ
theorem r52xC55:j8.bvp 10 r52xBank r52xA 618 r52xT55=true:=XJ
theorem r52xC65:j8.bvp 10 r52xBank r52xA 628 r52xT65=true:=XJ
theorem rup52xRefutes:aBT r52xL:=by
  intro v base ass
  have h0:j8.dG v r52xBank 563:=by
    intro i hi
    exact base _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  have h5:=j8.eug ass r52xT0 563 h0 r52xC0
  have h10:=j8.eug ass r52xT5 568 h5 r52xC5
  have h15:=j8.eug ass r52xT10 573 h10 r52xC10
  have h20:=j8.eug ass r52xT15 578 h15 r52xC15
  have h25:=j8.eug ass r52xT20 583 h20 r52xC20
  have h30:=j8.eug ass r52xT25 588 h25 r52xC25
  have h35:=j8.eug ass r52xT30 593 h30 r52xC30
  have h40:=j8.eug ass r52xT35 598 h35 r52xC35
  have h45:=j8.eug ass r52xT40 603 h40 r52xC40
  have h50:=j8.eug ass r52xT45 608 h45 r52xC45
  have h55:=j8.eug ass r52xT50 613 h50 r52xC50
  have h60:=j8.eug ass r52xT55 618 h55 r52xC55
  have h65:=j8.eug ass r52xT60 623 h60 r52xC60
  have h70:=j8.eug ass r52xT65 628 h65 r52xC65
  have h75:=j8.eug ass r52xT70 633 h70 r52xC70
  have h80:=j8.eug ass r52xT75 638 h75 r52xC75
  have h84:=j8.eug ass r52xT80 643 h80 r52xC80
  exact j8.ae5 h84 ass r52xEnd
open nI Finset MeasureTheory eD dD d5 jG eW in
theorem rup52xModels {ε:ℝ} {μ:Dist} {S:Finset (bY.Words 3)}
    (laws:Laws ε μ) (valid:iE μ jg)
    (live:c7 μ 3 {p | support p=S} ≠ 0) (shape:Shape aho S) :
    Models (mJ aho S) r52xL:=by
  have tags:ajm aho r52xL:=by
    intro l hl
    change l ∈ ([]:List Lit) at hl
    exact (List.not_mem_nil hl).elim
  apply djH laws valid live tags 0 1 rfl XJ (by decide)
  intro p ext acc clause hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  have labels:=Bool.and_eq_true_iff.mp (r52xLabels i (List.mem_range.mp hi))
  obtain ⟨l, member, hv⟩ := dDH shape ext acc _ labels.1
  exact ⟨l, of_decide_eq_true (List.all_eq_true.mp labels.2 l member), hv⟩
open nI Finset MeasureTheory eD dD d5 jG eW in
theorem row52xExcludes {ε:ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0, 1, 2} false p)
    (hm:b9 s 0 1=aho.m) (hu:b9 (support p) 0 2=aho.u)
    (hv:b9 (support p) 1 2=aho.v):False:=by
  have shape:=inside b4s entry hm hu hv
  obtain ⟨l,hl,_⟩ := l9 rup52xRefutes (rup52xModels laws valid entry.live shape)
  change l ∈ ([]:List Lit) at hl
  exact List.not_mem_nil hl
end bF.j9
end
end
open Bool renaming true_and → Z4, noConfusion → Z5, and_self → Z6
open Fintype renaming sum_prod_type → ZB
open List renaming range → Zz0, all_append → Zz1, not_mem_nil → Zz2, foldr_cons → Zz3, mem_cons → Zz4, finRange → Zz5, reverse → Zz6
open Nat renaming testBit_lt_two_pow → Zz7, pow_succ → Zz8, pow_le_pow_right → Zz9, one_shiftLeft → Zza, testBit_and → Zzb
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section
open Finset eD bY d5 eW
open dD jG cP
namespace bF.Recursive.abm
def grid:Data:= ⟨4140,9297,[[0,5,0],[0,5,3],[1,4,2],[2,3,1],[3,2,4],[4,1,0],[4,1,3],[5,0,5]],656⟩
def groups:List GZ:= [
  ⟨0,1,5,[492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587]⟩,⟨1,2,4,[684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715]⟩,⟨1,2,7,[716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747]⟩]
def choices:List Choice:= [
  ⟨492,0,1,(9347,6156)⟩,⟨493,0,1,(8850,2052)⟩,⟨494,0,1,(1104,4128)⟩,⟨495,0,1,(3460,28674)⟩,⟨496,0,1,(6156,9347)⟩,⟨497,0,1,(2117,8362)⟩,⟨498,0,1,(9000,19457)⟩,⟨499,0,1,(1744,4128)⟩,⟨500,0,1,(920,1)⟩,⟨501,0,1,(24770,2340)⟩,⟨502,0,1,(28674,2252)⟩,⟨503,0,1,(8362,2117)⟩,⟨504,0,1,(1804,16419)⟩,⟨505,0,1,(8227,3460)⟩,⟨506,0,1,(9000,16453)⟩,⟨507,0,1,(4874,19457)⟩,⟨508,0,1,(1744,4096)⟩,⟨509,0,1,(26113,4364)⟩,⟨510,0,1,(6432,9297)⟩,⟨511,0,1,(17490,4140)⟩,⟨512,0,1,(920,16385)⟩,⟨513,0,1,(12344,1093)⟩,⟨514,0,1,(26113,2344)⟩,⟨515,0,1,(19460,8362)⟩,⟨516,0,1,(4,8850)⟩,⟨517,0,1,(1093,4402)⟩,⟨518,0,1,(16963,2344)⟩,⟨519,0,1,(12674,2117)⟩,⟨520,0,1,(28673,2888)⟩,⟨521,0,1,(2340,24770)⟩,⟨522,0,1,(9297,4140)⟩,⟨523,0,1,(1364,28704)⟩,⟨524,0,1,(32,1744)⟩,⟨525,0,1,(19520,12344)⟩,⟨526,0,1,(16385,920)⟩,⟨527,0,1,(4131,1364)⟩,⟨528,0,1,(17490,6432)⟩,⟨529,0,1,(9347,2340)⟩,⟨530,0,1,(16385,776)⟩,⟨531,0,1,(4140,17490)⟩,⟨532,0,1,(2252,8227)⟩,⟨533,0,1,(4131,3160)⟩,⟨534,0,1,(3160,4131)⟩,⟨535,0,1,(16419,2888)⟩,⟨536,0,1,(3460,8227)⟩,⟨537,0,1,(12344,19520)⟩,⟨538,0,1,(2888,28673)⟩,⟨539,0,1,(16963,4364)⟩,⟨540,0,1,(8850,2048)⟩,⟨541,0,1,(920,16384)⟩,⟨542,0,1,(19457,9000)⟩,⟨543,0,1,(4402,1093)⟩,⟨544,0,1,(28674,3460)⟩,⟨545,0,1,(4874,16453)⟩,⟨546,0,1,(4128,1744)⟩,⟨547,0,1,(2344,26113)⟩,⟨548,0,1,(24770,6156)⟩,⟨549,0,1,(8227,2252)⟩,⟨550,0,1,(776,16385)⟩,⟨551,0,1,(2344,16963)⟩,⟨552,0,1,(4364,26113)⟩,⟨553,0,1,(2117,12674)⟩,⟨554,0,1,(19457,4874)⟩,⟨555,0,1,(2888,16419)⟩,⟨556,0,1,(6156,24770)⟩,⟨557,0,1,(28673,1804)⟩,⟨558,0,1,(8362,19460)⟩,⟨559,0,1,(4364,16963)⟩,⟨560,0,1,(28704,1364)⟩,⟨561,0,1,(4096,1744)⟩,⟨562,0,1,(1093,12344)⟩,⟨563,0,1,(8322,2052)⟩,⟨564,0,1,(28704,3160)⟩,⟨565,0,1,(16453,9000)⟩,⟨566,0,1,(8850,4)⟩,⟨567,0,1,(9297,6432)⟩,⟨568,0,1,(4140,9297)⟩,⟨569,0,1,(4128,1104)⟩,⟨570,0,1,(16419,1804)⟩,⟨571,0,1,(2048,8850)⟩,⟨572,0,1,(4402,19520)⟩,⟨573,0,1,(3160,28704)⟩,⟨574,0,1,(2052,8850)⟩,⟨575,0,1,(6432,17490)⟩,⟨576,0,1,(2052,8322)⟩,⟨577,0,1,(1,920)⟩,⟨578,0,1,(16453,4874)⟩,⟨579,0,1,(19520,4402)⟩,⟨580,0,1,(12674,19460)⟩,⟨581,0,1,(1744,32)⟩,⟨582,0,1,(19460,12674)⟩,⟨583,0,1,(2340,9347)⟩,⟨584,0,1,(1804,28673)⟩,⟨585,0,1,(2252,28674)⟩,⟨586,0,1,(16384,920)⟩,⟨587,0,1,(1364,4131)⟩,⟨684,1,2,(9347,36)⟩,⟨685,1,2,(2052,26113)⟩,⟨686,1,2,(4352,26113)⟩,⟨687,1,2,(16897,6432)⟩,⟨688,1,2,(9347,264)⟩,⟨689,1,2,(6432,656)⟩,⟨690,1,2,(16450,2344)⟩,⟨691,1,2,(17490,2052)⟩,⟨692,1,2,(8322,2344)⟩,⟨693,1,2,(6156,16897)⟩,⟨694,1,2,(17490,264)⟩,⟨695,1,2,(2052,17490)⟩,⟨696,1,2,(656,6432)⟩,⟨697,1,2,(1744,36)⟩,⟨698,1,2,(26113,2052)⟩,⟨699,1,2,(36,9347)⟩,⟨700,1,2,(16897,6156)⟩,⟨701,1,2,(4140,656)⟩,⟨702,1,2,(8322,4140)⟩,⟨703,1,2,(36,1744)⟩,⟨704,1,2,(26113,4352)⟩,⟨705,1,2,(656,4140)⟩,⟨706,1,2,(4352,1744)⟩,⟨707,1,2,(1744,4352)⟩,⟨708,1,2,(2344,16450)⟩,⟨709,1,2,(16450,6156)⟩,⟨710,1,2,(6156,16450)⟩,⟨711,1,2,(264,17490)⟩,⟨712,1,2,(6432,16897)⟩,⟨713,1,2,(4140,8322)⟩,⟨714,1,2,(264,9347)⟩,⟨715,1,2,(2344,8322)⟩,⟨716,1,2,(16902,6145)⟩,⟨717,1,2,(646,8232)⟩,⟨718,1,2,(4144,646)⟩,⟨719,1,2,(9257,258)⟩,⟨720,1,2,(17280,4144)⟩,⟨721,1,2,(16770,2120)⟩,⟨722,1,2,(16902,2120)⟩,⟨723,1,2,(5232,132)⟩,⟨724,1,2,(258,9257)⟩,⟨725,1,2,(3160,16388)⟩,⟨726,1,2,(17280,6145)⟩,⟨727,1,2,(3160,258)⟩,⟨728,1,2,(2120,16902)⟩,⟨729,1,2,(9257,132)⟩,⟨730,1,2,(6145,16902)⟩,⟨731,1,2,(132,9257)⟩,⟨732,1,2,(15361,768)⟩,⟨733,1,2,(2120,16770)⟩,⟨734,1,2,(6145,17280)⟩,⟨735,1,2,(15361,16388)⟩,⟨736,1,2,(8232,16770)⟩,⟨737,1,2,(16388,15361)⟩,⟨738,1,2,(258,3160)⟩,⟨739,1,2,(8232,646)⟩,⟨740,1,2,(768,15361)⟩,⟨741,1,2,(768,5232)⟩,⟨742,1,2,(132,5232)⟩,⟨743,1,2,(5232,768)⟩,⟨744,1,2,(16388,3160)⟩,⟨745,1,2,(4144,17280)⟩,⟨746,1,2,(16770,8232)⟩,⟨747,1,2,(646,4144)⟩]
def plan:jP:= ⟨grid,groups,choices⟩
lemma a81:plan.grid=grid:=rfl
end bF.Recursive.abm
end
section

end
section
namespace aY
open gX gX.Cover gX.lO nD
private lemma eBP {k w v:Nat} (h:v∈jO k w) :
    v< 2^k∧ ∀ i< k,v.testBit i=true→w.testBit i=true:=by
  induction k generalizing v with
  | zero=>
    simp [jO] at h
    subst v
    simp
  | succ k ih=>
    by_cases hbit:w.testBit k=true
    · simp only [jO,hbit,ite_true,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨hk,hs⟩ :=ih h
        refine ⟨by rw [Zz8]; omega,?_⟩
        intro i hi hv
        by_cases e:i=k
        · simpa [e] using hbit
        · exact hs i (by omega) hv
      · obtain ⟨x,hx,rfl⟩ :=List.mem_map.mp h
        obtain ⟨hk,hs⟩ :=ih hx
        refine ⟨by rw [Zza,Zz8]; omega,?_⟩
        intro i hi hv
        by_cases e:i=k
        · simpa [e] using hbit
        · have hk' :i< k:=by omega
          apply hs i hk'
          simpa [Zza,Nat.add_comm x (2^k),Nat.testBit_two_pow_add_gt hk'] using hv
    · have hf:=Bool.eq_false_iff.mpr hbit
      simp only [jO,hf] at h
      obtain ⟨hk,hs⟩ :=ih h
      refine ⟨by rw [Zz8]; omega,?_⟩
      intro i hi hv
      by_cases e:i=k
      · exact False.elim (Z5 (hv.symm.trans (e ▸ Zz7 hk)))
      · exact hs i (by omega) hv
lemma d2E {k w v:Nat} (h:v∈jO k w):v &&& w=v:=by
  obtain ⟨hsize,hbit⟩ :=eBP h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Zzb]
  cases he:v.testBit i
  · rfl
  · have hk:i< k:=by
      by_contra hn
      exact Z5 (he.symm.trans (Zz7
        (Nat.lt_of_lt_of_le hsize (Zz9 (by decide) (by omega)))))
    simp [hbit i hk he]
def abO (pool:List Nat) (m d k u:Nat):List Nat:=
  let tables:=(needs m d k u).map aTs
  let z:=a3h m u
  if u.testBit (edge d k) && a5I (NU m u) then
    pool.filter (fun v=>(v &&& z == v) && tables.all (bmM v))
  else []
lemma aUT {pool:List Nat} {m d k u v:Nat}
    (h:v∈JN m d k u) (hl:v∈pool) :
    v∈abO pool m d k u:=by
  have base:=(List.mem_filter.mp h).1
  by_cases hg: (u.testBit (edge d k) && a5I (NU m u))=true
  · simp only [K5,hg,ite_true] at base
    simp only [abO,hg,ite_true]
    obtain ⟨hx,hy⟩ :=List.mem_filter.mp base
    refine List.mem_filter.mpr ⟨hl,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (d2E hx),
      (Bool.and_eq_true_iff.mp hy).2⟩
  · simp [K5,hg] at base
lemma a5w {m d k u v:Nat} (h:v∈JN m d k u) :
    kN.testBit v=true∧n8.testBit v=true∧v.testBit (edge d k)=true:=by
  obtain ⟨base,ht⟩ :=List.mem_filter.mp h
  unfold K5 at base
  split at base
  · have a:=(Bool.and_eq_true_iff.mp (List.mem_filter.mp base).2).1
    exact ⟨ht,(Bool.and_eq_true_iff.mp a).1,(Bool.and_eq_true_iff.mp a).2⟩
  · exact False.elim (Zz2 base)
end aY
end
section
open cP bY
end
section
open cP
namespace bF.j9
open eD bY d5 eW
lemma c36
    {ε: ℝ} {μ:Dist} {s:Finset (bY.Words 2)} {p:Profile 3} {u v:Nat}
    (laws:Laws ε μ) (valid:iE μ jg)
    (entry:gT (c7 μ 3) s {0,1,2} false p)
    (hm:b9 s 0 1=920)
    (hu:b9 (support p) 0 2=u)
    (hv:b9 (support p) 1 2=v)
    (known: (u,v)∈([(4784,17473),(4920,16449),(4920,16453),(4920,17473)]:List (Nat × Nat))):False:=by
  simp only [Zz4,Zz2,or_false,Prod.mk.injEq] at known
  rcases known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact bRX b4q laws valid entry hm hu hv
  · exact aQ0.lanesY 540 19 1 bS0 bRZ b4r laws valid entry hm hu hv
  · exact row52xExcludes laws valid entry hm hu hv
  · exact bS3 b4t laws valid entry hm hu hv
end bF.j9
end
section

end
section
namespace jD
open iF
def cXp:List Rejected:= [
  ⟨4101,4757,20,[(18,4007),(21,4007),(108,3580),(111,3580)]⟩,⟨4101,4753,20,[(21,4007),(108,3580)]⟩,⟨4178,8973,48,[(109,12205),(186,9480)]⟩,⟨4178,8969,48,[(109,12205),(186,9480)]⟩,⟨4178,8717,1,[(57,11763),(69,9683)]⟩,⟨4178,8713,1,[(57,11763),(69,9683)]⟩,⟨4182,8717,1,[(57,11763),(69,9683)]⟩,⟨4225,5509,40,[(58,11758),(145,12213)]⟩,⟨4225,5381,40,[(58,11758),(145,12213)]⟩,
]
lemma dvQ:cXp.all (rejects 1884)=true:=XJ
def dSd:List Rejected:=cXp
lemma dvR:dSd.all (rejects 1884)=true:=by
  simp only [dSd,Zz1,dvQ,Z4]
end jD
end
section
namespace wT
open jf dM.Num dD
open gX.Cover (F5 colors)
inductive Shape where | star | triangle
def Shape.mask:Shape→Nat
  | .star=>5871
  | .triangle=>32732
def Shape.bound:Shape→Int
  | .star=>4
  | .triangle=>8
def Shape.weights (s:Shape) (i j:Col):Int:=
  if i=j then -3 else
    match s with
    | .star=>if i.val=5∨j.val=5 then 3 else 1
    | .triangle=>if i.val< 3∧j.val< 3 then 3 else if 3≤ i.val∧3≤j.val then 1 else 2
private def Shape.data:Shape→Array Nat
  | .star=>esK
  | .triangle=>dFv
private def euj:List Col→Nat→Nat
  | [],_=>0
  | a ::t,place=>t.countP (· < a)* place.factorial+ euj t (place - 1)
private def rank (xs:List Col):=euj xs 5
private def coefficient (s:Shape) (xs:List Col) (k:Nat):Int:=
  Int.ofNat ((s.data[rank xs]?.getD 0 >>> (7* k)) &&& 127) - 64
def g (s:Shape) (xs:List Col) (i:Col):Int:=coefficient s xs i.val
def h (s:Shape) (xs:List Col) (j:Col):Int:=coefficient s xs (j.val+6)
def dVc (xs:List Col) (e:Fin 15):Bool:=
  colors.any fun i=>((i,F5 xs i) == jf.edge e) ||
    ((F5 xs i,i) == jf.edge e)
private def c1n (s:Shape):Array Nat:=
  match s with
  | .star=> #[6143,7935,14079,22271,26911,8175,14319,22511,27121,16111,24303,28466,30447,31572,32152]
  | .triangle=> #[511,3647,29279,29855,31007,4067,29669,30185,31217,32358,32426,32562,32732,32732,32732]
private def dRY (s:Shape) (e:Fin 15):Nat:=(c1n s)[e.val]?.getD 0
private lemma dTT (s:Shape) (e:Fin 15) :
    dRY s e=je s.mask e:=by
  cases s <;> fin_cases e <;> decide +kernel
def coF (s:Shape) (xs:List Col):Nat:=
  (Zz5 15).foldr
    (fun f mask=>if dVc xs f then dRY s f &&& mask else mask) 32767
def allows (mask:Nat) (i j:Col):Bool:=
  (i == j) || mask.testBit (jB i j)
lemma e9q (s:Shape) (xs:List Col) (e:Fin 15)
    (compatible : ∀ f,dVc xs f=true→(je s.mask f).testBit e.val=true) :
    (coF s xs).testBit e.val=true:=by
  have init: (32767:Nat).testBit e.val=true:=by fin_cases e <;> decide
  unfold coF
  generalize Zz5 15=es
  induction es with
  | nil=>exact init
  | cons f es ih=>
    by_cases hit:dVc xs f=true
    · simpa [Zz3,hit,Zzb,dTT,compatible f hit] using ih
    · simpa [Zz3,hit] using ih
def verify (s:Shape) (xs:List Col):Bool:=
  let mask:=coF s xs
  decide ((colors.map (fun i=>s.weights i (F5 xs i)+ g s xs i+ h s xs i)).sum≤ s.bound) &&
  colors.all (fun i=>colors.all fun j=>
    !(allows mask i j) || decide (s.weights i j≤g s xs i+ h s xs j))
private def aiU:Nat→List Col→List (List Col)
  | 0,_=> [[]]
  | n+1,cs=>cs.flatMap (fun c=>(aiU n (cs.erase c)).map (c :: ·))
private lemma dws {cs xs:List Col} (perm:xs.Perm cs) :
    xs∈aiU xs.length cs:=by
  induction xs generalizing cs with
  | nil=>simp [aiU]
  | cons c xs ih=>
    have hc:c∈cs:=perm.mem_iff.mp (by simp)
    have he:xs.Perm (cs.erase c):=by simpa using perm.erase c
    exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨xs,ih he,rfl⟩⟩
private lemma d6B (σ:Equiv.Perm Col) :
    colors.map σ∈(aiU 6 colors).map Zz6:=by
  have hd:colors.Nodup:=List.nodup_finRange 6
  have hn: (colors.map σ).Nodup:=by
    change (colors.map σ).Pairwise (· ≠ ·)
    exact List.Pairwise.map σ (fun _ _ h e=>h (σ.injective e)) hd
  have hp: (colors.map σ).Perm colors:=by
    apply (List.perm_ext_iff_of_nodup hn hd).mpr
    intro k
    constructor
    · intro _
      simp [colors]
    · intro _
      obtain ⟨i,hi⟩ :=σ.surjective k
      exact List.mem_map.mpr ⟨i,by simp [colors],hi⟩
  have hr: (colors.map σ).reverse.Perm colors:=(List.reverse_perm _).trans hp
  refine List.mem_map.mpr ⟨(colors.map σ).reverse, ?_,List.reverse_reverse _⟩
  simpa [colors] using dws hr
private def cVG (i:Nat):List (List Col):=
  let a:=colors[i / 5]?.getD 0
  let rest:=colors.erase a
  let b:=rest[i % 5]?.getD 0
  (aiU 4 (rest.erase b)).map (fun tail=>(a ::b ::tail).reverse)
private def oP (s:Shape) (i:Nat):Bool:=
  (cVG i).all (verify s)
private lemma dTO :
    (Zz0 30).flatMap cVG=(aiU 6 colors).map Zz6:=by
  decide +kernel
private lemma ekT:oP .star 0=true:=XJ
private lemma ekU:oP .star 1=true:=XJ
private lemma ekV:oP .star 2=true:=XJ
private lemma ekW:oP .star 3=true:=XJ
private lemma ekX:oP .star 4=true:=XJ
private lemma ekY:oP .star 5=true:=XJ
private lemma ekZ:oP .star 6=true:=XJ
private lemma el0:oP .star 7=true:=XJ
private lemma el4:oP .star 8=true:=XJ
private lemma el5:oP .star 9=true:=XJ
private lemma el6:oP .star 10=true:=XJ
private lemma el7:oP .star 11=true:=XJ
private lemma el8:oP .star 12=true:=XJ
private lemma el9:oP .star 13=true:=XJ
private lemma ela:oP .star 14=true:=XJ
private lemma elb:oP .star 15=true:=XJ
private lemma elc:oP .star 16=true:=XJ
private lemma eld:oP .star 17=true:=XJ
private lemma ele:oP .star 18=true:=XJ
private lemma elg:oP .star 19=true:=XJ
private lemma elh:oP .star 20=true:=XJ
private lemma eli:oP .star 21=true:=XJ
private lemma elj:oP .star 22=true:=XJ
private lemma elk:oP .star 23=true:=XJ
private lemma elm:oP .star 24=true:=XJ
private lemma eln:oP .star 25=true:=XJ
private lemma elo:oP .star 26=true:=XJ
private lemma elp:oP .star 27=true:=XJ
private lemma elq:oP .star 28=true:=XJ
private lemma elr:oP .star 29=true:=XJ
private lemma dhb:oP .triangle 0=true:=XJ
private lemma dhc:oP .triangle 1=true:=XJ
private lemma dhd:oP .triangle 2=true:=XJ
private lemma dhe:oP .triangle 3=true:=XJ
private lemma dhf:oP .triangle 4=true:=XJ
private lemma dhg:oP .triangle 5=true:=XJ
private lemma dhh:oP .triangle 6=true:=XJ
private lemma dhi:oP .triangle 7=true:=XJ
private lemma dhj:oP .triangle 8=true:=XJ
private lemma dhk:oP .triangle 9=true:=XJ
private lemma dhl:oP .triangle 10=true:=XJ
private lemma dhm:oP .triangle 11=true:=XJ
private lemma dhn:oP .triangle 12=true:=XJ
private lemma dho:oP .triangle 13=true:=XJ
private lemma dhp:oP .triangle 14=true:=XJ
private lemma dhq:oP .triangle 15=true:=XJ
private lemma dhr:oP .triangle 16=true:=XJ
private lemma dhs:oP .triangle 17=true:=XJ
private lemma dht:oP .triangle 18=true:=XJ
private lemma dhu:oP .triangle 19=true:=XJ
private lemma dhv:oP .triangle 20=true:=XJ
private lemma dhw:oP .triangle 21=true:=XJ
private lemma dhx:oP .triangle 22=true:=XJ
private lemma dhy:oP .triangle 23=true:=XJ
private lemma dhz:oP .triangle 24=true:=XJ
private lemma dhA:oP .triangle 25=true:=XJ
private lemma dhB:oP .triangle 26=true:=XJ
private lemma dhC:oP .triangle 27=true:=XJ
private lemma dhD:oP .triangle 28=true:=XJ
private lemma dhE:oP .triangle 29=true:=XJ
private lemma checked (s:Shape) (i:Fin 30):oP s i=true:=by
  have bound:=i.isLt
  cases s
  · interval_cases i.val
    · exact ekT
    · exact ekU
    · exact ekV
    · exact ekW
    · exact ekX
    · exact ekY
    · exact ekZ
    · exact el0
    · exact el4
    · exact el5
    · exact el6
    · exact el7
    · exact el8
    · exact el9
    · exact ela
    · exact elb
    · exact elc
    · exact eld
    · exact ele
    · exact elg
    · exact elh
    · exact eli
    · exact elj
    · exact elk
    · exact elm
    · exact eln
    · exact elo
    · exact elp
    · exact elq
    · exact elr
  · interval_cases i.val
    · exact dhb
    · exact dhc
    · exact dhd
    · exact dhe
    · exact dhf
    · exact dhg
    · exact dhh
    · exact dhi
    · exact dhj
    · exact dhk
    · exact dhl
    · exact dhm
    · exact dhn
    · exact dho
    · exact dhp
    · exact dhq
    · exact dhr
    · exact dhs
    · exact dht
    · exact dhu
    · exact dhv
    · exact dhw
    · exact dhx
    · exact dhy
    · exact dhz
    · exact dhA
    · exact dhB
    · exact dhC
    · exact dhD
    · exact dhE
lemma aWb (s:Shape) (σ:Equiv.Perm Col) :
    verify s (colors.map σ)=true:=by
  have hs:=d6B σ
  rw [← dTO] at hs
  obtain ⟨n,hgroup,hmem⟩ :=List.mem_flatMap.mp hs
  exact List.all_eq_true.mp (checked s ⟨n,List.mem_range.mp hgroup⟩) _ hmem
end wT
end
section

end
section
end
section

end
section
namespace bF.Recursive.Mh
private def cMK:List (dH plan):=dH.rows plan 24 0x882cc40930824ea0832820c2083281cc40732818c40636814c40538014d00530014da0431010ea033100cc40236804c40136800c4003
private lemma dVI:cMK.all dH.ok=true:=XJ
private def cMN:List (dH plan):=dH.rows plan 24 0x28a122a83013d40300bd40280bc80280bc281405ca729cb09c309a10872887089c0893104da030c80c39830d40c31030c20c3282cc40b3
private lemma dVN:cMN.all dH.ok=true:=XJ
private def cMQ:List (dH plan):=dH.rows plan 24 0x81946a82e8d20451a207a3440d4688168d10251a203a344054688068d10051a00523441516a8262d00285a00581481802810601ed1a519d19518d180055
private lemma dVQ:cMQ.all dH.ok=true:=XJ
private def cMT:List (dH plan):=dH.rows plan 24 0xb3580596ce2c960163b00b1580586ce2c16015fb00af580576c02b97615bb00ad580566c02b160157b00ab5f0556c02a967153b00a95d8546c02a16014fb
private lemma dVT:cMT.all dH.ok=true:=XJ
private def cMW:List (dH plan):=dH.rows plan 24 0xbf5805f6c02f96017bb38bd5805e6ec2f160177b00bb5805d6c02e960173b00b95805c6c02e16016fb00b75805b6c02d96016bb00b559c5a6c02d160167b
private lemma dVW:cMW.all dH.ok=true:=XJ
private def cMZ:List (dH plan):=dH.rows plan 24 0xcb59c656c032960193b38c9580646c63216018fb00c759c636c03196018bbb0c559c626c031160187b00c358c616c030967183b00c1580606c03016317fb
private lemma dVZ:cMZ.all dH.ok=true:=XJ
private def cN2:List (dH plan):=dH.rows plan 24 0x30fad987d2cc3e77d1f2b28f8d947c2cc3df661eeb30f6df47b2cc3d7661eab30f4d987a2cc3cf651e6b28f2d98792cc3c7661e2b30f0d98782cc3bf60c
private lemma dW2:cN2.all dH.ok=true:=XJ
private def cN5:List (dH plan):=dH.rows plan 24 0x3106d98832cc4176620ab3104d98822ca40f66206b2902d98812cc4077d202b3100d98802cc3ff661febe8fed987f2cc3f7661fab30fcd987e2cc3ef661f6b
private lemma dW5:cN5.all dH.ok=true:=XJ
private def cN8:List (dH plan):=dH.rows plan 24 0x3112d98892cc44766222b3110d98882cc43f6621eb310ed98872fa4376521ab310cdf4862cc42f7d216b310ad98852cc42766212b3108d94842fa41f6620eb
private lemma dW8:cN8.all dH.ok=true:=XJ
private def cNb:List (dH plan):=dH.rows plan 24 0x311e5988eecc47566239b311c5988deca46d66235b311a5948cecc46566231b31185948becc45d6622db31165988aefa45566229b311459889ec386226b
private lemma dWb:cNb.all dH.ok=true:=XJ
private def c3r:List (dH plan):=dH.rows plan 24 0x312a59894ecc4a566251b312859493ecc49d6524db292659892efa4957d249be92459891ecc48d7d245be92259890ecc48566241b31205988fecc47d6623db
private lemma dKy:c3r.all dH.ok=true:=XJ
private def c3u:List (dH plan):=dH.rows plan 24 0x31365989aecc4d566269b313459499ecc4cd65265b313259898ecc4c57d261b31305f497ecc4bd6625db312e59896ecc4b566259b312c59895ecc4ad66255b
private lemma dKB:c3u.all dH.ok=true:=XJ
private def c3w:List (dH plan):=dH.rows plan 3 0xb0c4dd6626db
private lemma dKD:c3w.all dH.ok=true:=XJ
def e9k:tL plan:=
  ⟨.anchor ⟨5,by decide⟩ 0,cMK ++ cMN ++ cMQ ++ cMT ++ cMW ++ cMZ ++ cN2 ++ cN5 ++ cN8 ++ cNb ++ c3r ++ c3u ++ c3w,10,0x88⟩
lemma e9l:e9k.Fj=true:=by
  change (cMK ++ cMN ++ cMQ ++ cMT ++ cMW ++ cMZ ++ cN2 ++ cN5 ++ cN8 ++ cNb ++ c3r ++ c3u ++ c3w).all dH.ok=true
  simp only [Zz1,Z6,dVI,dVN,dVQ,dVT,dVW,dVZ,dW2,dW5,dW8,dWb,dKy,dKB,dKD]
lemma eoj:e9k.Jp=true:=XJ
end bF.Recursive.Mh
end
section
namespace cP.bwG
def dFW:Data:=datum n9 0 0
lemma cTD:TreeCut.ok dFW 1 2 6 (qB.map (rP n9 0 0))=true:=by rfl
lemma djt:Complete dFW:=by unfold Complete; decide +kernel
def dFO:Data:=datum n9 0 1
lemma cTv:TreeCut.ok dFO 0 2 6 (qB.map (rP n9 0 1))=true:=by rfl
lemma djl:Complete dFO:=by unfold Complete; decide +kernel
def cZI:Data:=datum n9 1 0
lemma cCB:TreeCut.ok cZI 1 2 9 (qB.map (rP n9 1 0))=true:=by rfl
lemma cTi:Complete cZI:=by unfold Complete; decide +kernel
def cZO:Data:=datum n9 1 1
lemma cCH:TreeCut.ok cZO 0 2 9 (qB.map (rP n9 1 1))=true:=by rfl
lemma cTt:Complete cZO:=by unfold Complete; decide +kernel
def cZJ:Data:=datum n9 2 0
lemma cCC:TreeCut.ok cZJ 1 2 3 (qB.map (rP n9 2 0))=true:=by rfl
lemma cTj:Complete cZJ:=by unfold Complete; decide +kernel
def cZP:Data:=datum n9 2 1
lemma cCI:TreeCut.ok cZP 0 2 3 (qB.map (rP n9 2 1))=true:=by rfl
lemma cTu:Complete cZP:=by unfold Complete; decide +kernel
def dFT:Data:=datum n9 3 0
lemma cTA:TreeCut.ok dFT 1 2 10 (qB.map (rP n9 3 0))=true:=by rfl
lemma djq:Complete dFT:=by unfold Complete; decide +kernel
def dFL:Data:=datum n9 3 1
lemma cTn:TreeCut.ok dFL 0 2 10 (qB.map (rP n9 3 1))=true:=by rfl
lemma djh:Complete dFL:=by unfold Complete; decide +kernel
def dFV:Data:=datum n9 4 0
lemma cTC:TreeCut.ok dFV 1 2 4 (qB.map (rP n9 4 0))=true:=by rfl
lemma djs:Complete dFV:=by unfold Complete; decide +kernel
def dFN:Data:=datum n9 4 1
lemma cTs:TreeCut.ok dFN 0 2 4 (qB.map (rP n9 4 1))=true:=by rfl
lemma djj:Complete dFN:=by unfold Complete; decide +kernel
def cZG:Data:=datum n9 5 0
lemma cCz:TreeCut.ok cZG 1 2 8 (qB.map (rP n9 5 0))=true:=by rfl
lemma cTg:Complete cZG:=by unfold Complete; decide +kernel
def cZK:Data:=datum n9 5 1
lemma cCD:TreeCut.ok cZK 0 2 8 (qB.map (rP n9 5 1))=true:=by rfl
lemma cTm:Complete cZK:=by unfold Complete; decide +kernel
def dSY:Data:=datum Ym 0 0
lemma djp:TreeCut.ok dSY 0 1 6 (a61.map (rP Ym 0 0))=true:=by rfl
lemma dFS:Complete dSY:=by unfold Complete; decide +kernel
def dSW:Data:=datum Ym 0 1
lemma djf:TreeCut.ok dSW 0 1 6 (a61.map (rP Ym 0 1))=true:=by rfl
lemma dFJ:Complete dSW:=by unfold Complete; decide +kernel
def dT0:Data:=datum o7 0 0
lemma djv:TreeCut.ok dT0 1 2 13 (qZ.map (rP o7 0 0))=true:=by rfl
lemma dFY:Complete dT0:=by unfold Complete; decide +kernel
def dT1:Data:=datum o7 0 1
lemma djy:TreeCut.ok dT1 0 2 13 (qZ.map (rP o7 0 1))=true:=by rfl
lemma dG1:Complete dT1:=by unfold Complete; decide +kernel
def dFI:Data:=datum o7 1 0
lemma cTk:TreeCut.ok dFI 1 2 12 (qZ.map (rP o7 1 0))=true:=by rfl
lemma dje:Complete dFI:=by unfold Complete; decide +kernel
def dFP:Data:=datum o7 1 1
lemma cTw:TreeCut.ok dFP 0 2 12 (qZ.map (rP o7 1 1))=true:=by rfl
lemma djm:Complete dFP:=by unfold Complete; decide +kernel
def cZH:Data:=datum o7 2 0
lemma cCA:TreeCut.ok cZH 1 2 14 (qZ.map (rP o7 2 0))=true:=by rfl
lemma cTh:Complete cZH:=by unfold Complete; decide +kernel
def cZL:Data:=datum o7 2 1
lemma cCE:TreeCut.ok cZL 0 2 14 (qZ.map (rP o7 2 1))=true:=by rfl
lemma cTo:Complete cZL:=by unfold Complete; decide +kernel
def dSZ:Data:=datum o7 3 0
lemma dju:TreeCut.ok dSZ 1 2 12 (qZ.map (rP o7 3 0))=true:=by rfl
lemma dFX:Complete dSZ:=by unfold Complete; decide +kernel
def dSX:Data:=datum o7 3 1
lemma djo:TreeCut.ok dSX 0 2 12 (qZ.map (rP o7 3 1))=true:=by rfl
lemma dFR:Complete dSX:=by unfold Complete; decide +kernel
def dFU:Data:=datum o7 4 0
lemma cTB:TreeCut.ok dFU 1 2 14 (qZ.map (rP o7 4 0))=true:=by rfl
lemma djr:Complete dFU:=by unfold Complete; decide +kernel
def dFM:Data:=datum o7 4 1
lemma cTq:TreeCut.ok dFM 0 2 14 (qZ.map (rP o7 4 1))=true:=by rfl
lemma dji:Complete dFM:=by unfold Complete; decide +kernel
def dFK:Data:=datum o7 5 0
lemma cTl:TreeCut.ok dFK 1 2 13 (qZ.map (rP o7 5 0))=true:=by rfl
lemma djg:Complete dFK:=by unfold Complete; decide +kernel
def dFZ:Data:=datum o7 5 1
lemma cTE:TreeCut.ok dFZ 0 2 13 (qZ.map (rP o7 5 1))=true:=by rfl
lemma djw:Complete dFZ:=by unfold Complete; decide +kernel
def dFQ:Data:=datum vW 0 0
lemma cTx:TreeCut.ok dFQ 0 1 10 (BG.map (rP vW 0 0))=true:=by rfl
lemma djn:Complete dFQ:=by unfold Complete; decide +kernel
def dG0:Data:=datum vW 0 1
lemma cTG:TreeCut.ok dG0 0 1 10 (BG.map (rP vW 0 1))=true:=by rfl
lemma djx:Complete dG0:=by unfold Complete; decide +kernel
def cZQ:Data:=datum vW 2 0
lemma cCJ:TreeCut.ok cZQ 0 1 9 (BG.map (rP vW 2 0))=true:=by rfl
lemma cTz:Complete cZQ:=by unfold Complete; decide +kernel
def cZM:Data:=datum vW 2 1
lemma cCF:TreeCut.ok cZM 0 1 9 (BG.map (rP vW 2 1))=true:=by rfl
lemma cTp:Complete cZM:=by unfold Complete; decide +kernel
def cZR:Data:=datum vW 4 0
lemma cCK:TreeCut.ok cZR 0 1 6 (BG.map (rP vW 4 0))=true:=by rfl
lemma cTF:Complete cZR:=by unfold Complete; decide +kernel
def cZN:Data:=datum vW 4 1
lemma cCG:TreeCut.ok cZN 0 1 6 (BG.map (rP vW 4 1))=true:=by rfl
lemma cTr:Complete cZN:=by unfold Complete; decide +kernel
def alD:List (Nat × Nat):= [(776,25667),(25667,776),(1104,21251),(21251,1104),(1104,25129),(25129,1104),(776,13361),(13361,776),(776,20594),(20594,776),(1104,12586),(12586,1104),(776,1104),(1104,776),(776,9297),(9297,776),(1104,4874),(4874,1104),(1104,17161),(17161,1104),(776,5232),(5232,776),(776,17490),(17490,776),(1104,9000),(9000,1104),(4874,9297),(9297,4874),(5232,17161),(17161,5232),(9000,17490),(17490,9000)]
end cP.bwG
end
section
namespace Rd
open Finset dD bY eW eD d5
lemma aAf (p:Profile 2) :
    mass p (fun w=>decide (w 0=w 1))=oR p:=by
  classical
  unfold mass oR
  rw [sum_filter, ← (finTwoArrowEquiv Col).symm.sum_comp
      (fun w:Words 2=>if decide (w 0=w 1) then (p w: ℝ) else 0),
    ZB]
  change (∑ i:Col, ∑ j:Col,if decide (i=j) then (p ![i,j]: ℝ) else 0)=_
  simp
lemma aCC (p:Profile 2) (a b c d:Words 2→Bool)
    (disjoint : ∀ w,a w=true→b w=false)
    (covers : ∀ w∈support p,(a w=true∨b w=true)→c w=true∨d w=true) :
    mass p a+ mass p b≤ mass p c+ mass p d:=by
  classical
  simp only [mass,sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  by_cases hw:w∈support p
  · have hp:=(p w).2.1
    have hd:=disjoint w
    have hc:=covers w hw
    cases ha:a w <;> cases hb:b w <;> cases hc' :c w <;> cases hd' :d w <;>
      simp_all <;> linarith
  · have zero: (p w: ℝ)=0:=
      le_antisymm (le_of_not_gt (mt mem_support.mpr hw)) (p w).2.1
    simp [zero]
lemma a7Y {p:Profile 2} {w:Words 2} (hw:w∈support p)
    (hne:w 0 ≠ w 1):adjacent (e4 p) (w 0) (w 1)=true:=by
  rw [← gC]
  exact (gP _ _ _ _ _).mpr ⟨hne,Or.inl ⟨w,hw,rfl,rfl⟩⟩
private lemma co8 (p:Profile 2)
    (uniform : ∀ (a:Fin 2) (i:Col),mass p (fun q=>decide (q a=i))=1/6)
    (low:oR p< 1/6):aOV (e4 p):=by
  have row (i:Col) : ∃ j,adjacent (e4 p) i j=true:=by
    by_contra absent
    have bound:=aCC p (fun q=>decide (q 0=i)) (fun _=>false)
      (fun q=>decide (q 0=q 1)) (fun _=>false) (fun _ _=>rfl) (by
        intro q hq hh
        simp only [decide_eq_true_eq,Bool.false_eq_true,or_false] at hh ⊢
        by_contra diff
        exact absent ⟨q 1,hh ▸ a7Y hq diff⟩)
    have empty:mass p (fun _=>false)=0:=by simp [mass]
    rw [uniform 0 i,aAf,empty] at bound
    linarith
  refine ⟨row, ?_⟩
  intro i k diff
  by_contra absent
  obtain ⟨j,hj⟩ :=row i
  obtain ⟨t,ht⟩ :=row k
  have same:j=t:=by
    by_contra h
    exact absent ⟨j,t,h,hj,ht⟩
  have onlyI {v:Col} (hv:adjacent (e4 p) i v=true):v=j:=by
    by_contra h
    exact absent ⟨v,j,h,hv,same.symm ▸ ht⟩
  have onlyK {v:Col} (hv:adjacent (e4 p) k v=true):v=j:=by
    by_contra h
    exact absent ⟨j,v,Ne.symm h,hj,hv⟩
  have bound:=aCC p (fun q=>decide (q 0=i)) (fun q=>decide (q 0=k))
    (fun q=>decide (q 1=j)) (fun q=>decide (q 0=q 1)) (by
      intro w hi
      exact decide_eq_false (fun hk=>diff ((of_decide_eq_true hi).symm.trans hk))) (by
      intro q hq hh
      simp only [decide_eq_true_eq] at hh ⊢
      by_cases diag:q 0=q 1
      · exact Or.inr diag
      · apply Or.inl
        rcases hh with hi | hk
        · exact onlyI (hi ▸ a7Y hq diag)
        · exact onlyK (hk ▸ a7Y hq diag))
  rw [uniform 0 i,uniform 0 k,uniform 1 j,aAf] at bound
  linarith
lemma aAy (p:Profile 2) {g n:Nat} {e:Equiv.Perm Col}
    (hsmall:kT (e4 p) g) (hperm:Renames g n e) :
    kT (e4 (j7 e 2 p)) n:=by
  apply (l7 _ _).mpr
  intro k hk
  have bound:e4 (j7 e 2 p)< 2^15:=by
    rw [← gC]
    exact gJ _ _ _
  by_cases hk15:k< 15
  · obtain ⟨i,j,hn,hidx⟩ :=a5W ⟨k,hk15⟩
    change jB i j=k at hidx
    obtain ⟨a,rfl⟩ :=e.surjective i
    obtain ⟨b,rfl⟩ :=e.surjective j
    have observed:adjacent (e4 (j7 e 2 p)) (e a) (e b)=true:=by
      simp [adjacent,hn,hidx,hk]
    have edge:adjacent (e4 p) a b=true:=
      ((qA e p).2.2 a b).trans observed
    have edge' :adjacent g a b=true:=by
      simp only [adjacent,Bool.and_eq_true,bne_iff_ne] at edge ⊢
      exact ⟨edge.1,(l7 _ _).mp hsmall _ edge.2⟩
    have cap:adjacent n (e a) (e b)=true:=(hperm.2.2 a b).symm.trans edge'
    simpa [adjacent,hn,hidx] using cap
  · have hlt:=bound.trans_le (Zz9 (by decide: 0< (2:Nat))
      (Nat.le_of_not_gt hk15))
    simp [Zz7 hlt] at hk
lemma cB1 (p:Profile 2) (hp:e4 p∈jg)
    (uniform : ∀ (a:Fin 2) (i:Col),mass p (fun q=>decide (q a=i))=1/6)
    (low:oR p< 1/6) :
    ∃ m∈reps, ∃ f,Renames (e4 p) m f:=by
  obtain ⟨g,hsmall,n,hn,f,hf⟩ :=hp
  let e:=qK hf
  have relabel:=qA e p
  have sub:=aAy p hsmall (show Renames g n e from hf)
  have cap:abV (e4 (j7 e 2 p)):=by
    change n∈ [662,684,920,1880] at hn
    simp only [Zz4,Zz2,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact Or.inl sub
    · exact Or.inr (Or.inl sub)
    · exact Or.inr (Or.inr (Or.inl sub))
    · exact Or.inr (Or.inr (Or.inr sub))
  obtain ⟨m,hm,f',hf'⟩ :=aQG cap (cCt relabel (co8 p uniform low))
  exact ⟨m,hm,f' ∘ e,compose relabel hf'⟩
end Rd
end
section
def P8.y55 :Nat:= 0x19060110871d00284810309107010f010f01081c028e0060882045a41c76102c083c3c40d0043608e91708c214600744b111550af004f6d021a185011a5004e2522180008cb080129e2f0ccc4aa430c8328811225004a1420052181470882310f110911060f0b061cff10113f68830c0a18402d8d0d2214fdb21f1c2a216204bbfc83868480011802330c20a103382ca818745004724861f1c3421ec035c7358e4005204c42855b200260ad224740c188808901631a8404344b3810c120c04f0095854512600408080055b0a9fae04de832449c1610083f63de0106905941876090041422f1f617ffc82383449b43358620308690ca0c0a3b0a6484c2901987628e858068110010145020c043a7a8401840c0800b064308258802858eca90081503050b321802130c2f7fc84f3b62540c80148c740c96403b2ae0120a698c00a4707fffa176ff611805120b050c011c661820112861e2583bc2202bc1ce78250c6000100022232e317fe0d3c1208bffeef57d2e0983dc3fc0203207442da023c07d28204c076438b1a007e0805a209f043861ec004a478402248620e1651141854c2c3c32000202f00c4f21cd043cf604802f0fff8181e43860c80c101ea165261d2fff86080b0a31c77e1fdfc21105c861003fe9fcf7e9fa38a214a01180888c3a4484125873e9fc061b4e18c0482441a30e50e1ef010a405d821867f06bad08274162442f8106ff01eb120604f2c81408eb0018e16c96b03182f1b3fea20809849e1cfaff000608a43ffe01ef0600143e8ea080410850d3f5ec21086bc0109487e001dfc0409ff068b8a0fc10138ba708c147f57f9e3100696e2ffac231e8255cf01c3130ac00213d00484005572312a00653cea79c01c430800d0ab001824600746834b083edff8c038601f08192c4a3b400b4f2a8601bfdff0209073016141a38e01028d3e5847e86f50d7e187ca5a3202148200ff9112c3426106680a7fbfff07bfe80a07dff48b10cdffe003f7e572610a1800e570c60ac34c26040377b941a864ba083414311090100248661a1c108007f7cae67f800a572b824007ebe2f282002f177fc1b2da82800be6fb02004bf0bc3407ff003c100e861078be809003c0808002c1a0807bbddfe07effc0a00185c2ec0
end
end
end
end

section
open bF.rF renaming join → XU, value → XK
open Bool renaming and_self → Z4
open List renaming all_cons → Z5, all_nil → Z6, all_append → Z7

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 64000 in
section
section

end
section

end
section
namespace aY
open bF
abbrev N5:qd:= ⟨⟨43,1112,[[0,0,0],[0,0,4],[0,4,0],[0,4,2],[0,4,4],[0,5,0],[1,1,1],[1,3,1],[1,5,0],[2,2,2],[2,3,1],[2,4,0],[2,4,2],[3,1,3],[3,3,3],[4,0,0],[4,0,4],[4,2,4],[4,4,0],[4,4,4],[5,0,5],[5,5,5]],1880⟩,1,2,
  (XU 55 (XU 27 (XU 13 (XU 6 (XU 3 (XU 1 (XK [17,29]) (XU 2 (XK [19]) (XK [23]))) (XU 4 (XK [54,377]) (XU 5 (XK [62,313]) (XK [62,343])))) (XU 9 (XU 7 (XK [62,391]) (XU 8 (XK [78,377]) (XK [90,317]))) (XU 11 (XU 10 (XK [114,369]) (XK [126,325])) (XU 12 (XK [16,131,133,135,137,139,141]) (XK [132,353]))))) (XU 20 (XU 16 (XU 14 (XK [134,359]) (XU 15 (XK [134,381]) (XK [136,383]))) (XU 18 (XU 17 (XK [138,365]) (XK [140,327])) (XU 19 (XK [140,367]) (XK [18,143,145,147,149,151,153])))) (XU 23 (XU 21 (XK [142,349]) (XU 22 (XK [146,321]) (XK [146,363]))) (XU 25 (XU 24 (XK [148,323]) (XK [148,367])) (XU 26 (XK [150,369]) (XK [160,329])))))) (XU 41 (XU 34 (XU 30 (XU 28 (XK [162,361]) (XU 29 (XK [22,167,169,171,173,175,177]) (XK [166,371]))) (XU 32 (XU 31 (XK [168,353]) (XK [170,381])) (XU 33 (XK [172,329]) (XK [174,365])))) (XU 37 (XU 35 (XK [176,333]) (XU 36 (XK [178,347]) (XK [180,371]))) (XU 39 (XU 38 (XK [182,361]) (XK [184,365])) (XU 40 (XK [186,331]) (XK [186,377]))))) (XU 48 (XU 44 (XU 42 (XK [188,369]) (XU 43 (XK [190,347]) (XK [192,381]))) (XU 46 (XU 45 (XK [194,361]) (XK [196,365])) (XU 47 (XK [198,331]) (XK [200,369])))) (XU 51 (XU 49 (XK [28,203,205,207,209,211,213]) (XU 50 (XK [204,383]) (XK [206,329]))) (XU 53 (XU 52 (XK [208,353]) (XK [210,335])) (XU 54 (XK [212,337]) (XK [222,365]))))))) (XU 82 (XU 68 (XU 61 (XU 58 (XU 56 (XK [234,377]) (XU 57 (XK [270,377]) (XK [294,339]))) (XU 59 (XK [306,369]) (XU 60 (XK [312,320,324,328]) (XK [312,322,328,330])))) (XU 64 (XU 62 (XK [312,322,328,332]) (XU 63 (XK [312,326,330,332]) (XK [312,364]))) (XU 66 (XU 65 (XK [312,368]) (XK [316,362])) (XU 67 (XK [320,366]) (XK [322,360]))))) (XU 75 (XU 71 (XU 69 (XK [324,358]) (XU 70 (XK [328,346]) (XK [332,346]))) (XU 73 (XU 72 (XK [334,342]) (XK [338,342])) (XU 74 (XK [332,382]) (XK [336,390])))) (XU 78 (XU 76 (XK [348,390]) (XU 77 (XK [352,390]) (XK [362,376]))) (XU 80 (XU 79 (XK [362,382]) (XK [366,370])) (XU 81 (XK [366,380]) (XK [62,130])))))) (XU 96 (XU 89 (XU 85 (XU 83 (XK [62,144]) (XU 84 (XK [62,152]) (XK [66,146]))) (XU 87 (XU 86 (XK [62,202]) (XK [102,146])) (XU 88 (XK [146,162]) (XK [148,154])))) (XU 92 (XU 90 (XK [148,156]) (XU 91 (XK [148,158]) (XK [148,164]))) (XU 94 (XU 93 (XK [146,198]) (XK [146,246])) (XU 95 (XK [146,258]) (XK [146,282]))))) (XU 103 (XU 99 (XU 97 (XK [55,67,79,91,103,115,127,139,151,163,175,187,199,211,223,235,247,259,271,283,295,307]) (XU 98 (XK [148,419]) (XK [140,423]))) (XU 101 (XU 100 (XK [424,155,167,179,191]) (XK [426,157,169,181,193])) (XU 102 (XK [428,159,171,183,195]) (XK [430,161,173,185,197])))) (XU 106 (XU 104 (XK [432,163,175,187,199]) (XU 105 (XK [434,165,177,189,201]) (XK [425,427,429,433,435,418]))) (XU 108 (XU 107 (XK [425,427,429,431,433,422]) (XK [146])) (XU 109 (XK [147,328]) (XK [147])))))))),107,[
    e9 [313,4,343,5,391,6,130,81,202,85,321,21,363,22,66,84,102,86,162,87,198,92,246,93,258,94,282,95,364,63,368,64,334,71,338,72,336,74,352,76,366,66,316,65,376,77,382,78,138,16,174,33,222,54,114,9,150,25,306,58,210,52,294,57,212,53,132,12,208,51,140,18,90,8,54,3,78,7,186,40,234,55,270,56,136,15,204,49,127,96,325,10,328,59,358,68,206,50,134,13,28,48,16,11] 0,
    e9 [19,1,313,4,391,6,144,82,152,83,346,69,364,63,368,64,348,75,352,76,178,35,190,42,174,33,150,25,188,41,200,47,142,20,168,30,149,19,323,23,367,24,154,88,156,89,158,90,164,91,419,97,330,60,332,61,360,67,370,79,380,80,186,39,198,46,176,34,162,27,182,37,194,44,166,29,180,36,170,31,192,43,432,103,434,104,428,101,424,99,426,100] 105,
    e9 [19,1,23,2,313,4,343,5,391,6,130,81,144,82,152,83,202,85,328,108,364,63,368,64,334,71,336,74,348,75,352,76,160,26,172,32,206,50,138,16,174,33,184,38,196,45,150,25,210,52,212,53,142,20,132,12,168,30,208,51,430,102,149,19,323,23,367,24,154,88,156,89,158,90,360,67,370,79,380,80,162,27,182,37,194,44,166,29,180,36,134,14,170,31,192,43,428,101,177,28,426,100,333,34,346,70,382,73,178,35,190,42,136,15,204,49,424,99,28,48,17,0,141,11,327,17,423,98,330,62,433,106,186,39,198,46] 103
  ],e9 [146,107] 109⟩
lemma cxw:N5.check=true:=XJ
abbrev Kz:qd:= ⟨⟨43,1114,[[0,0,0],[0,0,2],[0,0,4],[0,4,0],[0,4,2],[0,4,4],[0,5,0],[1,1,1],[1,3,1],[1,5,0],[2,2,0],[2,2,2],[2,3,1],[2,4,0],[2,4,2],[3,1,3],[3,3,3],[4,0,0],[4,0,4],[4,2,0],[4,2,4],[4,4,0],[4,4,4],[5,0,5],[5,5,5]],1880⟩,2,2,
  (XU 56 (XU 28 (XU 14 (XU 7 (XU 3 (XU 1 (XK [5,11,25,31]) (XU 2 (XK [15,49]) (XK [21]))) (XU 5 (XU 4 (XK [27]) (XK [4,65,67,69,71,73,75])) (XU 6 (XK [70,431]) (XK [72,389])))) (XU 10 (XU 8 (XK [74,391]) (XU 9 (XK [80,355]) (XK [80,385]))) (XU 12 (XU 11 (XK [80,433]) (XK [10,101,103,105,107,109,111])) (XU 13 (XK [100,389]) (XK [102,423]))))) (XU 21 (XU 17 (XU 15 (XK [104,403]) (XU 16 (XK [106,407]) (XK [108,359]))) (XU 19 (XU 18 (XK [110,411]) (XK [14,125,127,129,131,133,135])) (XU 20 (XK [124,391]) (XK [126,413])))) (XU 24 (XU 22 (XK [128,405]) (XU 23 (XK [130,357]) (XK [132,411]))) (XU 26 (XU 25 (XK [134,361]) (XK [20,161,163,165,167,169,171])) (XU 27 (XK [160,391]) (XK [166,365])))))) (XU 42 (XU 35 (XU 31 (XU 29 (XK [166,409]) (XU 30 (XK [166,417]) (XK [168,411]))) (XU 33 (XU 32 (XK [24,185,187,189,191,193,195]) (XK [190,431])) (XU 34 (XK [192,403]) (XK [26,197,199,201,203,205,207])))) (XU 38 (XU 36 (XK [196,413]) (XU 37 (XK [198,395]) (XK [200,423]))) (XU 40 (XU 39 (XK [202,371]) (XK [202,425])) (XU 41 (XK [204,407]) (XK [206,375]))))) (XU 49 (XU 45 (XU 43 (XK [206,429]) (XU 44 (XK [30,221,223,225,227,229,231]) (XK [220,389]))) (XU 47 (XU 46 (XK [222,423]) (XK [224,403])) (XU 48 (XK [226,407]) (XK [228,373])))) (XU 52 (XU 50 (XK [230,411]) (XU 51 (XK [234,425]) (XK [238,395]))) (XU 54 (XU 53 (XK [240,377]) (XK [242,379])) (XU 55 (XK [244,387]) (XK [246,395]))))))) (XU 84 (XU 70 (XU 63 (XU 59 (XU 57 (XK [252,407]) (XU 58 (XK [254,379]) (XK [48,329,331,333,335,337,339]))) (XU 61 (XU 60 (XK [328,361]) (XK [330,429])) (XU 62 (XK [332,435]) (XK [334,379])))) (XU 66 (XU 64 (XK [336,381]) (XU 65 (XK [338,391]) (XK [354,356,358,364]))) (XU 68 (XU 67 (XK [354,358,360,370]) (XK [354,364,370,372])) (XU 69 (XK [416,424,430,432]) (XK [354,406]))))) (XU 77 (XU 73 (XU 71 (XK [354,410]) (XU 72 (XK [364,402]) (XK [364,404]))) (XU 75 (XU 74 (XK [370,388]) (XK [376,384])) (XU 76 (XK [380,384]) (XK [364,434])))) (XU 80 (XU 78 (XK [370,428]) (XU 79 (XK [374,424]) (XK [378,432]))) (XU 82 (XU 81 (XK [386,428]) (XK [390,432])) (XU 83 (XK [394,432]) (XK [408,412])))))) (XU 98 (XU 91 (XU 87 (XU 85 (XK [408,422]) (XU 86 (XK [64,166]) (XK [66,166]))) (XU 89 (XU 88 (XK [68,166]) (XK [80,162])) (XU 90 (XK [80,170]) (XK [80,232])))) (XU 94 (XU 92 (XK [166,184]) (XU 93 (XK [166,186]) (XK [166,188]))) (XU 96 (XU 95 (XK [166,194]) (XK [164,234])) (XU 97 (XK [166,236]) (XK [164,244]))))) (XU 105 (XU 101 (XU 99 (XK [164,250]) (XU 100 (XK [166,248]) (XK [80,447]))) (XU 103 (XU 102 (XK [166,461]) (XK [478,233,245])) (XU 104 (XK [480,235,247]) (XK [482,237,249])))) (XU 108 (XU 106 (XK [484,239,251]) (XU 107 (XK [486,241,253]) (XK [488,243,255]))) (XU 110 (XU 109 (XK [479,481,485,487,489,446]) (XK [479,481,483,487,489,460])) (XU 111 (XK [166,478]) (XK [166])))))))),110,[
    e9 [27,3,355,8,385,9,433,10,232,90,365,27,409,28,417,29,64,85,66,86,68,87,184,91,186,92,188,93,194,94,245,102,406,69,410,70,380,75,378,79,390,81,394,82,402,71,404,72,434,76,412,83,422,84,387,54,106,15,204,40,226,47,110,17,132,23,230,49,336,63,334,62,74,7,124,19,338,64,198,36,104,14,192,33,224,46,128,21,332,61,126,20,196,35,102,13,200,37,222,45,428,80,206,42,330,60,203,34,371,38,425,39,372,67,388,73,430,68,228,48,72,6,100,12,220,44,70,5,190,32,30,43,4,4,24,31,11,0,109,11,359,16,356,65,360,66,130,22,134,24,328,59,14,18,48,58] 1,
    e9 [27,3,355,8,385,9,433,10,365,27,409,28,417,29,64,85,66,86,68,87,184,91,186,92,188,93,194,94,236,96,248,99,461,101,478,110,406,69,410,70,376,74,380,75,378,79,390,81,394,82,402,71,404,72,434,76,412,83,422,84,482,104,106,15,204,40,226,47,252,56,110,17,132,23,230,49,240,52,336,63,242,53,254,57,334,62,74,7,124,19,338,64,198,36,246,55,104,14,192,33,224,46,128,21,332,61,126,20,196,35,102,13,200,37,222,45,486,106,488,107,481,109,235,103,425,50,430,68,374,78,70,5,190,32,206,41,24,31,203,34,371,38,372,67,388,73,428,77,228,48,72,6,100,12,220,44,330,60,30,43,4,4,11,0,109,11,359,16,356,65,360,66,130,22,134,24,328,59,14,18,48,58] 1
  ],e9 [21,2,166,111,355,8,385,9,433,10,162,88,170,89,232,90,447,100,406,69,410,70,376,74,378,79,390,81,394,82,252,56,168,30,240,52,242,53,254,57,160,26,238,51,246,55,486,106,165,25,488,107,234,95,244,97,250,98,480,103,478,102,484,105] 108⟩
lemma cxx:Kz.check=true:=XJ
abbrev N6:qd:= ⟨⟨43,1144,[[0,0,0],[0,0,4],[0,4,0],[0,4,2],[0,4,4],[0,5,0],[1,1,1],[1,1,2],[1,3,1],[1,5,0],[2,2,1],[2,2,2],[2,3,1],[2,4,0],[2,4,2],[3,1,3],[3,3,3],[4,0,0],[4,0,4],[4,2,4],[4,4,0],[4,4,4],[5,0,5],[5,5,5]],1880⟩,1,2,
  (XU 54 (XU 27 (XU 13 (XU 6 (XU 3 (XU 1 (XK [21]) (XU 2 (XK [27]) (XK [66,341]))) (XU 4 (XK [66,371]) (XU 5 (XK [66,419]) (XK [74,375])))) (XU 9 (XU 7 (XK [78,389]) (XU 8 (XK [84,397]) (XK [86,375]))) (XU 11 (XU 10 (XK [90,389]) (XK [96,397])) (XU 12 (XK [102,389]) (XK [108,397]))))) (XU 20 (XU 16 (XU 14 (XK [122,399]) (XU 15 (XK [126,409]) (XK [132,385]))) (XU 18 (XU 17 (XK [134,339]) (XK [138,349])) (XU 19 (XK [144,421]) (XK [20,159,161,163,165,167,169])))) (XU 23 (XU 21 (XK [158,377]) (XU 22 (XK [164,351]) (XK [164,395]))) (XU 25 (XU 24 (XK [164,403]) (XK [166,397])) (XU 26 (XK [170,399]) (XK [180,391])))))) (XU 40 (XU 33 (XU 30 (XU 28 (XK [26,195,197,199,201,203,205]) (XU 29 (XK [194,399]) (XK [196,381]))) (XU 31 (XK [198,409]) (XU 32 (XK [200,357]) (XK [202,393])))) (XU 36 (XU 34 (XK [204,361]) (XU 35 (XK [206,375]) (XK [210,389]))) (XU 38 (XU 37 (XK [216,397]) (XK [218,375])) (XU 39 (XK [222,389]) (XK [228,397]))))) (XU 47 (XU 43 (XU 41 (XK [236,381]) (XU 42 (XK [238,363]) (XK [240,365]))) (XU 45 (XU 44 (XK [244,381]) (XK [250,393])) (XU 46 (XK [252,365]) (XK [278,405])))) (XU 50 (XU 48 (XK [282,359]) (XU 49 (XK [288,367]) (XK [290,375]))) (XU 52 (XU 51 (XK [294,389]) (XK [300,397])) (XU 53 (XK [306,389]) (XK [312,397]))))))) (XU 81 (XU 67 (XU 60 (XU 57 (XU 55 (XK [340,350,356,358]) (XU 56 (XK [338,394]) (XK [340,392]))) (XU 58 (XK [340,396]) (XU 59 (XK [348,394]) (XK [350,388])))) (XU 63 (XU 61 (XK [350,390]) (XU 62 (XK [356,374]) (XK [360,374]))) (XU 65 (XU 64 (XK [362,370]) (XK [366,370])) (XU 66 (XK [350,420]) (XK [364,418]))))) (XU 74 (XU 70 (XU 68 (XK [376,418]) (XU 69 (XK [380,418]) (XK [384,402]))) (XU 72 (XU 71 (XK [394,398]) (XK [394,404])) (XU 73 (XK [394,408]) (XK [66,160])))) (XU 77 (XU 75 (XK [66,168]) (XU 76 (XK [66,230]) (XK [98,164]))) (XU 79 (XU 78 (XK [164,174]) (XK [164,182])) (XU 80 (XK [164,186]) (XK [164,192])))))) (XU 95 (XU 88 (XU 84 (XU 82 (XK [162,232]) (XU 83 (XK [164,234]) (XK [162,242]))) (XU 86 (XU 85 (XK [162,248]) (XK [164,302])) (XU 87 (XK [204,282]) (XK [66,433])))) (XU 91 (XU 89 (XK [464,231,243]) (XU 90 (XK [466,233,245]) (XK [470,237,249]))) (XU 93 (XU 92 (XK [472,239,251]) (XK [474,241,253])) (XU 94 (XK [465,467,471,473,475,432]) (XK [512,123,135,231]))))) (XU 102 (XU 98 (XU 96 (XK [516,127,139,235]) (XU 97 (XK [522,133,145,241]) (XK [524,171,183,279]))) (XU 100 (XU 99 (XK [528,175,187,283]) (XK [534,181,193,289])) (XU 101 (XK [548,75,87,99,207,219,291,303]) (XK [552,79,91,103,211,223,295,307])))) (XU 105 (XU 103 (XK [558,85,97,109,217,229,301,313]) (XU 104 (XK [164,567]) (XK [513,517,523,525,529,535,549,553,559,566]))) (XU 107 (XU 106 (XK [394,350,164,360]) (XK [394,350,164])) (XU 108 (XK [394,350]) (XK [394])))))))),105,[
    e9 [27,1,341,2,371,3,419,4,230,75,338,55,348,58,398,70,404,71,408,72,388,59,390,60,420,65,403,23,98,76,174,77,182,78,186,79,192,80,234,82,302,85,567,103,374,62,392,56,396,57,366,64,364,66,380,68,134,16,138,17,122,13,170,25,194,28,278,46,126,14,198,30,78,6,90,9,102,11,210,35,222,38,294,50,306,52,180,26,144,18,384,69,524,97,516,95,74,5,86,8,206,34,218,37,290,49,202,32,84,7,96,10,108,12,216,36,228,39,300,51,312,53,288,48,240,42,196,29,512,94,552,101,534,99,132,15,548,100,558,102,522,96,529,104,283,98,359,47,204,86,356,54,201,27] 31,
    e9 [27,1,341,2,371,3,419,4,230,75,338,55,348,58,398,70,404,71,408,72,360,105,388,59,390,60,420,65,403,23,98,76,174,77,182,78,186,79,192,80,234,82,302,85,567,103,392,56,396,57,366,64,364,66,380,68,134,16,138,17,122,13,170,25,194,28,278,46,126,14,198,30,204,33,78,6,90,9,102,11,210,35,222,38,294,50,306,52,180,26,144,18,384,69,524,97,516,95,202,32,84,7,96,10,108,12,216,36,228,39,300,51,312,53,288,48,240,42,196,29,512,94,201,27,552,101,534,99,132,15,558,102,522,96,357,31,358,54,374,61,282,47,74,5,86,8,206,34,218,37,290,49,528,98,548,100] 104,
    e9 [21,0,341,2,371,3,419,4,160,73,168,74,230,75,433,87,164,106,392,56,396,57,362,63,364,66,376,67,380,68,250,44,166,24,238,41,240,42,252,45,158,20,236,40,244,43,472,91,163,19,474,92,232,81,242,83,248,84,466,89,464,88,470,90] 93,
    e9 [21,0,341,2,371,3,419,4,160,73,168,74,230,75,433,87,350,107,392,56,396,57,362,63,364,66,376,67,380,68,164,21,250,44,166,24,238,41,240,42,252,45,158,20,236,40,244,43,163,19,472,91,474,92,232,81,242,83,248,84,466,89,464,88,470,90] 93
  ],e9 [21,0,394,108,341,2,371,3,419,4,160,73,168,74,230,75,433,87,164,22,392,56,396,57,362,63,364,66,376,67,380,68,250,44,166,24,238,41,240,42,252,45,158,20,236,40,244,43,472,91,163,19,474,92,232,81,242,83,248,84,466,89,464,88,470,90] 93⟩
lemma cxy:N6.check=true:=XJ
abbrev EW:qd:= ⟨⟨1112,43,[[0,0,0],[0,0,4],[0,4,0],[0,4,4],[0,5,5],[1,1,1],[1,3,3],[2,2,2],[2,4,4],[3,1,1],[3,2,1],[3,3,3],[4,0,0],[4,0,2],[4,0,4],[4,2,0],[4,2,2],[4,4,0],[4,4,4],[5,0,0],[5,1,0],[5,5,5]],1880⟩,1,2,
  (XU 91 (XU 45 (XU 22 (XU 11 (XU 5 (XU 2 (XU 1 (XK [11,41]) (XK [15,21])) (XU 3 (XK [43]) (XU 4 (XK [23]) (XK [54,347])))) (XU 8 (XU 6 (XK [56,319]) (XU 7 (XK [62,313]) (XK [62,343]))) (XU 9 (XK [62,391]) (XU 10 (XK [68,399]) (XK [78,377]))))) (XU 16 (XU 13 (XU 12 (XK [80,369]) (XK [92,369])) (XU 14 (XK [10,95,97,99,101,103,105]) (XU 15 (XK [98,393]) (XK [100,367])))) (XU 19 (XU 17 (XK [102,369]) (XU 18 (XK [104,319]) (XK [106,341]))) (XU 20 (XK [110,351]) (XU 21 (XK [112,323]) (XK [114,325])))))) (XU 33 (XU 27 (XU 24 (XU 23 (XK [114,355]) (XK [116,327])) (XU 25 (XK [116,357]) (XU 26 (XK [14,119,121,123,125,127,129]) (XK [120,383])))) (XU 30 (XU 28 (XK [124,323]) (XU 29 (XK [126,365]) (XK [128,367]))) (XU 31 (XK [136,359]) (XU 32 (XK [138,331]) (XK [140,363]))))) (XU 39 (XU 36 (XU 34 (XK [142,347]) (XU 35 (XK [146,361]) (XK [148,365]))) (XU 37 (XK [150,331]) (XU 38 (XK [152,369]) (XK [20,155,157,159,161,163,165])))) (XU 42 (XU 40 (XK [156,323]) (XU 41 (XK [158,351]) (XK [160,383]))) (XU 43 (XK [162,335]) (XU 44 (XK [164,357]) (XK [164,387]))))))) (XU 68 (XU 56 (XU 50 (XU 47 (XU 46 (XK [22,167,169,171,173,175,177]) (XK [166,371])) (XU 48 (XK [168,323]) (XU 49 (XK [170,381]) (XK [172,359])))) (XU 53 (XU 51 (XK [174,335]) (XU 52 (XK [176,363]) (XK [180,323]))) (XU 54 (XK [186,365]) (XU 55 (XK [188,367]) (XK [190,317]))))) (XU 62 (XU 59 (XU 57 (XK [194,331]) (XU 58 (XK [196,335]) (XK [198,347]))) (XU 60 (XK [200,339]) (XU 61 (XK [202,317]) (XK [206,331])))) (XU 65 (XU 63 (XK [208,335]) (XU 64 (XK [210,347]) (XK [212,339]))) (XU 66 (XK [218,331]) (XU 67 (XK [220,335]) (XK [224,339])))))) (XU 79 (XU 73 (XU 70 (XU 69 (XK [226,317]) (XK [230,331])) (XU 71 (XK [232,335]) (XU 72 (XK [234,377]) (XK [236,339])))) (XU 76 (XU 74 (XK [238,317]) (XU 75 (XK [242,331]) (XK [244,335]))) (XU 77 (XK [248,339]) (XU 78 (XK [250,317]) (XK [254,331]))))) (XU 85 (XU 82 (XU 80 (XK [256,365]) (XU 81 (XK [258,377]) (XK [260,369]))) (XU 83 (XK [266,331]) (XU 84 (XK [268,365]) (XK [272,369])))) (XU 88 (XU 86 (XK [40,275,277,279,281,283,285]) (XU 87 (XK [274,319]) (XK [276,341]))) (XU 89 (XK [278,333]) (XU 90 (XK [280,345]) (XK [282,339])))))))) (XU 137 (XU 114 (XU 102 (XU 96 (XU 93 (XU 92 (XK [284,349]) (XK [42,287,289,291,293,295,297])) (XU 94 (XK [286,319]) (XU 95 (XK [290,333]) (XK [290,351])))) (XU 99 (XU 97 (XK [292,337]) (XU 98 (XK [292,353]) (XK [292,375]))) (XU 100 (XK [294,339]) (XU 101 (XK [306,369]) (XK [342,344,346,352]))))) (XU 108 (XU 105 (XU 103 (XK [342,350,354,356]) (XU 104 (XK [342,352,358,360]) (XK [342,350,354,362]))) (XU 106 (XK [348,352,356,362]) (XU 107 (XK [312,364]) (XK [312,368])))) (XU 111 (XU 109 (XK [316,362]) (XU 110 (XK [324,348]) (XK [324,358]))) (XU 112 (XK [330,352]) (XU 113 (XK [332,346]) (XK [334,342])))))) (XU 125 (XU 119 (XU 116 (XU 115 (XK [336,340]) (XK [336,350])) (XU 117 (XK [338,342]) (XU 118 (XK [312,398]) (XK [318,390])))) (XU 122 (XU 120 (XK [322,390]) (XU 121 (XK [326,374]) (XK [332,376]))) (XU 123 (XK [332,382]) (XU 124 (XK [336,370]) (XK [336,380]))))) (XU 131 (XU 128 (XU 126 (XK [352,392]) (XU 127 (XK [358,386]) (XK [362,382]))) (XU 129 (XK [366,390]) (XU 130 (XK [62,118]) (XK [62,154])))) (XU 134 (XU 132 (XK [62,288]) (XU 133 (XK [62,296]) (XK [66,290]))) (XU 135 (XK [90,290]) (XU 136 (XK [94,176]) (XK [122,292]))))))) (XU 160 (XU 148 (XU 142 (XU 139 (XU 138 (XK [130,292]) (XK [134,292])) (XU 140 (XK [138,290]) (XU 141 (XK [140,292]) (XK [150,290])))) (XU 145 (XU 143 (XK [166,308]) (XU 144 (XK [178,290]) (XK [182,292]))) (XU 146 (XK [184,290]) (XU 147 (XK [214,292]) (XK [222,290]))))) (XU 154 (XU 151 (XU 149 (XK [246,290]) (XU 150 (XK [262,292]) (XK [270,290]))) (XU 152 (XK [55,67,79,91,103,115,127,139,151,163,175,187,199,211,223,235,247,259,271,283,295,307]) (XU 153 (XK [57,69,81,93,105,117,129,141,153,165,177,189,201,213,225,237,249,261,273,285,297,309]) (XK [96,403])))) (XU 157 (XU 155 (XK [62,405]) (XU 156 (XK [412,107,119]) (XK [416,111,123]))) (XU 158 (XK [418,113,125]) (XU 159 (XK [420,115,127]) (XK [422,117,129])))))) (XU 171 (XU 165 (XU 162 (XU 161 (XK [424,131,143]) (XK [428,135,147])) (XU 163 (XK [430,137,149]) (XU 164 (XK [432,139,151]) (XK [434,141,153])))) (XU 168 (XU 166 (XK [436,155,167,179]) (XU 167 (XK [438,157,169,181]) (XK [440,159,171,183]))) (XU 169 (XK [442,161,173,185]) (XU 170 (XK [444,163,175,187]) (XK [446,165,177,189]))))) (XU 177 (XU 174 (XU 172 (XK [448,191,203,215,227,239,251,263]) (XU 173 (XK [452,195,207,219,231,243,255,267]) (XK [454,197,209,221,233,245,257,269]))) (XU 175 (XK [458,201,213,225,237,249,261,273]) (XU 176 (XK [292,467]) (XK [437,439,443,445,447,404])))) (XU 180 (XU 178 (XK [413,417,419,423,449,453,455,459,402]) (XU 179 (XK [417,421,423,429,433,435,441,445,447,466]) (XK [413,419,423,425,431,435,449,455,459,404]))) (XU 181 (XK [290]) (XU 182 (XK [291,172]) (XK [291]))))))))),180,[
    e9 [313,6,343,7,391,8,154,130,296,132,405,154,333,94,351,95,66,133,90,134,138,139,150,141,178,143,184,145,222,147,246,148,270,150,364,106,368,107,398,117,334,113,338,116,318,118,322,119,366,128,346,112,376,121,382,122,126,28,186,53,80,11,92,12,102,16,152,37,260,81,272,84,306,100,68,9,162,42,174,50,200,59,212,64,224,67,236,72,248,76,282,90,294,99,56,5,104,17,156,39,168,47,180,52,128,29,188,54,54,4,198,58,210,63,78,10,234,71,258,80,160,41,115,151,444,169,438,166,325,21,355,22,348,109,358,110,356,102,362,104,284,91,172,49,116,24,164,43,140,32,176,51,309,152,442,168,446,170,166,142,437,176] 165,
    e9 [43,2,313,6,343,7,391,8,118,129,154,130,288,131,296,132,359,49,364,106,368,107,334,113,338,116,318,118,322,119,366,128,324,110,386,126,126,28,186,53,152,37,162,42,174,50,294,99,286,93,124,27,156,39,128,29,188,54,114,21,164,44,420,158,444,169,293,92,337,96,353,97,375,98,122,136,134,138,140,140,182,144,467,175,350,115,380,124,360,103,330,111,326,120,434,164,110,19,158,40,170,48,146,34,138,31,150,36,116,23,416,156,440,167,428,161,432,163,422,159,447,178,177,170,363,51,382,127,120,26,160,41,14,25,20,38] 1,
    e9 [43,2,23,3,313,6,343,7,391,8,118,129,154,130,288,131,296,132,405,154,172,181,364,106,368,107,334,113,338,116,318,118,322,119,366,128,126,28,148,35,256,79,268,83,102,16,152,37,260,81,272,84,162,42,174,50,196,57,208,62,220,66,232,70,244,75,200,59,212,64,224,67,236,72,248,76,282,90,294,99,104,17,274,86,286,93,112,20,124,27,156,39,168,47,100,15,128,29,454,173,458,174,293,92,418,157,337,96,353,97,375,98,122,136,130,137,140,140,214,146,262,149,340,114,350,115,370,123,380,124,330,111,392,125,326,120,434,164,106,18,276,87,110,19,158,40,166,46,170,48,194,56,206,61,218,65,230,69,242,74,254,78,266,82,98,14,116,23,412,155,416,156,177,45,452,172,422,159,363,51,94,135,316,108,382,127,190,55,202,60,226,68,238,73,250,77,120,26,160,41,448,171,14,25,402,177,21,1,96,153,165,38,10,13,357,43,387,44,41,0,348,105,358,126,284,91,136,30,430,162,425,179,143,160,347,33,344,101,332,112,280,89,278,88] 85
  ],e9 [290,180] 182⟩
lemma cxz:EW.check=true:=XJ
end aY
end
section
namespace bF.Recursive.abr
private def Ak:List (dH plan):=dH.rows plan 40 0x88a205a018039a01003976130612c91345112a15ad029900a73029880a61029800a60502810c0043a80cca033a00cc4033080cc0033018340471011c004680118080a0131804e20130004ca0039000d40031000d0003
private lemma D9:Ak.all dH.ok=true:=XJ
private def yJ:List (dH plan):=dH.rows plan 40 0x426d62135b109a5884cec426562131b10985c00d5a4002b540b12a0162550244a80489440712a00a2520144a6018944031280062520004a40ff07424287b46946b06906ac68c66c62c60c6a868868466462460461001690c8
private lemma Da:yJ.all dH.ok=true:=XJ
private def yT:List (dH plan):=dH.rows plan 40 0xe105dec82ed76175b20ba5d85cec82e564171b20b85905bec82dd6416db20b65905aec82d564169b20b459059ec82cd60cd0a0dc8506d828362140b489fdf04feec27f7013fb609fda04fecc27f6013fb109f5884f6c42796213bb109d5884e6c427162137b
private lemma Db:yT.all dH.ok=true:=XJ
def vF:tL plan:=
  ⟨.anchor ⟨0,by decide⟩ 2,Ak ++ yJ ++ yT,9,0xc900001921e00001922f000a8002900090000064800013f0f000623c⟩
lemma vH:vF.Fj=true:=by
  change (Ak ++ yJ ++ yT).all dH.ok=true
  simp only [Z7,Z4,D9,Da,Db]
lemma xW:vF.Jp=true:=XJ
end bF.Recursive.abr
end
section
open MeasureTheory Filter
open bY eD dD eW d5
open jG BK Kr Gz Dt
open d6 (mapped Ee yW)
namespace qu
def aeD (c:Col):Nat:=([44790,44785,37820,37640,32240,5935]:List Nat)[c.val]?.getD 0
lemma eAl (d:Col) :
    yW (aeD d)=true∧mapped 5905 (aeD d)=5905∧
    mapped cross (aeD d)=cross∧Ee (aeD d) d=0∧
    ∀ i j:Col,
      (Ci (Ee (aeD d) i).val == Ci (Ee (aeD d) j).val) =
        (Ci i.val == Ci j.val):=by
  revert d
  decide +kernel
lemma dS0 (a b:Col) (h:adjacent cross a b=true) :
    (Ci a.val == Ci b.val)=false:=by
  revert a b
  decide +kernel
lemma enA {ν:Measure (Profile 3)} {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT ν s rE true p) {u v:Nat}
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    (bu:kT u cross) (bv:kT v cross) :
    ∃ d:Col,(fun _=>d)∈support p:=by
  obtain ⟨q,hq,h02⟩ :=entry.agree
  have h0:=entry.grid q hq
  have h12:jW rE 1 2 q=true:=
    (b2Q q h0.2).trans h02
  have e₀:q 0=q 2:=by
    by_contra hh
    have had:=h0.1.2.1.resolve_left hh
    rw [hu] at had
    rw [← bF.a18] at had
    have he:=dS0 (q 0) (q 2)
      (by rw [← bF.a18]; exact bx6 bu had)
    simp only [jW,R5,he] at h02
    contradiction
  have e₁:q 1=q 2:=by
    by_contra hh
    have had:=h0.1.2.2.resolve_left hh
    rw [hv] at had
    rw [← bF.a18] at had
    have he:=dS0 (q 1) (q 2)
      (by rw [← bF.a18]; exact bx6 bv had)
    simp only [jW,R5,he] at h12
    contradiction
  refine ⟨q 2,?_⟩
  have hq' :q=fun _=>q 2:=by
    funext i
    fin_cases i
    · exact e₀
    · exact e₁
    · rfl
  exact hq' ▸ hq
lemma ai5 {ε: ℝ} {μ:Dist} (laws:Laws ε μ)
    (hc:iE μ kC)
    {s:Finset (Words 2)} {p:Profile 3}
    (entry:gT (c7 μ 3) s rE true p)
    {u v:Nat} (hm:b9 s 0 1=5905)
    (hu:b9 (support p) 0 2=u) (hv:b9 (support p) 1 2=v)
    (hcu:u∈kC) (hcv:v∈kC)
    (bu:kT u cross) (bv:kT v cross)
    {f:bF.Gh} (checked : ∀ c∈f, ∃ r:Tagged,r.checked c=true)
    (replay : ∀ w:Nat→Bool,bF.Sat w f→False):False:=by
  obtain ⟨d,hd⟩ :=enA entry hu hv bu bv
  obtain ⟨ht,hm5905,hcross,hzero,hcut⟩ :=eAl d
  let e:=axn (aeD d) ht
  have he : ∀ i,e i=Ee (aeD d) i:=NR (aeD d) ht
  have hpres:DU e rE rE:=by
    intro i j
    simp only [R5,he]
    exact hcut i j
  have hbu:u< 32768:=hu ▸ gJ (support p) 0 2
  have hbv:v< 32768:=hv ▸ gJ (support p) 1 2
  have hrm:=pZ he (show 5905< 32768 by decide)
  have hru:=pZ he hbu
  have hrv:=pZ he hbv
  have hrc:=pZ he (show cross< 32768 by decide)
  rw [hm5905] at hrm
  rw [hcross] at hrc
  obtain ⟨laws',p',hp',hs',hm',hu',hv'⟩ :=
    Xm laws e hpres false entry hm hu hv hrm hru hrv
      (by decide) (zK he u) (zK he v)
  have hp0: (fun _=>(0:Col))∈support p' :=by
    have ht:=(a8Q e (rotate false) p _).mpr ⟨fun _=>d,hd,rfl⟩
    rw [hs']
    have he0:aLQ e (rotate false) (fun _:Fin 3=>d)=fun _=>(0:Col):=
      funext fun _=>(he d).trans hzero
    exact he0 ▸ ht
  have huCap:=Jv ht hbu hcu
  have hvCap:=Jv ht hbv hcv
  have hc' :iE (l6 e μ) kC:=alj he hc
  exact aGF laws' hc' hp' hm' hu' hv' huCap hvCap
    (avL hru hrc (zK he u) bu)
    (avL hrv hrc (zK he v) bv) checked replay hp0
end qu
end
section

end
section
namespace gX.lO
private lemma dhG:i9 (qL[0]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhH:i9 (qL[1]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhI:i9 (qL[2]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhJ:i9 (qL[3]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhK:i9 (qL[4]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhL:i9 (qL[5]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhM:i9 (qL[6]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhN:i9 (qL[7]?.getD ⟨[],0,[]⟩)=true:=XJ
lemma dRh:qL.all i9=true:=by
  have listing:qL =
      [(qL[0]?.getD ⟨[],0,[]⟩),
       (qL[1]?.getD ⟨[],0,[]⟩),
       (qL[2]?.getD ⟨[],0,[]⟩),
       (qL[3]?.getD ⟨[],0,[]⟩),
       (qL[4]?.getD ⟨[],0,[]⟩),
       (qL[5]?.getD ⟨[],0,[]⟩),
       (qL[6]?.getD ⟨[],0,[]⟩),
       (qL[7]?.getD ⟨[],0,[]⟩)]:=rfl
  rw [listing]
  simp only [Z5,Z6,dhG,dhH,dhI,dhJ,dhK,dhL,dhM,dhN,Z4]
private lemma dhO:i9 (qM[0]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhP:i9 (qM[1]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhQ:i9 (qM[2]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhR:i9 (qM[3]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhS:i9 (qM[4]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhT:i9 (qM[5]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhU:i9 (qM[6]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhV:i9 (qM[7]?.getD ⟨[],0,[]⟩)=true:=XJ
lemma dRi:qM.all i9=true:=by
  have listing:qM =
      [(qM[0]?.getD ⟨[],0,[]⟩),
       (qM[1]?.getD ⟨[],0,[]⟩),
       (qM[2]?.getD ⟨[],0,[]⟩),
       (qM[3]?.getD ⟨[],0,[]⟩),
       (qM[4]?.getD ⟨[],0,[]⟩),
       (qM[5]?.getD ⟨[],0,[]⟩),
       (qM[6]?.getD ⟨[],0,[]⟩),
       (qM[7]?.getD ⟨[],0,[]⟩)]:=rfl
  rw [listing]
  simp only [Z5,Z6,dhO,dhP,dhQ,dhR,dhS,dhT,dhU,dhV,Z4]
private lemma dhW:i9 (qN[0]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhX:i9 (qN[1]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhY:i9 (qN[2]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dhZ:i9 (qN[3]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma di0:i9 (qN[4]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma di1:i9 (qN[5]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma di2:i9 (qN[6]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma di3:i9 (qN[7]?.getD ⟨[],0,[]⟩)=true:=XJ
lemma dRj:qN.all i9=true:=by
  have listing:qN =
      [(qN[0]?.getD ⟨[],0,[]⟩),
       (qN[1]?.getD ⟨[],0,[]⟩),
       (qN[2]?.getD ⟨[],0,[]⟩),
       (qN[3]?.getD ⟨[],0,[]⟩),
       (qN[4]?.getD ⟨[],0,[]⟩),
       (qN[5]?.getD ⟨[],0,[]⟩),
       (qN[6]?.getD ⟨[],0,[]⟩),
       (qN[7]?.getD ⟨[],0,[]⟩)]:=rfl
  rw [listing]
  simp only [Z5,Z6,dhW,dhX,dhY,dhZ,di0,di1,di2,di3,Z4]
end gX.lO
end
section

end
section
namespace gX.lO
private lemma di4:i9 (qO[0]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma di5:i9 (qO[1]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma di6:i9 (qO[2]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma di7:i9 (qO[3]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma di8:i9 (qO[4]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma di9:i9 (qO[5]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dia:i9 (qO[6]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dib:i9 (qO[7]?.getD ⟨[],0,[]⟩)=true:=XJ
lemma dRk:qO.all i9=true:=by
  have listing:qO =
      [(qO[0]?.getD ⟨[],0,[]⟩),
       (qO[1]?.getD ⟨[],0,[]⟩),
       (qO[2]?.getD ⟨[],0,[]⟩),
       (qO[3]?.getD ⟨[],0,[]⟩),
       (qO[4]?.getD ⟨[],0,[]⟩),
       (qO[5]?.getD ⟨[],0,[]⟩),
       (qO[6]?.getD ⟨[],0,[]⟩),
       (qO[7]?.getD ⟨[],0,[]⟩)]:=rfl
  rw [listing]
  simp only [Z5,Z6,di4,di5,di6,di7,di8,di9,dia,dib,Z4]
private lemma dic:i9 (qP[0]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dii:i9 (qP[1]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dil:i9 (qP[2]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma din:i9 (qP[3]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dio:i9 (qP[4]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dip:i9 (qP[5]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diq:i9 (qP[6]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dit:i9 (qP[7]?.getD ⟨[],0,[]⟩)=true:=XJ
lemma dRl:qP.all i9=true:=by
  have listing:qP =
      [(qP[0]?.getD ⟨[],0,[]⟩),
       (qP[1]?.getD ⟨[],0,[]⟩),
       (qP[2]?.getD ⟨[],0,[]⟩),
       (qP[3]?.getD ⟨[],0,[]⟩),
       (qP[4]?.getD ⟨[],0,[]⟩),
       (qP[5]?.getD ⟨[],0,[]⟩),
       (qP[6]?.getD ⟨[],0,[]⟩),
       (qP[7]?.getD ⟨[],0,[]⟩)]:=rfl
  rw [listing]
  simp only [Z5,Z6,dic,dii,dil,din,dio,dip,diq,dit,Z4]
private lemma diu:i9 (qQ[0]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diw:i9 (qQ[1]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dix:i9 (qQ[2]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diy:i9 (qQ[3]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diz:i9 (qQ[4]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diA:i9 (qQ[5]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diB:i9 (qQ[6]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diC:i9 (qQ[7]?.getD ⟨[],0,[]⟩)=true:=XJ
lemma dRm:qQ.all i9=true:=by
  have listing:qQ =
      [(qQ[0]?.getD ⟨[],0,[]⟩),
       (qQ[1]?.getD ⟨[],0,[]⟩),
       (qQ[2]?.getD ⟨[],0,[]⟩),
       (qQ[3]?.getD ⟨[],0,[]⟩),
       (qQ[4]?.getD ⟨[],0,[]⟩),
       (qQ[5]?.getD ⟨[],0,[]⟩),
       (qQ[6]?.getD ⟨[],0,[]⟩),
       (qQ[7]?.getD ⟨[],0,[]⟩)]:=rfl
  rw [listing]
  simp only [Z5,Z6,diu,diw,dix,diy,diz,diA,diB,diC,Z4]
end gX.lO
end
section
namespace gX.lO
private lemma diD:i9 (qU[0]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diE:i9 (qU[1]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diF:i9 (qU[2]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diG:i9 (qU[3]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diH:i9 (qU[4]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diI:i9 (qU[5]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diJ:i9 (qU[6]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diK:i9 (qU[7]?.getD ⟨[],0,[]⟩)=true:=XJ
lemma dRn:qU.all i9=true:=by
  have listing:qU =
      [(qU[0]?.getD ⟨[],0,[]⟩),
       (qU[1]?.getD ⟨[],0,[]⟩),
       (qU[2]?.getD ⟨[],0,[]⟩),
       (qU[3]?.getD ⟨[],0,[]⟩),
       (qU[4]?.getD ⟨[],0,[]⟩),
       (qU[5]?.getD ⟨[],0,[]⟩),
       (qU[6]?.getD ⟨[],0,[]⟩),
       (qU[7]?.getD ⟨[],0,[]⟩)]:=rfl
  rw [listing]
  simp only [Z5,Z6,diD,diE,diF,diG,diH,diI,diJ,diK,Z4]
private lemma diL:i9 (qV[0]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diM:i9 (qV[1]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diN:i9 (qV[2]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diO:i9 (qV[3]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diP:i9 (qV[4]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diQ:i9 (qV[5]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diR:i9 (qV[6]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diS:i9 (qV[7]?.getD ⟨[],0,[]⟩)=true:=XJ
lemma dRo:qV.all i9=true:=by
  have listing:qV =
      [(qV[0]?.getD ⟨[],0,[]⟩),
       (qV[1]?.getD ⟨[],0,[]⟩),
       (qV[2]?.getD ⟨[],0,[]⟩),
       (qV[3]?.getD ⟨[],0,[]⟩),
       (qV[4]?.getD ⟨[],0,[]⟩),
       (qV[5]?.getD ⟨[],0,[]⟩),
       (qV[6]?.getD ⟨[],0,[]⟩),
       (qV[7]?.getD ⟨[],0,[]⟩)]:=rfl
  rw [listing]
  simp only [Z5,Z6,diL,diM,diN,diO,diP,diQ,diR,diS,Z4]
private lemma diT:i9 (qW[0]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diU:i9 (qW[1]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diV:i9 (qW[2]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diW:i9 (qW[3]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diX:i9 (qW[4]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diY:i9 (qW[5]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma diZ:i9 (qW[6]?.getD ⟨[],0,[]⟩)=true:=XJ
private lemma dj0:i9 (qW[7]?.getD ⟨[],0,[]⟩)=true:=XJ
lemma dRp:qW.all i9=true:=by
  have listing:qW =
      [(qW[0]?.getD ⟨[],0,[]⟩),
       (qW[1]?.getD ⟨[],0,[]⟩),
       (qW[2]?.getD ⟨[],0,[]⟩),
       (qW[3]?.getD ⟨[],0,[]⟩),
       (qW[4]?.getD ⟨[],0,[]⟩),
       (qW[5]?.getD ⟨[],0,[]⟩),
       (qW[6]?.getD ⟨[],0,[]⟩),
       (qW[7]?.getD ⟨[],0,[]⟩)]:=rfl
  rw [listing]
  simp only [Z5,Z6,diT,diU,diV,diW,diX,diY,diZ,dj0,Z4]
end gX.lO
end
end
end
end

end
