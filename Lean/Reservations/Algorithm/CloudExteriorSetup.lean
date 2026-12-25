import CloudExteriorPanel
import CloudExteriorSingle
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Selection of active children, the exact number of repair labels
needed on the complement, and certified lottery data with the explicit
forest from the scan. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def activeRow (m : ℕ) (book : List Pair) (P U : Cell) :=
  decide ((book.filter (inside P)).length + 1 = size m P) &&
    decide ((book.filter (outward P P)).length ≤ 21) &&
    decide ((book.filter (outward P U)).length = 1)

def repairCount (m : ℕ) (book : List Pair) (P U : Cell) :=
  size m (rest P U) - 1 - (book.filter (inside (rest P U))).length

def markup (n : ℕ) (cs : List ℚ) (s : ℚ) (old : List Pair) :=
  (old.map fun e => entry n cs e - s).sum

variable {n : ℕ} {xs costs : List ℚ} {book : List Pair} {P U : Cell} {K : Cells} {s : ℚ}
  {B : Finset (Shore (n+1))} {L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B}
  {o : Outcome n}
local notation "M" => members (n+1)
local notation "G" => sampled (Prod.fst o) (Prod.fst (Prod.snd o)) (Prod.snd (Prod.snd o))
local notation "W" => firstAttachment (Prod.fst o) (Prod.fst (Prod.snd o))
local notation "c" => edgeVec (n+1) costs
local notation "x" => edgeVec (n+1) xs

theorem Ordered.length {m : ℕ} {F : Finset (Label m)} {X : List Pair}
    (data : Ordered F.val X) : X.length = F.card := by
  obtain ⟨z,h,rfl⟩ := data
  rw [List.length_map,card_def,←h,Multiset.coe_card]

theorem Ordered.markup {F : Finset (Label (n+1))} {X : List Pair}
    (data : Ordered F.val X) :
    (Code.markup n costs s X:ℝ) = ∑ e ∈ F, ((c) e - s) := by
  obtain ⟨z,h,rfl⟩ := data
  rw [Code.markup,Rat.cast_list_sum,sum_eq_multiset_sum,←h]
  simp only [List.map_map,Function.comp_def,Rat.cast_sub,entry_real,Multiset.map_coe,
    Multiset.sum_coe]

theorem internal_count (data : Ordered G book) (off : o.2.2.val ∉ internalEdges (M P)) :
    (book.filter (inside P)).length = (internalEdges (M P) ∩ W).card := by
  have eq : internalEdges (M P) ∩ W = (W).filter (· ∈ internalEdges (M P)) := by
    ext e
    simp only [mem_inter,mem_filter,and_comm]
  have h := data.filter (inside_renders (n+1) P)
  rw [←attached_eq,Multiset.filter_add,Multiset.filter_singleton,ite_eq_right off,
    show (∅ : Edges (n+1)) = 0 from rfl,add_zero] at h
  rw [eq]
  exact Ordered.length (F:=(W).filter (· ∈ internalEdges (M P))) h

theorem activeRow_iff (data : Ordered G book) (row : RowData L P K s Column.rho)
    (hu : U ∈ K) :
    activeRow (n+1) book P U = true ↔ M U ∈ L.proposals o.1 o.2.1 o.2.2 (M P) := by
  obtain ⟨d,hp,_,_,_⟩ := L.checked _ row.node _ (row.mem hu)
  have off : o.2.2.val ∉ internalEdges (M P) := by rw [hp]; exact root_outside _ _
  rw [activeRow,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    decide_eq_true_eq,internal_count data off,size_eq,data.count_eq (cut_renders (n+1) P),
    data.count_eq (outward_renders (n+1) P U),RegionList.proposals,mem_filter,
    and_iff_right (row.mem hu),inducesTreeOn_iff_card (attached_tree o.1 o.2.1)]
  tauto

theorem repairCount_eq (data : Ordered G book) (row : RowData L P K s Column.rho)
    (hu : U ∈ K) :
    repairCount (n+1) book P U = deficit W (M P \ M U) := by
  obtain ⟨d,hp,_,_,_⟩ := L.checked _ row.node _ (row.mem hu)
  have off : o.2.2.val ∉ internalEdges (M (rest P U)) := by
    rw [rest_eq,hp]
    exact fun h => root_outside d.P o.2.2 (internalEdges_mono sdiff_subset h)
  rw [repairCount,internal_count data off,size_eq,rest_eq,deficit]

theorem rowPanel (data : Ordered G book) (row : RowData L P K s Column.rho) (hu : U ∈ K)
    (act : M U ∈ L.proposals o.1 o.2.1 o.2.2 (M P)) :
    ∃ t : Panel G W (M P) (M U) c (L.price (M P)) L.ρ (deficit W (M P \ M U)),
      Ordered t.L.val (book.filter (inward P U)) ∧ Ordered t.A (repairs n costs P U s Column.rho book) := by
  obtain ⟨d,hp,hq,hs,hr⟩ := L.checked _ row.node _ (row.mem hu)
  have tree := (mem_filter.mp act).2.1
  rw [hp,inducesTreeOn_iff_card (attached_tree o.1 o.2.1),attached_count,
    card_image_of_injective _ (Fin.castSucc_injective n)] at tree
  have hd := (inducesTreeOn_iff_card (mem_treeFamily.mp o.1.property) d.P).mpr tree
  rw [hs,hr,hp,hq,←image_sdiff _ _ (Fin.castSucc_injective n),attached_deficit]
  exact panel_spec d data rfl hp hq (row.price.trans hs) (row.extra.trans hr) hd

theorem rowLottery (hx : x ∈ subtourLP (n+1))
    (data : Ordered G book) (row : RowData L P K s Column.rho) (hu : U ∈ K)
    (act : M U ∈ L.proposals o.1 o.2.1 o.2.2 (M P)) :
    ∃ d : Lottery G W (M P) (M U) c x,
      Ordered d.t.L.val (book.filter (inward P U)) ∧
      Ordered d.t.A (repairs n costs P U s Column.rho book) ∧
      (s:ℝ) = d.s ∧ (Column.rho:ℝ) = d.ρ ∧ repairCount (n+1) book P U = d.k ∧
      d.A = L.fullA o.1 hx intensityQ_nonneg (M P) (M U) ∧
      d.B = L.fullB o.1 hx intensityQ_nonneg (M P) (M U) ∧
      d.nine = L.full9 o.1 (M P) (M U) ∧
      d.draw = ((L.make o.1 o.2.1 o.2.2 hx intensityQ_nonneg).entry (M P) row.node (M U) act).draw := by
  obtain ⟨t,old,extra⟩ := rowPanel data row hu act
  obtain ⟨_,hb,hr,hw⟩ := L.candidate_panel o.1 o.2.1 o.2.2 row.node act
  let d := t.toLottery hx intensityQ_nonneg (L.interval (M P)) hb hr hw
  refine ⟨d,old,extra,row.price,row.extra,repairCount_eq data row hu,?_⟩
  have labels : t.L = Exchange.inner (M P) (M U) ∩ W := by
    obtain ⟨b,hp,_,_,_⟩ := L.checked _ row.node _ (row.mem hu)
    have off : o.2.2.val ∉ internalEdges (M P) := by rw [hp]; exact root_outside _ _
    ext e
    rw [←mem_val,←t.original_labels,Multiset.mem_filter,←attached_eq,Multiset.mem_add,
      Multiset.mem_singleton,mem_val,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.resolve_right (fun z => off (z ▸ (mem_inter.mp h.2).2))⟩,
      fun h => ⟨.inl h.2,h.1⟩⟩
  have scores := t.scores hx intensityQ_nonneg hb hr hw W labels rfl
  obtain ⟨b,hp,_,_,_⟩ := L.checked _ row.node _ (row.mem hu)
  have off : o.2.1.val ∉ internalEdges (M P) := by rw [hp]; exact root_outside _ _
  have same : internalEdges (M P) ∩ W = internalEdges (M P) ∩ RegionList.core o.1 := by
    rw [firstAttachment,inter_insert_of_notMem off]; rfl
  obtain ⟨a1,a2,a3⟩ := scores_agree hx intensityQ_nonneg c (L.price (M P)) L.ρ (M P) (M U) same
  exact ⟨scores.1.trans a1,scores.2.1.trans a2,scores.2.2.trans a3,rfl⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.activeRow_iff
#print axioms Reservations.Exterior.Code.rowLottery
