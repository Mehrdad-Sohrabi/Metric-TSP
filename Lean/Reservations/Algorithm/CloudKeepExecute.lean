import CloudKeepBatch
import CloudKeepEndpoint
import CloudKeepFlags
import CloudKeepActivation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness of the complete sweep given the realized geometric data -/
noncomputable section
namespace Reservations.Paper.Keep
open MetricTSP ShiftMachine Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access Assembly
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 9800

section
variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec n xs)}
    (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (C : ChildTrees d) (L : d.Schedules (Near.feasible_gap hx))
    {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
    (r : Fin n) (m : Finset (Fin n) → ℝ)

theorem extremes_listed (K : Nodes) (D : Finset (Fin n)) :
    D ∈ readFamily n K ↔ ∃ E ∈ withExtremes n K, SmallCut.members n E = D := by
  have all : SmallCut.members n (List.range n) = univ := by
    ext v
    rw [SmallCut.mem_members,List.mem_range]
    exact iff_of_true v.isLt (mem_univ _)
  rw [read_iff]
  simp only [withExtremes,List.mem_cons,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (rfl|⟨v,rfl⟩|⟨E,he,rfl⟩)
    · exact ⟨_,Or.inl rfl,all⟩
    · exact ⟨_,Or.inr (.inl ⟨v.val,v.isLt,rfl⟩),Flex.singleton_city v⟩
    exact ⟨_,Or.inr (.inr he),SmallCut.members_decode _ _⟩
  rintro ⟨E,(rfl|⟨v,lt,rfl⟩|he),rfl⟩
  · exact Or.inl all
  · exact Or.inr (.inl ⟨⟨v,lt⟩,Flex.singleton_city (⟨v,lt⟩ : Fin n)⟩)
  exact Or.inr (.inr ⟨_,he,(SmallCut.members_decode _ _).symm⟩)

include hn hc in
theorem hierarchy_cells (hs : (s:ℝ) = d.u) :
    Flex.ListsFamily (ofBands d hn) (withExtremes n (cellRows (input c,s))) := by
  exact fun D => (pool_iff hn hc hs D).symm.trans (extremes_listed _ _)

include hc in
theorem prices_correct : edgeVec n (prices (input c)) = realCost c := by
  rw [prices,normalize_input,Prim.cities_correct]
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rcases lt_trichotomy u v with lt|rfl|gt
    · rw [edgeVec_map_of_lt _ _ lt,value_correct hc]
      rfl
    · simp [edgeVec_mk,edgeEntry,realCost,hc.diag]
    rw [Sym2.eq_swap,edgeVec_map_of_lt _ _ gt,value_correct hc]
    rfl

theorem cluster_of_region {b : Block} {R : d.Region} (hb : ShiftMachine.Describes b R) :
    Flex.ClusterFor R b := by
  refine ⟨hb.price,?_,?_⟩
  · rw [SmallCut.members_decode,hb.parent]
  ext D
  rw [List.mem_toFinset,List.mem_map,← hb.child,mem_family]
  simp only [SmallCut.members_decode]

include hc in
theorem hierarchy_clusters (hs : (s:ℝ) = d.u) : Flex.Clusters d (regions (input c,s)) := by
  constructor
  · intro b hb
    obtain ⟨R,h⟩ := region_sound hc hs hb
    exact ⟨R,cluster_of_region h⟩
  intro R
  obtain ⟨b,hb,h⟩ := region_complete hc hs R
  exact ⟨b,hb,cluster_of_region h⟩

theorem hierarchy_of_records {A : Register}
    (rows : Flex.Records hn C (portionAt (T:=T) C L (metric_gap hc) hK) r m A) :
    Hierarchy (T:=T) hn hc hx C L hK r m A := by
  have one {P : d.Region} {e : Entry}
      (row : Flex.RecordFor hn C (portionAt (T:=T) C L (metric_gap hc) hK) r m P e) :
      Original (T:=T) hn hc hx C L hK r m e P := by
    exact ⟨(SmallCut.members_decode _ _).symm.trans row.parent,row.tree,row.signals,row.incoming⟩
  constructor
  · intro e he
    obtain ⟨P,h⟩ := rows.sound _ he
    exact ⟨P,one h⟩
  intro P _ _
  obtain ⟨e,he,h⟩ := rows.complete P
  exact ⟨e,he,one h⟩

end

section
variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    (C : ChildTrees d) {T : Finset (Label (n+1))} (ht : IsKruskal (-(realCost c)) T)
    {b : ShiftMachine.Bundle} (v : Built d hx b)
    {rx : RationalData (edgeVec (n+1) xs)} {Z : SiteRequests v.P}
    {D : Flex.Sides} {A : List Flex.Sign.Site} {mode : Bool}

local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d (Near.feasible_gap hx)
local notation "𝕘" => metric_gap hc
local notation "𝔽" => portionAt (T:=T) C 𝔼 𝕘 ht

theorem execute_raw
    (hl : xs.length = (edgePairs (n+1)).length)
    (hs : (s:ℝ) = d.u)
    (tree : Flex.ReadsTree C D) (sites : Flex.Sign.ListsSites rx Z A)
    (ties : Flex.FirstRule (ofBands d 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (mode,removed b.1) v.P.removals)
    (ok : FinalCredit C v.P (Z.extraAt ((Cheap.plan v.P rx).pair rx) (Cheap.plan v.P rx).inc)
      (extraEnabled v.P ((Cheap.plan v.P rx).en rx)))
    {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    let B := Cheap.plan v.P rx
    let en := extraEnabled v.P (B.en rx)
    let m := enlarged C v.P en (Z.extraAt (B.pair rx) B.inc)
    let rule := Witness.rule (T:=T) 𝕟 C 𝔼 𝕘 ht 𝕣
      (WallAudit.Scheduled.enable 𝕘 (Near.feasible_gap hx) C v.P ht en m)
      (pairOnCut (T:=T) 𝕟 C v.P 𝕘 ht)
      (WallAudit.Scheduled.pick 𝕘 (Near.feasible_gap hx) C v.P ht en m)
    ∃ row ∈ sweepBatch (((((input c,s),xs),(𝕣).val),b.1),mode,D,A),
      (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ E, E ∈ readFamily (n+1) row.2 ↔ E ∈ (ofBands d 𝕟).sets ∧
        procKeep (edgeVec (n+1) xs) 𝕣 rule z E := by
  let B := Cheap.plan v.P rx
  let en := extraEnabled v.P (B.en rx)
  let a := Z.extraAt (B.pair rx) B.inc
  have hp (E) : (∃ F ∈ removed b.1, SmallCut.members (n+1) F = E) ↔ E ∈ v.P.removals := by
    simp only [SmallCut.members_decode,removed_iff v.records]
  have marked := sites.marked hp
  have rows := Flex.assemble_spec (prices_correct hc) rfl (hierarchy_clusters hc hs)
    tree marked (hierarchy_cells 𝕟 hc hs) ties routing
  have ready := hierarchy_of_records (T:=T) 𝕟 hc hx C 𝔼 ht 𝕣
    (Flex.offered C v.P 𝕣 en a) rows
  have result := solve_covers (T:=T) 𝕟 hc hx C 𝔼 v.P ht 𝕣 _ hl v.records ready hs hz
  rw [Flex.activated_coverage C v.P 𝕘 ht en a ok hz.1] at result
  simp only [sweepBatch,configured,inputs,normalize_input,Prim.cities_correct]
  exact result

end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.execute_raw
