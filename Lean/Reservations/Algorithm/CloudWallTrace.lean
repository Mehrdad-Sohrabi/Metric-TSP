import CloudWallCutoff
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Identifying the second walk and the site loss with a rational computation. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 MetricTSP Laminar.HeadSite
  Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
set_option quotPrecheck false

def cleared (r : ℕ) (v : InputRow) : Bool :=
  v.1.1.contains r || v.1.2.contains r

def trail (n r : ℕ) (M : Priority) (v : InputRow) : Path :=
  (siteTransitions n M (ledger r v.1.2 v.2.2) v.2.1,v.1.1)

def rowShare (G : Graph) (r : ℕ) (M : Priority) (v : InputRow) (D U : Cell) :=
  if cleared r v then 0 else
    charge G (trail G.1 r M v) D (mass G.1 (ledger r v.1.2 v.2.2) U)

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d} {hx : x ∈ subtourLP n} {L : d.Schedules hx}
    {hc : IsMetric c} {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}
    {r : Fin n} {M : Priority} {i : Rows C} {v : InputRow}
local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK
local notation "𝕎" => siteWeights C L hc hK (T:=T) r
local notation "𝕄" => shares C (everyEdge d hx) hc hK (T:=T) r
local notation "ℒ" => ofBands d hn
local notation "𝕊" => sideNode hn (adjOf C i.1) i.2
local notation "𝔻" => cellOf hn C 𝕎 i.1 i.2

structure Frames (hn : 0 < n) (C : ChildTrees d) (L : d.Schedules hx)
    (hc : IsMetric c) (hK : IsKruskal (-c) K₀) (T : Finset (Label n))
    (r : Fin n) (M : Priority) (i : Rows C) (v : InputRow) : Prop where
  input : InputFor hn C (portionAt (T:=T) C (everyEdge d hx) hc hK) r M L.removals i v
  ties : HonorsTies (ofBands d hn) (sideNode hn (adjOf C i.1) i.2)
    (siteWeights C L hc hK (T:=T) r i.1 i.2) v.2.1

variable (hz : ∀ B, B ∈ L.removals ↔ ∃ q ∈ M.2, members n q = B)
    (h : Frames hn C L hc hK T r M i v)
include h

theorem clears_iff : cleared r.val v = true ↔ Cleared C r i.1 := by
  simp only [cleared,Bool.or_eq_true,List.contains_iff_mem,← mem_members (i:=r),
    h.input.start,h.input.opposite]
  change r ∈ sideOf (adjOf C i.1) i.2 ∨ r ∈ sideOf (adjOf C i.1) (!i.2) ↔ _
  cases i.2 <;> simp [sideOf,Cleared,or_comm]

theorem row_ledger {B : Finset (Fin n)} (hb : B ⊆ sideOf (adjOf C i.1) i.2) :
    amountAt n (ledger r.val v.1.2 v.2.2) B = 𝕄 i.1 i.2 B :=
  ledger_eq (adjOf C i.1) r i.2 h.input.portions h.input.opposite
    ((sideOf_disjoint _ i.2).mono_left hb)

include hz

theorem stepAt_eq (k : ℕ) :
    members n (stepAt n (trail n r.val M v) k) = (𝔻 k).val := by
  refine iterate_eq (w:=𝕎 i.1 i.2) (p:=𝕊) (T:=siteTransitions n M
    (ledger r.val v.1.2 v.2.2) v.2.1) ?_ h.input.start k
  refine siteTransitions_spec h.input.lists ?_ h.ties
  intro U hu
  rw [site_score_eq hz,row_ledger h hu]
  rfl

variable {xs : List ℚ} (data : edgeVec n xs = x)
include data

theorem cutoff_actual (free : ¬ Cleared C r i.1) (k : ℕ) :
    (cutoff (n,xs) (trail n r.val M v) k:ℝ) = cutoffOf hn C 𝕎 r i.1 i.2 k := by
  apply cutoff_eq (a:=aOf hn C 𝕎 r i.1 i.2)
  intro j
  have hroot : r ∉ sideOf (adjOf C i.1) i.2 := by
    unfold Cleared at free
    cases i.2 <;> simp [sideOf] <;> tauto
  have he : r ∉ (𝔻 j).val := fun hr => hroot (Family.freeSeq_le (w:=𝕎 i.1 i.2) 𝕊 j hr)
  rw [terrain_eq,data,stepAt_eq hz h,aOf,cutSum_splitPoint_lift r _ he]

theorem rowShare_eq {P : d.Region} {D U : Cell} (hd : members n D = P.P)
    (hu : members n U ⊆ P.P) :
    (rowShare (n,xs) r.val M v D U : ℝ) =
      site_rowShare hn C L hc hK (T:=T) r P i (members n U) := by
  unfold rowShare site_rowShare site_visitRow
  simp only [clears_iff h]
  split
  · exact Rat.cast_zero
  rename_i free
  simp only [charge,Rat.cast_list_sum,List.map_map,depth_eq,trail,h.input.start]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine sum_congr rfl fun k _ => ?_
  change (visit (n,xs) (trail n r.val M v) D (mass n (ledger r.val v.1.2 v.2.2) U) k:ℝ) = _
  unfold visit
  have hit : equalCity n (stepAt n (trail n r.val M v) k) D = true ↔ 𝔻 k = regionNode hn P := by
    rw [equalCity_iff,stepAt_eq hz h,hd]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp only [hit]
  split
  · rename_i hik
    have hp : P.P ⊆ sideOf (adjOf C i.1) i.2 := by
      change (regionNode hn P).val ⊆ _
      rw [← hik]
      exact Family.freeSeq_le _ _
    rw [Rat.cast_mul,Rat.cast_min,Rat.cast_max,Rat.cast_zero,Rat.cast_one,
      cutoff_actual hz h data free,mass_eq,row_ledger h (hu.trans hp)]
  exact Rat.cast_zero

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.rowShare_eq
