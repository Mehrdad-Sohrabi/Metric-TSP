import Reservations.SiteSupplement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "ℓ" => lost hn C 𝔼 hc hK (T := T) W root
local notation "𝔸" => adjOf C

def destination (r : HeadTripod.Rows C) := sideOf (𝔸 r.1) r.2

def source (r : HeadTripod.Rows C) := sideOf (𝔸 r.1) (!r.2)

def spent (r : HeadTripod.Rows C) :=
  if Cleared C root r.1 then 0 else ∑ i ∈ range (destination C r).card, ℓ r.1 r.2 i

def interior (U : Piece n) :=
  ∑ r : HeadTripod.Rows C, if destination C r = U ∧ source C r ∈ L.removals then
    spent hn C L hc hK (T := T) root r else 0

def routed (U : Piece n) :=
  if root ∈ U then 0 else outbound C L U + interior hn C L hc hK (T := T) root U

theorem outbound_rows (U : Piece n) :
    outbound C L U =
      ∑ r : HeadTripod.Rows C, if destination C r = U ∧ source C r ∉ L.removals then
        volume (𝔸 r.1) else 0 := by
  rw [outbound,atChild,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  let A := 𝔸 j
  change edgeCredit U A (fun V => V ∈ (L.localPlan A.parent).final) = _
  rw [Fintype.sum_bool,add_comm]
  simp only [edgeCredit,L.final_iff_not_removed A.left,L.final_iff_not_removed A.right,
    destination,source,sideOf,Bool.not_false,Bool.not_true,A]
  simp

theorem spent_nn (r : HeadTripod.Rows C) :
    0 ≤ spent hn C L hc hK (T := T) root r := by
  unfold spent
  split
  · exact le_rfl
  exact sum_nonneg fun i _ => mul_nonneg (stepLoss_nonneg hn C 𝔼 hc hK W root _ _ _)
    (le_min zero_le_one (le_max_left _ _))

theorem outgoing_floor (U : Piece n) : 0 ≤ outbound C L U := by
  unfold outbound atChild
  exact sum_nonneg fun j _ => edge_nn U hx (𝔸 j) _

theorem routed_floor (U : Piece n) (hu : root ∉ U) :
    outbound C L U ≤ routed hn C L hc hK (T := T) root U := by
  rw [routed,ite_eq_right hu]
  refine le_add_of_nonneg_right (sum_nonneg fun r _ => ?_)
  split
  · exact spent_nn hn C L hc hK root r
  exact le_rfl

theorem routed_nn (U : Piece n) : 0 ≤ routed hn C L hc hK (T := T) root U := by
  by_cases hr : root ∈ U
  · rw [routed,ite_eq_left hr]
  exact (outgoing_floor C L U).trans (routed_floor hn C L hc hK root U hr)

theorem enters_spent {A : (𝔽).Node} (ha : A.val ∈ L.removals)
    (hb : ((𝔽).children A).Nonempty) (r : HeadTripod.Rows C) :
    (if Cleared C root r.1 then 0 else enters hn C 𝔼 hc hK (T := T) W root r.1 r.2 A)
      ≤ if destination C r = A.val then spent hn C L hc hK (T := T) root r else 0 := by
  by_cases h : Cleared C root r.1
  · simp [spent,h]
  rw [ite_eq_right h,enters]
  have h0 := spent_nn hn C L hc hK (T := T) root r
  by_cases hh : ∃ i ∈ range (sideOf (𝔸 r.1) r.2).card, D r.1 r.2 i = A
  · obtain ⟨i,hi,he⟩ := hh
    have hs := removed_starts hn C L W (site_prefers C L hc hK root) r.1 r.2 i (he.symm ▸ ha)
    rw [he] at hs
    rw [ite_eq_left (show destination C r = A.val from hs),sum_eq_single_of_mem i hi,ite_eq_left he]
    · rw [spent,ite_eq_right h,destination]
      unfold suffixMass
      refine sum_le_sum fun k _ => ?_
      split
      · exact le_rfl
      exact mul_nonneg (stepLoss_nonneg hn C 𝔼 hc hK W root _ _ _)
        (le_min zero_le_one (le_max_left _ _))
    intro k _ hk
    have hch : ((𝔽).children (D r.1 r.2 i)).Nonempty := by rw [he];exact hb
    exact ite_eq_right fun hit => hk (Family.freeSeq_inj hch (hit.trans he.symm))
  rw [sum_eq_zero (fun i hi => ite_eq_right (fun hit => hh ⟨i,hi,hit⟩))]
  split; exacts [h0,le_rfl]

theorem routed_traffic {A : (𝔽).Node} (ha : A.val ∈ L.removals) :
    traffic hn C 𝔼 hc hK (T := T) W root A ≤ routed hn C L hc hK (T := T) root A.val := by
  obtain ⟨v,hv⟩ := (𝔽).ne _ A.property
  by_cases hs : root ∈ A.val ∨ ∃ v, A.val = {v}
  · rw [(zero_node hn C 𝔼 hc hK (T := T) W root A hs).1]
    exact routed_nn hn C L hc hK root _
  obtain ⟨B,hb,_⟩ := (𝔽).point_child hv (fun h => hs (.inr ⟨v,h⟩))
  have he : traffic hn C 𝔼 hc hK (T := T) W root A =
      ∑ r : HeadTripod.Rows C, if Cleared C root r.1 then 0 else
        enters hn C 𝔼 hc hK (T := T) W root r.1 r.2 A := by
    rw [traffic,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => by by_cases h : Cleared C root j <;> simp [h]
  rw [he,routed,ite_eq_right (fun h => hs (.inl h)),outbound_rows,interior,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  by_cases hm : source C r ∈ L.removals
  · simpa only [hm,not_true_eq_false,and_false,ite_false,zero_add,and_true] using
      enters_spent hn C L hc hK (T:=T) root ha ⟨B,hb⟩ r
  simp only [hm,not_false_eq_true,and_false,ite_false,add_zero,and_true]
  split
  · split
    · exact volume_nn hx _
    exact le_rfl
  rename_i hcl
  have hw := site_prefers C L hc hK (T:=T) root
  have h := (enters_le hn C 𝔼 hc hK (T:=T) W root r.1 r.2 A hcl ⟨B,hb⟩).trans
    (start_bound hn C L hc hK W hw ha r.1 r.2)
  exact h.trans (mul_le_of_le_one_right (by split; exacts [volume_nn hx _,le_rfl]) (F_le _))

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.routed_traffic
