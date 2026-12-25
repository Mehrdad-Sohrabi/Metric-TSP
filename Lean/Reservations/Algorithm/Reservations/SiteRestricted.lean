import Reservations.SiteInterior
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Restricting second losses to rows from remaining neighbors
Every other row at a removed parent uses only the expected loss
already booked in the interior. The retained share of that row
is thereby available to pay for its deletion.
-/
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
variable (P : d.Region)
local notation "A" => regionNode hn P
local notation "J" => site_rowShare hn C L hc hK (T:=T) root P
local notation "κ" => site_rowTake hn C L hc hK (T:=T) root P
local notation "M" => shares C 𝔼 hc hK (T:=T) root
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "𝕄" => site_lossCell hn C L hc hK (T:=T) root P
local notation "𝕍" => HeadTripod.remaining L P

theorem share_whole (r : HeadTripod.Rows C) :
    (∑ V ∈ (L.localPlan P).final, J r V) ≤ J r P.P := by
  refine (sum_le_sum_of_subset_of_nonneg (f:=J r) (L.localPlan P).final_sub
    (fun V _ _ => site_share_nn hn C L hc hK root P r V)).trans ?_
  unfold site_rowShare site_visitRow
  by_cases h : Cleared C root r.1
  · simp [h]
  simp only [h,ite_false]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    rw [mass_children hn C 𝔼 hc hK W root P r.1 r.2 i hi,sum_mul]
  simp

theorem share_cap (ha : P.P ∈ L.removals) (r : HeadTripod.Rows C) :
    J r P.P ≤ (if destination C r = P.P then volume (𝔸 r.1) else 0)*F := by
  unfold site_rowShare site_visitRow
  split
  · exact mul_nonneg (by split; exacts [volume_nn hx _,le_rfl]) (F_nn (parent_excess_nn P hx))
  rename_i hcl
  exact (visit_direction hn C 𝔼 hc hK W root P P.P _ _ hcl).trans
    (start_bound hn C L hc hK W («A» := A) (site_prefers C L hc hK root) ha r.1 r.2)

theorem share_spent (ha : P.P ∈ L.removals) (r : HeadTripod.Rows C) :
    J r P.P - κ r ≤ if destination C r = P.P then spent hn C L hc hK (T:=T) root r else 0 := by
  by_cases h : destination C r = P.P
  swap
  · rw [ite_eq_right h]
    have hh := share_cap hn C L hc hK (T:=T) root P ha r
    rw [ite_eq_right h,zero_mul] at hh
    exact sub_nonpos.mpr (hh.trans (site_take_nn hn C L hc hK root P r))
  rw [ite_eq_left h]
  unfold site_rowShare site_rowTake site_visitRow spent destination
  split
  · simp
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have hn' : 0 ≤ ℓ r.1 r.2 i := mul_nonneg (stepLoss_nonneg hn C 𝔼 hc hK W root _ _ _)
    (le_min zero_le_one (le_max_left _ _))
  split
  · rename_i hi
    rw [← sub_mul]
    change _ ≤ (M r.1 r.2 (D r.1 r.2 i).val - M r.1 r.2 (D r.1 r.2 (i+1)).val) * _
    rw [hi]
    exact le_rfl
  simpa only [sub_self] using hn'

def restricted : HeadTripod.Cell (HeadTripod.Rows C) (Fin P.children.card) :=
  { 𝕄 with
    live := univ.filter (fun r => source C r ∉ L.removals)
    nonneg := fun r _ => (𝕄).nonneg r (mem_univ _)
    row := fun r _ => (𝕄).row r (mem_univ _)
    col := fun v hv => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun r hr _ => (𝕄).nonneg r hr v hv)).trans ((𝕄).col v hv)
    keep_nn := fun r _ => (𝕄).keep_nn r (mem_univ _)
    keep := fun r _ => (𝕄).keep r (mem_univ _) }

local notation "ℛ" => restricted hn C L hc hK (T:=T) root P

theorem restricted_mass (ha : P.P ∈ L.removals) :
    (∑ r ∈ (ℛ).live, (ℛ).mass r) ≤ outbound C L P.P := by
  change (∑ r ∈ univ.filter (fun r => source C r ∉ L.removals),
    ∑ v ∈ 𝕍, J r (P.kid v)/F) ≤ _
  rw [sum_filter,outbound_rows]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_div,rem_sum L P (J r)]
  by_cases h : source C r ∈ L.removals
  · simp [h]
  simp only [h,not_false_eq_true,and_true,ite_true]
  rcases (F_nn (parent_excess_nn P hx)).eq_or_lt with h0|h0
  · rw [← h0,div_zero]
    split; exacts [volume_nn hx _,le_rfl]
  exact (div_le_iff₀ h0).mpr ((share_whole hn C L hc hK root P r).trans
    (share_cap hn C L hc hK root P ha r))

theorem restricted_delta (ha : P.P ∈ L.removals) :
    site_secondCost hn C L hc hK (T:=T) W root P ≤
      F*(ℛ).loss + interior hn C L hc hK (T:=T) root P.P := by
  rw [site_loss_eq]
  let f (r : HeadTripod.Rows C) := (∑ v ∈ 𝕍, J r (P.kid v)/F) - κ r/F
  change F*(∑ r, f r) ≤ F*(∑ r ∈ univ.filter (fun r => source C r ∉ L.removals), f r) + _
  rw [sum_filter,mul_sum,mul_sum,interior,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  by_cases h : source C r ∈ L.removals
  swap
  · simp [h]
  simp only [h,not_true_eq_false,ite_false,mul_zero,zero_add,and_true]
  unfold f
  rw [← sum_div,rem_sum L P (J r),← sub_div]
  by_cases hF : F = 0
  · rw [hF,zero_mul]
    split; exacts [spent_nn hn C L hc hK root r,le_rfl]
  rw [mul_div_cancel₀ _ hF]
  exact (sub_le_sub (share_whole hn C L hc hK root P r) le_rfl).trans
    (share_spent hn C L hc hK root P ha r)

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.restricted_delta
#print axioms Reservations.Laminar.HeadSite.restricted_mass
