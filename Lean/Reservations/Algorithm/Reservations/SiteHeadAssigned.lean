import Reservations.SiteHeadResidual
import Reservations.SiteOrdinary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Ordinary directional income on the selected covering edges
The selected volumes are used only at their actual removed endpoints.
The half-weighting applies only through y + 0.0735 and a zero request
incurs no incremental mixed charge.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar
open Laminar.HeadSite
set_option maxHeartbeats 3900000
set_option maxRecDepth 5600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} (Z : SiteRequests L) {C : ChildTrees d}

def targetAt (U : Piece (n+1)) : ℝ :=
  ∑ i : Fin L.m, if U ∈ (L.step i).ends then Z.incoming i U else 0

theorem targetAt_eq (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    Z.targetAt U = Z.incoming i U := by
  rw [targetAt,sum_eq_single_of_mem i (mem_univ _),ite_eq_left hu]
  exact fun j _ hj => ite_eq_right fun h => hj (L.no_repeat h hu)

def headAdd (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  (gamma:ℝ) * HeadT1.rootOrRestore x (Fin.last n) U +
    (chi:ℝ)*HeadSite.surcharge (Grid.excess x U) (Z.incoming i U)

def headNet (i : Fin L.m) := Z.headAdd i (L.U i) + Z.headAdd i (L.V i) - Z.ordinary i

variable {Z}
namespace Selection
variable (H : Z.Selection) (E : H.plan.Placed C)

theorem targetValid (E : H.plan.Placed C) : ValidCredit C L Z.targetAt := by
  intro U hu
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  rw [targetAt_eq Z i hi,inbound_at C (L.removal_parent i hi)]
  obtain ⟨_,_,_,h0,h1,hv,_,he⟩ := H.eligible E i hi
  refine ⟨h0,hv,?_⟩
  by_cases hm : cutSum x U - 2 ≤ (Sites.yPlus:ℝ)
  · refine .inr (.inr ⟨?_,h1⟩)
    rw [HeadPole.child_excess_eq (L.site i) (L.removal_parent i hi)]
    have h : (Sites.yPlus:ℝ) = (y:ℝ)+0.0735 := by norm_num [Sites.yPlus,Sites.y,Column.y]
    exact hm.trans_eq h
  exact .inl (he (lt_of_not_ge hm))

include E in
theorem net_le (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    siteNet C L (Fin.last n) Z.targetAt U ≤
      Z.headAdd i U - (gamma:ℝ)*(H.outgoing i U + Z.incoming i U / 2) := by
  have h := mul_le_mul_of_nonneg_left (H.eligible E i hu).2.2.1 gamma_nn
  rw [siteNet,headAdd,targetAt_eq Z i hu,outbound_at C L (L.removal_parent i hu)]
  linarith only [h]

include E in
theorem sites_sum (hc : IsMetric c) :
    (∑ U ∈ members c ∩ L.removals,
      arrival hc d.u U * siteNet C L (Fin.last n) Z.targetAt U) ≤ atSites L Z.headNet := by
  rw [L.sum_removed hc]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d.positive (L.site i).level).le
  have h₁ := H.net_le E i (U := L.U i) (mem_insert_self _ _)
  have h₂ := H.net_le E i (U := L.V i) (mem_insert_of_mem (mem_singleton_self _))
  rw [headNet,H.ordinary_funded i]
  linarith only [h₁,h₂]

end Selection
end Reservations.Assembly.SiteRequests

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
open Laminar.HeadSite
set_option maxHeartbeats 4100000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx

theorem site_assigned {Z : SiteRequests 𝕃} (H : Z.Selection) (E : H.plan.Placed C) (β : ℝ) :
    siteBalance hc hx C ht β ≤ survivingBalance hc hx C ht β + atSites 𝕃 Z.headNet :=
  (site_surviving hc hx C ht (H.targetValid E) β).trans
    (add_le_add le_rfl (H.sites_sum E hc))

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.site_assigned
