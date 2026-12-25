import Reservations.SiteParentSupport
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The exact residual over root-free surviving parents
The input consists of the metric, subtour vector, choices of trees
and placed site assignments. All active and removed root terms have
been paid before the remaining regional comparison.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Column Grid Bands HeadPole HeadT1
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝕣" => Fin.last n

def freeDebt : ℝ :=
  if 𝕣 ∈ P.P ∨ P.P ∈ L.removals then 0 else parentGap hn C L hc hK (T := T) P

theorem debt_nn : 0 ≤ freeDebt hn C L hc hK (T := T) P := by
  unfold freeDebt
  split
  · exact le_rfl
  exact le_max_left _ _

theorem charged :
    surviving hn C L hc hK (T := T) P ≤ rateAt L P.P + freeDebt hn C L hc hK (T := T) P := by
  by_cases hm : P.P ∈ L.removals
  · simp [surviving,rateAt,freeDebt,hm]
  rw [surviving,ite_eq_right hm,rateAt,freeDebt]
  by_cases hr : 𝕣 ∈ P.P
  · rw [ite_eq_left (Or.inl hr),ite_eq_left (Or.inl hr),add_zero]
    exact root_delta hn C L hc hK P hr
  simp only [hr,hm,or_self,ite_false,parentGap]
  rw [add_comm,← sub_le_iff_le_add]
  exact le_max_right _ _

theorem debt_transfer :
    (∑ P : d.Region, P.price * surviving hn C L hc hK (T := T) P) ≤
      (∑ P : d.Region, P.price * rateAt L P.P) +
      (∑ P : d.Region, P.price * freeDebt hn C L hc hK (T := T) P) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (charged hn C L hc hK P) (d.positive P.level).le

end Reservations.Laminar.HeadSite

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed HeadPole
open Laminar.HeadSite
set_option maxHeartbeats 3900000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n

def proposalBalance (β : ℝ) :=
    (∑ P : (𝔇).Region, P.price * freeDebt 𝕟 C 𝕃 hc ht (T := K₀) P) -
      (poleCost:ℝ)*(3/2-β+precision)

theorem survivor_paid (β : ℝ) :
    survivingBalance hc hx C ht β ≤ proposalBalance hc hx C ht β + activeGift hc 𝕃 := by
  unfold survivingBalance proposalBalance
  linarith only [debt_transfer 𝕟 C 𝕃 hc ht (T:=K₀),rate_sum (s:=s) (hs:=hs) hc hx]

theorem assigned_price {Z : SiteRequests 𝕃} (H : Z.Selection) (E : H.plan.Placed C) (β : ℝ) :
    rootChargeAt hc hx C ht β - atSites 𝕃 (memberBill 𝕃) ≤
      proposalBalance hc hx C ht β + atSites 𝕃 Z.rootNet + (R:ℝ)*(𝕃).art := by
  linarith only [root_charge_saved hc hx C ht β,root_assigned hc hx C ht H E β,
    survivor_paid hc hx C ht β]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.assigned_price
