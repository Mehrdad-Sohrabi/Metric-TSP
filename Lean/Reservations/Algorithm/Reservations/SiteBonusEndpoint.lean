import Reservations.SiteBonusLedger
import Reservations.SiteBonusChoice
import Reservations.SiteAccessMute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Assembling the assigned high-site saving with both directions
The same physical table serves all tour lower bounds. There is no
assumption on an assigned gain, a clearing, or a restoration price.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 980000
set_option maxRecDepth 6700
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
variable (rx : RationalData x)


def pairedBalance (Z : SiteRequests 𝕃) (β : ℝ) :=
  activationBalance hc hx C ht (activated 𝕃 rx) (Z.pairAt rx)
    (rateMap (L:=𝕃) (bonusRate 𝕃 rx)) β

theorem paired_price {p : Fin (𝕃).m → ℝ} {q : Fin (𝕃).m → Piece (n+1) → ℝ}
    {t l w : Fin (𝕃).m → ℝ} (H : (fundedRequests 𝕃 p q t l w).Selection)
    (E : H.plan.Placed C) {a : Fin (𝕃).m → ℝ} (ha : FarDirections 𝕃 a)
    (K : H.Additional C (farPortion 𝕃 a)) (P : pairCovered 𝕃 rx C)
    (hT : HighDirections 𝕃 t) (hw : WitnessDirections 𝕃 w) (β : ℝ) :
    retainedCharge hc hx C ht (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a)) β -
      atSites 𝕃 (memberBill 𝕃) ≤ pairedBalance hc hx C ht rx (fundedRequests 𝕃 p q t l w) β +
      atSites 𝕃 (fun i => H.enabledNet (farPortion 𝕃 a) (enabled 𝕃 rx) (pairPortion 𝕃 rx) i -
        assignedGain 𝕃 rx i (t i)) + (R:ℝ)*(𝕃).art := by
  exact bonus_price hc hx C ht rx H E (far_compatible H hT hw ha) K P (bonusRate 𝕃 rx)
    (fun i U _ => bonusRate_range 𝕃 rx i U) (fun i => assignedGain 𝕃 rx i (t i))
    (fun i => assignedGain_bound rx p q l w hT i) β

theorem paired_rows {p : Fin (𝕃).m → ℝ} {q : Fin (𝕃).m → Piece (n+1) → ℝ}
    {t l w : Fin (𝕃).m → ℝ} (H : (fundedRequests 𝕃 p q t l w).Selection)
    (E : H.plan.Placed C) {a : Fin (𝕃).m → ℝ} (ha : FarDirections 𝕃 a)
    (K : H.Additional C (farPortion 𝕃 a)) (P : pairCovered 𝕃 rx C)
    (hT : HighDirections 𝕃 t) (hw : WitnessDirections 𝕃 w) {ε : ℝ} (he : 0 < ε) :
    ∃ tab, SmallerOpen hc hx C ht hn2 tab ∧ ∀ β,
      headAt hc 𝕃 tab ((𝕃).mixedScore 𝕄) β - atSites 𝕃 (memberBill 𝕃) ≤
      pairedBalance hc hx C ht rx (fundedRequests 𝕃 p q t l w) β +
      atSites 𝕃 (fun i => H.enabledNet (farPortion 𝕃 a) (enabled 𝕃 rx) (pairPortion 𝕃 rx) i -
        assignedGain 𝕃 rx i (t i)) + (R:ℝ)*(𝕃).art + (gamma:ℝ)*ε := by
  obtain ⟨tab,h,h'⟩ := retained_rows hc hx C ht hn2 (activated 𝕃 rx)
    (H.stopAt (farPortion 𝕃 a)) he
  exact ⟨tab,h,fun β => by
    refine (sub_le_sub (h' β) (le_refl (atSites 𝕃 (memberBill 𝕃)))).trans ?_
    rw [add_sub_right_comm]
    exact add_le_add (paired_price hc hx C ht rx H E ha K P hT hw β) le_rfl⟩

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.paired_rows
