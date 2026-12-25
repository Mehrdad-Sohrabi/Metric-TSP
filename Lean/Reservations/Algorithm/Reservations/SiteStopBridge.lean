import Reservations.SiteStopMatch
import Reservations.SiteStopPrice
import Reservations.SiteStopRegional
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Restoration stopping from the reverse-completed trees -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 2500000
set_option maxRecDepth 6700
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
variable (rx : RationalData x)



local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n

theorem restored_rows {Z : SiteRequests 𝕃} (H : Z.Selection) (a : Fin (𝕃).m → ℝ)
    (rev : ReverseCover 𝕃 C) {ε : ℝ} (he : 0 < ε) :
    ∃ tab, StoppedOpen hc hx C ht hn2 tab ∧
      ∀ β, headAt hc 𝕃 tab ((𝕃).mixedScore 𝕄) β ≤
        restoredCharge hc hx C ht rx H a β + (gamma:ℝ)*ε := by
  refine stopped_payment hc hx C ht hn2 rx H a ?_ he
  intro z _
  refine safe_geometric 𝕟 C 𝕃 hc ht 𝕣 hn2 ht _ z ?_
  intro U hs q X ok j b hown hside hw hB hU hLast
  exact Assembly.Stop.region_floor
    (paperHeadsWith_spec 𝕟 (keep := initKeep x 𝕣 (Retention.eta z))
      (htop := initKeep_top x 𝕣 _) (hsingle := initKeep_single x 𝕣 _) C
      (sitePortion (T := K₀) C) ht 𝕣)
    ht hc rev hs (X:=X) ok j b hown hside hw hB hU hLast

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.restored_rows
