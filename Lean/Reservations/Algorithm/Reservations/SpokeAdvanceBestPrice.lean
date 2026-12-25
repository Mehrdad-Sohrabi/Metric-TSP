import Reservations.SpokeAdvancePaidPlain
import Reservations.SpokeAdvancePaidFive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Keep all four estimates on one outstanding set. Taking the minimum
before summing over regions avoids a fixed matching overhead on empty
sets and preserves all refunds when no exchange is needed. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Region.Schedule Bypass
set_option maxHeartbeats 780000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {C : ChildTrees d} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {l w z : Fin L.m → ℝ}
  {far : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q z l w



def remainingSites (W : Realized L T) (pay : Fin L.m → ℝ) (A : Finset (Fin L.m)) :=
  min ((∑ i ∈ A, max 0 (pay i)) - 18.55 * (Early.Concentration.credit L - Early.credit L))
    (min ((∑ i ∈ A.filter (fun i => ¬readySplit L i), max 0 (pay i)) + 12.55 * offerGain W)
      (min ((∑ i ∈ A.filter (fun i => ¬orientedSplit L i), max 0 (pay i)) + 10.04 * tourRoom W)
           ((∑ i ∈ A.filter (fun i => ¬plainSplit L i), max 0 (pay i)) + 20.66 * tourRoom W)))

theorem site_alternatives (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (ht : HighDirections L z) (hw : WitnessDirections L w)
    (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pay : Fin L.m → ℝ) (A : Finset (Fin L.m))
    (high : ∀ i ∈ A, 0.05 ≤ W.pairPrice i)
    (small : ∀ i ∈ A, W.balance i < L.price i * 0.00319)
    (bound : ∀ i, pay i + 18.55 * Early.funds L i ≤
      Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i) :
    (∑ i ∈ A, max 0 (pay i)) ≤
      remainingSites W pay A + 18.55 * (Early.Concentration.credit L - Early.credit L) := by
  rw [remainingSites,← sub_le_iff_le_add]
  refine le_min le_rfl (le_min ?_ (le_min ?_ ?_))
  · exact sub_le_iff_le_add.mpr (paid_five H E W hc hT ha full hq ht hw pay A high small bound)
  · exact sub_le_iff_le_add.mpr
      (paid_weighted H E W hc hT ha full hq ht hw hn unit pay A high small bound)
  · exact sub_le_iff_le_add.mpr
      (paid_plain H E W hc hT ha full hq ht hw hn unit pay A high small bound)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.site_alternatives
