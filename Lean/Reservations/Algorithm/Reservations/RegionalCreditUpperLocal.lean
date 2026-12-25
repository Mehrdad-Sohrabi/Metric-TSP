import Reservations.RegionalCreditUpper
import Reservations.ProposalNextFinal
import Reservations.SiteNextReserve
import Reservations.SpokeAdvanceSupplement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! All upper sites are affordable at the realized price, including the
first high interval, before spending any of the connector gain. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {T : Finset (Label (n+1))}
  {a : Fin L.m → ℝ} {C : ChildTrees D}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m}
local notation "𝒵" => fundedRequests L p q t l w

theorem actual_upper_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (hk : (k0:ℝ) ≤ (L.trial i).z) :
    Discount.rest rx W (revisedPrice rx H E a (fundedSupplement L rx)) i +
      L.price i * siteReserve L i - 14.55 * shareAt W i ≤ 0 := by
  have closed : ¬lowOpen L i := fun h => hk.not_gt h.1
  have reserve : siteReserve L i = 0 := by
    rw [siteReserve,paidOmission,ite_eq_right (fun h => hk.not_gt h.1),
      openOmission,ite_eq_right (fun h => closed h.1.1),add_zero]
  rw [reserve,mul_zero,add_zero,sub_nonpos]
  refine le_trans ?_ (mul_nonneg (by norm_num) (share_nn hc hT W i))
  have reduce := extra_rest_le rx H E a (fundedSupplement_valid H hq hw) ht W closed
  unfold Discount.rest
  rw [revised_closed H E a rx _ closed]
  refine reduce.trans ?_
  have spare : 0 ≤ if i ∈ activeSpokes L rx then 0 else spendable W i := by
    split
    · exact le_rfl
    exact spendable_nn W hc hT i
  have localPaid : localRemainder rx H a i - H.stoppedRefund rx a i ≤ 0 →
      rest rx W (actualPrice rx H E a) i ≤ 0 := fun h =>
    (actual_rest_le H E W ha full hp hq ht hl hw secondary positive i).trans
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sitePrice_nonneg L i) h).trans spare))
  by_cases hi : highSingle L i
  case neg => exact localPaid (stopped_middle_cost H a hk hi)
  by_cases h : mateDifference x (L.step i) ≤ (L.trial i).z ∨ 2 ≤ (L.step i).increase (L.site i)
  · have fee : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    exact localPaid (by linarith only [fee,stopped_high_cost (rx:=rx) H a hi h])
  have hd := lt_of_not_ge (not_or.mp h).1
  have under : actualPrice rx H E a i ≤ activeAmount L rx i ∨
      localRemainder rx H a i - H.stoppedRefund rx a i ≤ 0 := by
    by_cases h1 : countFirst L i
    · have off : i ∉ activeSpokes L rx := fun h => by
        linarith only [h1.2.1,(mem_filter.mp h).2.2.1]
      left
      rw [activeAmount,ite_eq_right off]
      exact count_full_price H E ha full hp hq ht hl hw h1 hd
    by_cases h0 : (L.step i).increase (L.site i) = 0
    · exact .inl (primary_full_price H E ha full hp hq ht hl hw hi h1 h0 hd (positive i))
    exact .inr (by linarith only [secondary_upper_cost H a hl hw hi h1 h0])
  rcases under with under|under
  swap
  · exact localPaid under
  rw [Discount.rest,sub_nonpos]
  refine (mul_le_mul_of_nonneg_left under (sitePrice_nonneg L i)).trans ?_
  rw [activeAmount_eq,Discount.payment]
  split
  · exact le_rfl
  exact spendable_nn W hc hT i

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.actual_upper_paid
