import Reservations.SiteNextAnchors
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Reserving the common bonus site by site

Both connector prices retain the same full-list margin. Their combined
contribution at a site is 14.55 times its balance and unused premium.
The spoke entry still uses its own comparison.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

def shareAt (W : Realized L T) (i : Fin L.m) := W.balance i + W.unspent i

def netBill (rx : RationalData x) (H : (𝒵).Selection)
    (a : Fin L.m → ℝ) (W : Realized L T) (i : Fin L.m) :=
  finalBill rx H a W i - 14.55 * shareAt W i

theorem share_nn (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
    (i : Fin L.m) : 0 ≤ shareAt W i :=
  add_nonneg (W.balance_nonneg hc hT i) (W.unspent_nonneg i)

theorem factor_value (W : Realized L T) (hc : IsMetric c) :
    14.55 * (W.bonus + offerGain W) ≤ factorBill W hc := by
  have h : W.bonus + offerGain W ≤ available W := le_max_right _ _
  unfold factorBill splitValue laterValue
  linarith only [h,le_max_right (0:ℝ) (windowBalance L hc),le_max_left (0:ℝ) (windowBalance L hc)]

theorem net_total (rx : RationalData x) (H : (𝒵).Selection)
    (a : Fin L.m → ℝ) (W : Realized L T) :
    (∑ i, finalBill rx H a W i) = (∑ i, netBill rx H a W i) + 14.55 * W.bonus := by
  simp only [netBill,sum_sub_distrib,←mul_sum]
  exact (sub_add_cancel _ _).symm

theorem net_paid (rx : RationalData x) (H : (𝒵).Selection)
    (a : Fin L.m → ℝ) (W : Realized L T) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
    {events : Finset ℝ} (P : Spokes.Partition events)
    {surviving child : ℝ}
    (bound : ∀ z, ∀ hz : z ∈ P.cells,
      (∑ i, netBill rx H a W i) + surviving - child +
        spokeCost W hc rx (charge rx full P)
          (due (levels L rx) (board L rx full) (legal P hz) hc hT W) ≤
      14.55 * offerGain W) :
    Ledger W hc rx full hT ((∑ i, finalBill rx H a W i) + surviving - child) := by
  refine paid_of_due W hc rx full hT P fun z hz => ?_
  rw [net_total]
  linarith only [bound z hz,factor_value W hc]

theorem pair_price_bound (hi : lowPairUsed L i)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ) (W : Realized L T) :
    netBill rx H a W i + 0.70 * (L.price i * Grid.retained W i) + 19.66 * W.balance i ≤
      L.price i * farDue L i := by
  have nf := mul_nonneg (sitePrice_nonneg L i) (fixedSurplus_nn W i)
  have nc : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  rw [netBill,finalBill,ite_eq_left hi,shareAt,localFunds]
  linarith only [nf,mul_nonneg (sitePrice_nonneg L i) nc,W.unspent_nonneg i]

theorem pair_positive (hi : lowPairUsed L i)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    {H : (𝒵).Selection} (pos : 0 < netBill rx H a W i) :
    0 < farDue L i := by
  have hh := pair_price_bound hi hc hT rx H a W
  by_contra! neg
  linarith only [hh,pos,mul_nonpos_of_nonneg_of_nonpos (sitePrice_nonneg L i) neg,
    mul_nonneg (sitePrice_nonneg L i) (retained_nn W i),W.balance_nonneg hc hT i]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.net_paid
#print axioms Reservations.Assembly.Discount.Cutoff.pair_positive
