import Reservations.RegionalCreditUpperLocal
import Reservations.CloudKruskalFeeUpper
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # An estimate at the unrounded price passes through the physical plan. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)
  {a : Fin L.m → ℝ} {C : ChildTrees D}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {T : Finset (Label (n+1))}
local notation "𝒵" => fundedRequests L p q t l w


variable {L rx}

theorem fee_revised_upper (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hw : WitnessDirections L w)
    (hk : (k0:ℝ) ≤ (L.trial i).z)
    (under : actualPrice rx H E a i + 0.062563*((L.step i).increase (L.site i):ℝ) ≤
      activeAmount L rx i) :
    Discount.rest rx W (revisedPrice rx H E a (fundedSupplement L rx)) i +
      L.price i * siteReserve L i +
      0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤ 0 := by
  have closed : ¬lowOpen L i := fun h => hk.not_gt h.1
  have reserve : siteReserve L i = 0 := by
    rw [siteReserve,paidOmission,ite_eq_right (fun h => hk.not_gt h.1),
      openOmission,ite_eq_right (fun h => closed h.1.1),add_zero]
  have reduce := extra_rest_le rx H E a (fundedSupplement_valid H hq hw) ht W closed
  have base := mul_le_mul_of_nonneg_left under (sitePrice_nonneg L i)
  rw [activeAmount_eq,Discount.payment] at base
  have paid : Discount.rest rx W (actualPrice rx H E a) i +
      0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤ 0 := by
    rw [Discount.rest]
    split at base <;> rename_i h
    · rw [ite_eq_left h]
      linarith only [base]
    · rw [ite_eq_right h]
      linarith only [base,spendable_nn W hc hT i]
  rw [reserve,mul_zero,add_zero]
  have rev : Discount.rest rx W (revisedPrice rx H E a (fundedSupplement L rx)) i ≤
      Discount.rest rx W (actualPrice rx H E a) i := by
    unfold Discount.rest
    rw [revised_closed H E a rx _ closed]
    exact reduce
  linarith only [rev,paid,share_nn hc hT W i]

end Reservations.Assembly.Discount.Cutoff
