import Reservations.CloudKruskalFeeTarget
import Reservations.SiteCountInput
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The second lower price retains 0.063 even after the surplus withdrawal -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2900000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem fee_three_margin (full : ∀ R, (L.localPlan R).Full)
    {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l : Fin L.m → ℝ}
    (ht : HighDirections L t) (i : Fin L.m) (hi : highSingle L i) (hs : highSecond L i = true)
    (many : 3 ≤ highCount L i) (hz : (L.trial i).z ≤ 0.5) :
    0.063 + (siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i) ≤
      countedSiteCost L rx p q t l i := by
  have hcheck := fee_three_target L rx i hi hs many hz
  have hsmall := counted_small L rx i hi (full _) ((ht i).1 hi)
  have hb := full_high_exterior L i
  have hinc := (high_amounts_at L rx i hi (full _)).1
  have spare : secondSurplus L i ≤ 0.170 := by rw [secondSurplus]; split <;> norm_num
  rw [countedSiteCost,discountedSiteCost,siteReturn,ite_eq_left hi,lowerNetSiteCost,
    ite_eq_left hi,siteCharge,← hinc,lowerHighRow,highReserve,highSurplus,highUnused]
  linarith only [hcheck,hsmall,hb,spare]

end Reservations.Assembly
