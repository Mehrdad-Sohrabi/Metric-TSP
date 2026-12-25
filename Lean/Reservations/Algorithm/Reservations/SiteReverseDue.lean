import Reservations.SiteReverseLarge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The sole selected needy member with assigned partner in §12. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w




def reverseDue (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  reverseDemand L i + needyCap L i + wideSurcharge L rx i +
    (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
      siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i - savingPair L i

theorem reverse_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleReverse L i) :
    extraPrice rx H E a (supplement L rx) i ≤ reverseDue L rx i := by
  have hs := h.2.2.1
  have h1 := reverse_needy H ha hq hw h hs
  have h2 := reverse_partner H ha hq hw h
  have h3 := reverse_base rx h (q i (largerEnd L i))
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (extraNet rx H a (supplement L rx) i)
  have h6 := low_aggregate H E full hq a (supplement L rx) h.1
  have cap : ((min 0.084 (Sites.γ * (exactSmall L rx i + exactLarge L rx i) / 2):ℚ):ℝ) =
      needyCap L i := by
    rw [needyCap,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,exactSmall_cast,
      exactLarge_cast,show ((0.084:ℚ):ℝ) = 0.084 by norm_num,show ((2:ℚ):ℝ) = 2 by norm_num]
    rfl
  rw [residualLow,lowPending,lowRequest,hs,Sites.Low.required,ite_eq_right (reverse_large rx h).not_ge,
    ite_eq_right Bool.false_ne_true,Sites.Low.needCredit,Rat.cast_add,Rat.cast_add,Rat.cast_add,
    cap,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,exactRate_cast,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl,
    lowMembers,Rat.cast_add,Rat.cast_mul,memberBill_ordered] at h6
  have hm := Grid.sc_le (min_le_right Sites.G
    (Sites.G₂credit + Sites.Pb (exactRate L rx i) (exactLarge L rx i)))
  rw [Rat.cast_add] at hm
  rw [hs] at h2
  rw [show Sites.γ = gamma from rfl] at h3
  rw [reverseDue,hs,savingPair]
  linarith only [h1,h2,h3,h4,h5,h6,hm,Paths.Global.improvement_nn L i]
end Reservations.Assembly
