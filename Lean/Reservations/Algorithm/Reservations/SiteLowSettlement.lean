import Reservations.SiteLowOrdinary
import Reservations.SiteHighDiscount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Charging every low-rate assignment to its physical edge and its fixed credit

The residual records only the required member targets after their assigned
base income, the exact prior-incidence shortfalls, the secondary surcharge,
and the net incidence and exterior balances. All sums use the actual site
and its actual pair of removed members.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def lowPending (i : Fin L.m) (q : Piece (n+1) → ℝ) :=
  lowRequest L rx (smallAssigned L i) (largeAssigned L i) i -
    (lowBase L rx i (L.U i) (q (L.U i)) + lowBase L rx i (L.V i) (q (L.V i)))

def residualLow (i : Fin L.m) (q : Piece (n+1) → ℝ) :=
  lowPending L rx i q + (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
    siteY L L.sideCredit i - Paths.Global.improvement L i -
    unusedFixed L i - lowMargin L rx (smallAssigned L i) i +
    (memberBill L i - lowMembers L rx (smallAssigned L i) i)

variable {L rx} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {C : ChildTrees D}
local notation "𝒵" => fundedRequests L p q t l w

theorem low_fixed_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ)) :
    lowFixed L rx i (L.U i) + lowFixed L rx i (L.V i) ≤ H.fixed E i := by
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have h1 := (low_fixed_at L rx (full _) hz (((hq i).2 hz).1 (L.U i) hu)).1
  have h2 := (low_fixed_at L rx (full _) hz (((hq i).2 hz).1 (L.V i) hv)).1
  have h : q i (L.U i) + q i (L.V i) ≤ (𝒵).total i := by
    rw [total_eq,low_pool_eq _ _ _ _ _ hz,low_pool_eq _ _ _ _ _ hz]
    exact le_add_of_le_of_nonneg (add_le_add (le_max_right ..) (le_max_right ..)) (le_max_left ..)
  have hx' : (Sites.σ:ℝ)*(𝒵).total i ≤ H.fixed E i := H.fixed_min E i
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h sigma_nn,hx']

theorem low_settlement (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ)) :
    discountedSiteCost L rx p q t l i ≤
      (𝒵).ordinary i + H.fixed E i + residualLow L rx i (q i) := by
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have h1 := low_gross_paid p t l w hq hz hu
  have h2 := low_gross_paid p t l w hq hz hv
  have h3 := low_fixed_paid H E full hq hz
  have h : q i (L.U i) + q i (L.V i) ≤ (𝒵).total i := by
    rw [total_eq,low_pool_eq _ _ _ _ _ hz,low_pool_eq _ _ _ _ _ hz]
    exact le_add_of_le_of_nonneg (add_le_add (le_max_right ..) (le_max_right ..)) (le_max_left ..)
  have hh : ¬ highSingle L i := fun h => hz.not_ge (Incidence.paperPolicy.ordered'.trans h.1)
  rw [discountedSiteCost,siteReturn,ite_eq_right hh,lowerNetSiteCost,ite_eq_right hh,
    allSiteCost,ite_eq_left hz,SiteRequests.ordinary,inTotal]
  unfold residualLow lowPending lowRow lowContactCost lowBase
  dsimp only
  rw [show (L.step i).U = L.U i from rfl,show (L.step i).V = L.V i from rfl]
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h gamma_nn]

end Reservations.Assembly
