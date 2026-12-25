import Reservations.SiteRootNet
import Reservations.SiteAssignedPair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Clearing and the low direct assigned cases

After root cancellation the signed residual on two assigned selected
members is bounded by their activation terms and the remaining last
column. At a directly paid site even this column is covered.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem half_clear (Z : SiteRequests L) (i : Fin L.m) {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) : Z.rootAdd i U + rootHalfExcess x U ≤ Z.headAdd i U := by
  refine le_trans ?_ (Z.rootAdd_offset i U)
  have he : 0 ≤ Grid.excess x U := by
    rw [HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)]
    exact (L.site i).child_excess hx (L.removal_parent i hu)
  rw [rootExcess,rootHalfExcess]
  split
  · linarith only [mul_nonneg gamma_nn he]
  exact le_rfl

theorem root_pair (Z : SiteRequests L) (i : Fin L.m) :
    Z.rootAdd i (L.U i) + Z.rootAdd i (L.V i) + pairClearing L i ≤
      Z.headAdd i (L.U i) + Z.headAdd i (L.V i) := by
  rw [pairClearing,← ends_permute L i (rootHalfExcess x)]
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  linarith only [half_clear L Z i hu,half_clear L Z i hv]

def afterAssigned (i : Fin L.m) :=
  selectedColumn L rx i + (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
    siteY L L.sideCredit i - Paths.Global.improvement L i -
    unusedFixed L i - lowMargin L rx (smallAssigned L i) i

theorem afterAssigned_direct (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m)
    (hz : (L.trial i).z < (k0:ℝ)) (hd : lowDirect L i) :
    afterAssigned L rx i + componentFees L i ≤ -0.024 := by
  rw [afterAssigned]
  linarith only [selectedColumn_upper L rx i,direct_low_credit L rx full i hz hd,
    unusedFixed_nonneg L i,Paths.Global.improvement_nn L i]

variable {L rx} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {C : ChildTrees D}

theorem root_assigned_remainder (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (p t l w : Fin L.m → ℝ) {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    (ha : bothAssigned L i) :
    rootNetRemainder L rx p q t l w i ≤ pairActivation L rx i (q i) + afterAssigned L rx i := by
  let Z := fundedRequests L p q t l w
  have hp {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) : q i U ≤ 1-(L.trial i).z :=
    (low_fixed_at L rx (full _) hz (((hq i).2 hz).1 U hu)).2.2
  have h1 := assigned_pending L rx Z i ha hz (q i)
    (hp (smallerEnd_spec L i).1) (hp (largerEnd_spec L i).1)
  rw [rootNetRemainder]
  rw [ite_eq_left hz,residualLow,afterAssigned]
  linarith only [h1,root_pair L Z i]

theorem root_assigned_direct (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (p t l w : Fin L.m → ℝ) {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    (ha : bothAssigned L i) (hd : lowDirect L i) :
    rootNetRemainder L rx p q t l w i ≤
      pairActivation L rx i (q i) - 0.024 - componentFees L i := by
  linarith only [root_assigned_remainder full hq p t l w hz ha,afterAssigned_direct L rx full i hz hd]

end Reservations.Assembly
