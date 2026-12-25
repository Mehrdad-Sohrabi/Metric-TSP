import Reservations.CloudKruskalDirected
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! At the full secondary rate, choosing the cheaper deficit pays for both anchor premiums. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly Discount.Cutoff Spokes
open Bands.Region.Schedule Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i : Fin L.m} {U V : Piece (n+1)}
  {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ} {e : Label (n+1)}

private theorem bridge_budget (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Mate.Tight W pay i) (pos : 0 < pay i) :
    0 ≤ farRemainder L i ∧ farRemainder L i ≤
      0.062563 - 0.519 * (L.memberDeficit i + partnerDeficit L i) -
        1.265 * mateDifference x (L.step i) := by
  have hp := (direct_off L pr.1.far.1.2.1).1
  constructor
  · by_contra! neg
    linarith only [pos,pr.2,W.balance_nonneg hc hT i,
      mul_nonpos_of_nonneg_of_nonpos (sitePrice_nonneg L i) neg.le]
  rw [farRemainder]
  linarith only [preserved_connector L i hp,deficit_parts L i hp,
    (L.localPlan _).primary_deficit hx (L.in_plan i) hp,(L.valid i).2.1,(L.valid i).2.2.2,
    ((L.localPlan _).high_bounds hx (L.in_plan i)).1,savingPair_nonneg L i,
    Paths.Global.improvement_nn L i]

theorem charge_left_min (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Mate.Tight W pay i) (pos : 0 < pay i)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (sm : L.memberDeficit i ≤ partnerDeficit L i) :
    pay i ≤ 2.68 * (L.adjustedUnit i * (0.07204 -
      (L.memberDeficit i + L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A))) := by
  have row := bridge_budget hc hT pr pos
  have h : farRemainder L i ≤ 2.68 * (1+(Column.u:ℝ)) * (0.07204 - L.memberDeficit i) := by
    norm_num [Column.u]
    linarith only [row.1,row.2,sm,L.memberDeficit_nonneg hx i,(L.localPlan _).mateDifference_nn (L.in_plan i)]
  have core := mul_le_mul_of_nonneg_left h (sitePrice_nonneg L i)
  have px := Bypass.anchor_credit (U:=L.U i) hc hT pr.1 (mem_insert_self ..) X
  have py := Bypass.anchor_credit (U:=L.V i) hc hT pr.1 (mem_insert_of_mem (mem_singleton_self _)) Y
  unfold adjustedUnit at px py ⊢
  linarith only [pr.1.due,core,px,py,W.balance_nonneg hc hT i]

theorem charge_right_min (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Mate.Tight W pay i) (pos : 0 < pay i)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (sm : partnerDeficit L i ≤ L.memberDeficit i) :
    pay i ≤ 2.68 * (L.adjustedUnit i * (0.07204 -
      (Rotation.shortfall L i + L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A))) := by
  have row := bridge_budget hc hT pr pos
  have h : farRemainder L i - 19.66 * (Column.ds:ℝ) * mateDifference x (L.step i) ≤
      2.68 * (1 + (Column.u:ℝ)) * (0.07204 - Rotation.shortfall L i) := by
    norm_num [Rotation.shortfall,Column.ds,Column.rho,Column.u]
    linarith only [row.1,row.2,sm,partner_nonneg L i,(L.localPlan _).mateDifference_nn (L.in_plan i)]
  have core : L.price i * farRemainder L i - 19.66 * Mate.reserveAt L i ≤
      2.68 * (L.adjustedUnit i * (0.07204 - Rotation.shortfall L i)) := by
    unfold Mate.reserveAt adjustedUnit
    linarith only [mul_le_mul_of_nonneg_left h (sitePrice_nonneg L i)]
  have px := Mate.anchor (U:=L.U i) hc hT pr.1 (mem_insert_self ..) X
  have py := Mate.anchor (U:=L.V i) hc hT pr.1 (mem_insert_of_mem (mem_singleton_self _)) Y
  linarith only [pr.2,core,px,py,Mate.free hc hT pr.1 X]

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.charge_left_min
#print axioms Reservations.Manuscript.Sparse.Shore.charge_right_min
