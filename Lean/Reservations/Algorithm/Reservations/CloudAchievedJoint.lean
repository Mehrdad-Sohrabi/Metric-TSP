import Reservations.CloudAchievedOffer
import Reservations.RegionalCreditPlacement
import Reservations.RegionalCreditExact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The joint price on a specified retention table

Evaluate both comparisons at the public target. The machine need only
supply the actual selected records and an upper bound for the price.
The middle subset below is the one used on those records.
-/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 4300000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {T K : Finset (Label (n+1))} (hc : IsMetric c)
  (ht : IsKruskal (-c) K) (W : Realized L T) (C : ChildTrees D)

theorem debit_at_target (mid : Finset (Fin (C.fullPrescription K).count))
    (cap : let links := ((C.fullPrescription K).withMid mid).links L hc ht
      links.path - pathAt hc links W L.sideCredit uniform ≤
        -((R:ℝ)*L.art) - atSites L (Paths.Global.improvement L)) :
    let links := ((C.fullPrescription K).withMid mid).links L hc ht
    links.path - pathAt hc links W L.sideCredit uniform ≤
      pathDebit hc ht W C uniform - atSites L (Paths.Global.improvement L) := by
  intro links
  exact le_sub_iff_add_le.mpr (le_min (le_sub_iff_add_le.mp cap)
    (add_le_add (sub_le_sub le_rfl (pathAt_mono (C.fullPrescription K) L hc ht W L.sideCredit
      uniform (empty_subset mid))) le_rfl))

theorem joint_head_at_target (tab : Retention.Table)
    {score reference saving rebate ε : ℝ}
    (bound : headAt hc L tab score uniform ≤ reference - rebate + (extCost:ℝ)*ε)
    (ext : score + saving/(extCost:ℝ) + ε ≤
      3/2-uniform+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u) :
    headAt hc L tab (3/2-uniform+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
      uniform ≤ reference - rebate - saving := by
  have pos : 0 < (Column.extCost:ℝ) :=
    by exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
  have h := mul_le_mul_of_nonneg_left ext pos.le
  rw [mul_add (extCost:ℝ),mul_add (extCost:ℝ),mul_div_cancel₀ _ pos.ne'] at h
  unfold headAt at bound ⊢
  linarith only [bound,h]

theorem joint_price_at_target (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (rx : RationalData x)
    {Z : SiteRequests L} (H : Z.Selection) (E : H.plan.Placed C)
    (tab : Retention.Table) (mid : Finset (Fin (C.fullPrescription K).count))
    {X : Finset C.Edge} {surplus score reference saving rebate ε : ℝ}
    (disjoint : Disjoint X E.credited) (edges : ∀ a ∈ E.credited, CreditEdge C L a)
    (valid : ∀ a ∈ X, CreditEdge C L a) (extra : surplus ≤ chargedAmount C L X)
    (cap : let links := ((C.fullPrescription K).withMid mid).links L hc ht
      links.path - pathAt hc links W L.sideCredit uniform ≤
        -((R:ℝ)*L.art) - atSites L (Paths.Global.improvement L))
    (head : headAt hc L tab score uniform ≤ reference - rebate + (extCost:ℝ)*ε)
    (ext : score + saving/(extCost:ℝ) + ε ≤
      3/2-uniform+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (bill : let m := metricData hn hc hx unit ht
      (∑ i, Discount.rest rx W (physicalPrice H E) i) +
        (reference + pathDebit hc ht W C uniform) -
        (Reservations.Directed.childRoom hc L + saving + rebate + surplus) +
        Discount.Cutoff.earnings rx W ≤
        sharedAllowance W hc (m.H D.u) (m.D D.u) uniform +
          shiftRoom (m.H D.u) (m.D D.u) (m.residual D.u)) :
    (∀ a ∈ X ∪ E.credited, CreditEdge C L a) ∧
    JointPrice hn hc unit ht W C tab (fun _ _ => 0) (X ∪ E.credited) mid := by
  let links := ((C.fullPrescription K).withMid mid).links L hc ht
  let m := metricData hn hc hx unit ht
  let room := sharedAllowance W hc (m.H D.u) (m.D D.u) uniform +
          shiftRoom (m.H D.u) (m.D D.u) (m.residual D.u)
  have path := debit_at_target hc ht W C mid cap
  have h := joint_head_at_target hc tab head ext
  have pair := price_joint_sites W H E rx hc links uniform
    (room:=room+surplus) (head:=reference-rebate) (saving:=saving) path
    (by dsimp only at bill; unfold room m; linarith only [bill])
  rw [← add_assoc _ room surplus, add_right_comm _ surplus (chargedAmount C L E.credited)] at pair
  obtain ⟨good,total⟩ := add_placement_credit disjoint edges valid extra pair
  exact ⟨good,(add_le_add le_rfl h).trans total⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.joint_price_at_target
