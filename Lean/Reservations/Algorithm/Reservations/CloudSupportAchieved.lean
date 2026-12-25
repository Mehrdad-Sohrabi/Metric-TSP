import Reservations.CloudAchievedOffer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Purchases from a finite list of candidate tours

An offer at price b means that the actual candidate list contains a
valid tour of cost at most b, measured in original input units.
The choice of witness may depend on the retention interval.
-/
noncomputable section
namespace Reservations.Assembly
open Reservations.Review Reservations.Grid.Achieved
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {T K : Finset (Label (n+1))}

structure FiniteRows (scale : ℝ) (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (W : Realized L T)
    (offer : ℝ → Prop) where
  C : ChildTrees D
  tab : Retention.Table
  credit : D.Region → Bands.Region.Step (n+1) → ℝ
  E : Finset C.Edge
  hE : ∀ a ∈ E, CreditEdge C L a
  M : Finset (Fin (C.fullPrescription K).count)
  sep : MiddleSeparates C L (K:=K) M
  price : JointPrice hn hc unit ht W C tab credit E M
  cover : let links := ((C.fullPrescription K).withMid M).links L hc ht
    ∀ l ∈ tab.starts, offer (tab.rightPrice links.ledger.F
      (mergeGap c x K D.u) links.ledger.fix l * scale)

theorem FiniteRows.paid {y scale : ℝ} {hn : 3 ≤ n+1} {hc : IsMetric c}
    {unit : lpCost c x = 1} {ht : IsKruskal (-c) K} {W : Realized L T}
    {offer : ℝ → Prop} (rows : FiniteRows scale hn hc unit ht W offer)
    (hscale : 0 < scale) (accept : ∀ b, offer b → y ≤ b) :
    y < uniform * scale := by
  obtain ⟨l,hl,hprice⟩ := uniform_offer hn hc unit ht W rows.C rows.tab rows.credit
    rows.hE rows.sep rows.price
  exact (accept _ (rows.cover l hl)).trans_lt (mul_lt_mul_of_pos_right hprice hscale)

end Reservations.Assembly
#print axioms Reservations.Assembly.FiniteRows.paid
