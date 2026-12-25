import Reservations.CloudAchievedFinite
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! It suffices to check one scalar comparison on a proposed price table.
Evaluate every row at the public uniform threshold. Using the largest
valid exterior charge removes three auxiliary real numbers from the test.
A successful test exhibits a cheap threshold interval in the finite list. -/
noncomputable section
namespace Reservations.Assembly
open Reservations.Review Reservations.Grid.Achieved
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {T K : Finset (Label (n+1))}


def JointPrice (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (W : Realized L T)
    (C : ChildTrees D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ) (E : Finset C.Edge)
    (M : Finset (Fin (C.fullPrescription K).count)) : Prop :=
  let links := ((C.fullPrescription K).withMid M).links L hc ht
  let g := metricData hn hc hx unit ht
  let q := 3/2-uniform+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u
  pairCharges hc L credit + (links.path - pathAt hc links W credit uniform) +
    headAt hc L tab q uniform ≤ (∑ i, spendable W i) +
      (sharedAllowance W hc (g.H D.u) (g.D D.u) uniform +
        shiftRoom (g.H D.u) (g.D D.u) (g.residual D.u)) + chargedAmount C L E

theorem uniform_offer (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (W : Realized L T)
    (C : ChildTrees D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    {E : Finset C.Edge} (hE : ∀ a ∈ E, CreditEdge C L a)
    {M : Finset (Fin (C.fullPrescription K).count)} (sep : MiddleSeparates C L (K:=K) M)
    (price : JointPrice hn hc unit ht W C tab credit E M) :
    let links := ((C.fullPrescription K).withMid M).links L hc ht
    ∃ l ∈ tab.starts, tab.rightPrice links.ledger.F (mergeGap c x K D.u)
      links.ledger.fix l < uniform := by
  intro links
  by_contra! h
  let q := 3/2-uniform+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u
  let σ := links.path - pathAt hc links W credit uniform
  have cover := tab.finite_mean h
  apply lt_irrefl uniform
  refine achieved_price uniform hn hc unit ht W C tab credit q le_rfl hE sep
    (σ:=σ) ?_ le_rfl cover ?_
  · change links.path ≤ pathAt hc links W credit uniform + σ
    unfold σ
    exact le_of_eq (by ring)
  · simp only [finalRoom,sub_self,mul_zero,add_zero]
    exact price

end Reservations.Assembly
#print axioms Reservations.Assembly.uniform_offer
