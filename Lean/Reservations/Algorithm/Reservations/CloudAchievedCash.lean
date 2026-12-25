import Reservations.CloudKruskalFeeMate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Direct comparison of the selected discounted retention table with
the public threshold. The reference tariff cancels between two ledger
entries and is never an alternative execution of the algorithm. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 2800000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T K : Labels (n+1)} (W : Realized L T)
    (hc : IsMetric c) (rx : RationalData x) (pay : Fin L.m → ℝ)

def targetRoom (W : Realized L T) : ℝ :=
  W.plan.oldPrice x (Windows.clipped d) + 1/2 - uniform

def mateTest (H D₀ : ℝ) : ℝ :=
  3/2 + D₀ - (Grid.baseline W H).full -
    (Grid.floorPrice L hc + (earnings rx W +
      (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) -
      (18.55 * (priceSlack W - L.joint hc - Shore.credit L pay) +
        Reservations.Directed.childRoom hc L))/2.70)

theorem cash_at_target (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T)
    (hscore : let g := metricData (by omega) hc hx unit ht
      totalScore W hc (g.H d.u) ≤ 3/2 + g.D d.u - uniform)
    (spokes : let g := metricData (by omega) hc hx unit ht
      uniform ≤ mateTest W hc rx pay (g.H d.u) (g.D d.u)) :
    let g := metricData (by omega) hc hx unit ht
    14.55*W.bonus + 21.85*targetRoom W + postSpokeRoom W hc +
      earnings rx W + (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) +
      18.55*Shore.credit L pay ≤
        sharedAllowance W hc (g.H d.u) (g.D d.u) uniform +
        Reservations.Directed.childRoom hc L := by
  intro g
  have connector : (baseline W (g.H d.u)).full + (priceSlack W + W.bonus + targetRoom W) ≤
      3/2+g.D d.u-uniform := by
    have eq := tourRoom_eq W hc hT hn unit ht
    dsimp only [targetRoom,g] at *
    unfold tourRoom at eq
    linarith only [eq]
  have room := shared_after_spokes W hc (g.H d.u) (g.D d.u) uniform
    (offer:=targetRoom W) (earnings:=earnings rx W +
      (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) + 18.55 * Shore.credit L pay)
    (child:=Reservations.Directed.childRoom hc L) hscore connector
  have paid := room (by
    rw [show earnings rx W + (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) + 18.55 * Shore.credit L pay -
        (18.55 * (priceSlack W - L.joint hc) + Reservations.Directed.childRoom hc L) =
      earnings rx W + (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) - (18.55 * (priceSlack W - L.joint hc - Shore.credit L pay) +
        Reservations.Directed.childRoom hc L) by ring]
    dsimp only [mateTest] at spokes
    dsimp only [g]
    linarith only [spokes])
  unfold postSpokeRoom
  linarith only [paid]

theorem direct_cost {tariff direct saving spare charge early bonus debt first pole gain
      b rebateCost neg fees inc secondary due targeted post credit paid
      exterior shared child earn shift γ : ℝ}
    (amount : tariff - saving + spare ≤ due + 18.55*early + 14.55*bonus + debt - first - pole)
    (reclaim : debt ≤ γ*gain + tariff - direct + spare + b + pole)
    (mates : inc + secondary + rebateCost ≤ neg + fees)
    (regular : due + neg ≤ paid + 21.85*targeted + inc + secondary)
    (offset : 18.55 * credit = 18.55 * early + paid)
    (funds : 14.55 * bonus + 21.85*targeted + post + earn + fees + 18.55*credit ≤ shared + child)
    (room : 0 ≤ post + first + shift)
    (score : saving + b ≤ exterior + charge) :
    direct - charge - (γ*gain - rebateCost) - (child+exterior) + earn ≤ shared + shift := by
  linarith only [amount,reclaim,mates,regular,offset,funds,room,score]

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.cash_at_target
#print axioms Reservations.Manuscript.Sparse.Shore.direct_cost
