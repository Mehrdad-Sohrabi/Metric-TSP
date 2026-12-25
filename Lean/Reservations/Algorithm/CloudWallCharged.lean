import CloudWallDynamic
import CloudWallCart
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Price the actual finite repair for a chosen cart, with an arbitrary
valid system of internal trees that attains the Kruskal bound. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Paper.Cable
set_option maxHeartbeats 3200000
set_option maxRecDepth 12500
variable {n : ℕ} [NeZero n] {q : Reservations.Prices n} {x : Vec n}
  {d : Bands (realCost q) x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n} {h : ℝ}
  {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {hc : IsMetric (realCost q)} {hT : Bands.Greedy L.priorityKey T}
  {Y : ℤ → Piece n → Labels n} {W : Realized L T}
  {es : Rows} {rows : List Paper.Cable.Source}
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT
local notation "δ" => Windows.clipped d

theorem Repriced.charged (R : Repriced J A hh hc hT W Y W.bonus)
    (hn : 3 ≤ n) (hq : Reservations.Metric q) (unit : lpCost (realCost q) x = 1)
    (ht : IsKruskal (-(realCost q)) K)
    (hprice : cost (δ) ((ℱ).edited Y) - (ℱ).correction ≤
        cost (δ) W.plan.full + ((ℱ).windows hT).earned)
    (S : R.switches.Rule) (w : S.switches.Printed (realCost q) es rows) :
    let g := Grid.metricData hn hc hx unit ht
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ 3/2 + g.D d.u - (Grid.baseline W (g.H d.u)).full -
        (Grid.floorPrice L hc + (ℬ).liveTotal) := by
  obtain ⟨tour,t⟩ := S.core_charged hn hq hx (δ) (fun _ => d.adjusted_ge _)
    ((ℱ).units R.e) ((ℱ).widthsAt R.e) ((ℬ).atTime ∘ R.e) R.price R.restore w
  rw [unit,(ℱ).correction_eq R.switches R.e R.agree] at t
  have exactBase := Grid.full_slack_eq W hc hn unit ht hT
  rw [show (fun e => d.adjusted (realCost q e)) = (δ) by rfl] at exactBase
  have old : ordinarySavings W.plan x (δ) =
      ((∑ i, W.gain i) + (∑ i, W.debit i) + (∑ i, W.unspent i)) := by
    unfold ordinarySavings
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (W.exact_gain i).symm
  have g := R.live_gain
  rw [ContactFamily.improvement,old] at g
  simp only [Realized.bonus,sum_add_distrib] at g
  refine ⟨tour,?_⟩
  dsimp only [Grid.baseline]
  linarith only [t,hprice,exactBase,g,selected_window_price J A hh hc hT W]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Repriced.charged
