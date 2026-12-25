import CloudBlockTicket
import CloudBlockSchedule
import CloudJointFinitePrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Print the tour priced by the route packet. Only the edge list and
the recorded repair tests are read by the parity solver. -/
noncomputable section
namespace Reservations.Paper.Basis
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Paper.Cable
open Reservations.Route Grid Grid.PriceFamily Bands

set_option maxHeartbeats 3000000
set_option maxRecDepth 8600
variable {n : ℕ} {K : Kit n} {x : Vec n} {es : Rows} {rows : List Source}
    {q : Reservations.Prices n}

theorem Recorded.printed (R : Recorded K es rows)
    (hn : 3 ≤ n) (hq : Reservations.Metric q) (hx : x ∈ subtourLP n)
    (clean : Clean K) (after : OddAfter 0 K) (unite : Unifies K) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ Charge (realCost q) (realCost q) x K + lpCost (realCost q) x / 2 := by
  obtain ⟨ht,le⟩ := finite_price hn hq hx R.edges R.tests (Rule.backup ∘ R.rule)
    (fun i => realCost q (R.rule i).backup) clean.1
    (fun i _ => clean.2 _ (R.stored i)) (fun i _ => le_rfl)
    (fun i _ => R.odd after i)
    (fun J _ _ => R.connected (by omega) unite J)
  exact ⟨ht,le.trans_eq R.price⟩

theorem path_printed (hn : 3 ≤ n) (hq : Reservations.Metric q)
    (hc : IsMetric (realCost q)) {hx : x ∈ subtourLP n}
    {d : Bands (realCost q) x} {L : d.Schedules hx} {T : Labels n}
    {W : Schedules.Realized L T} {P : PriceFamily L (L.quoted (paperChords L))}
    (a : Played P W) (R : Recorded (a.pairs.actualKit a.reply) es rows) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ a.pairs.charges + a.pairs.finalCharges a.reply + lpCost (realCost q) x / 2 := by
  obtain ⟨c,o,u,e⟩ := a.pairs.assembled a.reply a.closed hc
  rw [← e]
  exact R.printed hn hq hx c o u

end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.path_printed
