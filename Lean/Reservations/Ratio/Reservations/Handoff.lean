import Reservations.Directed
import Reservations.AttachmentBill
import Reservations.SweepChoice

/-!
# Assembly helper for the open Directed.Request

This lemma assembles the two open comparisons into a local witness.
The existence of the required data and bounds remains open.
-/
noncomputable section
namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x d' : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

theorem assemble_local (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (adj : Prescription D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (plans : TreeOffers x d') (hd : ∀ e, c e ≤ d' e)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Purchase.Offer.Diagram.OnFlows (adj.links L hc ht) tab z)
    (paid : let m := metricData hn hc hx unit ht
      attachmentBill hc (adj.links L hc ht) W credit tab ≤
        allowanceTotal W (plans.offers W hc (m.H D.u) (m.D D.u))) :
    let m := metricData hn hc hx unit ht
    Nonempty (Local hc ht W (m.H D.u) (m.D D.u)) := by
  intro m
  let a : Payments := ⟨0,headBill hc L tab,pathRoom hc (adj.links L hc ht) W credit,
    plans.offers W hc (m.H D.u) (m.D D.u)⟩
  exact ⟨⟨tab,adj,a,credit,buy,plans.modified W hn hc unit ht hT hd,
    exact_rows hc (adj.links L hc ht) W credit tab paid⟩⟩

end Reservations.Directed
