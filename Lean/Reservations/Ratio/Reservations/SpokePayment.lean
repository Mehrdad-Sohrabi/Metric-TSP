import Reservations.SpokeGain

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price
open PriceIntervals Grid Bands.Schedules Laminar
set_option maxHeartbeats 650000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))} (W : Realized L T)

namespace SpokeInputs
variable {W} (B : SpokeInputs W)

/-- Substitute the computed lower bound for the requested spoke tour
in the three-tour payment estimate. -/
theorem pair_row (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (hT : Bands.Greedy L.priorityKey T)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    {σ τ Bs Bl : ℝ} (ts : TourAt c Bs) (tl : TourAt c Bl)
    (arithmetic : let g := metricData hn hc hx unit ht
      pairCharges hc L credit + σ + τ ≤ allowanceTotal W (guaranteed W hc) +
        13.51*tourGain hc W (g.H D.u) (g.D D.u) Bs +
        1.04*tourGain hc W (g.H D.u) (g.D D.u) Bl + 2.70*B.gain hc) :
    let g := metricData hn hc hx unit ht
    PairRowOpen hc credit L W σ τ (g.H D.u) (g.D D.u) := by
  intro g
  obtain ⟨Bp,tp,le⟩ := B.gain_le hn hc unit ht hT
  apply pairRow_of_tours hc W credit ts tl tp (by_score W hn hc unit ht)
  unfold PairToursOpen
  exact arithmetic.trans (add_le_add_right (mul_le_mul_of_nonneg_left le (by norm_num)) _)

/-- With the other two tours, their arithmetic, and the path and head
rows, the original `PricedPaidOpen` conclusion follows. -/
theorem priced (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (hT : Bands.Greedy L.priorityKey T)
    (C : ChildTrees D) (tab : Retention.Table)
    {σ τ Bs Bl : ℝ} (ts : TourAt c Bs) (tl : TourAt c Bl)
    (path : PathRowOpen hc ((C.fullPrescription K₀).links L hc ht) W (fun _ _ => 0) σ)
    (head : HeadRowOpen hc tab L L.plainScore τ)
    (arithmetic : let g := metricData hn hc hx unit ht
      pairCharges hc L (fun _ _ => 0) + σ + τ ≤ allowanceTotal W (guaranteed W hc) +
        13.51*tourGain hc W (g.H D.u) (g.D D.u) Bs +
        1.04*tourGain hc W (g.H D.u) (g.D D.u) Bl + 2.70*B.gain hc) :
    let g := metricData hn hc hx unit ht
    PricedPaidOpen hc ht W C tab (g.H D.u) (g.D D.u) := by
  intro g
  exact pricedPaid_of_rows hc _ W _ tab _ path head
    (B.pair_row hn hc unit ht hT _ ts tl arithmetic)

end SpokeInputs
end Reservations.Assembly
