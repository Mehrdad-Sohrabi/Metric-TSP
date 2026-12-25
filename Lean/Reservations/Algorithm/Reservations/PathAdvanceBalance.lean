import Reservations.PathAdvancePool

/-! # Remaining §6 comparison after the path and aggregate estimates -/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

/-- Small weighted counts are paid, including 393 exceptional leaves or
25 isolates in the other positive blocks. The rank cap also pays
every instance up to 88 cities and every instance of small base cost. The remaining comparison may
use all unspent search, pressure and soft credits of the same play.
A positive shortfall requires a block with insufficient covering
deficiency and no successful replacement for the actual earlier edges.
In unmarked straight blocks, the filtered count removes cheap small
scores, blocks without cheap displacements, and the cases settled by a
two-coloring or by the residual chord-weight bound. -/
def RemainingPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 88 < n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    ∀ K : Labels (n+1), IsKruskal (-c) K →
    L.rootReserve hc (Fin.last n) < 0.086 * (∑ e ∈ K, Grid.basePrice D.u (c e)) →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) →
      P.guaranteedPrice hc (Fin.last n) K W < (∑ e ∈ K, c e) + lpCost c x / 2 →
      ∀ (a : Played P W) (t : a.Tracking),
      t.BidStrategy →
      (Column.v:ℝ)*L.rootReserve hc (Fin.last n) + P.rankCredit < a.shortfallTotal →
      a.signedReserve K hc (Fin.last n) < a.shortfallTotal →
      7.507 < a.filteredLoad →
      7.507 < 0.300*(a.outsideCount:ℝ) + 0.019071*(a.disputedCount:ℝ) →
      7.507 < a.uncoveredLoad →
      (393 < a.leafCount ∨ 0 < a.outsideTotal) →
        a.afterBridges ≤ t.retainedReserve K hc (Fin.last n)

theorem pathEstimates_of_remaining_price (price : RemainingPriceComparison) : PathEstimates := by
  intro n c x d hx L hn hc unit K ht full T hT W
  rcases le_or_gt (n+1) 88 with small|many
  · exact pathEstimates_small L hn small hc unit K ht full W
  obtain ⟨P,hP,a,t,hb⟩ := bidStrategy L hn hc full W
  have h := hb.soft
  rcases le_or_gt (0.086 * (∑ e ∈ K, Grid.basePrice d.u (c e))) (L.rootReserve hc (Fin.last n))
      with low|high
  · exact ⟨P.bases,t.priced_payment hc (Fin.last n) hn unit ht full h.toPrepared
      (t.priced_of_mass hc (Fin.last n) ht full h low)⟩
  rcases le_or_gt ((∑ e ∈ K, c e) + lpCost c x / 2) (P.guaranteedPrice hc (Fin.last n) K W)
      with cheap|costly
  · exact ⟨P.bases,P.payment_of_tree hn hc (Fin.last n) ht W cheap⟩
  rcases le_or_gt a.shortfallTotal ((Column.v:ℝ)*L.rootReserve hc (Fin.last n) + P.rankCredit)
      with settled|shortfall
  · exact ⟨P.bases,t.retained_payment hn hc (Fin.last n) ht full h
      (t.retained_of_shortfall hc (Fin.last n) unit ht full hb settled)⟩
  rcases le_or_gt a.shortfallTotal (a.signedReserve K hc (Fin.last n)) with signed|cost
  · exact ⟨P.bases,t.retained_payment hn hc (Fin.last n) ht full h
      (t.retained_of_signed hc (Fin.last n) full hb signed)⟩
  have weighted := t.filtered_large hc (Fin.last n) unit ht full hb cost
  have counts := weighted.trans_le a.filteredLoad_le
  by_cases limit : a.uncoveredLoad ≤ 7.507
  · exact ⟨P.bases,t.retained_payment hn hc (Fin.last n) ht full h
      ((t.available_of_load hc (Fin.last n) full h limit).trans
        (t.available_le_retained hc (Fin.last n) unit ht full h))⟩
  by_cases large : 393 < a.leafCount ∨ 0 < a.outsideTotal
  · exact ⟨P.bases,t.retained_payment hn hc (Fin.last n) ht full h
      (price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost weighted counts
        (lt_of_not_ge limit) large)⟩
  exact ⟨P.bases,t.priced_payment hc (Fin.last n) hn unit ht full h.toPrepared
    (t.priced_of_leaf_count hc (Fin.last n) full h (le_of_not_gt fun hh => large (.inl hh))
      (le_of_not_gt fun hh => large (.inr hh)))⟩

end Manuscript
end Reservations
#print axioms Reservations.Manuscript.pathEstimates_of_remaining_price
