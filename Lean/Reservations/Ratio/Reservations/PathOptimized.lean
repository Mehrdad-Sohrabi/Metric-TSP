import Reservations.PathSparseBridges

/-! # Proposition 6.1 through the optimized sparse strategy

This sufficient condition leaves one scalar comparison on actual
runs. The search, ranked pair responses, parity, arbitrary sparse
reservations, bypass edits, reconstruction and accounting are proved.
-/
noncomputable section
namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def PathOptimized : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T,
      ∃ P : PriceFamily L (L.quoted (paperChords L)),
      ∃ (a : Played P W) (t : a.Tracking), t.Optimized ∧ a.comparison

theorem pathEstimates_of_optimized (h : PathOptimized) : PathEstimates := by
  intro n c x d hx L hn hc unit K ht full T hT W
  obtain ⟨P,a,t,hh,hp⟩ := h L hn hc unit full T hT W
  exact ⟨P.bases,t.priced_payment hc (Fin.last n) hn unit ht full hh.toPrepared
    (t.priced_of_comparison hc (Fin.last n) full hh hp)⟩

theorem optimized_of_comparison (h :
    ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
      (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
      (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
      ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.Optimized → a.comparison) : PathOptimized := by
  intro n c x d hx L hn hc unit full T hT W
  obtain ⟨P,hP,a,t,hh⟩ := optimize L hn hc full W
  exact ⟨P,a,t,hh,h L hn hc unit full T hT W P hP a t hh⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.pathEstimates_of_optimized
#print axioms Reservations.Manuscript.optimized_of_comparison
