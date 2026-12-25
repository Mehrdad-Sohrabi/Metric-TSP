import Reservations.PhysicalSearch

/-!
# The path estimate on the common physical tree in Proposition 6.1

Choose block trees before the remaining contacts are added. The two
ledgers may depend on that extension and on the realized schedule.
-/
noncomputable section
namespace Reservations.Manuscript
open TSPGap RecursiveTSP Finset Classical Grid Bands.Schedules Paths.Global

def PathEstimates : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    ∀ K : Finset (Label (n+1)), ∀ ht : IsKruskal (-c) K,
      (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
      ∀ W : Realized L T, ∃ F : Grid.Blocks L,
        ∀ (C : ChildTrees D) (sub : ∀ R, (F.optimized R).lift ⊆ C.tree R),
        ∃ (g : Paths.Global.Ledger) (u : Paths.Global.TourTerms),
        PaperComparisons hc (((C.fullPrescription K).withMid (F.middleSet K sub)).links L hc ht)
          W (Fin.last n) g u

theorem pathEstimates_of_search (h : Grid.PriceFamily.Played.Tracking.Search) :
    PathEstimates := by
  intro n c x D hx L hn hc unit K ht full T hT W
  obtain ⟨chords,P,_,a,t,hready,hpaid⟩ := h L hn hc unit K ht full T hT W
  refine ⟨P.bases, fun C sub => ?_⟩
  have hh := t.fullCharges hc ht (Fin.last n) sub (PriceFamily.Played.Tracking.room hc (Fin.last n) a)
    hready hpaid (by unfold PriceFamily.Played.Tracking.room; exact le_of_eq (by ring))
  exact ⟨_,_, (hh.inputs hn unit full).comparisons full⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.pathEstimates_of_search
