import Reservations.PathAssembly

/-!
# Price search to tour on the unblocked path system
Actual child-graph costs, Kruskal ranks, triangle packing, parity and
restoration are combined. The graph hypotheses are isolated as Tests.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Search Paths.Polygon Paths.Polygon.Problem Residual
set_option maxHeartbeats 2600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H B : Labels q.final.card} {stop : ℝ}

theorem search_to_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : ρ ≤ stop) (chords : Labels q.final.card) (t : Vec n) (ht : ∀ b, 0 ≤ t b)
    (hb : B ⊆ H) (hbr : ∀ e ∈ B, (edgeGraph q.F).IsBridge e)
    (hh : H ⊆ q.F) (hz : ∀ e ∈ H, threshold ≤ Incidence.mass x q.U e)
    (ha : (edgeGraph H).IsAcyclic) :
    let Q := q.quotations chords t ht
    ∃ g : Paths.Search.Prices q.F (Q.rate H stop) stop, ∃ T l,
      SearchTree q.F (Q.rate H stop) T ∧ ∃ hsub : H ⊆ T, ∃ hl : q.Purchases Q H T stop l t,
      ∀ (D : Diagram) (E : q.Embedding D H) (a : E.Tests T chords)
        (G : Edges n) (hG : ∀ i, Joined G (q.U i)),
        (∀ i ∈ D.vertices, Even (crossings (E.cell i) G)) →
        (∀ e ∈ G + copies T l, ¬ e.IsDiag) → (support (G + copies T l)).Connected →
        TourAt c (cost c G + lpCost c x/2 + q.bill Q H B T stop l +
          (a.position hsub hl.label hG).adjustment hx hq t ht g) := by
  obtain ⟨g,T,l,hT,hsub,hl,hbill⟩ := q.search_bill hx hs chords t ht hb hbr hh hz ha
  refine ⟨g,T,l,hT,hsub,hl,?_⟩
  intro D E a G hG he hf hconn
  have hw := E.whole hsub hl.label hG
  exact (a.position hsub hl.label hG).tour hx hq t ht g hsub (fun _ _ => rfl)
    hbill hw hn hc (a.even hsub hl.label hG he) (by rw [hw]; exact hf) (by rw [hw]; exact hconn)

end Reservations.Bands.Region.Schedule
