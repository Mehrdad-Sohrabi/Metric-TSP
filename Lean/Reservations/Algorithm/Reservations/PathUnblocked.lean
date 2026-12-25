import Reservations.PathConnectivity

/-!
# The unblocked regional comparison with exact rank and all labels
The exterior graph is supplied independently of the selected labels.
The original scaffold suffices for connectivity. The rate, weight,
triangle corrections and discounted search are all determined by the
input graph, placement and the chosen forest.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Search Paths.Polygon Paths.Polygon.Problem Residual
set_option maxHeartbeats 2600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H B T : Labels q.final.card} {stop : ℝ}

theorem exact_count {p : Vec q.final.card} (hT : SearchTree q.F p T) :
    (T.card:ℝ)+q.attachmentCount = (R.children.card:ℝ)-1 := by
  have hh := q.decompose (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  have hr := congrArg (Nat.cast : ℕ → ℝ)
    (card_add_numComp_of_isAcyclic (hT.sub.trans q.F_sub) hT.forest)
  rw [numComp_eq_of_reachable_eq hT.complete,Nat.cast_add,← q.pieces_card,q.piece_count] at hr
  unfold attachmentCount
  linarith only [hh,hr]

theorem unblocked (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full)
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
        (∀ e ∈ G, ¬ e.IsDiag) → (q.scaffold G).Connected →
        let z := a.position hsub hl.label hG
        let geom := (z.data t ht hx hq g).tags.geometry
        TourAt c (cost c G + lpCost c x/2 + R.price*((R.children.card:ℝ)-1 +
          (∑ e ∈ q.F, Q.available x e) + (∑ e ∈ H, Q.correction x e (l e)) +
          (q.selectedChords Q H T stop).card*(η*ρ) +
          stop*(2*q.steps.card + q.D/2 - q.prescribedDeficit B) +
          (∑ i, geom.reserve i) - ζ*(∑ i : D.skeleton.Vertex, q.netWeight (E.line hsub hl.label hG) i.val) - (1+stop)*q.attachmentCount)) := by
  obtain ⟨g,T,l,hT,hsub,hl,hw⟩ := q.search_to_tour hn hc hx hq hs chords t ht hb hbr hh hz ha
  refine ⟨g,T,l,hT,hsub,hl,?_⟩
  intro D E a G hG he hf hconn
  obtain ⟨v,w,hw',hc⟩ := hw D E a G hG he (q.no_loops hT hl.label hf)
    (q.connected hT hl.label hG hconn)
  refine ⟨v,w,hw',hc.trans_eq ?_⟩
  dsimp only [bill,Position.adjustment]
  rw [← q.exact_count hT]
  ring

end Reservations.Bands.Region.Schedule
