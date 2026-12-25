import Reservations.PathPayment

/-!
# Regional unblocked comparison including the discounted search
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Position
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Paths.Search Paths.Polygon Paths.Polygon.Problem
set_option maxHeartbeats 2200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {D : Diagram} {B : Line D.layout n}
  {H chords : Labels q.final.card} (z : q.Position B H chords)
  {stop : ℝ} (hx : x ∈ subtourLP n) (hq : q.Full)
  (t : Vec n) (ht : ∀ b, 0 ≤ t b)
  (g : Paths.Search.Prices q.F ((q.quotations chords t ht).rate H stop) stop)

open RecursiveTSP.Pricing

def adjustment :=
  R.price*((∑ i, (z.data t ht hx hq g).tags.geometry.reserve i) -
    ζ*(∑ i : D.skeleton.Vertex, q.netWeight B i.val) - stop*q.attachmentCount)

theorem tour {T bridges : Labels q.final.card} (hsub : H ⊆ T)
    {l : Label q.final.card → Label n} (hl : ∀ j ∈ B.positions, B.label j = l (z.chain j))
    (bill :
      (∑ e ∈ T, q.trackedCost c t R.price (q.quotations chords t ht) H stop e (l e)) +
      R.price*(stop*q.attachmentCount +
        ∑ e ∈ q.F \ H, Incidence.mass x q.U e * (q.quotations chords t ht).discount g e) ≤
      q.bill (q.quotations chords t ht) H bridges T stop l)
    {G : Edges n} (hs : B.whole = G + copies T l)
    (hn : 3 ≤ n) (hc : IsMetric c)
    (he : ∀ i ∈ D.vertices, Even (crossings (B.cell i) B.fixed))
    (hf : ∀ e ∈ B.whole, ¬ e.IsDiag) (hconn : (support B.whole).Connected) :
    TourAt c (cost c G + lpCost c x/2 + q.bill (q.quotations chords t ht) H bridges T stop l +
      z.adjustment hx hq t ht g) := by
  obtain ⟨A,ha,_,v,w,hw,hcost⟩ := (z.physical hx hq t ht g).prices.tour hn hc hx he hf hconn
  refine ⟨v,w,hw,hcost.trans ?_⟩
  have pay := z.tracking_bound hx hq t ht g hsub hl ha
  have rebate := mul_le_mul_of_nonneg_left (z.rebate hx hq t ht g) (d.positive R.level).le
  change cost c B.whole + lpCost c x/2 + (z.physical hx hq t ht g).prices.spent A +
    R.price*((∑ i, (z.data t ht hx hq g).tags.geometry.reserve i) +
    (∑ e, (z.data t ht hx hq g).tags.geometry.covered e) -
    ζ*(∑ i : D.skeleton.Vertex, q.netWeight B i.val)) ≤ _
  rw [hs,cost_add,cost_copies,adjustment]
  change R.price*_ ≤ R.price*_ at rebate
  linarith only [pay,rebate,bill]

end Reservations.Bands.Region.Schedule.Position
