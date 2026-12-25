import Reservations.SoftNextCross

/-!
# The local bridge price for every cyclic block with no isolated terminal

After the live and height comparisons there are two possible shapes, with six
or eight marked terminals. In the first shape every completion link must have
a terminal end. In the second at least one such incidence is necessary. Both
contradict the required number of failed tests.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem no_isolates_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 0) : P.localGap A G J ≤ 0 := by
  by_contra! h
  obtain ⟨hm,hz,cases⟩ := P.simple_of_pos A G hx hq hs hf hsat hp hj hi h
  have hb := (mem_filter.mp hj).1
  have hr := (P.openPrice_of_pos A G hx hq hs hf hsat hp hj h).support.shape.focused.rel
  have pair : q.PairBlock (B.heavy J) J :=
    ⟨hr,P.order.priority hx hq J hb,hi,by omega,by omega⟩
  have flat : q.FlatBlock (B.heavy J) (q.portion P.tree J) J :=
    ⟨pair,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb,
      (eq_of_subset_of_card_le (q.mark_terminal_base J) hm.ge).ge,hz,by omega⟩
  have bound := flat.missed (by omega)
  unfold failures at cases
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.no_isolates_paid
