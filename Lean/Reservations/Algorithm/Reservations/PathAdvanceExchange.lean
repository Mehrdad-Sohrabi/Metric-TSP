import Reservations.PathAdvanceAlternate
import Reservations.PathDoubleExchange

/-!
# §6.7. A replacement across the cut of a paid tree edge

This tests the actual full price of the inserted label. The only
additional tracking charge on the remaining tree is for labels which
were stopped in the original search.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {e p : Label q.final.card}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def extraTracking (J : Finset (Piece n)) (e : Label q.final.card) :=
  ∑ i ∈ (q.portion P.tree J).erase e ∩ P.stopped, R.price*S.tracking (P.labels i)

theorem tracked_remainder (J) (e) :
    (∑ i ∈ (q.portion P.tree J).erase e,
      (c (P.labels i) + R.price*S.tracking (P.labels i))) =
    (∑ i ∈ (q.portion P.tree J).erase e, (c (P.labels i) + P.surchargeAt i)) +
      P.extraTracking J e := by
  rw [extraTracking,← filter_mem_eq_inter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  split
  next h =>
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    rw [surchargeAt,ite_eq_right (not_or.mpr ⟨(mem_sdiff.mp h₁).2,h₂.not_gt⟩),add_zero]
  next h =>
    rw [add_zero,P.surchargeAt_eq (mem_inter.mp (mem_erase.mp hi).2).1 h]

theorem accepts_exchange (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (no : ¬(J ∩ A.edits G).Nonempty) (he : e ∈ q.portion P.tree J)
    (hp : p ∈ q.blockEdges J \ q.portion P.tree J)
    (across : ¬Paths.Search.joined ((q.portion P.tree J).erase e) p)
    {b : Label n} (hb : b ∈ Paths.Search.labels q.U p)
    {z : ℝ} (hz : 0 ≤ z)
    (price : c b + R.price*S.tracking b + P.extraTracking J e +
        R.price*P.bestOffer A G J + z ≤ c (P.labels e) + P.surchargeAt e) :
    P.offered A G J z := by
  let H := (q.portion P.tree J).erase e
  let l (i) := if i = p then b else P.labels i
  have hn : p ∉ H := fun h => (mem_sdiff.mp hp).2 (mem_erase.mp h).2
  have same (i) (hi : i ∈ H) : l i = P.labels i :=
    ite_eq_right (fun h : i = p => hn (h ▸ hi))
  have tree : q.OnTree (insert p H) J l := by
    refine ⟨hj,(P.atTree hj).forest.replace ((q.block_sub J).trans q.F_sub) he hp across,?_⟩
    intro i hi
    rcases mem_insert.mp hi with eq|hm
    · subst i
      simpa [l] using hb
    rw [same _ hm]
    exact (P.atTree hj).label _ (mem_erase.mp hm).2
  have tail : (∑ i ∈ H, (c (l i) + R.price*S.tracking (l i))) =
      (∑ i ∈ H, (c (P.labels i) + P.surchargeAt i)) + P.extraTracking J e := by
    refine Eq.trans (sum_congr rfl fun i hi => ?_) (P.tracked_remainder J e)
    rw [same i hi]
  apply P.offered_tree A G hx no tree hz
  rw [sum_insert hn,tail,show l p = b from ite_eq_left rfl,
    ← add_sum_erase _ (fun i => c (P.labels i) + P.surchargeAt i) he]
  dsimp only [H]
  linarith only [price]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.accepts_exchange
