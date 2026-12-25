import Reservations.PathNextTwin

/-!
# §6.7. Every unmarked obstruction needs a failed ordinary–ordinary link

This applies to the actual path tree, the given orientation, and any
choice of retained covering basis. No assumptions on attachment labels
or the order of earlier edges are needed.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem unmarked_needs_inner (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) : 1 ≤ P.innerFailures J := by
  by_contra! hl
  have hi : P.innerFailures J = 0 := by omega
  have r := P.openPrice_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.support.shape.focused.rel
  obtain ⟨ht,his,_,hs₁,hf₁⟩ := r.unmarked hm hi
  have g : q.TwoPoles J := ⟨hr,by omega,his.ge⟩
  have longer := r.long hm
  have t := P.twin_of_ends A hx hq g hs₁ (by omega) hf₁ hi
  have hnet := P.twin_net A G hx hq hs hsat t his hm hf₁
  have hn := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
  rw [localGap,ite_eq_left hr.2] at h
  linarith only [h,hnet,hn,q.pressureCredit_nn J]

theorem unmarked_all_inner_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hm : (q.marked J).card = 0)
    (h : P.innerFailures J = 0 ∨ q.innerBridges J = ∅) : P.localGap A G J ≤ 0 := by
  by_contra! hg
  have he := P.unmarked_needs_inner A G hx hq hs hf hsat hp hj hg hm
  have hb := P.inner_le_bridges A hj
  rcases h with hi|hi
  · omega
  rw [hi,card_empty] at hb
  omega

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_needs_inner
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_all_inner_paid
