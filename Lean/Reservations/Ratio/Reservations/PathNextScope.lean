import Reservations.PathNextSeven
import Reservations.SoftNextFour
import Reservations.SoftTodayReduction

/-!
# §6.7. Reducing the path comparison on the actual reservations

The conditions refer to the same data as OpenPriceComparison. In the
unmarked case only a failed interior bridge with at least three failed
tests can still matter. With no isolate only the six- and eight-terminal
fully marked cases remain at this stage.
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

structure TightSupport (J : Finset (Piece n)) : Prop where
  live : P.LiveRemainder J
  noIso : (q.isolates J).card = 0 → P.simpleRemainder J
  unmarked : (q.marked J).card = 0 →
    3 ≤ P.failures J ∧ 1 ≤ P.innerFailures J ∧ 1 ≤ (q.innerBridges J).card ∧
      (P.failures J ≤ 7 →
       q.Straight (B.heavy J) (q.portion P.tree J) J ∧ B.completionCap J < 1 ∧
       160*(q.isolates J).card < 209*P.failures J ∧ P.failures J ≤ 2*(q.isolates J).card)

theorem tight_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.TightSupport J := by
  refine ⟨P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h,
    fun hi => P.simple_of_pos A G hx hq hs hf hsat hp hj hi h,?_⟩
  intro hm
  have h₁ := P.unmarked_needs_inner A G hx hq hs hf hsat hp hj h hm
  exact ⟨P.unmarked_three A G hx hq hs hf hsat hp hj h hm,h₁,h₁.trans (P.inner_le_bridges A hj),
    P.small_straight A G hx hq hs hf hsat hp hj h hm⟩

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking
set_option maxHeartbeats 5400000
set_option maxRecDepth 10000

def TightPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.SoftStrategy → ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).TightSupport J →
        (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0

theorem open_of_tight_price (price : TightPriceComparison) : OpenPriceComparison := by
  intro n c x D hx L hn hc unit full T hT W P hP a t h R J hj _
  by_contra! hg
  exact hg.not_ge (price L hn hc unit full T hT W P hP a t h R J hj
    ((P.search R).tight_of_pos (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R) hj hg))

end Reservations.Manuscript
#print axioms Reservations.Manuscript.open_of_tight_price
