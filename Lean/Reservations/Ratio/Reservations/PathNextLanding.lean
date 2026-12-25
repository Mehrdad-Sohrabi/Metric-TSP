import Reservations.PathNextFilter
import Reservations.PathNextPending
import Reservations.SoftNextFive

/-!
# §6.7. Reduction to the remaining pendant and marked configurations

With a single heavy path all blocks are paid except for the stated
leaf configuration. A single isolate forces exactly two nontrivial
classes. The five-terminal case also requires six contacts or failures.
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

structure LeafSupport (J : Finset (Piece n)) : Prop where
  batch : P.BatchSupport J
  one : (q.isolates J).card = 1 →
    ((q.terminals J).card = 5 ∨ (q.terminals J).card = 6) ∧
    (q.heavyClasses (B.heavy J) J).card = 2 ∧ q.cycles J ≤ 3 ∧ 1 ≤ (q.marked J).card
  five : (q.isolates J).card = 1 → (q.terminals J).card = 5 →
    q.cycles J = 0 ∧ 2 ≤ (q.marked J).card ∧ P.failures J + P.terminalCount J = 6 ∧
      (P.terminalCount J = 0 ∨ P.terminalCount J = 1 ∧ (q.marked J).card = 4)
  path : (q.marked J).card = 0 →
    ((q.terminals J).card = (q.isolates J).card+2 ∨ P.failures J ≤ 7) →
    P.PathPending J

theorem leaf_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.LeafSupport J := by
  have g := P.batch_of_pos A G hx hq hs hf hsat hp hj h
  refine ⟨g,fun hi => P.single_pair_of_pos A G hx hq hs hf hsat hp hj hi h,
    fun hi ht => P.five_of_pos A G hx hq hs hf hsat hp hj hi ht h,?_⟩
  intro hm ht
  exact P.two_poles_pending A G hx hq hs hf hsat hp hj h hm
    (ht.elim id fun hf₇ => ((g.tight.unmarked hm).2.2.2 hf₇).1.g.size)

theorem straight_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hm : (q.marked J).card = 0)
    (ht : (q.terminals J).card = (q.isolates J).card+2 ∨ P.failures J ≤ 7)
    (no : ¬ P.PathPending J) : P.localGap A G J ≤ 0 :=
  le_of_not_gt fun h => no ((P.leaf_of_pos A G hx hq hs hf hsat hp hj h).path hm ht)

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking
set_option maxHeartbeats 5400000
set_option maxRecDepth 10000

def LeafPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.SoftStrategy → ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).LeafSupport J →
        (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0

theorem open_of_leaf_price (price : LeafPriceComparison) : OpenPriceComparison := by
  intro n c x D hx L hn hc unit full T hT W P hP a t h R J hj _
  by_contra! hg
  exact hg.not_ge (price L hn hc unit full T hT W P hP a t h R J hj
    ((P.search R).leaf_of_pos (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R) hj hg))

end Reservations.Manuscript
#print axioms Reservations.Manuscript.open_of_leaf_price
