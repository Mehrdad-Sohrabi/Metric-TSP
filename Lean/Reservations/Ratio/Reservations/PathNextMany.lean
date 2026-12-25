import Reservations.PathNextTwoPaid
import Reservations.SoftNextOnePaid

/-!
# §6.7. Price comparison restricted to blocks with several isolates

One isolate is always paid. Two isolates are also paid in an unmarked
block. In the latter branch a single heavy path can remain only in
the presence of a large shared pendant bond.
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

theorem plain_many (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) : 3 ≤ (q.isolates J).card := by
  have h₁ := P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h
  have h₂ : (q.isolates J).card ≠ 2 := fun hi =>
    h.not_ge (P.two_isolates_paid A G hx hq hs hf hsat hp hj hm hi)
  omega

theorem small_isolates_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (small : (q.isolates J).card ≤ 1 ∨
      (q.isolates J).card ≤ 2 ∧ (q.marked J).card = 0) : P.localGap A G J ≤ 0 := by
  by_contra! h
  rcases small with hi|⟨hi,hm⟩
  · have := P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h
    omega
  have := P.plain_many A G hx hq hs hf hsat hp hj h hm
  omega

structure ManySupport (J : Finset (Piece n)) : Prop where
  live : P.LiveRemainder J
  many : 2 ≤ (q.isolates J).card
  fewer : 1 ≤ P.innerFailures J → liveCount B J < (q.unbroken (B.heavy J) J).card
  unmarked : (q.marked J).card = 0 →
    3 ≤ (q.isolates J).card ∧ 4 ≤ P.failures J ∧ 1 ≤ P.innerFailures J ∧
    1 ≤ (q.innerBridges J).card
  path : (q.marked J).card = 0 →
    ((q.terminals J).card = (q.isolates J).card+2 ∨ P.failures J ≤ 7) →
    P.PathPending J
  short : (q.marked J).card = 0 → P.failures J ≤ 7 →
    q.Straight (B.heavy J) (q.portion P.tree J) J ∧ B.completionCap J < 1 ∧
    160*(q.isolates J).card < 209*P.failures J ∧ P.failures J ≤ 2*(q.isolates J).card
  obstruction : (q.marked J).card = 0 → B.completionCap J < 1 →
    ∀ M : q.MissBatch (B.heavy J) (q.portion P.tree J) J,
      76*M.doubles.card + 160*(q.isolates J).card <
        48*M.singles.card + 160*M.owners.card ∧
      (M.doubles.card = 0 → 4 ≤ M.singles.card)

theorem many_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.ManySupport J := by
  have r := P.contact_of_pos A G hx hq hs hf hsat hp hj h
  have b := r.leaf.batch
  refine ⟨b.tight.live,P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h,r.fewer,?_,
    r.leaf.path,fun hm => (b.tight.unmarked hm).2.2.2,b.obstruction⟩
  intro hm
  have g := b.tight.unmarked hm
  exact ⟨P.plain_many A G hx hq hs hf hsat hp hj h hm,(b.plain hm).1,g.2.1,g.2.2.1⟩

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking
set_option maxHeartbeats 5400000
set_option maxRecDepth 10000

def ManyPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.SoftStrategy → ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).ManySupport J →
        (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0

theorem open_of_many_price (price : ManyPriceComparison) : OpenPriceComparison := by
  intro n c x D hx L hn hc unit full T hT W P hP a t h R J hj _
  by_contra! hg
  exact hg.not_ge (price L hn hc unit full T hT W P hP a t h R J hj
    ((P.search R).many_of_pos (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R) hj hg))

end Reservations.Manuscript
#print axioms Reservations.Manuscript.open_of_many_price
