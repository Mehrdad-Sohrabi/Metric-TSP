import Reservations.PathNextSecondVoid

/-!
# §6.7. One isolate or two unmarked isolates both require six terminals

The assumptions are all consequences of a strictly positive gap.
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

structure ContactSupport (J : Finset (Piece n)) : Prop where
  leaf : P.LeafSupport J
  fewer : 1 ≤ P.innerFailures J → liveCount B J < (q.unbroken (B.heavy J) J).card
  one : (q.isolates J).card = 1 →
    (q.terminals J).card = 6 ∧ (q.heavyClasses (B.heavy J) J).card = 2 ∧
    (q.marked J).card = 6 ∧ 1 ≤ q.cycles J ∧ q.cycles J ≤ 2 ∧
    P.failures J + P.terminalCount J = q.cycles J + 7 ∧ P.terminalCount J ≤ 1 ∧
    liveCount B J = 1 + P.terminalCount J ∧ chargedCount B J = liveCount B J ∧
    (P.terminalCount J = 0 → q.cycles J = 1)
  two : (q.marked J).card = 0 → (q.isolates J).card = 2 →
    q.TwoLeaves (B.heavy J) (q.portion P.tree J) J ∧ B.completionCap J < 0.148

theorem contact_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.ContactSupport J := by
  have r := P.leaf_of_pos A G hx hq hs hf hsat hp hj h
  have hj' := r.batch.tight.live.prior.shape.support.shape.focused.rel
  refine ⟨r,P.dormant_count A hx hq hj',fun hi =>
    P.six_marked_of_pos A G hx hq hs hf hsat hp hj hi h,?_⟩
  intro hm hi
  obtain ⟨ht,hk,hz,he,hn,hc⟩ := P.unmarked_two_only A G hx hq hs hf hsat hp hj h hm hi
  have hb := (mem_filter.mp hj).1
  exact ⟨⟨hj',P.order.priority hx hq J hb,q.portion_forest A.tree hb,
    B.fixed_on A.extendsFixed hb,ht,hi,hk,hz,he,hn⟩,hc⟩

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking
set_option maxHeartbeats 5400000
set_option maxRecDepth 10000

def ContactPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.SoftStrategy → ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).ContactSupport J →
        (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0

theorem open_of_contact_price (price : ContactPriceComparison) : OpenPriceComparison := by
  intro n c x D hx L hn hc unit full T hT W P hP a t h R J hj _
  by_contra! hg
  exact hg.not_ge (price L hn hc unit full T hT W P hP a t h R J hj
    ((P.search R).contact_of_pos (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R) hj hg))

end Reservations.Manuscript
#print axioms Reservations.Manuscript.open_of_contact_price
