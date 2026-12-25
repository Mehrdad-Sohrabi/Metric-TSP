import Reservations.PathNextAmount
import Reservations.SoftNextDimensions

/-!
# §6.7. Size limits and the remaining short-path gap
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

theorem short_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) (small : P.failures J ≤ 7) :
    (q.isolates J).card + 1 ≤ P.failures J ∧
      P.localGap A G J + qE*q.hardLoss J ≤ 0.019071 := by
  obtain ⟨b,hc,_⟩ := P.small_straight A G hx hq hs hf hsat hp hj h hm small
  obtain ⟨M⟩ := b.has_batch
  obtain ⟨hc₁,hd,ho⟩ := P.short_unique A G M hx hq hs hsat h hm hc small
  have h₁ : M.singles.card+2*M.doubles.card ≤ P.failures J := M.lower
  have h₂ := M.parts
  have h₃ := P.amount_le A G M hx hq hs hsat hm
  rw [hc₁,Nat.cast_one,one_mul] at h₃
  exact ⟨by omega,(le_add_of_nonneg_right
    (mul_nonneg MissBatch.rate_constants.2.2.2 (M.free_nn hx))).trans h₃⟩

def BoundedSupport (J : Finset (Piece n)) :=
  let p := (q.isolates J).card
  let t := (q.terminals J).card
  let k := (q.heavyClasses (B.heavy J) J).card
  P.ManySupport J ∧
  (HeightEnvelope p (t-p-2*k) (k-1) (q.cycles J) (P.terminalCount J) (P.failures J) ∧
    t ≤ 5*p ∧ q.cycles J ≤ 3*p ∧ P.failures J + P.terminalCount J ≤ 9*p) ∧
  ((q.marked J).card = 0 → P.failures J ≤ 7 →
    p + 1 ≤ P.failures J ∧ P.localGap A G J + qE*q.hardLoss J ≤ 0.019071)

theorem bounded_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.BoundedSupport A G J :=
  ⟨P.many_of_pos A G hx hq hs hf hsat hp hj h,
    P.dimensions_of_pos A G hx hq hs hf hsat hp hj h,
    P.short_bound A G hx hq hs hf hsat hp hj h⟩

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking
set_option maxHeartbeats 5400000
set_option maxRecDepth 10000

def BoundedPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.SoftStrategy → ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).BoundedSupport (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0

theorem open_of_bounded_price (price : BoundedPriceComparison) : OpenPriceComparison := by
  intro n c x D hx L hn hc unit full T hT W P hP a t h R J hj _
  by_contra! hg
  exact hg.not_ge (price L hn hc unit full T hT W P hP a t h R J hj
    ((P.search R).bounded_of_pos (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R) hj hg))

end Reservations.Manuscript
#print axioms Reservations.Manuscript.open_of_bounded_price
