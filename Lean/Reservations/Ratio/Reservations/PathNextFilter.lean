import Reservations.PathNextIsolates
import Reservations.PathNextStakeExact
import Reservations.SoftNextHubPaid

/-!
# §6.7. A narrower price comparison on actual regional data

The unmarked branch includes a lower bound on the largest necessary
ordinary-to-isolate bond. The one-isolate branch excludes central blocks.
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

structure BatchSupport (J : Finset (Piece n)) : Prop where
  tight : P.TightSupport J
  someIso : 1 ≤ (q.isolates J).card
  oneIso : (q.isolates J).card = 1 →
    ((q.terminals J).card=4 ∧ (q.heavyClasses (B.heavy J) J).card=1 ∨
     ((q.terminals J).card=5 ∨ (q.terminals J).card=6) ∧
       (q.heavyClasses (B.heavy J) J).card=2) ∧
    q.cycles J ≤ 3 ∧ 1 ≤ (q.marked J).card ∧ q.cycles J < P.failures J ∧
    (∀ X, ¬q.CentralBlock J X) ∧ ((q.terminals J).card=4 → (q.marked J).card≠4)
  plain : (q.marked J).card = 0 →
    4 ≤ P.failures J ∧ (P.failures J ≤ 7 →
      3 ≤ (q.isolates J).card ∧ ((q.isolates J).card = 3 →
      0.255 < B.completionCap J ∧
      ∃ U ∈ J ∩ q.ordinary, ∃ W ∈ q.isolates J,
        q.stake (B.heavy J) (q.portion P.tree J) J U = {W} ∧ 0.255 < q.bond q.F U W))
  obstruction : (q.marked J).card = 0 → B.completionCap J < 1 →
    ∀ M : q.MissBatch (B.heavy J) (q.portion P.tree J) J,
      76*M.doubles.card + 160*(q.isolates J).card <
        48*M.singles.card + 160*M.owners.card ∧
      (M.doubles.card = 0 → 4 ≤ M.singles.card)

theorem batch_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.BatchSupport J := by
  have t := P.tight_of_pos A G hx hq hs hf hsat hp hj h
  have hi : 1 ≤ (q.isolates J).card := by
    by_contra! small
    exact h.not_ge (P.no_isolates_paid A G hx hq hs hf hsat hp hj (by omega))
  refine ⟨t,hi,?_,?_,fun hm hc M => P.batch_obstruction A G M hx hq hs hsat h hm hc⟩
  · intro hs₁
    obtain ⟨hh,hz,hm⟩ := P.single_of_pos A G hx hq hs hf hsat hp hj hs₁ h
    exact ⟨hh,hz,hm,P.single_missed A G hx hq hs hf hsat hp hj hs₁ h,
      fun _ hX => h.not_ge (P.central_paid A G hx hq hs hf hsat hp hj hs₁ hX),
      fun ht hall => h.not_ge (P.marked_four_paid A G hx hq hs hf hsat hp hj hs₁ ht hall)⟩
  intro hm
  obtain ⟨hh,hi'⟩ := P.unmarked_four A G hx hq hs hf hsat hp hj h hm
  refine ⟨hh,fun h₇ => ⟨hi' h₇,?_⟩⟩
  obtain ⟨b,hc,_⟩ := (t.unmarked hm).2.2.2 h₇
  exact P.three_bond A G hx hq hs hsat h hm hc b

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking
set_option maxHeartbeats 5400000
set_option maxRecDepth 10000

def BatchPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.SoftStrategy → ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).BatchSupport J →
        (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0

theorem open_of_batch_price (price : BatchPriceComparison) : OpenPriceComparison := by
  intro n c x D hx L hn hc unit full T hT W P hP a t h R J hj _
  by_contra! hg
  exact hg.not_ge (price L hn hc unit full T hT W P hP a t h R J hj
    ((P.search R).batch_of_pos (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R) hj hg))

end Reservations.Manuscript
#print axioms Reservations.Manuscript.open_of_batch_price
