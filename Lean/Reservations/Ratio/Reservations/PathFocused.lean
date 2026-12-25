import Reservations.PathConnectedLimits
import Reservations.PathNoTriad

/-!
# Structural support of a positive local charge in Proposition 6.1
The remaining inequalities involve only the cases listed in Focused.
In particular a connected heavy basis with no isolated terminals has
at most ten terminals, independently of the lengths of all strings.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
set_option maxHeartbeats 3900000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

structure Focused (J : Finset (Piece n)) : Prop where
  rel : q.relevant J
  pending : P.pendingLocal J
  noTriad : ¬q.Triad J
  noLow : ¬P.lowProfile J
  connected : (q.isolates J).card = 0 → (q.heavyClasses (B.heavy J) J).card = 1 →
    ConnectedCases (q.terminals J).card (q.marked J).card (q.cycles J) (P.failures J)
  three : (q.terminals J).card = 3 →
    (q.isolates J).card = 0 ∧ (q.heavyClasses (B.heavy J) J).card = 1 ∧
    ThreeCases (q.marked J).card (q.cycles J) (P.failures J)
  few : (q.isolates J).card ≤ 6+2*P.innerFailures J ∧
    (q.terminals J).card ≤ 21+7*P.innerFailures J ∧ q.cycles J ≤ 28+7*P.innerFailures J ∧
    ((q.marked J).card = 0 → (q.terminals J).card ≤ 6+2*P.innerFailures J)

theorem focused_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.Focused J := by
  obtain ⟨hpen,hno⟩ := P.open_of_pos_no_triad A G hx hq hS hf hsat hp hj h
  have hn := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
  have hb := q.bridgeCreditAt_nn hx hj
  rw [localGap] at h
  split at h
  next ha =>
    have he : q.relevant J := ⟨hj,ha⟩
    have hl : ¬P.lowProfile J := by
      intro hlow
      linarith only [h,hb,hn,P.low_paid A G hx hq hS hsat he hlow]
    have hh := P.connected_limits A hx hq he hpen.2.1 hpen.2.2 hl
    refine ⟨he,hpen,hno,hl,hh,?_,P.outside_profile A hx hq he hpen.2.2⟩
    intro ht
    have hk := q.classes_positive he.2.1 (B.heavy J)
    have hu := q.classes_bound hj (B.basis J (mem_filter.mp hj).1) (q.relevant_two he)
    have hn' : (q.isolates J).card ≠ 1 := fun h => hno ⟨he,ht,h⟩
    have hp' : (q.isolates J).card = 0 := by omega
    have hk' : (q.heavyClasses (B.heavy J) J).card = 1 := by omega
    exact ⟨hp',hk',(hh hp' hk').2.2.2.1 ht⟩
  linarith only [hn,hb,q.pressureCredit_nn J,h]

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played.Tracking
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} {a : Played P W} (t : a.Tracking)

theorem comparison_of_focused (full : ∀ R, (L.localPlan R).Full)
    (h : t.Optimized)
    (gain : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).uncovered (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).sparseGap (a.dirs R) (a.pairs.earlier R) J ≤ 0)
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic →
      (P.search R).Focused J →
      (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    a.comparison := by
  refine t.comparison_of_nontriads full h gain fun R J hj _ => le_of_not_gt fun hp => ?_
  exact hp.not_ge (price R J hj ((P.search R).focused_of_pos (a.dirs R)
    (a.pairs.earlier R) hx (full R) (ordinary L R) (a.funded R) (h.saturated R)
    (h.parallel R) hj hp))

end Grid.PriceFamily.Played.Tracking
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.focused_of_pos
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.comparison_of_focused
