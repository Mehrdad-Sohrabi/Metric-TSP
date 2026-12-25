import Reservations.PathSparseBridges
import Reservations.PathTriadComplete

/-!
# Reducing the optimized comparison after the three-terminal calculation
A positive local charge requires a failure of all three integer tests,
and cannot arise in a three-terminal block with an isolated terminal.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem open_of_pos_no_triad (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) :
    P.pendingLocal J ∧ ¬ q.Triad J := by
  refine ⟨(P.open_of_pos A G hx hq hS hf hsat hp hj h).1,fun g => ?_⟩
  have hh := P.triad_complete A G hx hq hS hsat hf g
  rw [remainingPrice] at hh
  rw [localGap,ite_eq_left g.rel.2] at h
  linarith only [hh,h]

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played.Tracking
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} {a : Played P W} (t : a.Tracking)

theorem comparison_of_nontriads (full : ∀ R, (L.localPlan R).Full)
    (h : t.Optimized)
    (gain : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).uncovered (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).sparseGap (a.dirs R) (a.pairs.earlier R) J ≤ 0)
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic →
      (P.search R).pendingLocal J ∧ ¬ (L.localPlan R).Triad J →
      (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    a.comparison := by
  refine t.comparison_of_blockwise full h gain fun R J hj _ => le_of_not_gt fun hp => ?_
  exact hp.not_ge (price R J hj ((P.search R).open_of_pos_no_triad (a.dirs R)
    (a.pairs.earlier R) hx (full R) (ordinary L R) (a.funded R) (h.saturated R)
    (h.parallel R) hj hp))

end Grid.PriceFamily.Played.Tracking
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.open_of_pos_no_triad
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.comparison_of_nontriads
