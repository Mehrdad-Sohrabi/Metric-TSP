import Reservations.PathSoftComparison
import Reservations.PathSoftReduction
import Reservations.PathResidualCase

/-! # Section 6, localized residuals after all available payments

For the polygon proof the right hand side includes the exact LP
discount and the middle-edge margin in the block where they occur.
The local price proof may restrict to the residual contact cases.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ ρ)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)

def offset (J) :=
  (∑ e ∈ q.portion (q.F \ q.prescribedPool) J,
    Incidence.mass x q.U e * S.book.discount P.layers e) +
  α*(∑ e ∈ B.locked J, (1-q.cap e)*(ρ-min ρ (S.book.premium (P.labels e))))

theorem offset_nn (hx : x ∈ subtourLP n) (J) : 0 ≤ P.offset J := by
  have hα : 0 ≤ α := (Rat.cast_nonneg (K := ℝ)).mpr Paths.Price.triangle.1
  refine add_nonneg (sum_nonneg fun e he => mul_nonneg ?_ ?_)
    (mul_nonneg hα (sum_nonneg fun _ _ =>
      mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_left _ _))))
  · induction e using Sym2.ind with
    | _ i j => exact pairSum_nonneg hx.1 _ _
  exact S.book.discount_nn P.layers (mem_sdiff.mp (mem_inter.mp he).1).1

theorem offset_total :
    (∑ J ∈ q.blocks.blocks, P.offset J) = P.chordSaving +
      α*(∑ J ∈ q.blocks.blocks, ∑ e ∈ B.locked J,
        (1-q.cap e)*(ρ-min ρ (S.book.premium (P.labels e)))) := by
  unfold offset chordSaving BlockTrees.savings
  rw [sum_add_distrib,← mul_sum,q.portion_sum (show q.F \ q.prescribedPool ⊆ q.F from sdiff_subset)]

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played.Tracking
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} {a : Played P W} (t : a.Tracking)

theorem softComparison_of_residual_cases (full : ∀ R, (L.localPlan R).Full)
    (h : t.SoftStrategy)
    (gain : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).uncovered (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).softGap (a.dirs R) (a.pairs.earlier R) J ≤ (P.search R).offset J)
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).ResidualCase J →
      (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    a.softComparison := by
  have hg : a.afterSoft ≤ P.chordSaving + α*P.middleTotal := by
    unfold afterSoft PriceFamily.chordSaving PriceFamily.middleTotal PriceFamily.previousMargin
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun R _ => ?_
    rw [mul_left_comm α R.price,← mul_add,← (P.search R).offset_total]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun J hj => ?_) (d.positive R.level).le
    by_cases hp : 0 < (P.search R).softGap (a.dirs R) (a.pairs.earlier R) J
    · exact gain R J hj ((P.search R).uncovered_of_pos (a.dirs R)
        (a.pairs.earlier R) hx (full R) (h.shares R) hj (hp.trans_le
          ((P.search R).soft_le (a.dirs R) (a.pairs.earlier R) J)))
    exact (not_lt.mp hp).trans ((P.search R).offset_nn hx J)
  have hp : a.afterBridges ≤ 0 := by
    refine sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
      (sum_nonpos fun J hj => le_of_not_gt fun hp => ?_)
    exact hp.not_ge (price R J hj ((P.search R).residualCase_of_pos (a.dirs R)
      (a.pairs.earlier R) hx (full R) (ordinary L R) (a.funded R)
      (h.saturated R) (h.parallel R) hj hp))
  exact add_le_add hg (mul_le_mul_of_nonneg_left (hp.trans L.smallSupport_nn) v_pos.le)

end Grid.PriceFamily.Played.Tracking
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.softComparison_of_residual_cases
