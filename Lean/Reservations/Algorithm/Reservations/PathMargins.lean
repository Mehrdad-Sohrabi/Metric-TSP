import Reservations.PathTestBalance
import Reservations.PhysicalSearch

/-!
# Section 6, the nonnegative actual margin terms

All movement-independent bonuses and the edit allowance are calculated
on the same physical search that produced the reservations.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global Paths.Search
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  (P : PriceFamily L (L.quoted chords))

theorem middle_nn : 0 ≤ P.middleTotal := by
  refine sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le ?_
  exact sum_nonneg fun J _ => sum_nonneg fun e _ =>
    mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_left _ _))

theorem chord_nn : 0 ≤ P.chordSaving := by
  unfold chordSaving PriceRun.chordSaving BlockTrees.savings
  refine sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le ?_
  refine sum_nonneg fun e he => mul_nonneg ?_ ?_
  · induction e using Sym2.ind with
    | _ i j => exact pairSum_nonneg hx.1 _ _
  exact (L.quoted chords R).book.discount_nn (P.search R).layers (mem_sdiff.mp he).1

namespace Played
variable {P} (a : Played P W)

theorem edit_nn : 0 ≤ a.editCost := by
  refine sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
    (sum_nonneg fun _ hu => R.child_excess hx ((L.localPlan R).final_sub
      ((L.localPlan R).ordinary_final (a.centers_ordinary R hu))))

def Modest := ∀ R, ∀ J ∈ (L.localPlan R).blocks.blocks,
  (P.search R).modest (a.dirs R) (a.pairs.earlier R) J

theorem covered_gains (full : ∀ R, (L.localPlan R).Full)
    (ha : ∀ R, (a.dirs R).AllShares) (hm : a.Modest) : a.needed ≤ 0 :=
  sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
    (sum_nonpos fun J hj => (P.search R).modest_gain (a.dirs R)
      (a.pairs.earlier R) hx (full R) hj (ha R) (hm R J hj))

namespace Tracking
variable {a} (t : a.Tracking)

def earnedMargin := ζ*a.editCost + P.chordSaving + α*P.middleTotal + t.extraGain

theorem earned_nn (h : t.Progress) : 0 ≤ t.earnedMargin := by
  have hα : 0 ≤ α := (Rat.cast_nonneg (K := ℝ)).mpr Paths.Price.triangle.1
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg zeta_nn a.edit_nn)
    P.chord_nn) (mul_nonneg hα P.middle_nn)) (t.extraGain_nn h)

end Tracking
end Played
end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.earned_nn
