import Reservations.PathSearchReady
import Reservations.PathActivePrice
import Reservations.PathCountPrice

/-!
# Proposition 6.1, actual search and the two residual local comparisons

A priced direction family is constructed unconditionally on the
ordinary chord sets. Only active complex blocks can make a positive
local-price claim. An unedited block can make a positive gain claim
only on a positive tested link whose price exceeds ρ+1/3−ζ. In an
edited block at least six positive unblocked witnesses are needed.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))}
  (a : Played P W)

def complexNeed := ∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic.filter
    (fun J => (L.localPlan R).active J ∧ (L.localPlan R).complex J),
  min ((P.search R).openCost (a.dirs R) (a.pairs.earlier R) J)
      ((P.search R).countCost (a.dirs R) J)

def countCovered := ∀ R, ∀ J, (L.localPlan R).relevant J →
  (P.search R).countCost (a.dirs R) J ≤ 0

theorem complex_only (full : ∀ R, (L.localPlan R).Full)
    (hs : ∀ R, (a.dirs R).Saturated) : a.activeTotal ≤ a.complexNeed := by
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (sum_le_sum fun J hj => ?_)
    (d.positive R.level).le
  exact le_min le_rfl ((P.search R).counted _ _ hx (full R) (ordinary L R)
    (hs R) (mem_filter.mp hj))

theorem count_clear (h : a.countCovered) : a.complexNeed ≤ 0 :=
  sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
    (sum_nonpos fun J hj => (min_le_right _ _).trans (h R J (mem_filter.mp hj)))

namespace Tracking
variable {a} (t : a.Tracking) (hc : IsMetric c) (r : Fin n)

def ResidualPrice : Prop :=
  a.hardGain + (Column.v:ℝ)*a.complexNeed ≤ t.earnedMargin +
    (Column.v:ℝ)*(allowances hc r P)

theorem from_residual (h : t.Prepared) (full : ∀ R, (L.localPlan R).Full)
    (hp : t.ResidualPrice hc r) : t.Paid hc r := by
  refine t.from_two hc r (allowances hc r P - a.activeTotal) ?_
    (a.active_price hc r (ordinary L) full)
  have hm := mul_le_mul_of_nonneg_left (a.complex_only full h.saturated) v_pos.le
  unfold ResidualPrice earnedMargin at hp
  linarith only [hp,hm,a.hard_only full h.shares]

theorem from_counts (h : t.Prepared) (full : ∀ R, (L.localPlan R).Full)
    (hm : a.Modest) (hl : a.countCovered) : t.Paid hc r := by
  refine t.from_two hc r (allowances hc r P - a.activeTotal) ?_
    (a.active_price hc r (ordinary L) full)
  have ha := (a.complex_only full h.saturated).trans (a.count_clear hl)
  have ht := mul_nonneg v_pos.le (sub_nonneg.mpr (ha.trans (allowances_nn hc r P)))
  have he := t.earned_nn h.toProgress
  unfold earnedMargin at he
  linarith only [a.covered_gains full h.shares hm,ht,he]

theorem restore (h : t.Prepared) (full : ∀ R, (L.localPlan R).Full)
    (hp : t.ResidualPrice hc r) :
    ∃ (chords : ∀ R, Labels (L.localPlan R).final.card)
      (P : PriceFamily L (L.quoted chords)), (∀ R, (P.search R).Bound) ∧
      ∃ (a : Played P W) (t : a.Tracking), t.Progress ∧ t.Paid hc r :=
  ⟨paperChords L,P,fun R => (P.search R).bound hx (full R),a,t,h.toProgress,
    t.from_residual hc r h full hp⟩

end Tracking
end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.restore
