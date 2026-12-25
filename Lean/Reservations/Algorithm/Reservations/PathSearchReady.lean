import Reservations.PathMargins
import Reservations.PathSaturatedPrice

/-!
# Proposition 6.1, explicit simultaneous schedule on the ordinary chords

The schedule reserves every available test orientation, tracks the
charged labels, selects one center per edited component and pays the
rank of its bypass. No comparison of the remaining two price totals
is needed for these existence and accounting statements.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)}

def paperChords (L : d.Schedules hx) (R) := (L.localPlan R).ordinaryChords

theorem ordinary (L : d.Schedules hx) (R) : (L.quoted (paperChords L) R).Ordinary :=
  ordinary_seed rfl

namespace Played
variable (a : Played P W)

def hardGain := ∑ R, R.price * ∑ J ∈ (L.localPlan R).blocks.blocks.filter
    (fun J => ¬(P.search R).modest (a.dirs R) (a.pairs.earlier R) J),
  (P.search R).needed (a.dirs R) (a.pairs.earlier R) J

theorem hard_only (full : ∀ R, (L.localPlan R).Full) (ha : ∀ R, (a.dirs R).AllShares) :
    a.needed ≤ a.hardGain := by
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  rw [sum_filter]
  refine sum_le_sum fun J hj => ?_
  split
  · exact le_rfl
  next hm =>
    exact (P.search R).modest_gain (a.dirs R) (a.pairs.earlier R) hx (full R)
      hj (ha R) (not_not.mp hm)

namespace Tracking
variable {a} (t : a.Tracking)

structure Prepared : Prop extends t.Progress where
  saturated : ∀ R, (a.dirs R).Saturated
  shares : ∀ R, (a.dirs R).AllShares

theorem prepared (P : PriceFamily L (L.quoted chords))
    (W : Schedules.Realized L T) (hn : 3 ≤ n) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) :
    ∃ a : Played P W, ∃ t : a.Tracking, t.Prepared := by
  choose A hf hs ha using fun R => (P.search R).saturated hx (full R)
  obtain ⟨a,t,rfl,h,h₁⟩ := P.simultaneous_floor W A hf hn hc
  exact ⟨a,t,⟨h,h₁⟩,hs,ha⟩

theorem before_payment (L : d.Schedules hx) (hn : 3 ≤ n) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) (W : Schedules.Realized L T) :
    ∃ P : PriceFamily L (L.quoted (paperChords L)), (∀ R, (P.search R).Bound) ∧
      ∃ (a : Played P W) (t : a.Tracking), t.Prepared := by
  obtain ⟨P,hP⟩ := exists_bound (L.quoted (paperChords L)) full
  exact ⟨P,hP,prepared P W hn hc full⟩

end Tracking
end Played
end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.before_payment
