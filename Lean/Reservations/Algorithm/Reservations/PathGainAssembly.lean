import Reservations.PathRegionalGain
import Reservations.PathSimultaneous
import Reservations.PathBypassEnds

/-!
# Proposition 6.1, simultaneous path gains in original units

The ranked pair reservation and an actual block response yield both
the token inequality and the edit cap. The remaining tests paid below
their target are precisely the premium and mixed edit terms.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Residual
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {K T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} (a : Played P W)

def needed := ∑ R, R.price * (P.search R).remainingGain (a.dirs R) (a.pairs.earlier R)

namespace Tracking
variable {a} (t : a.Tracking)

structure Progress : Prop extends P.Ready W a t where
  floor : ∀ R, (∑ J ∈ (L.localPlan R).blocks.blocks,
    P.floorAt a.dirs R (a.pairs.earlier R) J) ≤ t.net R

theorem progress (hn : 3 ≤ n) (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full)
    (P : PriceFamily L (L.quoted chords)) (W : Schedules.Realized L T) :
    ∃ a : Played P W, ∃ t : a.Tracking, t.Progress := by
  obtain ⟨a,t,hh,h⟩ := P.ready W hn hc full
  exact ⟨a,t,hh,h⟩

theorem events_le (h : P.Ready W a t) (R : d.Region) :
    t.events R ≤ 3 * (((a.dirs R).edits (a.pairs.earlier R)).card : ℝ) := by
  obtain ⟨z⟩ := h.unmarked R
  rw [events,← a.centers_eq,a.center_count]
  linarith only [z.byEnds_le]

theorem floor_region (h : t.Progress) (R : d.Region) :
    let g := (a.dirs R).regionBill (a.pairs.earlier R)
    ζ*(R.price*g.unblocked - R.price*g.dPlus) + (Column.B:ℝ)*(R.price*t.events R) ≤
      t.net R + R.price*(P.search R).previous (a.dirs R) (a.pairs.earlier R) +
      R.price*(P.search R).remainingGain (a.dirs R) (a.pairs.earlier R) := by
  intro g
  have hs : 0 ≤ R.price := (d.positive R.level).le
  have h₁ := mul_le_mul_of_nonneg_left
    ((P.search R).region_gain (a.dirs R) (a.pairs.earlier R) hx) hs
  have h₂ := mul_le_mul_of_nonneg_left (t.events_le h.toReady R)
    (mul_nonneg Schedules.quoted_B_nn (show 0 ≤ R.price from hs))
  have h₃ := h.floor R
  unfold floorAt at h₃
  rw [← mul_sum] at h₃
  dsimp only [g]
  linarith only [h₁,h₂,h₃]

theorem floor_gain (h : t.Progress) :
    ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus) + (Column.B:ℝ)*t.bypass ≤
    (∑ R, t.net R) + P.previous a.dirs a.pairs.earlier + a.needed := by
  have hs := sum_le_sum (s := univ) fun R _ => t.floor_region h R
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at hs
  rw [a.plan.unblocked_eq]
  exact hs

variable {C : ChildTrees d} (hc : IsMetric c) (ht : IsKruskal (-c) K) (r : Fin n)
  (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) (m : ℝ)

theorem charges (h : t.Progress)
    (mixed : a.needed ≤ ζ*a.editCost + (Column.v:ℝ)*m + P.chordSaving + α*P.middleTotal)
    (localCost : P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      m + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      P.bases.exchangeGain + L.childE + wi*(L.HO + 2*rootCharge hc d r)) :
    a.Charges C hc ht (P.bases.middleSet K sub) r (a.ledger m) t.booked := by
  refine ⟨sub,?_,t.claim hc h.rank h.unmarked,?_,a.edit_cap⟩
  · have hs := t.floor_gain h
    have hm := P.middle_paid hc ht sub
    change ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus - a.editCost) +
      (Column.B:ℝ)*t.bypass ≤ a.score (a.ledger m) t.token +
        (P.chordSaving + P.previous a.dirs a.pairs.earlier) +
        (Column.v:ℝ)*Paths.Global.middle (P.markedLinks hc ht sub)
    rw [t.net_score m]
    linarith only [hs,hm,mixed]
  simpa only [ledger,add_zero] using localCost

end Tracking
end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.charges
