import Reservations.PathGainAssembly

/-!
# Lemma 6.3, keeping all improvements on the baseline choice

The payment of the stronger packing or mixed edit uses the actual
reserved rules and the exact tracking bill. An improvement over the
baseline remains available in the triangle estimate.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Reservations.Bands.Residual
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {K T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W} (t : a.Tracking)

def baseline (a : Played P W) (R) :=
  ∑ J ∈ (L.localPlan R).blocks.blocks, P.floorAt a.dirs R (a.pairs.earlier R) J

def extraGain := (∑ R, t.net R) - ∑ R, baseline a R

theorem extraGain_nn (h : t.Progress) : 0 ≤ t.extraGain :=
  sub_nonneg.mpr (sum_le_sum fun R _ => h.floor R)

theorem baseline_region (h : P.Ready W a t) (R : d.Region) :
    let g := (a.dirs R).regionBill (a.pairs.earlier R)
    ζ*(R.price*g.unblocked - R.price*g.dPlus) + (Column.B:ℝ)*(R.price*t.events R) ≤
      baseline a R + R.price*(P.search R).previous (a.dirs R) (a.pairs.earlier R) +
      R.price*(P.search R).remainingGain (a.dirs R) (a.pairs.earlier R) := by
  intro g
  have hs : 0 ≤ R.price := (d.positive R.level).le
  have h₁ := mul_le_mul_of_nonneg_left
    ((P.search R).region_gain (a.dirs R) (a.pairs.earlier R) hx) hs
  have h₂ := mul_le_mul_of_nonneg_left (t.events_le h R)
    (mul_nonneg Schedules.quoted_B_nn hs)
  unfold baseline floorAt
  rw [← mul_sum]
  dsimp only [g]
  linarith only [h₁,h₂]

theorem baseline_gain (h : P.Ready W a t) :
    ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus) + (Column.B:ℝ)*t.bypass ≤
    (∑ R, baseline a R) + P.previous a.dirs a.pairs.earlier + a.needed := by
  have hs := sum_le_sum (s := univ) fun R _ => t.baseline_region h R
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at hs
  rw [a.plan.unblocked_eq]
  exact hs

variable {C : ChildTrees d} (hc : IsMetric c) (ht : IsKruskal (-c) K) (r : Fin n)
  (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) (m : ℝ)

theorem fullCharges (h : t.Progress)
    (mixed : a.needed ≤ ζ*a.editCost + (Column.v:ℝ)*m + P.chordSaving + α*P.middleTotal +
      t.extraGain)
    (localCost : P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      m + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      P.bases.exchangeGain + L.childE + wi*(L.HO + 2*rootCharge hc d r)) :
    a.Charges C hc ht (P.bases.middleSet K sub) r (a.ledger m) t.booked := by
  refine ⟨sub,?_,t.claim hc h.rank h.unmarked,?_,a.edit_cap⟩
  · have hs := t.baseline_gain h.toReady
    have hm := P.middle_paid hc ht sub
    change ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus - a.editCost) +
      (Column.B:ℝ)*t.bypass ≤ a.score (a.ledger m) t.token +
        (P.chordSaving + P.previous a.dirs a.pairs.earlier) +
        (Column.v:ℝ)*Paths.Global.middle (P.markedLinks hc ht sub)
    rw [t.net_score m]
    unfold extraGain at mixed
    linarith only [hs,hm,mixed]
  simpa only [ledger,add_zero] using localCost

end Reservations.Grid.PriceFamily.Played.Tracking
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.fullCharges
