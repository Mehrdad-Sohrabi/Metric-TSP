import Reservations.PathFullCharges
/-!
# Payment left after the actual path and all its edit decisions
Eliminating the free transfer m leaves one comparison. It contains
the earned surplus over the floor, rather than discarding that
surplus on the unblocked pieces.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Reservations.Bands.Residual
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec n} {d : Bands c x}
    {hx : x ∈ subtourLP n} {L : d.Schedules hx} {K T : Labels n} {W : Schedules.Realized L T}
    {chords : ∀ R, Labels (L.localPlan R).final.card} {P : PriceFamily L (L.quoted chords)}
    {a : Played P W} (t : a.Tracking)

def room (hc : IsMetric c) (r : Fin n) (a : Played P W) :=
  (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
  P.bases.exchangeGain + L.childE + wi*(L.HO + 2*rootCharge hc d r) -
  (P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
    (Column.R:ℝ)*L.markSum + cs*P.selected)

def Paid (hc : IsMetric c) (r : Fin n) :=
  a.needed ≤ ζ*a.editCost + (Column.v:ℝ)*(room hc r a) +
    P.chordSaving + α*P.middleTotal + t.extraGain

theorem from_two (hc : IsMetric c) (r : Fin n) (m : ℝ)
    (mixed : a.needed ≤ ζ*a.editCost + (Column.v:ℝ)*m + P.chordSaving + α*P.middleTotal +
      t.extraGain)
    (localCost : P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      m + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      P.bases.exchangeGain + L.childE + wi*(L.HO + 2*rootCharge hc d r)) :
    t.Paid hc r := by
  have le : m ≤ room hc r a := by unfold room; linarith only [localCost]
  have hv : (0:ℝ) ≤ Column.v := by exact_mod_cast (by decide +kernel : 0 ≤ Column.v)
  unfold Paid
  linarith only [mixed,mul_le_mul_of_nonneg_left le hv]

def Search : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : d.Schedules hx), 3 ≤ n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    ∀ K : Labels (n+1), IsKruskal (-c) K →
      (∀ R, (L.localPlan R).Full) → ∀ T, Greedy L.priorityKey T →
      ∀ W : Schedules.Realized L T, ∃ (chords : ∀ R, Labels (L.localPlan R).final.card)
        (P : PriceFamily L (L.quoted chords)), (∀ R, (P.search R).Bound) ∧
          ∃ (a : Played P W) (t : a.Tracking), t.Progress ∧ t.Paid hc (Fin.last n)

end Reservations.Grid.PriceFamily.Played.Tracking
