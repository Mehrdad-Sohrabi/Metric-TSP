import Reservations.PathPriceTotals
import Reservations.PathInactivePrice

/-!
# Proposition 6.1, restricting the local invoice to active complex blocks

All other cyclic blocks pay their local price directly. Each remaining
block uses its actual marked height, skipped strings, untested tests,
rank allowance, direct premiums and selected discounted chords.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} (a : Played P W)

def activeTotal := ∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic.filter
    (fun J => (L.localPlan R).active J ∧ (L.localPlan R).complex J),
  (P.search R).openCost (a.dirs R) (a.pairs.earlier R) J

theorem active_subtotal (hs : ∀ R, (L.quoted chords R).Ordinary)
    (full : ∀ R, (L.localPlan R).Full) : a.openTotal ≤ a.activeTotal := by
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  let q := L.localPlan R
  rw [sum_filter]
  refine sum_le_sum fun J hj => ?_
  split
  · exact le_rfl
  next hn =>
    by_cases ha : q.active J
    · exact (P.search R).simple_paid _ _ (hs R) hx hj (fun h => hn ⟨ha,h⟩)
    exact (P.search R).inactive_all _ _ (hs R) hx (full R) hj ha

def allowances (hc : IsMetric c) (r : Fin n) (P : PriceFamily L (L.quoted chords)) :=
  L.articulationDraw + P.bases.exchangeGain + L.childE + wi*(L.HO + 2*rootCharge hc d r)

theorem allowances_nn (hc : IsMetric c) (r : Fin n) (P : PriceFamily L (L.quoted chords)) :
    0 ≤ allowances hc r P := by
  have hw : 0 ≤ wi := by exact_mod_cast (by decide +kernel : 0 ≤ Paths.Price.wi)
  have ha : 0 ≤ L.articulationDraw := sum_nonneg fun R _ =>
    mul_nonneg (d.positive R.level).le (sum_nonneg fun U hu => (L.localPlan R).drawVa_nn hx hu)
  have h₁ : 0 ≤ L.HO := sum_nonneg fun R _ =>
    mul_nonneg (d.positive R.level).le (sum_nonneg fun U _ =>
      sum_nonneg fun _ _ => surcharge_nn U)
  have h₂ : 0 ≤ L.childE := by
    have h₀ : (0:ℝ) ≤ Paths.Price.w₀ := by
      exact_mod_cast (by decide +kernel : 0 ≤ Paths.Price.w₀)
    have hs : 0 ≤ wi-Paths.Price.w₀ := sub_nonneg.mpr
      (by exact_mod_cast (by decide +kernel : Paths.Price.w₀ ≤ Paths.Price.wi))
    refine sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le (sum_nonneg fun U hu => ?_)
    exact add_nonneg (add_nonneg (mul_nonneg h₀ (R.child_excess hx ((L.localPlan R).final_sub hu)))
      (mul_nonneg hs (le_max_right _ _)))
      (ite_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) le_rfl)
  have h₃ : 0 ≤ rootCharge hc d r := div_nonneg (fees_nn hc (shift_ok d) r) (by norm_num)
  exact add_nonneg (add_nonneg (add_nonneg ha P.bases.exchangeGain_nn) h₂)
    (mul_nonneg hw (add_nonneg h₁ (mul_nonneg (by norm_num) h₃)))

theorem active_price (hc : IsMetric c) (r : Fin n)
    (hs : ∀ R, (L.quoted chords R).Ordinary)
    (full : ∀ R, (L.localPlan R).Full) :
    P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      (allowances hc r P - a.activeTotal) + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      P.bases.exchangeGain + L.childE + wi*(L.HO + 2*rootCharge hc d r) := by
  unfold allowances
  linarith only [a.subtotal hs full,a.active_subtotal hs full]

end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.active_price
