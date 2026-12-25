import Reservations.PathStoppedLinks
import Reservations.PathPairTotal

/-!
# Section 6, the price comparison for an arbitrary valid search

This estimate uses only the search-tree, purchase, admissibility and
schedule hypotheses. It includes the B′ rebate on completions.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Polygon.Problem Paths.Search Paths.Graphic Paths.Global
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region} {hx : x ∈ subtourLP n}

namespace Bands.Region.Schedule.PriceRun
variable {q : Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)

theorem priced (hx : x ∈ subtourLP n) (hq : q.Full)
    (A : RegionalDirections B P.tree) (G : Edges n) (hf : A.funded S.book) :
    P.paid + R.price*(paperStop*q.attachmentCount + P.chordSaving +
      P.previous A G + Bprime*P.stopped.card) ≤
    R.price*(B.common S.book P.tree paperStop +
      ρ*((A.regionBill G).net + q.QO + q.QC + ∑ U ∈ q.final, q.heavyInc U)) := by
  have hs : 0 ≤ R.price := (d.positive R.level).le
  have h₁ := mul_le_mul_of_nonneg_left (P.search_cost hx) hs
  have h₂ := mul_le_mul_of_nonneg_left (B.search_refund S.book P.layers hx) hs
  have h₃ := mul_le_mul_of_nonneg_left (B.extra_bridges S.book P.labels hx hq) hs
  have h₄ := mul_le_mul_of_nonneg_left (A.regional_premium G S.book P.labels hx hq hf) hs
  have h₅ := P.purchase
  unfold selected at h₅
  unfold chordSaving BlockTrees.savings previous BlockTrees.common
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem bound (hx : x ∈ subtourLP n) (hq : q.Full) : P.Bound := by
  intro A G hf
  refine le_trans ?_ (P.priced hx hq A G hf)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (d.positive R.level).le
  exact le_add_of_nonneg_right (mul_nonneg (show 0 ≤ Bprime from by unfold Bprime; exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.chi*Column.B))
    (Nat.cast_nonneg _))

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily
variable {L : d.Schedules hx} {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S)

def completions := ∑ R, R.price*((P.search R).stopped.card:ℝ)
def fixedCount := attachments L + P.completions

theorem all_prices (full : ∀ R, (L.localPlan R).Full)
    (D : P.Directions) (hd : P.admissible D) (G : d.Region → Edges n) :
    P.paid + paperStop*attachments L + P.chordSaving + P.previous D G +
      Bprime*P.completions ≤ P.allowance D G := by
  have he : (P.path D G).bill.net =
      ∑ R, R.price*((D R).regionBill (G R)).net := by
    simp only [Blocks.DirectionPlan.bill,path,TestBill.net_total,TestBill.net_scale]
  rw [allowance,he,site_reindex]
  unfold paid attachments chordSaving previous completions units available selected Schedules.missing
    Schedules.bridgeCredit Schedules.QO Schedules.QC Schedules.HO Schedules.sumFinal
  simp only [mul_sum,sum_div,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun R _ => ?_
  have h := (P.search R).priced hx (full R) (D R) (G R) (hd R)
  unfold BlockTrees.common at h
  unfold PriceRun.selected
  simp only [← mul_sum]
  linarith only [h]

end Grid.PriceFamily
end Reservations
