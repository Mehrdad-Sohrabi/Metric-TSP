import Reservations.PathPremiumGap
import Reservations.PathJointCost
/-!
# Keeping the premium difference in the path-tour estimate (§6.4)
Each regional difference is multiplied by its own price, including
the region's share of every omitted heavy edge.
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

theorem priced_gap (hx : x ∈ subtourLP n) (hq : q.Full)
    (A : RegionalDirections B P.tree) (G : Edges n) (hf : A.funded S.book) :
    P.paid + R.price*(paperStop*q.attachmentCount + P.chordSaving +
      P.previous A G + Bprime*P.stopped.card +
      ∑ J ∈ q.blocks.blocks, A.premiumGap G S.book P.labels J) ≤
    R.price*(B.common S.book P.tree paperStop +
      ρ*((A.regionBill G).net + q.QO + q.QC + ∑ U ∈ q.final, q.heavyInc U)) := by
  have hs : 0 ≤ R.price := (d.positive R.level).le
  have h₁ := mul_le_mul_of_nonneg_left (P.search_cost hx) hs
  have h₂ := mul_le_mul_of_nonneg_left (B.search_refund S.book P.layers hx) hs
  have h₃ := mul_le_mul_of_nonneg_left (B.extra_bridges S.book P.labels hx hq) hs
  have h₄ := mul_le_mul_of_nonneg_left (A.regional_gap G S.book P.labels).le hs
  have h₅ := P.purchase
  unfold selected at h₅
  unfold chordSaving BlockTrees.savings previous BlockTrees.common
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily
variable {L : d.Schedules hx} {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S)


def XP (D : P.Directions) (G : d.Region → Edges n) :=
  ∑ R, R.price * ∑ J ∈ (L.localPlan R).blocks.blocks,
    (D R).premiumGap (G R) (S R).book (P.search R).labels J

theorem XP_nonneg (full : ∀ R, (L.localPlan R).Full) (D : P.Directions)
    (hd : P.admissible D) (G : d.Region → Edges n) : 0 ≤ P.XP D G :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
    (sum_nonneg fun _ hj => (D R).premiumGap_nonneg _ _ _ hx (full R) (hd R) hj)

theorem all_premiums (full : ∀ R, (L.localPlan R).Full)
    (D : P.Directions) (hd : P.admissible D) (G : d.Region → Edges n) :
    P.paid + paperStop*attachments L + P.chordSaving + P.previous D G +
      Bprime*P.completions + P.XP D G ≤ P.allowance D G := by
  have he : (P.path D G).bill.net =
      ∑ R, R.price*((D R).regionBill (G R)).net := by
    simp only [Blocks.DirectionPlan.bill,path,TestBill.net_total,TestBill.net_scale]
  rw [allowance,he,site_reindex]
  unfold XP paid attachments chordSaving previous completions units available selected Schedules.missing
    Schedules.bridgeCredit Schedules.QO Schedules.QC Schedules.HO Schedules.sumFinal
  simp only [mul_sum,sum_div,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun R _ => ?_
  have h := (P.search R).priced_gap hx (full R) (D R) (G R) (hd R)
  unfold BlockTrees.common at h
  unfold PriceRun.selected
  simp only [← mul_sum]
  linarith only [h]

end Grid.PriceFamily
end Reservations
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Polygon.Problem
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n} {H : d.Region → Edges n}
  {chords : ∀ R, Labels (L.localPlan R).final.card} (P : PriceFamily L (L.quoted chords))
  (D : P.Directions) (A : PairRun L H)

theorem joint_premium (hc : IsMetric c) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (hd : P.admissible D)
    (W : Schedules.Realized L T) (ha : A.Bound W) (g : Ledger) (u : TourTerms) :
    P.jointCost A g u + P.XP D A.earlier ≤ Paths.Global.upper L K W
      ((P.path D A.earlier).ledger (P.affected g))
      ((P.path D A.earlier).terms (P.terms D A u)) := by
  have h₁ := P.all_premiums full D hd A.earlier
  have h₂ := P.price_budget hc unit ht
  unfold allowance paperStop ρ η TestBill.net at h₁
  rw [PairRun.Bound,Region.Schedule.mu_eq] at ha
  unfold ρ at ha
  simp only [Paths.Global.upper,Blocks.DirectionPlan.ledger,Blocks.DirectionPlan.terms,
    Blocks.ledgerFor,affected,terms,jointCost,fixedCount,bonus]
  linarith only [h₁,h₂,ha]

end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.joint_premium
