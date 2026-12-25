import Reservations.PathJointBills
import Reservations.PathWitnessTotal

/-!
# Lemma 6.2, incidence in the two-tree comparison

The terminal count, complex ordinary incidence, secondary credit, both
reserves, edit allowance, extra contacts and the articulation draw all
use the same schedule. The LP, metric and fullness of the removal lists
are the only hypotheses. The weighted form is the terminal inequality
required by Paths.Global.Estimates.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Global Grid
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}

namespace Region.Schedule
variable (q : Schedule R R.children)

theorem incidence_balance :
    (∑ U ∈ q.final, (q.incidenceFunds U - q.loss U)) =
      (∑ s ∈ q.steps, q.allWitnesses.cost s) - (∑ U ∈ q.final, netArt R U)
       - (∑ U ∈ q.ordinary, allowance R U) + q.QX/oddsQ + q.markTotal +
       (∑ U ∈ q.final, q.directInc U)/(2*thresholdQ) := by
  have h₁ : (∑ U ∈ q.final, q.editAllowance U) = ∑ U ∈ q.ordinary, allowance R U := by
    simp only [editAllowance,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show q.ordinary ⊆ q.final from fun _ h => q.ordinary_final h)]
  have h₂ : (∑ U ∈ q.final, q.witnessPay U) = ∑ s ∈ q.steps, q.allWitnesses.cost s :=
    q.allWitnesses.cost_children.symm
  simp only [incidenceFunds,incidenceBase,sum_sub_distrib,sum_add_distrib,← sum_div,
    q.otherFee_total,q.markFee_total,q.endpointFee_total,h₁,h₂]
  ring

theorem region_incidence (hx : x ∈ subtourLP n) (hq : q.Full) (r : Fin n) :
    q.terminalRank + q.QC + (q.ledger hx r q.allWitnesses.credit).count +
      (∑ U ∈ q.final, netArt R U) + q.localVa/(Column.R:ℝ) +
      (∑ U ∈ q.ordinary, allowance R U) +
      (∑ s ∈ q.steps, max (((SiteWitnesses.ordinarySides q s).card:ℝ)-1) 0) ≤
    q.D + R.twice/2 + q.QX/oddsQ + q.markTotal +
      (∑ U ∈ q.final, q.directInc U)/(2*thresholdQ) := by
  have count := q.complete_count hx hq
  rw [q.incidence_balance] at count
  have site := q.allWitnesses.region_payment hx r
    (u := fun s => (SiteWitnesses.ordinarySides q s).card) (fun _ _ => le_rfl)
  linarith only [count,site]

end Region.Schedule
namespace Schedules
open Region.Schedule
variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)

/-- Secondary credit for the full witness list, including singleton components. -/
def incidenceCredit (R : d.Region) := (L.localPlan R).allWitnesses.credit
/-- Site-pricing notation for the same credit. -/
abbrev sideCredit (R : d.Region) := L.incidenceCredit R

/-- The complete permitted articulation draw V_a, with regional prices. -/
def articulationDraw := ∑ R, R.price * (L.localPlan R).localVa

def ordinaryAllowance := ∑ R, R.price * ∑ U ∈ (L.localPlan R).ordinary, allowance R U

theorem articulationDraw_nn : 0 ≤ L.articulationDraw :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
    (sum_nonneg fun _ hu => (L.localPlan R).drawVa_nn hx hu)

theorem incidence_total (full : ∀ R, (L.localPlan R).Full) (r : Fin n) :
    L.termRank + L.QC + L.counts r L.incidenceCredit + L.art +
      L.articulationDraw/(Column.R:ℝ) + L.ordinaryAllowance + L.sideContacts.extra ≤
    L.missing + aboveMass (d := d)/2 + L.QX/oddsQ + L.markSum + L.HT/(2*thresholdQ) := by
  rw [termRank,QC,counts,art,articulationDraw,ordinaryAllowance,L.side_extra,missing,aboveMass,
    QX,markSum,HT,sumFinal,sumFinal,sum_div,sum_div,sum_div,sum_div]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  simp only [mul_div_assoc,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  exact (L.localPlan R).region_incidence hx (full R) r

/-- Lemma 6.2 with both optional deductions, before multiplying by R. -/
theorem paper_incidence (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full) (r : Fin n) :
    L.termRank + L.QC + L.counts r L.incidenceCredit + L.art +
      L.articulationDraw/(Column.R:ℝ) + L.ordinaryAllowance + L.sideContacts.extra ≤
    L.missing + missingMass c x d.u/2 + L.QX/oddsQ + L.markSum + L.HT/(2*thresholdQ) := by
  linarith only [L.incidence_total full r,above_bound hc hx d]

/-- The same inequality at the rate required by Proposition 6.1. -/
theorem paper_terminal (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full) (r : Fin n) :
    (Column.R:ℝ)*(L.termRank + L.QC + L.counts r L.incidenceCredit + L.art) +
      L.articulationDraw + (ordinaryPay L + (Column.R:ℝ)*L.sideContacts.extra) ≤
    (Column.R:ℝ)*(L.missing + missingMass c x d.u/2) + rq*L.QX +
      (Column.R:ℝ)*L.markSum + rh*L.HT := by
  have h := mul_le_mul_of_nonneg_left (L.paper_incidence hc full r) r_pos.le
  have q : (Column.R:ℝ) * (L.QX / oddsQ) = rq * L.QX := by
    rw [oddsQ,Incidence.odds,rq,div_div_eq_mul_div]
    change (Column.R:ℝ) * (L.QX * (1 - (Column.theta:ℝ)) / Column.theta) = _
    ring
  have e : (Column.R:ℝ) * (L.HT / (2*thresholdQ)) = rh * L.HT := by
    rw [rh]
    change (Column.R:ℝ) * (L.HT / (2*(Column.theta:ℝ))) = _
    ring
  have v := mul_div_cancel₀ L.articulationDraw r_pos.ne'
  have a : ordinaryPay L = (Column.R:ℝ) * L.ordinaryAllowance := rfl
  linarith only [h,q,e,a,v]

end Schedules
end Reservations.Bands

#print axioms Reservations.Bands.Schedules.paper_incidence
#print axioms Reservations.Bands.Schedules.paper_terminal
