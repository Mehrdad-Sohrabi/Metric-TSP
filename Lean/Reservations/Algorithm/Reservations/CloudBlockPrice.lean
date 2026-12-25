import Reservations.CloudBlockLedger

/-! Charge the actual pair packets and the actual minimum tree.
This comparison tests only those two prices against the target. -/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ ρ η μ)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}


namespace Grid.PriceFamily.Played
variable {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)


theorem actual_upper (m : ℝ) (u : TourTerms)
    (mst : uniform ≤ (∑ e ∈ K, c e) + lpCost c x / 2)
    (packets : uniform ≤ a.pairs.charges + a.pairs.finalCharges a.reply + lpCost c x / 2) :
    uniform ≤ upper L K W (a.cappedLedger m) (a.retainedTerms K m u) := by
  have h : uniform ≤ P.jointCost a.pairs (a.ledger m) (a.earned (a.ledger m) u) - a.exchangeCredit K := by
    simp only [jointCost,earned,score,reduction,exchangeCredit]
    rcases le_total ((a.pairs.charges + a.pairs.finalCharges a.reply) - ∑ e ∈ K, c e) 0 with low|high
    · rw [max_eq_left low]
      linarith only [packets]
    rw [max_eq_right high]
    linarith only [mst]
  refine h.trans_eq ?_
  change _ = upper L K W (a.netLedger m) (a.retainedTerms K m u)
  simp only [retainedTerms,enhancedTerms,searchSurplus,openingSurplus,budgetCredit,
    premiums,allowance,paperStop,Region.Schedule.mu_eq,ρ,η,TestBill.net,
    Paths.Global.upper,netLedger,plan,Blocks.DirectionPlan.ledger,Blocks.DirectionPlan.terms,
    Blocks.ledgerFor,affected,terms,PriceFamily.terms,jointCost,fixedCount,bonus]
  ring

namespace Tracking
variable {a} (t : a.Tracking)

theorem flexPaidPrice (hn : 3 ≤ n) (hc : IsMetric c) (r : Fin n)
    (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy)
    (paid : a.afterBridges ≤ t.retainedReserve K hc r)
    (C : ChildTrees d) (sub : P.bases.ExtendsBy C)
    (mst : uniform ≤ (∑ e ∈ K, c e) + lpCost c x / 2)
    (packets : uniform ≤ a.pairs.charges + a.pairs.finalCharges a.reply + lpCost c x / 2) :
    ∃ g u, PaperComparisons hc (P.flexMarkedLinks hc ht sub) W r g u ∧ uniform ≤ upper L K W g u := by
  let m := a.transferLocal hc r + (a.treeCredit + P.coverCredit)
  refine ⟨a.cappedLedger m,a.retainedTerms K m t.booked,
    ⟨a.flexCapped C sub hc ht,⟨rfl,?_,t.claim hc h.rank h.unmarked,
      a.retained_tour hn hc ht m t.booked⟩,?_,(editLimit_eq L).le⟩,a.actual_upper m t.booked mst packets⟩
  · change ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus - editLimit L) +
      (Column.B:ℝ)*t.bypass ≤
        a.score (a.ledger m) t.token + a.premiums + a.searchSurplus + a.openingSurplus +
        budgetCredit P K + a.exchangeCredit K +
        (P.chordSaving + P.previous a.dirs a.pairs.earlier) +
        (Column.v:ℝ)*Paths.Global.middle (P.flexMarkedLinks hc ht sub)
    rw [t.net_score m]
    have h₁ := mul_le_mul_of_nonneg_left (a.pressure_spent_bound full) v_pos.le
    have h₂ := mul_le_mul_of_nonneg_left paid v_pos.le
    rw [mul_add (Column.v:ℝ) (_ + _) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at h₁
    rw [retainedReserve,mul_add (Column.v:ℝ) (_ + _) (_ / _),mul_div_cancel₀ _ v_pos.ne',
      mul_add (Column.v:ℝ) _ a.editCredit,a.editCredit_eq,
      mul_add (Column.v:ℝ) _ (a.treeCredit + P.coverCredit),availableReserve,
      mul_add (Column.v:ℝ) (_ - _) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at h₂
    unfold softCredit signedGap at h₂
    dsimp only [m,transferLocal]
    linarith only [h₁,h₂,P.flexMiddle_paid hc ht sub]
  · change P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      m + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      (a.treeSurplus + P.coverCredit) + 0 + L.childE + wi*(L.HO + 2*rootCharge hc d r)
    dsimp only [m,transferLocal,freeLocal,treeCredit]
    exact le_of_eq (by ring)

end Tracking
end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.flexPaidPrice
