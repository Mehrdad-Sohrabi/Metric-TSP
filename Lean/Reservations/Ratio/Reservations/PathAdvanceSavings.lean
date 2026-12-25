import Reservations.PathAdvanceRoot
import Reservations.PathAdvanceCover

/-!
# §6.7. Spending the actual search and pressure balances

The comparison here uses the search prices and the earlier edges of
the same play. Reserve the premiums first, then add only the unused
difference to the tour score. This allows a cheap completion to finance
a positive charge at an unmoved leaf. The aggregate bound also retains
the unused part of the regional pressure allowances. A separate
comparison with the Kruskal tree makes the cheaper of two actual
Hamiltonian bounds available in the same score. The tree uses its exact
cap count and the final edit limit is chosen at the available allowance.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ ρ η μ)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}

namespace Bands.Schedules
variable (L : d.Schedules hx)

def pressureSpent := ∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic,
  ((L.localPlan R).pressureCredit J + (L.localPlan R).bridgeCreditAt J)

end Bands.Schedules

namespace Grid.PriceFamily.Played
variable {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

/-- Left over after all marked and stopped links, the prescribed
corrections and the chord discounts have been accounted for. -/
def searchSurplus :=
  P.allowance a.dirs a.pairs.earlier -
    (P.paid + paperStop*attachments L + P.chordSaving + P.previous a.dirs a.pairs.earlier +
      Bprime*P.completions + a.premiums)

def openingSurplus :=
  μ*attachments L + pairAllowance L - ρ*Nsites L - payments W -
    (a.pairs.paid - (Column.B:ℝ)*a.pairs.count)

theorem searchSurplus_nn (full : ∀ R, (L.localPlan R).Full) : 0 ≤ a.searchSurplus :=
  sub_nonneg.mpr (P.all_premiums full a.dirs a.funded a.pairs.earlier)

theorem openingSurplus_nn : 0 ≤ a.openingSurplus := sub_nonneg.mpr a.bound

/-- Unassigned LP price after the physical search and pair budgets. -/
def budgetCredit (P : PriceFamily L (L.quoted (paperChords L))) (K : Labels n) :=
  ideal L K - (P.units + attachments L + pairAllowance L +
    available L (L.quoted (paperChords L)) + lpCost c x/2)

/-- Taking the smaller tour bound saves precisely this amount. -/
def exchangeCredit (K : Labels n) := max 0
  ((a.pairs.charges + a.pairs.finalCharges a.reply) - ∑ e ∈ K, c e)

def treeCredit :=
  (Column.R:ℝ)*L.termRank + qE*L.QC + L.extra + a.treeSurplus + a.afterLocal -
    (P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      (Column.R:ℝ)*L.markSum + cs*P.selected)

theorem treeCredit_nn (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (hs : ∀ R, (a.dirs R).Saturated) :
    0 ≤ a.treeCredit := by
  have h := a.local_net hc r full hs
  unfold transferLocal freeLocal at h
  unfold treeCredit
  linarith only [h]

theorem exchange_tour (hn : 3 ≤ n) (hc : IsMetric c) (ht : IsKruskal (-c) K)
    (g : Ledger) (u : TourTerms) :
    TourAt c (P.jointCost a.pairs g (a.earned g u) - a.exchangeCredit K) := by
  unfold exchangeCredit
  rcases le_total ((a.pairs.charges + a.pairs.finalCharges a.reply) - ∑ e ∈ K, c e) 0
    with low|high
  · rw [max_eq_left low,sub_zero]
    exact a.tour hn hc g u
  rw [max_eq_right high]
  obtain ⟨v,w,hw,hcost⟩ := tour_of_tree hn hc hx ht.1
  refine ⟨v,w,hw,hcost.trans_eq ?_⟩
  simp only [jointCost,earned,score,reduction]
  ring

def retainedTerms (K : Labels n) (m : ℝ) (u : TourTerms) : TourTerms :=
  let b := a.enhancedTerms m u
  {b with score := b.score + a.searchSurplus + a.openingSurplus +
    budgetCredit P K + a.exchangeCredit K}

theorem retained_tour (hn : 3 ≤ n) (hc : IsMetric c)
    (ht : IsKruskal (-c) K) (m : ℝ) (u : TourTerms) :
    TourAt c (upper L K W (a.netLedger m) (a.retainedTerms K m u)) := by
  obtain ⟨v,w,hw,hcost⟩ := a.exchange_tour hn hc ht (a.ledger m) u
  refine ⟨v,w,hw,hcost.trans_eq ?_⟩
  simp only [retainedTerms,enhancedTerms,searchSurplus,openingSurplus,budgetCredit,
    premiums,allowance,paperStop,Region.Schedule.mu_eq,ρ,η,TestBill.net,
    Paths.Global.upper,netLedger,plan,Blocks.DirectionPlan.ledger,Blocks.DirectionPlan.terms,
    Blocks.ledgerFor,affected,terms,PriceFamily.terms,jointCost,fixedCount,bonus]
  ring

/-- The edit coordinate has no effect on tour cost. -/
def editCredit := ordinaryPay L - τ*a.editCost

theorem editCredit_nn : 0 ≤ a.editCredit := sub_nonneg.mpr a.edit_cap

theorem editCredit_eq :
    (Column.v:ℝ)*a.editCredit = ζ*(editLimit L-a.editCost) := by
  rw [editCredit,← editLimit_eq L,← mul_sub,← mul_assoc,normalize.2.2.1]

def cappedLedger (m : ℝ) : Ledger :=
  {a.netLedger m with XF := a.treeSurplus + P.coverCredit, edit := editLimit L}

theorem capped_tree (C : ChildTrees d) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) :
    (P.markedLinks hc ht sub).path ≤
      2*Nsites L + L.missing/2 + a.plan.bill.shared + (L.QO + L.QC) + a.plan.bill.beyond +
        L.HO - a.plan.bill.dPlus + P.bases.rankCharge - (a.treeSurplus + P.coverCredit) := by
  have cap := P.rank_under_cap hc ht C sub
  unfold requiredRank at cap
  unfold coverCredit treeSurplus Blocks.rankCharge
  linarith only [cap,P.bases.net_invariant P.bases.optimized]

def availableReserve (hc : IsMetric c) (r : Fin n) :=
  freeLocal hc L r - L.pressureSpent +
    (a.searchSurplus + a.openingSurplus + (P.chordSaving + α*P.middleTotal - a.afterSoft)) /
      (Column.v:ℝ)

theorem pressure_spent_bound (full : ∀ R, (L.localPlan R).Full) :
    a.afterLocal ≤ a.afterBridges + L.pressureSpent + a.premiums/(Column.v:ℝ) := by
  have h := sum_le_sum (s := univ) fun R _ => mul_le_mul_of_nonneg_left
    ((P.search R).actual_local (a.dirs R) (a.pairs.earlier R) hx (full R) (a.funded R))
    (show 0 ≤ R.price from (d.positive R.level).le)
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] at h
  unfold afterLocal afterBridges Schedules.pressureSpent premiums PriceFamily.XP
  simp only [sum_add_distrib,mul_add] at *
  exact h

namespace Tracking
variable {a} (t : a.Tracking)

theorem root_le_available (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy) :
    L.rootReserve hc r ≤ a.availableReserve hc r := by
  have reserve : L.rootReserve hc r ≤ freeLocal hc L r - L.pressureSpent := by
    unfold Schedules.rootReserve freeLocal Schedules.pressureSpent
    linarith only [L.pressure_at_top]
  exact reserve.trans (le_add_of_nonneg_right (div_nonneg
    (add_nonneg (add_nonneg (a.searchSurplus_nn full) a.openingSurplus_nn)
      (sub_nonneg.mpr (t.total_soft_paid hc full h))) v_pos.le))

def softCredit := ζ*a.editCost + a.afterSoft - t.signedGap

def retainedReserve (K : Labels n) (hc : IsMetric c) (r : Fin n) :=
  a.availableReserve hc r + (a.treeCredit + P.coverCredit) + a.editCredit +
    (budgetCredit P K + a.exchangeCredit K + t.softCredit)/(Column.v:ℝ)

theorem available_le_retained (hc : IsMetric c) (r : Fin n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy) :
    a.availableReserve hc r + P.coverCredit ≤ t.retainedReserve K hc r := by
  have hb : 0 ≤ budgetCredit P K := sub_nonneg.mpr (P.price_budget hc unit ht)
  have hs : 0 ≤ t.softCredit := sub_nonneg.mpr (t.afterSoft_bound h)
  refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg (add_nonneg
    (add_nonneg hb (le_max_left _ _)) hs) v_pos.le))
  exact (add_le_add le_rfl (le_add_of_nonneg_left (a.treeCredit_nn hc r full h.saturated))).trans
    (le_add_of_nonneg_right a.editCredit_nn)

theorem retained_payment (hn : 3 ≤ n) (hc : IsMetric c) (r : Fin n)
    (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy)
    (paid : a.afterBridges ≤ t.retainedReserve K hc r)
    (C : ChildTrees d) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) :
    ∃ g u, PaperComparisons hc (P.markedLinks hc ht sub) W r g u := by
  let m := a.transferLocal hc r + (a.treeCredit + P.coverCredit)
  refine ⟨a.cappedLedger m,a.retainedTerms K m t.booked,
    a.capped_tree C sub hc ht,⟨rfl,?_,t.claim hc h.rank h.unmarked,
      a.retained_tour hn hc ht m t.booked⟩,?_,(editLimit_eq L).le⟩
  · change ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus - editLimit L) +
      (Column.B:ℝ)*t.bypass ≤
        a.score (a.ledger m) t.token + a.premiums + a.searchSurplus + a.openingSurplus +
        budgetCredit P K + a.exchangeCredit K +
        (P.chordSaving + P.previous a.dirs a.pairs.earlier) +
        (Column.v:ℝ)*Paths.Global.middle (P.markedLinks hc ht sub)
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
    linarith only [h₁,h₂,P.middle_paid hc ht sub]
  · change P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      m + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      (a.treeSurplus + P.coverCredit) + 0 + L.childE + wi*(L.HO + 2*rootCharge hc d r)
    dsimp only [m,transferLocal,freeLocal,treeCredit]
    exact le_of_eq (by ring)

end Tracking
end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.retained_tour
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.retained_payment
