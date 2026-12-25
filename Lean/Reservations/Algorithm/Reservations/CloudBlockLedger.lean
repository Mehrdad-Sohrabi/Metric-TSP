import Reservations.CloudBlockMiddle
import Reservations.CloudRatioPath

/-! A specified optimal basis suffices for the full retained payment.
The completion loss and the locked edges do not depend on the tie rule. -/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ ρ η μ)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}


namespace Grid.Blocks
variable {L : d.Schedules hx} (B A : Blocks L)

theorem loss_le (h : B.Achieves A) (R) :
    (A R).cappedLoss ≤ (B.optimized R).cappedLoss := by
  rw [BlockTrees.cappedLoss,BlockTrees.cappedLoss,BlockTrees.all,BlockTrees.all,
    sum_biUnion (A R).disjoint,sum_biUnion (B.optimized R).disjoint]
  refine add_le_add le_rfl (sum_le_sum fun J hj => ?_)
  change (A R).loss J ≤ (B.optimized R).loss J
  rw [(A R).loss_split hj,(B.optimized R).loss_split hj,(A R).completion_same (B.optimized R) hj]
  exact add_le_add ((h R).exchanged hj ((B.optimized R).basis J hj) (B.preserves R hj)) le_rfl

end Grid.Blocks
namespace Grid.PriceFamily
variable {L : d.Schedules hx} {K : Labels n}
  {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S)

theorem flexRank (hc : IsMetric c) (ht : IsKruskal (-c) K)
    (C : ChildTrees d) (sub : P.bases.ExtendsBy C) :
    requiredRank (P.flexMarkedLinks hc ht sub) ≤ P.coveredRank := by
  let M := P.bases.flexMiddleSet K sub
  obtain ⟨A,h,he⟩ := sub
  have hh := A.any_path C he hc ht M
  exact sub_le_sub (hh.trans (sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
    (P.bases.loss_le A h R) (d.positive R.level).le)) le_rfl

end Grid.PriceFamily

namespace Grid.PriceFamily.Played
variable {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

theorem flexCapped (C : ChildTrees d) (sub : P.bases.ExtendsBy C)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) :
    (P.flexMarkedLinks hc ht sub).path ≤
      2*Nsites L + L.missing/2 + a.plan.bill.shared + (L.QO + L.QC) + a.plan.bill.beyond +
        L.HO - a.plan.bill.dPlus + P.bases.rankCharge - (a.treeSurplus + P.coverCredit) := by
  have cap := P.flexRank hc ht C sub
  unfold requiredRank at cap
  unfold coverCredit treeSurplus Blocks.rankCharge
  linarith only [cap,P.bases.net_invariant P.bases.optimized]


namespace Tracking
variable {a} (t : a.Tracking)

theorem flexPayment (hn : 3 ≤ n) (hc : IsMetric c) (r : Fin n)
    (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy)
    (paid : a.afterBridges ≤ t.retainedReserve K hc r)
    (C : ChildTrees d) (sub : P.bases.ExtendsBy C) :
    ∃ g u, PaperComparisons hc (P.flexMarkedLinks hc ht sub) W r g u := by
  let m := a.transferLocal hc r + (a.treeCredit + P.coverCredit)
  refine ⟨a.cappedLedger m,a.retainedTerms K m t.booked,
    a.flexCapped C sub hc ht,⟨rfl,?_,t.claim hc h.rank h.unmarked,
      a.retained_tour hn hc ht m t.booked⟩,?_,(editLimit_eq L).le⟩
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
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.flexPayment
