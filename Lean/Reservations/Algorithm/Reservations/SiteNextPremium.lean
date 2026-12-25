import Reservations.SiteNextReserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# A positive connector bill forces cheap anchors and a costly pair

The retained pair credit covers every adjusted pair premium below
0.05. For each of the two anchors the integrated balance covers
a 0.65 multiple of its premium truncated at 0.020.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 240000
set_option maxRecDepth 2400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

theorem cheap_retention (W : Realized L T) (small : (L.trial i).z < (Column.fH:ℝ))
    (low : W.pairPrice i < 0.05) : 0.13 ≤ Grid.retained W i := by
  have z : 0.166 ≤ (L.trial i).z :=
    (by norm_num [Column.f] : (0.166:ℝ) ≤ Column.f).trans (L.valid i).2.2.2
  have h : 0.022 ≤ (Column.rho:ℝ)-max (W.rawPrice i) (Column.u:ℝ) := by
    rw [← W.converted_price i]
    norm_num [Column.u,Bands.ratio,Column.rho,Column.ds]
    linarith only [low]
  have a := mul_le_mul z h (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.166).trans z)
  rw [Grid.retained,Grid.keepRate,ite_eq_left small,Realized.reserve]
  norm_num [PairBudget.lowPayment,Column.P]
  linarith only [a]

theorem fund_nn (h : farClass L i) : 0 ≤ connectorFund L i := by
  have hp := (direct_off L h.1.2.1).1
  have b := (L.localPlan _).bounded hx (L.in_plan i)
  linarith only [connector_lower L i hp,b.1,b.2]

private theorem no_cheap {u a f b z : ℝ}
    (h : z + 0.70 * (u * a) + 19.66 * b ≤ u * (0.073 - f))
    (hu : 0 ≤ u) (hf : 0 ≤ f) (hb : 0 ≤ b) (hz : 0 < z) (ha : 0.13 ≤ a) :
    False := by
  linarith only [h,hu,hb,hz,mul_le_mul_of_nonneg_left ha hu,mul_nonneg hu hf]

variable (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    {H : (fundedRequests L p q t l w).Selection} (hi : lowPairUsed L i) (pos : 0 < netBill rx H a W i)

include hc hT hi pos

theorem needed_pair_high : 0.05 ≤ W.pairPrice i := by
  have live := needed_class (pair_positive (i:=i) (a:=a) (W:=W) (rx:=rx) (H:=H) hi hc hT pos)
  have small : (L.trial i).z < (Column.fH:ℝ) :=
    hi.1.trans_le (show (Column.k0:ℝ) ≤ (Column.fH:ℝ) from Incidence.paperPolicy.ordered')
  by_contra! low
  have p := sitePrice_nonneg L i
  have hh := pair_price_bound (i:=i) hi hc hT rx H a W
  rw [farDue,ite_eq_left live] at hh
  exact no_cheap hh p (fund_nn live) (W.balance_nonneg hc hT i) pos
    (cheap_retention W small low)

theorem needed_anchor_bound {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (X : L.Anchor i U (anchorMass L i)) :
    (L.contactPremium i U X.A < 0.006) ∧
    L.adjustedUnit i * L.contactPremium i U X.A * 0.65 ≤ W.balance i := by
  have live := needed_class (pair_positive (i:=i) (a:=a) (W:=W) (rx:=rx) (H:=H) hi hc hT pos)
  have hp := (direct_off L live.1.2.1).1
  have high : 0.020 ≤ W.pairPrice i :=
    (by norm_num : (0.020:ℝ) ≤ 0.05).trans (needed_pair_high hc hT hi pos)
  have mass : 0.65 ≤ (L.site i).link U X.A :=
    (by norm_num : (0.65:ℝ) ≤ 0.68).trans ((mass_bound L i).trans X.heavy)
  have credit := W.assignment_margin hc hT hp hu
    (L.final_rest (mem_filter.mp X.final).2) mass high
  have lt : L.contactPremium i U X.A < 0.006 := by
    by_contra! ge
    have le := mul_le_mul_of_nonneg_left (le_min (by norm_num : (0.006:ℝ) ≤ 0.020) ge)
      (L.adjustedUnit_pos i).le
    have p := sitePrice_nonneg L i
    have hh := pair_price_bound (i:=i) hi hc hT rx H a W
    rw [farDue,ite_eq_left live] at hh
    have base : L.price i ≤ L.adjustedUnit i := Windows.floor_ge d _
    linarith only [pos,p,hh,base,le,credit,mul_nonneg p (Grid.retained_nn W i),
      mul_nonneg p (fund_nn live)]
  rw [min_eq_right (lt.trans (by norm_num : (0.006:ℝ) < 0.020)).le] at credit
  exact ⟨lt,credit⟩

omit hc hT hi pos in
theorem fee_at_anchor {U : Piece (n+1)} (X : L.Anchor i U (anchorMass L i)) :
    anchorFee L i (L.anchorLink (L.final_sub _ _ X.final)) = L.contactPremium i U X.A := by
  have h := L.anchorLink_spec (L.final_sub _ _ X.final)
  unfold anchorFee contactPremium contactCost
  rw [Bands.least_eq h.1 h.2]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.needed_anchor_bound

