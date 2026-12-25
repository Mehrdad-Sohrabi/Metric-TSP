import Reservations.SiteNextPremium
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Sufficiency of two physical edge thresholds

The actual connector fund determines how much of the gross premium
has to be spent. For a zero allocation 0.064 suffices. When at
least half the allocation is outside the tested member a premium
of 0.071 suffices, with the smaller multiplier.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
open Bands.Region.Schedule

def Financed (L : d.Schedules hx) (i : Fin L.m) (e : Label (n+1)) (r : ℝ) :=
  0.073 - connectorFund L i ≤
    r * (1 + (Column.u:ℝ)) * (premiumCap L i e - L.memberDeficit i)

def HalfAway (L : d.Schedules hx) (i : Fin L.m) :=
  L.memberDeficit i + (L.localPlan (L.site i)).allocated (L.step i) / 2 ≤
    (L.localPlan (L.site i)).deficit (L.step i)

theorem half_away_of_partner (h : farClass L i)
    (side : L.memberDeficit i ≤ partnerDeficit L i) : HalfAway L i := by
  have hp := (direct_off L h.1.2.1).1
  rw [HalfAway]
  linarith only [deficit_parts L i hp,side,(L.localPlan _).mateDifference_nn (L.in_plan i),
    ((L.localPlan _).bounded hx (L.in_plan i)).2]

theorem half_away_of_zero (h : farClass L i)
    (off : (L.localPlan (L.site i)).allocated (L.step i) = 0) : HalfAway L i := by
  have hp := (direct_off L h.1.2.1).1
  rw [HalfAway,off,zero_div,add_zero]
  exact (le_add_of_nonneg_right ((L.localPlan _).mateDifference_nn (L.in_plan i))).trans
    (deficit_control L i hp).1

theorem paid_later (h : farClass L i) (half : HalfAway L i) {e : Label (n+1)}
    (edge : L.adjustedUnit i * (1+0.071) ≤ Windows.clipped d e) : Financed L i e 1.037 := by
  have hp := (direct_off L h.1.2.1).1
  have cap := premiumCap_ge L i e (by norm_num [Bands.ratio,Column.u,Column.ds,Column.rho]) edge
  rw [HalfAway] at half
  have fund : 1.038 * L.memberDeficit i ≤ connectorFund L i := by
    linarith only [connector_lower L i hp,half,((L.localPlan _).bounded hx (L.in_plan i)).2]
  rw [Financed]
  norm_num [Column.u]
  linarith only [cap,fund,L.memberDeficit_nonneg hx i]

theorem paid_split (h : farClass L i)
    (off : (L.localPlan (L.site i)).allocated (L.step i) = 0) {e : Label (n+1)}
    (edge : L.adjustedUnit i * (1+0.064) ≤ Windows.clipped d e) : Financed L i e 1.145 := by
  have hp := (direct_off L h.1.2.1).1
  have cap := premiumCap_ge L i e (by norm_num [Bands.ratio,Column.u,Column.ds,Column.rho]) edge
  have fund : 1.15 * L.memberDeficit i ≤ connectorFund L i := by
    linarith only [connector_lower L i hp,off,(deficit_control L i hp).1,
      (L.localPlan _).mateDifference_nn (L.in_plan i)]
  rw [Financed]
  norm_num [Column.u]
  linarith only [cap,fund,L.memberDeficit_nonneg hx i]

theorem grow_rate (h : farClass L i) (due : 0 < farDue L i) {e : Label (n+1)} {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (paid : Financed L i e r) : Financed L i e s := by
  rw [farDue,ite_eq_left h] at due
  rw [Financed] at paid ⊢
  have pos : 0 ≤ 1 + (Column.u:ℝ) := by norm_num [Column.u]
  have nn : 0 ≤ premiumCap L i e - L.memberDeficit i := by
    by_contra! neg
    exact due.not_ge (paid.trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr pos) neg.le))
  exact paid.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrs pos) nn)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.paid_later
#print axioms Reservations.Assembly.Discount.Cutoff.paid_split
