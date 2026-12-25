import Reservations.SpokeAdvanceMateMargin
import Reservations.SpokeAdvanceRotationGain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The extra 0.70 of the ordinary local funds supplies another 5.11
of balance. Hence the exact unspent second-member margin pays the
reversal even when the outside-mass difference is large. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Region.Schedule Bypass
open Bands
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {A B U V : Piece (n+1)} {t : ℝ} {e : Label (n+1)}
variable {pay : Fin L.m → ℝ} {F G : Labels (n+1)}


def Tight (W : Realized L T) (pay : Fin L.m → ℝ) (i : Fin L.m) : Prop :=
  Charge W pay i ∧ pay i ≤ L.price i * farRemainder L i - 19.66 * W.balance i

theorem tight (W : Realized L T) (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (hi : farClass L i) (high : 0.05 ≤ W.pairPrice i)
    (small : W.balance i < L.price i * 0.00319)
    (price : pay i + 18.55 * Early.funds L i ≤ L.price i * farRemainder L i -
      0.70 * localFunds W i - L.price i * fixedSurplus W i - 14.55 * shareAt W i) :
    Tight W pay i := by
  rw [shareAt,localFunds] at price
  have h : pay i ≤ L.price i * farRemainder L i - 19.66 * W.balance i := by
    linarith only [price,Early.funds_nn L i,W.unspent_nonneg i,
      mul_nonneg (sitePrice_nonneg L i) (Grid.retained_nn W i),
      mul_nonneg (sitePrice_nonneg L i) (fixedSurplus_nn W i)]
  exact ⟨⟨hi,high,small,by linarith only [h,W.balance_nonneg hc hT i]⟩,h⟩

theorem free (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (pr : Charge W pay i) (X : L.Anchor i (L.U i) (anchorMass L i)) :
    reserveAt L i ≤ W.balance i :=
  (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (L.adjustedUnit_pos i).le
      (surcharge_nn _ _)) (by norm_num : (0:ℝ) ≤ 0.65))).trans
    (anchor hc hT pr (mem_insert_self ..) X)

theorem buffered (pr : Charge W pay i) (cost : partnerDeficit L i ≤
    Bands.Region.Schedule.high (L.site i) (L.step i))
    (price : L.adjustedUnit i * (1+0.025) ≤ Windows.clipped d e) :
    L.price i * farRemainder L i - 19.66 * reserveAt L i ≤
      2.51 * (L.adjustedUnit i * (premiumCap L i e - Rotation.shortfall L i)) := by
  have cap := premiumCap_ge L i e (by norm_num [Bands.ratio,Column.u,Column.ds,Column.rho]) price
  have h : farRemainder L i - 19.66 * (Column.ds:ℝ) * mateDifference x (L.step i) ≤
      2.51 * (1 + (Column.u:ℝ)) * (premiumCap L i e - Rotation.shortfall L i) := by
    norm_num [Rotation.shortfall,Column.ds,Column.rho,Column.u]
    linarith only [Rotation.allowance pr.far cost,cap,partner_nonneg L i,
      (L.localPlan _).mateDifference_nn (L.in_plan i)]
  have k := mul_le_mul_of_nonneg_left h (sitePrice_nonneg L i)
  unfold reserveAt adjustedUnit
  linarith only [k]

theorem reversed (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (pr : Tight W pay i) (cost : partnerDeficit L i ≤
      Bands.Region.Schedule.high (L.site i) (L.step i))
    (price : L.adjustedUnit i * (1+0.025) ≤ Windows.clipped d e)
    (X : L.Anchor i (L.U i) (anchorMass L i))
    (Y : L.Anchor i (L.V i) (anchorMass L i)) :
    pay i ≤ 2.51 * Rotation.gain L i e (L.anchorLink (L.final_sub _ _ X.final))
      (L.anchorLink (L.final_sub _ _ Y.final)) := by
  have px := anchor (U:=L.U i) hc hT pr.1 (mem_insert_self ..) X
  have py := anchor (U:=L.V i) hc hT pr.1 (mem_insert_of_mem (mem_singleton_self _)) Y
  rw [Rotation.gain,fee_at_anchor X,fee_at_anchor Y]
  linarith only [pr.2,buffered pr.1 cost price,px,py,free hc hT pr.1 X]

end Reservations.Assembly.Discount.Cutoff.Mate
#print axioms Reservations.Assembly.Discount.Cutoff.Mate.reversed
