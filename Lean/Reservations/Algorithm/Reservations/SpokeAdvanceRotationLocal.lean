import Reservations.SpokeAdvanceRotationGain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Local V-oriented price and the two premium tests. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Rotation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {F : Finset (Fin L.m)}
open Route
variable {Z A : Piece (n+1)} {h : ℝ} {e : Label (n+1)}
  {S : Finset (Fin L.m)} {F' : Fin L.m → Piece (n+1)}
open Bands.Region.Schedule Bypass
variable {r : ℝ} {pay : Fin L.m → ℝ}

def premiumTest (L : d.Schedules hx) (i : Fin L.m) (h r : ℝ) : Prop :=
  0.062563 + (r * (1 + (Column.u:ℝ)) - 1.15) * mateDifference x (L.step i) ≤
    r * (1 + (Column.u:ℝ)) * h

theorem short_test (low : mateDifference x (L.step i) ≤ 0.0077) :
    premiumTest L i 0.025 3.11 := by
  norm_num [premiumTest,Column.u]
  linarith only [low]

theorem long_test (L : d.Schedules hx) (i : Fin L.m) :
    premiumTest L i 0.055 1.14 := by
  norm_num [premiumTest,Column.u]
  linarith only [(L.localPlan _).mateDifference_nn (L.in_plan i)]

theorem priced (pr : Charge W pay i) (band : h ∈ Set.Ioc 0 0.07204)
    (size : r ∈ Set.Icc 0 3.11) (test : premiumTest L i h r)
    (cost : partnerDeficit L i ≤ Bands.Region.Schedule.high (L.site i) (L.step i))
    (price : L.adjustedUnit i * (1+h) ≤ Windows.clipped d e) :
    L.price i * farRemainder L i ≤ r * (L.adjustedUnit i * (premiumCap L i e - shortfall L i)) := by
  have ratio : h ≤ Bands.ratio := band.2.trans (by
    norm_num [Bands.ratio,Column.ds,Column.u,Column.rho])
  have pos : (0:ℝ) ≤ 1 + (Column.u:ℝ) := by norm_num [Column.u]
  have rate : r * (1 + (Column.u:ℝ)) ≤ 3.119 :=
    (mul_le_mul_of_nonneg_right size.2 pos).trans (by norm_num [Column.u])
  have cap := mul_le_mul_of_nonneg_left (premiumCap_ge L i e ratio price)
    (mul_nonneg size.1 pos)
  have corr := mul_le_mul_of_nonneg_right rate (partner_nonneg L i)
  have p : farRemainder L i ≤
      r * (1 + (Column.u:ℝ)) * (premiumCap L i e - shortfall L i) := by
    unfold premiumTest at test
    rw [shortfall]
    linarith only [allowance pr.far cost,cap,corr,test]
  refine (mul_le_mul_of_nonneg_left p (sitePrice_nonneg L i)).trans_eq ?_
  unfold adjustedUnit
  ring

theorem physical (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) (band : h ∈ Set.Ioc 0 0.07204)
    (size : r ∈ Set.Icc 0 3.11) (test : premiumTest L i h r)
    (cost : partnerDeficit L i ≤ Bands.Region.Schedule.high (L.site i) (L.step i))
    (price : L.adjustedUnit i * (1+h) ≤ Windows.clipped d e)
    (X : L.Anchor i (L.step i).U (anchorMass L i))
    (Y : L.Anchor i (L.step i).V (anchorMass L i)) :
    pay i ≤ r * gain L i e (L.anchorLink (L.final_sub _ _ X.final))
      (L.anchorLink (L.final_sub _ _ Y.final)) := by
  have px := anchor_credit hc hT pr (mem_insert_self ..) X
  have py := anchor_credit hc hT pr (mem_insert_of_mem (mem_singleton_self _)) Y
  rw [gain,fee_at_anchor X,fee_at_anchor Y]
  have bound := mul_le_mul_of_nonneg_right size.2 (W.balance_nonneg hc hT i)
  linarith only [pr.due,priced pr band size test cost price,
    mul_le_mul_of_nonneg_left px size.1,mul_le_mul_of_nonneg_left py size.1,
    bound,W.balance_nonneg hc hT i]

end Reservations.Assembly.Discount.Cutoff.Rotation
#print axioms Reservations.Assembly.Discount.Cutoff.Rotation.physical
