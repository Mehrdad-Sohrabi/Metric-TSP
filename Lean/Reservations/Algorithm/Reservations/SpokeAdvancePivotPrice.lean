import Reservations.SpokeAdvancePivotPass
import Reservations.SpokeAdvanceOrientTour
import Reservations.SpokeAdvanceRotationLocal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Pricing the group 2 route at either split cutoff. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Pivot
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching Spokes.PieceBudget RecursiveTSP.Price.Exposure
variable {E F : Labels (n+1)} {Z : Piece (n+1)}

open Bands.Region.Schedule
variable {edge : Fin L.m → Label (n+1)} {r : ℝ} {pay : Fin L.m → ℝ}

theorem first_price (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) (band : h ∈ Set.Ioc 0 0.07204)
    (size : r ∈ Set.Icc 0 3.11) (threshold : 0.062563 ≤ r * (1 + (Column.u:ℝ)) * h)
    (cost : L.memberDeficit i ≤ Bands.Region.Schedule.high (L.site i) (L.step i))
    (price : L.adjustedUnit i * (1+h) ≤ Windows.clipped d e)
    (X : L.Anchor i (L.step i).U (anchorMass L i))
    (Y : L.Anchor i (L.step i).V (anchorMass L i)) :
    pay i ≤ r * (L.adjustedUnit i * (premiumCap L i e -
        (L.memberDeficit i + anchorFee L i (L.anchorLink (L.final_sub _ _ Y.final)) +
             anchorFee L i (L.anchorLink (L.final_sub _ _ X.final))))) := by
  have ratio : h ≤ Bands.ratio := band.2.trans (by
    norm_num [Bands.ratio,Column.ds,Column.u,Column.rho])
  have pos : (0:ℝ) ≤ 1 + (Column.u:ℝ) := by norm_num [Column.u]
  have rate : r * (1 + (Column.u:ℝ)) ≤ 3.119 :=
    (mul_le_mul_of_nonneg_right size.2 pos).trans (by norm_num [Column.u])
  have cap := mul_le_mul_of_nonneg_left (premiumCap_ge L i e ratio price)
    (mul_nonneg size.1 pos)
  have corr := mul_le_mul_of_nonneg_right rate (L.memberDeficit_nonneg hx i)
  have bound : farRemainder L i ≤ 0.062563 - 3.119 * L.memberDeficit i := by
    have hp := (direct_off L pr.far.1.2.1).1
    rw [farRemainder]
    linarith only [cost,connector_lower L i hp,deficit_parts L i hp,partner_nonneg L i,
      (L.localPlan _).primary_deficit hx (L.in_plan i) hp,
      (L.localPlan _).mateDifference_nn (L.in_plan i),(L.valid i).2.1,(L.valid i).2.2.2,
      savingPair_nonneg L i,Paths.Global.improvement_nn L i]
  have p : farRemainder L i ≤ r * (1+(Column.u:ℝ)) * (premiumCap L i e - L.memberDeficit i) := by
    linarith only [bound,cap,corr,threshold]
  have main : L.price i * farRemainder L i ≤
      r * (L.adjustedUnit i * (premiumCap L i e - L.memberDeficit i)) := by
    refine (mul_le_mul_of_nonneg_left p (sitePrice_nonneg L i)).trans_eq ?_
    unfold adjustedUnit
    ring
  have px := anchor_credit hc hT pr (mem_insert_self ..) X
  have py := anchor_credit hc hT pr (mem_insert_of_mem (mem_singleton_self _)) Y
  rw [fee_at_anchor Y,fee_at_anchor X]
  linarith only [pr.due,main,mul_le_mul_of_nonneg_left px size.1,
    mul_le_mul_of_nonneg_left py size.1,mul_le_mul_of_nonneg_right size.2
      (W.balance_nonneg hc hT i),W.balance_nonneg hc hT i]

namespace Row
variable (R : Row W S h edge)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
    (pr : ∀ i ∈ S, Charge W pay i)
    (size : r ∈ Set.Icc 0 3.11) (threshold : 0.062563 ≤ r * (1 + (Column.u:ℝ)) * h)
    (test : ∀ i ∈ S, Rotation.premiumTest L i h r)
local notation "Q" => R.selection
local notation "F" => swaps W S h edge
include hT pr size threshold test

theorem price (hc : IsMetric c) (j : Fin (Q).sites.card) :
    pay ((Q).pick j) ≤ r * (Orient.rates (Q) full (F)).gain j := by
  let i := (Q).pick j
  have hi : i ∈ S := (Q).mem j
  obtain ⟨X,Y,ex,ey,_⟩ := (R.active.ready i hi).pieces
  have cost := top_costs (R.active.good i hi) (full _) X Y (ex.trans ey.symm)
  have costEdge := eligible_price (R.pick i hi)
  let hu := (Q).first full j
  let hv := (Q).second full j
  change pay i ≤ r * (L.adjustedUnit i * (premiumCap L i (edge i) -
    (Orient.loss L (F) i + anchorFee L i (if i ∈ (F) then (Q).leftLink full j else (Q).rightLink full j) +
    anchorFee L i (if i ∈ (F) then (Q).rightLink full j else (Q).leftLink full j))))
  by_cases flip : i ∈ (F)
  · rw [Orient.loss,if_pos flip,if_pos flip,if_pos flip]
    exact Rotation.physical hc hT (pr _ hi) R.active.band size (test i hi) cost.2 costEdge hu hv
  rw [Orient.loss,if_neg flip,if_neg flip,if_neg flip]
  exact first_price hc hT (pr _ hi) R.active.band size threshold cost.1 costEdge hu hv

end Row

theorem paid (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pr : ∀ i ∈ S, Charge W pay i) (band : h ∈ Set.Ioc 0 0.07204)
    (size : r ∈ Set.Icc 0 3.11) (threshold : 0.062563 ≤ r * (1 + (Column.u:ℝ)) * h)
    (ready : ∀ i ∈ S, ∃ Z, Scene L i h Z) (test : ∀ i ∈ S, Rotation.premiumTest L i h r)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (L.site i).level = (L.site j).level →
      chamber L h i ≠ chamber L h j) :
    (∑ i ∈ S, pay i) ≤ r * tourRoom W := by
  have R : Active L S h :=
    ⟨band,fun _ hi => (pr _ hi).far,fun _ hi => at_chamber (ready _ hi)⟩
  obtain ⟨e,P⟩ := build W hT full R apart
  let Q := P.selection
  have eq : (∑ i ∈ S, pay i) = ∑ j, pay (Q.pick j) := by
    change (∑ i ∈ Q.sites, pay i) = _
    conv_lhs => rw [← Q.image]
    exact sum_image Q.reverse.injective.injOn
  have gain := Orient.financed Q full (swaps W S h e) (P.cut full hT) (filter_subset _ _)
    (P.stable full hT) hn hc unit
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left gain size.1)
  rw [mul_sum]
  exact sum_le_sum fun j _ => P.price full hT pr size threshold test hc j

end Reservations.Assembly.Discount.Cutoff.Pivot
#print axioms Reservations.Assembly.Discount.Cutoff.Pivot.paid
