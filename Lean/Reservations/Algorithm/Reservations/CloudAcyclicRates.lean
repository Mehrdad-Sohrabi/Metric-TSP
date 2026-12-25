import Reservations.CloudAcyclicChoice
import Reservations.SpokeAdvanceMarkerRates
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Savings on either orientation of a nested connector

The premium calculation uses the costly edge of the lifted trace.
The orientation, mate reserve and two selected anchors are unchanged. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker.Lifted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching hiding Scene chamber at_chamber
open Spokes.PieceBudget RecursiveTSP.Price.Exposure
variable {E F : Labels (n+1)} {Z : Piece (n+1)}


variable {path : Fin L.m → Labels (n+1)} {Aset : Finset (Fin L.m)}
    {edge : Fin L.m → Label (n+1)}

open Bands.Region.Schedule
variable {pay : Fin L.m → ℝ}

namespace Trace
variable (R : Trace L i 0.025) (full : ∀ R, (L.localPlan R).Full)
include R full

theorem raw_left (he : e ∈ costly W i 0.025) :
    L.price i * farRemainder L i + 0.0491 * L.price i ≤
      4.47 * (L.adjustedUnit i * (premiumCap L i e - L.memberDeficit i)) := by
  have cap := premiumCap_ge L i e (by norm_num [Bands.ratio,Column.u,Column.ds,Column.rho])
    (eligible_price he)
  have p : farRemainder L i + 0.0491 ≤
      4.47 * (1 + (Column.u:ℝ)) * (premiumCap L i e - L.memberDeficit i) := by
    norm_num [Column.u]
    linarith only [(Mate.common R.good (full _) R.X R.Y (R.ex.trans R.ey.symm)).1,
      cap,L.memberDeficit_nonneg hx i]
  have main := mul_le_mul_of_nonneg_left p (sitePrice_nonneg L i)
  unfold adjustedUnit
  linarith only [main]

theorem raw_right (he : e ∈ costly W i 0.025) :
    L.price i * farRemainder L i + 0.0044 * L.price i - 19.66 * Mate.reserveAt L i ≤
      2.68 * (L.adjustedUnit i * (premiumCap L i e - Rotation.shortfall L i)) := by
  have cap := premiumCap_ge L i e (by norm_num [Bands.ratio,Column.u,Column.ds,Column.rho])
    (eligible_price he)
  have p : farRemainder L i + 0.0044 - 19.66 * (Column.ds:ℝ) * mateDifference x (L.step i) ≤
      2.68 * (1 + (Column.u:ℝ)) * (premiumCap L i e - Rotation.shortfall L i) := by
    norm_num [Rotation.shortfall,Column.ds,Column.rho,Column.u]
    linarith only [(Mate.common R.good (full _) R.X R.Y (R.ex.trans R.ey.symm)).2,
      cap,partner_nonneg L i,(L.localPlan _).mateDifference_nn (L.in_plan i)]
  have main := mul_le_mul_of_nonneg_left p (sitePrice_nonneg L i)
  unfold Mate.reserveAt adjustedUnit
  linarith only [main]

end Trace

namespace Picked
variable {R : Portfolio W S 0.025 path} (P : Picked R Aset edge)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
    (pr : ∀ i ∈ S, Mate.Tight W pay i)
local notation "Q" => P.selection
include hT pr

theorem direct (hc : IsMetric c) (F : Finset (Fin L.m)) (j : Fin Aset.card)
    (no : (Q).pick j ∉ F) :
    pay ((Q).pick j) + 0.0491 * L.price ((Q).pick j) ≤ 4.47 * (Orient.rates (Q) full F).gain j := by
  let i := (Q).pick j
  have hi : i ∈ Aset := (Q).mem j
  have selected := (pr _ (P.subset hi)).1
  have core := (R.obs _ (P.subset hi)).raw_left full (P.costly_mem hi)
  let hu := (Q).first full j
  let hv := (Q).second full j
  have px := anchor_credit (U:=L.U i) hc hT selected (mem_insert_self ..) hu
  have py := anchor_credit (U:=L.V i) hc hT selected (mem_insert_of_mem (mem_singleton_self _)) hv
  change pay i + 0.0491 * L.price i ≤ 4.47 * (L.adjustedUnit i * (premiumCap L i (edge i) -
    (Orient.loss L F i + anchorFee L i (if i ∈ F then (Q).leftLink full j else (Q).rightLink full j) +
    anchorFee L i (if i ∈ F then (Q).rightLink full j else (Q).leftLink full j))))
  have first : anchorFee L i ((Q).leftLink full j) = L.contactPremium i (L.U i) hu.A :=
    fee_at_anchor hu
  have last : anchorFee L i ((Q).rightLink full j) = L.contactPremium i (L.V i) hv.A :=
    fee_at_anchor hv
  change i ∉ F at no
  rw [Orient.loss,ite_eq_right no,ite_eq_right no,ite_eq_right no,first,last]
  linarith only [selected.due,core,px,py,W.balance_nonneg hc hT i]

theorem reversed (hc : IsMetric c) (F : Finset (Fin L.m)) (j : Fin Aset.card)
    (yes : (Q).pick j ∈ F) :
    pay ((Q).pick j) + 0.0044 * L.price ((Q).pick j) ≤ 2.68 * (Orient.rates (Q) full F).gain j := by
  let i := (Q).pick j
  have hi : i ∈ Aset := (Q).mem j
  have selected := pr _ (P.subset hi)
  have core := (R.obs _ (P.subset hi)).raw_right full (P.costly_mem hi)
  let hu := (Q).first full j
  let hv := (Q).second full j
  have px := Mate.anchor (U:=L.U i) hc hT selected.1 (mem_insert_self ..) hu
  have py := Mate.anchor (U:=L.V i) hc hT selected.1 (mem_insert_of_mem (mem_singleton_self _)) hv
  change pay i + 0.0044 * L.price i ≤ 2.68 * (L.adjustedUnit i * (premiumCap L i (edge i) -
    (Orient.loss L F i + anchorFee L i (if i ∈ F then (Q).leftLink full j else (Q).rightLink full j) +
    anchorFee L i (if i ∈ F then (Q).rightLink full j else (Q).leftLink full j))))
  have first : anchorFee L i ((Q).leftLink full j) = L.contactPremium i (L.U i) hu.A :=
    fee_at_anchor hu
  have last : anchorFee L i ((Q).rightLink full j) = L.contactPremium i (L.V i) hv.A :=
    fee_at_anchor hv
  change i ∈ F at yes
  rw [Orient.loss,ite_eq_left yes,ite_eq_left yes,ite_eq_left yes,first,last]
  linarith only [selected.2,core,px,py,Mate.free hc hT selected.1 hu]

end Picked

end Reservations.Assembly.Discount.Cutoff.Marker.Lifted
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Picked.direct
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Picked.reversed
