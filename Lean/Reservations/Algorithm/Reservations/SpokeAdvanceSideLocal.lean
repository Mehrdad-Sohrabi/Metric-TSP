import Reservations.SpokeAdvanceSideEnd
import Reservations.SpokeAdvanceSupplementPrice
import Reservations.SpokeAdvanceCheapest
import Reservations.SpokeAdvanceReversePrice
import Reservations.ProposalNextFinal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Positive low-site prices after the additional contact and the reserve

The actual price, including the site reserve and share of the full
tree, can be positive only on two types of primary sites.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

namespace Discount.Cutoff
variable {T : Finset (Label (n+1))} {far : Fin L.m → ℝ}

theorem actual_low_positive (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (secondary : SecondaryPaid L rx w) (positive : ∀ i, 0 < (L.trial i).x)
    {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    (pos : 0 < Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i) :
    L.Principal i ∧ (farClass L i ∨ (selectedOpen L i ∧ 0 < cheapestDue L i)) := by
  have hm := final_revised_rest H E W hc hT ha full hp hq ht hl hw secondary positive i
  have hpay : sideReceipt L i < netBill rx H far W i := by
    rw [netBill]
    linarith only [hm,pos,fundedSupplement_rest rx H E far W i]
  obtain ⟨hpr,h⟩ := low_positive (tree:=W) (sel:=H) (direction:=far) (i:=i) (rx:=rx) hc hT full hz hpay
  refine ⟨hpr,?_⟩
  rcases h with hf|hs|⟨hr,_⟩
  · exact .inl hf
  · exact .inr hs
  have hno : ¬selectedOpen L i := fun h => hr.2.1.not_ge h.2
  have hR : siteReserve L i = 0 := by
    rw [siteReserve,paidOmission,ite_eq_right (fun h => h.2 (reverse_open hr)),
      openOmission,ite_eq_right (fun h => hno h.1),zero_add]
  have hcost := (fundedSupplement_price rx H E far i).trans
    (primary_reverse_paid H E ha full hq hw hr hpr)
  have hn : i ∉ activeSpokes L rx := fun h =>
    hz.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp h).2.1.1)
  rw [Discount.rest,ite_eq_right hn,hR,mul_zero] at pos
  linarith only [pos,spendable_nn W hc hT i,share_nn hc hT W i,
    mul_nonpos_of_nonneg_of_nonpos (sitePrice_nonneg L i) hcost]

theorem actual_low_spread (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (secondary : SecondaryPaid L rx w) (positive : ∀ i, 0 < (L.trial i).x)
    {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    (pos : 0 < Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i) :
    L.Principal i ∧ (farClass L i ∨ CheapestSpread L i) := by
  obtain ⟨hpr,h⟩ := actual_low_positive H E W hc hT ha full hp hq ht hl hw secondary positive hz pos
  refine ⟨hpr,?_⟩
  rcases h with hf|⟨ho,h⟩
  · exact .inl hf
  have hi : cheapestClass L i := by
    by_contra hno
    rw [cheapestDue,ite_eq_right hno] at h
    exact lt_irrefl _ h
  have h2 := hi.2.2.1
  have hR : siteReserve L i = 0 := by
    rw [siteReserve,paidOmission,ite_eq_right (fun h => h.2 ho.1),
      openOmission,ite_eq_right (fun h => h.2.2 h2),zero_add]
  have hn : i ∉ activeSpokes L rx := fun h =>
    hz.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp h).2.1.1)
  rw [Discount.rest,ite_eq_right hn,hR,mul_zero] at pos
  have hp' : 0 < revisedPrice rx H E far (fundedSupplement L rx) i := by
    by_contra! hcost
    linarith only [pos,spendable_nn W hc hT i,share_nn hc hT W i,
      mul_nonpos_of_nonneg_of_nonpos (sitePrice_nonneg L i) hcost]
  have hm := revised_activation_margin H E ha full hq hw ho hpr
  rw [keptCorrection,ite_eq_left (.inl h2),add_zero] at hm
  have hg := fundedSupplement_exact rx H E far i
  have hf : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  apply Or.inr
  apply cheapest_spread rx hi
  rw [sideRefund]
  linarith only [hm,hp',hg,hf,savingPair_nonneg L i]

end Discount.Cutoff
end Reservations.Assembly
#print axioms Reservations.Assembly.Discount.Cutoff.actual_low_positive
#print axioms Reservations.Assembly.Discount.Cutoff.actual_low_spread
