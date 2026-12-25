import Reservations.SpokeAdvanceSideSolo
import Reservations.SiteNextReserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Localization of unpaid low sites

After including the physical secondary receipt, a positive low site
is primary. Only a far assigned pair, an open cheapest attachment,
or a wide unselected partner can remain.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

namespace Discount.Cutoff
variable {T : Finset (Label (n+1))}

theorem low_positive {tree : Realized L T} {sel : (fundedRequests L p q t l w).Selection}
    {direction : Fin L.m → ℝ} (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hz : (L.trial i).z < (k0:ℝ))
    (hp : sideReceipt L i < netBill rx sel direction tree i) :
    L.Principal i ∧ (farClass L i ∨ (selectedOpen L i ∧ 0 < cheapestDue L i) ∨
      (soleReverse L i ∧ 0 < wideSurcharge L rx i)) := by
  by_cases hi : lowPairUsed L i
  · have h := needed_class (pair_positive (i:=i) (a:=direction) (W:=tree) (rx:=rx) (H:=sel)
      hi hc hT ((side_receipt_nn L i).trans_lt hp))
    exact ⟨(direct_off L h.1.2.1).1,.inl h⟩
  have hn := spendable_nn tree hc hT i
  have hs := share_nn hc hT tree i
  have hf : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hcost {a : ℝ} (h : sideReceipt L i < L.price i * a - spendable tree i -
      14.55 * shareAt tree i) : sideRefund L i < a := by
    by_contra! hu
    rw [sideReceipt] at h
    linarith only [hn,hs,h,mul_le_mul_of_nonneg_left hu (sitePrice_nonneg L i)]
  rw [netBill,finalBill,ite_eq_right hi,caseBill,ite_eq_left hz,ite_eq_right hi] at hp
  by_cases hs : singleAssigned L i
  · rw [ite_eq_left hs] at hp
    linarith only [hcost hp,hf,side_refund_nn L i]
  rw [ite_eq_right hs] at hp
  by_cases hm : selectedOpen L i
  · rw [ite_eq_left hm] at hp
    have he := hcost hp
    by_cases h : L.Principal i
    · rw [selectedDue,ite_eq_left h] at he
      exact ⟨h,.inr (.inl ⟨hm,by linarith only [he,hf,side_refund_nn L i]⟩)⟩
    linarith only [he,selected_side_paid rx (full _) hm h]
  rw [ite_eq_right hm] at hp
  by_cases ho : soleOpen L i
  · rw [ite_eq_left ho] at hp
    linarith only [hcost hp,side_refund_nn L i,sole_side_paid rx (full _) ho]
  rw [ite_eq_right ho] at hp
  have hopen : lowOpen L i := by
    refine ⟨hz,?_⟩
    by_contra h
    have hu : smallAssigned L i = true := Bool.eq_true_of_not_eq_false (fun he => h (.inl he))
    have hv : largeAssigned L i = true := Bool.eq_true_of_not_eq_false (fun he => h (.inr he))
    rcases le_or_gt (largeEx L i) (y:ℝ) with hc|hc
    · exact hi ⟨hz,hc,hu,hv⟩
    exact hs ⟨hz,hc,hu,hv⟩
  have he : (y:ℝ) < largeEx L i := lt_of_not_ge fun hl => hm ⟨hopen,hl⟩
  have hb : largeAssigned L i = true := Bool.eq_true_of_not_eq_false (fun e => ho ⟨hz,he,e⟩)
  have hrev : soleReverse L i := ⟨hz,he,hopen.2.resolve_right
    (fun e => Bool.false_ne_true (e.symm.trans hb)),hb⟩
  by_cases h : L.Principal i
  · refine ⟨h,.inr (.inr ⟨hrev,?_⟩)⟩
    linarith only [hcost hp,hf,side_refund_nn L i,reverse_primary rx (full _) hrev h]
  linarith only [hcost hp,side_refund_nn L i,reverse_side_paid rx (full _) hrev h]

end Discount.Cutoff
end Reservations.Assembly
#print axioms Reservations.Assembly.Discount.Cutoff.low_positive
