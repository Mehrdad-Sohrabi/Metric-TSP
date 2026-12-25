import Reservations.RegionalCreditUpper
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Retaining the fee at medium and counted high steps. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)
  {a : Fin L.m → ℝ} {C : ChildTrees D}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m}
local notation "𝒵" => fundedRequests L p q t l w


variable {L rx}

theorem medium_fee_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (_hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hw : WitnessDirections L w)

    (hk : (k0:ℝ) ≤ (L.trial i).z) (hz : (L.trial i).z < (fH:ℝ)) :
    actualPrice rx H E a i + componentFees L i ≤ 0 := by
  have hn : ¬highSingle L i := fun u => hz.not_ge u.1
  have hu : ¬upperPair L rx i := fun u => hn u.1
  have noTail : rootNetRemainder L rx p q t l w i + H.activeRefund a i - rootRestoration L i +
      componentFees L i ≤ 0 := by
    have hm := H.liveRefund_le a i (smallerEnd L i)
    have h0 := (medium_unassigned H hw (i := i) ⟨hk,hz⟩).1
    have hL : H.liveRefund a i (largerEnd L i) = 0 := by
      rw [Selection.liveRefund,h0,far_other ha hn,add_zero,ite_eq_left rfl]
    change _ ≤ smallRefund L i at hm
    rw [rootNetRemainder,ite_eq_right hk.not_gt,Selection.activeRefund,ite_eq_left hz,hL]
    linarith only [hm,(small_refund_cap L i).1]
  have paid : discountedSiteCost L rx p q t l i + H.suppressedNet (farPortion L a) i - H.fixed E i +
      componentFees L i ≤ 0 := by
    rw [H.suppressed_net_eq ha]
    linarith only [root_site_net H E full hq ht i,mul_nonneg gamma_nn (ha i).1,noTail]
  rw [actualPrice,countedSiteCost,H.net_without_mate ha hu,siteGain,
    ite_eq_right (show ¬lowPairUsed L i from fun h => hk.not_gt h.1),no_high_gain rx ht hn]
  linarith only [paid, H.stoppedRefund_nonneg rx a i,assignedSurplus_nn L rx i,secondSurplus_nn L i]

theorem count_fee_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (h : countFirst L i) (hd : (L.trial i).z < mateDifference x (L.step i)) :
    actualPrice rx H E a i + componentFees L i ≤ 0 := by
  have hi := h.1
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
  have hu : ¬upperPair L rx i := fun h => hd.not_ge h.2.2.2.2.2
  have u := suppressed_site_net H E ha full hp hq ht hw i
  rw [suppressedRemainder,ite_eq_right hk.not_gt,ite_eq_left hi,residualHigh] at u
  have tail := counted_tail_paid H hl hw a hi hu
  rw [assignedTail,ite_eq_right hu,ite_eq_right h.2.2.2,multiTail,ite_eq_right h.2.2.2] at tail
  rw [actualPrice,countedSiteCost,H.net_without_mate ha hu,siteGain,
    ite_eq_right (show ¬lowPairUsed L i from fun h => hk.not_gt h.1),assignedGain,ite_eq_right hu]
  have u₀ := secondSurplus_nn L i
  have u₁ := H.stoppedAt_nonneg rx a i (smallerEnd L i)
  have u₂ := H.stoppedAt_nonneg rx a i (largerEnd L i)
  rw [H.stopped_split]
  by_cases stop : largerEnd L i = (L.step i).U
  · have hb := H.live_stopped rx a i (show geometricStop L (largerEnd L i) by
      rw [stop]; exact tested_stops L i)
    have budget := count_first_funds L rx ha hw full h ((hl i).1 (.inr ⟨h,.inr stop⟩)).1
    have hs := count_restoration L rx h hd
    have live : H.liveRefund a i (smallerEnd L i) ≤ smallRefund L i := H.liveRefund_le _ _ _
    split at tail <;> linarith only [tail,hb,budget,hs,live,u,u₀,u₁,countTail_nonneg L rx full i]
  have small : smallerEnd L i = (L.step i).U := by
    unfold largerEnd at stop
    unfold smallerEnd
    split
    · rfl
    next h => exact (stop (ite_eq_right h)).elim
  have zero := (hl i).2 (fun hh => hh.elim (fun h => hd.not_ge h.2.2.2.2.2)
    (fun h => h.2.elim hd.not_ge stop))
  have w0 := (hw i).2 (fun h => hd.not_ge h.2.2.2)
  have big := H.outgoing_zero i _ ((high_small_pool p q t l w hi).2.1.trans zero) w0
  have inv : H.liveRefund a i (largerEnd L i) = 0 := by
    simp [Selection.liveRefund,big,farPortion,(smaller_ne_larger L i).symm]
  have hs := H.live_stopped rx a i (show geometricStop L (smallerEnd L i) by
    rw [small]; exact tested_stops L i)
  have budget := count_without_large L rx ha hw h hd small
  rw [zero] at u
  split at tail <;> linarith only [tail,hs,inv,budget,u,u₀,u₁,u₂]


theorem high_fee_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)

    (secondary : SecondaryPaid L rx w) (positive : ∀ i, 0 < (L.trial i).x)
    (hi : highSingle L i) (hd : (L.trial i).z < mateDifference x (L.step i))
    (h₁ : (L.step i).increase (L.site i) = 1)
    (good : charged L rx i ∨ smallerEnd L i = (L.step i).U ∨ highCount L i = 0) :
    actualPrice rx H E a i + componentFees L i ≤ activeAmount L rx i := by
  by_cases hn : countFirst L i
  · have off : i ∉ activeSpokes L rx := fun h => by
      linarith only [hn.2.1,(mem_filter.mp h).2.2.1]
    rw [activeAmount,ite_eq_right off]
    exact count_fee_price H E ha full hp hq ht hl hw hn hd
  have hu : ¬upperPair L rx i := fun h => hd.not_ge h.2.2.2.2.2
  have h₂ : ¬2 ≤ (L.step i).increase (L.site i) := by omega
  have h := dense_site_net H E ha full hp hq ht hl hw secondary positive i
  rw [denseRemainder,localRemainder,ite_eq_left hi,assignedTail,ite_eq_right hu,ite_eq_right h₂,
    no_unstopped_large H a hl hw hi hd hn,zero_add] at h
  rw [actualPrice]
  by_cases hc : charged L rx i
  · rw [ite_eq_left hc] at h
    linarith only [h,H.stoppedRefund_nonneg rx a i]
  rw [ite_eq_right hc] at h
  rcases good.resolve_left hc with stop|none
  · have u := H.live_stopped rx a i (show geometricStop L (smallerEnd L i) by
      rw [stop]; exact tested_stops L i)
    rw [H.stopped_split]
    linarith only [h,u,H.stoppedAt_nonneg rx a i (largerEnd L i)]
  have small : t i = 0 := by
    rcases (ht i).1 hi with h|⟨v,hv,_⟩
    · exact h.1
    have hn : 0 < highCount L i := Finset.card_pos.mpr ⟨v,hv⟩
    exact (hn.ne' none).elim
  have zero := (hw i).2 (fun h => hd.not_ge h.2.2.2)
  have any := H.outgoing_zero i _ ((high_small_pool p q t l w hi).1.trans small) zero
  have far : a i = 0 := le_antisymm (not_lt.mp fun hp => by
    have two := ((ha i).2.1 hp).1.2.2.1
    omega) (ha i).1
  have live : H.liveRefund a i (smallerEnd L i) = 0 := by
    simp [Selection.liveRefund,any,farPortion,far]
  linarith only [h,live,H.stoppedRefund_nonneg rx a i]

end Reservations.Assembly
#print axioms Reservations.Assembly.medium_fee_price
#print axioms Reservations.Assembly.count_fee_price
#print axioms Reservations.Assembly.high_fee_price
