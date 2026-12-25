import Reservations.SiteDensePrice
import Reservations.SiteStopRefund
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Stopped upper and lower high-rate rows (§12)

For the upper mate assignment the large direction is enabled independently
of the assignment to the smaller member. A common stopping test removes
both charges. A witness on a secondary component also requires that test.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
set_option maxHeartbeats 1200000
set_option maxRecDepth 3900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
namespace SiteRequests.Selection
variable {Z : SiteRequests L} (H : Z.Selection)

theorem live_stopped (rx : RationalData x) (a : Fin L.m → ℝ) (i : Fin L.m)
    {U : Piece (n+1)} (hs : geometricStop L U) :
    H.liveRefund a i U ≤ H.stoppedAt rx a i U := by
  by_cases he : H.outgoing i U + farPortion L a i U = 0
  · rw [liveRefund,ite_eq_left he]
    exact H.stoppedAt_nonneg rx a i U
  rw [liveRefund,ite_eq_right he,HeadT1.refund]
  split
  · rw [mul_zero]; exact H.stoppedAt_nonneg rx a i U
  next ht => exact le_of_eq (ite_eq_left (And.intro ht (And.intro hs (Or.inr he))) |>.symm)

theorem stopped_split (rx : RationalData x) (a : Fin L.m → ℝ) (i : Fin L.m) :
    H.stoppedRefund rx a i =
      H.stoppedAt rx a i (smallerEnd L i) + H.stoppedAt rx a i (largerEnd L i) :=
  ends_permute L i (H.stoppedAt rx a i)

theorem mate_stopped (a : Fin L.m → ℝ) {i : Fin L.m} (hi : upperPair L rx i) :
    largeRefund L i ≤ H.stoppedAt rx a i (largerEnd L i) := by
  have hs := both_stop L i hi.2.2.2.2.2 (largerEnd_spec L i).1
  have he : enabled L rx i (largerEnd L i) := ⟨hi,rfl⟩
  rw [largeRefund,HeadT1.refund]
  split
  · rw [mul_zero]; exact H.stoppedAt_nonneg rx a i _
  next ht => rw [stoppedAt,ite_eq_left ⟨ht,hs,.inl he⟩]
end SiteRequests.Selection

theorem tail_stopped (H : (𝒵).Selection) (a : Fin L.m → ℝ) {i : Fin L.m}
    (hd : mateDifference x (L.step i) ≤ (L.trial i).z) :
    assignedTail rx H a i ≤ H.stoppedRefund rx a i := by
  have hs := H.live_stopped rx a i (both_stop L i hd (smallerEnd_spec L i).1)
  have hl := H.live_stopped rx a i (both_stop L i hd (largerEnd_spec L i).1)
  rw [assignedTail]
  split
  next h => rw [H.stopped_split]; exact add_le_add hs (H.mate_stopped a h)
  split
  · exact H.stoppedRefund_nonneg rx a i
  rw [H.stopped_split,add_comm]
  exact add_le_add (by split; exacts [H.stoppedAt_nonneg rx a i _,hs]) hl

theorem stopped_high_cost (H : (𝒵).Selection) (a : Fin L.m → ℝ) {i : Fin L.m}
    (hi : highSingle L i)
    (h : mateDifference x (L.step i) ≤ (L.trial i).z ∨
      2 ≤ (L.step i).increase (L.site i)) :
    localRemainder rx H a i - H.stoppedRefund rx a i + componentFees L i ≤ -0.000000200 := by
  have he : assignedTail rx H a i ≤ H.stoppedRefund rx a i := by
    by_cases h₀ : upperPair L rx i
    · exact tail_stopped H a h₀.2.2.2.2.2
    rcases h with h|h
    · exact tail_stopped H a h
    rw [assignedTail,ite_eq_right h₀,ite_eq_left h]; exact H.stoppedRefund_nonneg rx a i
  rw [localRemainder,ite_eq_left hi]; linarith only [he]

theorem no_unstopped_large (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) {i : Fin L.m}
    (hi : highSingle L i) (hd : (L.trial i).z < mateDifference x (L.step i))
    (hn : ¬ countFirst L i) : H.liveRefund a i (largerEnd L i) = 0 := by
  have hc : ¬ countLarge L rx i := by
    rintro (h|h)
    · exact hd.not_ge h.2.2.2.2.2
    exact hn h.1
  have hw' := (hw i).2 (fun h => hd.not_ge h.2.2.2)
  have h := H.outgoing_zero i _ ((high_small_pool p q t l w hi).2.1.trans ((hl i).2 hc)) hw'
  simp [Selection.liveRefund,h,farPortion,(smaller_ne_larger L i).symm]

theorem stopped_middle_cost (H : (𝒵).Selection) (a : Fin L.m → ℝ) {i : Fin L.m}
    (hk : (k0:ℝ) ≤ (L.trial i).z) (hn : ¬highSingle L i) :
    localRemainder rx H a i - H.stoppedRefund rx a i ≤ 0 := by
  have h : ¬lowPairUsed L i := fun h => hk.not_gt h.1
  rw [localRemainder,ite_eq_right hn,pricedRemainder,ite_eq_right h,countedRemainder,
    ite_eq_right hk.not_gt,ite_eq_right hn]
  exact sub_nonpos.mpr (H.stoppedRefund_nonneg rx a i)

theorem secondary_upper_cost (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) {i : Fin L.m}
    (hi : highSingle L i) (hn : ¬ countFirst L i)
    (hq : (L.step i).increase (L.site i) ≠ 0) :
    localRemainder rx H a i - H.stoppedRefund rx a i ≤ -0.000000200 := by
  have hq' : (1:ℝ) ≤ ((L.step i).increase (L.site i):ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hq)
  have hf : 0.073 ≤ componentFees L i := by unfold componentFees; linarith only [hq']
  by_cases he : mateDifference x (L.step i) ≤ (L.trial i).z ∨ 2 ≤ (L.step i).increase (L.site i)
  · linarith only [hf,stopped_high_cost (rx := rx) H a hi he]
  have hd := lt_of_not_ge (fun h => he (.inl h))
  have hu : ¬upperPair L rx i := fun h => hq h.2.2.2.1
  have h₁ : H.liveRefund a i (smallerEnd L i) ≤ smallRefund L i := H.liveRefund_le _ _ _
  have hb := Grid.sc_le (by decide +kernel : gamma*y/2 ≤ 73/1000)
  push_cast at hb
  rw [localRemainder,ite_eq_left hi,assignedTail,ite_eq_right hu,
    ite_eq_right (fun h => he (.inr h)),no_unstopped_large H a hl hw hi hd hn]
  split <;> linarith only [hf,h₁,(small_refund_cap L i).2,hb,H.stoppedRefund_nonneg rx a i]
end Reservations.Assembly
