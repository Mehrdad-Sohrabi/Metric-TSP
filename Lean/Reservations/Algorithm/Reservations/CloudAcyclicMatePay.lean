import Reservations.CloudAcyclicFee
import Reservations.CloudAcyclicSpoke
import Reservations.CloudKruskalFeeSpoke
import Reservations.SpokeAdvanceEarlyLayers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Pay the secondary cost simultaneously with the restoration charge.
On an uncharged mate the original secondary credit is enough. On a charged
mate the same calculation covers both costs together. -/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar
open Laminar.HeadSite.Access Bands.Region.Schedule Discount.Cutoff
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection) (C : ChildTrees d)
  (far : Fin L.m → Piece (n+1) → ℝ) (en : Fin L.m → Piece (n+1) → Prop)

theorem mate_fee_total (rx : RationalData x) {i : Fin L.m} (full : (L.localPlan (L.site i)).Full)
    {due receipt hold : ℝ} (hr : 0 ≤ receipt)
    (base : 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) + hold ≤
      max 0 (-due) + Discount.spokeFee L rx i)
    (low : (L.trial i).z < (k0:ℝ) → ¬ en i (L.V i) → H.outgoing i (L.V i) + far i (L.V i) = 0 →
      (L.trial i).z < mateDifference x (L.step i) →
      due + hold + 18.55 * Early.funds L i + receipt +
        L.price i * (componentFees L i + (gamma:ℝ) * HeadT1.restore (Grid.excess x (L.V i))) ≤ 0)
    (high : (k0:ℝ) ≤ (L.trial i).z → ¬ en i (L.V i) → H.outgoing i (L.V i) + far i (L.V i) = 0 →
      (L.trial i).z < mateDifference x (L.step i) →
      due + hold + 18.55 * Early.funds L i + receipt +
        L.price i * (componentFees L i + (gamma:ℝ) * min (HeadT1.restore (Grid.excess x (L.V i)))
          (min (max 0 (mateDifference x (L.step i) - (L.trial i).z)) (removedVolume L C i))) ≤
          Discount.mateSpoke L rx i) :
    0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) + hold + L.price i * H.mateFee C far en i ≤
      max 0 (-due) + (Discount.spokeFee L rx i + Discount.mateSpoke L rx i) := by
  have mate := Discount.mateSpoke_nonneg L rx i full
  rw [mateFee]
  split
  swap
  · rw [mul_zero,add_zero,←add_assoc]
    exact le_add_of_le_of_nonneg base mate
  rename_i guard
  have hdiff : (L.trial i).z < mateDifference x (L.step i) := lt_of_not_ge fun h =>
    guard.2.1 (both_stop L i h (mem_insert_of_mem (mem_singleton_self _)))
  have hn := guard.2.2.1
  have hout := guard.2.2.2
  have price := sitePrice_nonneg L i
  have pay : due + hold + 18.55 * Early.funds L i + receipt +
      L.price i * (componentFees L i + (gamma:ℝ) * min (HeadT1.restore (Grid.excess x (L.V i)))
        (min (max 0 (mateDifference x (L.step i) - (L.trial i).z)) (removedVolume L C i))) ≤
        Discount.mateSpoke L rx i := by
    rcases lt_or_ge (L.trial i).z (k0:ℝ) with hz|hz
    · refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) gamma_nn)) price)) ?_
      exact (low hz hn hout hdiff).trans mate
    exact high hz hn hout hdiff
  have hp' := mul_nonneg price (Nat.cast_nonneg (α := ℝ) ((L.step i).increase (L.site i)))
  rw [componentFees] at pay
  linarith only [pay,hp',Early.funds_nn L i,hr,Discount.spokeFee_nonneg L rx i,le_max_right 0 (-due)]

end Reservations.Assembly.SiteRequests.Selection
#print axioms Reservations.Assembly.SiteRequests.Selection.mate_fee_total
