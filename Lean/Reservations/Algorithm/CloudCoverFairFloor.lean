import CloudCoverFairLift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Owner and slot inequalities with explicit rounding reserve.
Negative coefficients use the unconditional upper bound. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 11300

variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype Ω] {S : D.SelectiveScan Ω} (a : S.Allocation)

def floorSlot (v L g : ℝ) :=
  max v 0*(1/2+(2*L+g)/12)+min v 0*(7/12)

theorem split_floor (j : J) (m r t : ℝ) :
    secondFloor m r t (lossCap a j) (gainMin a j) =
      m*(7/12-chosenLoss a j m r t/3) +
      floorSlot r (chosenLoss a j m r t) (gainMin a j) +
      floorSlot t (chosenLoss a j m r t) (gainMin a j) := by
  unfold secondFloor floorSlot chosenLoss
  split
  next h => rw [max_eq_left h]; ring
  next h => rw [max_eq_right (le_of_not_ge h)]; ring

theorem pay_slot {j : J} {m r t v p : ℝ}
    (paid : ∃ i, (a.Z j).rates.slotPaid (extraK a j) (raiseBy a j m r t) i v p) :
    weightFactor*v + buffer*|v| + V*(max v 0)*D.offset j m r t/24 ≤
      v*p + T*floorSlot v (chosenLoss a j m r t) (gainMin a j) +
      V*(max v 0*(1/2+(D.bias j+D.markCap j-D.jointCap j)/24)+min v 0*(7/12)) := by
  obtain ⟨i,hi⟩ := paid
  have hc := (a.Z j).calibrated
  have hz : (a.Z j).rates.Safe := Rates.safe (a.Z j).code
  unfold floorSlot
  by_cases hn : 0 ≤ v
  · rw [max_eq_left hn,min_eq_right hn,abs_of_nonneg hn]
    rw [Rates.slotPaid,ite_eq_left hn] at hi
    have hb := hz.high i
    rw [hc.bias,hc.cap,hc.joint] at hb
    unfold raiseBy at hi
    have ht : weightFactor + buffer + V*D.offset j m r t/24 ≤
        p + T*(1/2+(2*chosenLoss a j m r t+gainMin a j)/12) +
        V*(1/2+(D.bias j+D.markCap j-D.jointCap j)/24) := by
      have hg : 10*T*(gainMin a j-((a.Z j).rates.g:ℝ))/3 = 2*extraE a j-extraK a j := by
        unfold gainMin T
        ring
      linarith only [hi,hb,hg]
    linarith only [mul_le_mul_of_nonneg_left ht hn]
  have hv := (lt_of_not_ge hn).le
  rw [max_eq_right hv,min_eq_left hv,abs_of_nonpos hv]
  rw [Rates.slotPaid,ite_eq_right hn] at hi
  have ht : p + T*(7/12) + V*(7/12) ≤ weightFactor-buffer := by
    linarith only [hi,hz.low i]
  linarith only [mul_le_mul_of_nonpos_left ht hv]

theorem pay_owner {j : J} {m r t : ℝ} (hm : 0 ≤ m) {P : Plan J A}
    (paid : D.Lifted P j (a.Z j).rates (extraE a j) (extraK a j) (raiseBy a j m r t) r t) :
    (1+T+V)*Cover.pHat*(m+r+t) + buffer*(|m|+|r|+|t|) -
      T*secondFloor m r t (lossCap a j) (gainMin a j) -
      V*D.thirdPrice j m r t ≤ D.donorPrice P j m r t := by
  have hc := (a.Z j).calibrated
  have hz : (a.Z j).rates.Safe := Rates.safe (a.Z j).code
  have hm' : weightFactor + buffer - V*D.offset j m r t/12 ≤ 11/20-D.ownMean P j/10 +
      T*(7/12-chosenLoss a j m r t/3) + V*(7/12-D.markCap j/12) := by
    have bound := hz.mark
    rw [hc.cap] at bound
    have price := paid.mark
    unfold raiseBy at price
    linarith only [price,bound]
  have hw := mul_le_mul_of_nonneg_left hm' hm
  have hr := pay_slot a (paid.slot true)
  have ht := pay_slot a (paid.slot false)
  simp only [ite_true,Bool.false_eq_true,ite_false,weightFactor,offset] at hw hr ht
  rw [split_floor,abs_of_nonneg hm]
  unfold donorPrice thirdPrice
  linarith only [hw,hr,ht]

theorem ordinary_reserve (x : ℝ) :
    (1+T+V)*Cover.pHat*x+buffer*|x|-T*(x*(7/12))-V*(x*(7/12)) ≤
      x * ordinaryPrice x := by
  unfold T V Cover.pHat buffer ordinaryPrice
  split
  next h => rw [abs_of_nonneg h]; linarith only [h]
  next h => rw [abs_of_nonpos (le_of_not_ge h)]; linarith only [h]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.pay_owner
#print axioms Reservations.Paper.Fair.ordinary_reserve
