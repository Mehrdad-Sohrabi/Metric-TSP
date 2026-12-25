import Reservations.TransferLevel

/-!
# Combining both transfers for real signed weights

The price of the mark is charged with the extra mean on the negative
C slot and gets the third-comparison shift back. A negative coefficient
uses the upper bound on its slot throughout.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap
open scoped Classical
set_option maxHeartbeats 1500000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

def Rates.slotPaid (a : Rates) (k l : ℝ) (i : Bool) (v p : ℝ) :=
  if 0 ≤ v then (a.high i:ℝ) + (k+l)/40 ≤ p else p ≤ (a.low i:ℝ)

structure Lifted (P : Plan J A) (j : J) (a : Rates) (e k l : ℝ) (r t : ℝ) : Prop where
  mark : (a.mark:ℝ) - e/10 - l/20 ≤ 11/20-D.ownMean P j/10
  slot : ∀ b, ∃ i, a.slotPaid k l i (if b then r else t) (23/40-D.slotMean P j b/5)

theorem paid_mark {j : J} {a : Rates} (hc : D.Calibrated j a)
    (hz : a.Bounds) {e m r t v : ℝ}
    (paid : (a.mark:ℝ)-e/10-D.level j a e m r t/20 ≤ v) :
    weightFactor - V*D.offset j m r t/12 ≤ v + T*(7/12-D.collapse j/3) +
      V*(7/12-D.markCap j/12) := by
  have h := hz.mark
  rw [hc.cap] at h
  unfold level at paid
  linarith only [paid,h]

theorem paid_high {j : J} {a : Rates} (hc : D.Calibrated j a)
    (hz : a.Bounds) {e k : ℝ} (h : D.Allowance j a e k) {m r t v : ℝ} {i : Bool}
    (paid : (a.high i:ℝ)+(k+D.level j a e m r t)/40 ≤ v) :
    weightFactor + V*D.offset j m r t/24 ≤ v +
      T*(1/2+(2*D.collapse j+D.gain j)/12) +
      V*(1/2+(D.bias j+D.markCap j-D.jointCap j)/24) := by
  have hb := hz.high i
  rw [hc.bias,hc.cap,hc.joint] at hb
  unfold level at paid
  linarith only [paid,hb,h.gain]

theorem paid_low (hh : D.Distinct) (g : D.Regular) (j : J) {a : Rates}
    (hz : a.Bounds) {v : ℝ} {i : Bool} (paid : v ≤ (a.low i:ℝ)) :
    v + T*(1/2+(2*D.collapse j+D.gain j)/12) + V*(7/12) ≤ weightFactor := by
  have hl : 1/2+(2*D.collapse j+D.gain j)/12 ≤ 7/12 := by
    rw [← (D.uniform_prices hh g.complete j true).2]
    exact D.slot_upper 0 (fun _ => fair) j true
  linarith only [paid,hz.low i,mul_le_mul_of_nonneg_left hl (show 0 ≤ T by norm_num [T])]

theorem paid_slot (hh : D.Distinct) (g : D.Regular) {j : J} {a : Rates}
    (hc : D.Calibrated j a) (hz : a.Bounds) {e k : ℝ} (h : D.Allowance j a e k)
    {m r t v p : ℝ} (paid : ∃ i, a.slotPaid k (D.level j a e m r t) i v p) :
    weightFactor*v + V*(max v 0)*D.offset j m r t/24 ≤
      v*p + T*v*(1/2+(2*D.collapse j+D.gain j)/12) +
      V*(max v 0*(1/2+(D.bias j+D.markCap j-D.jointCap j)/24)+min v 0*(7/12)) := by
  obtain ⟨i,hi⟩ := paid
  by_cases hn : 0 ≤ v
  · rw [max_eq_left hn,min_eq_right hn]
    rw [Rates.slotPaid,ite_eq_left hn] at hi
    linarith only [mul_le_mul_of_nonneg_left (D.paid_high hc hz h hi) hn]
  · have hv := (lt_of_not_ge hn).le
    rw [max_eq_right hv,min_eq_left hv]
    rw [Rates.slotPaid,ite_eq_right hn] at hi
    linarith only [mul_le_mul_of_nonpos_left (D.paid_low hh g j hz hi) hv]

theorem paid_owner (hh : D.Distinct) (g : D.Regular) {j : J} {a : Rates}
    (hc : D.Calibrated j a) (hz : a.Bounds) {e k : ℝ} (h : D.Allowance j a e k)
    {m r t : ℝ} (hm : 0 ≤ m) {P : Plan J A}
    (paid : D.Lifted P j a e k (D.level j a e m r t) r t) :
    D.requiredPrice j m r t ≤ D.donorPrice P j m r t := by
  have hw := mul_le_mul_of_nonneg_left (D.paid_mark hc hz paid.mark) hm
  have hr := D.paid_slot hh g hc hz h (paid.slot true)
  have ht := D.paid_slot hh g hc hz h (paid.slot false)
  simp only [ite_true,Bool.false_eq_true,ite_false,weightFactor,offset] at hw hr ht
  unfold requiredPrice donorPrice thirdPrice
  linarith only [hw,hr,ht]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.paid_owner
