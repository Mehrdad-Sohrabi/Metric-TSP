import CloudCoverFairEnvelope
import CloudCoverFairBuffer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The unfavorable endpoint of the collapse interval is selected
separately for each owner. This modification affects only the witness
to the first comparison. No probability is computed by the machine. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 11300

variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype Ω] {S : D.SelectiveScan Ω} (a : S.Allocation)

def chosenLoss (j : J) (m r t : ℝ) :=
  if 0 ≤ m-(max r 0+max t 0)/2 then lossCap a j else 0

theorem chosen_bounds (hh : D.Distinct) (g : D.Regular) (j : J) (m r t : ℝ) :
    0 ≤ chosenLoss a j m r t ∧ chosenLoss a j m r t ≤ lossCap a j := by
  have h := (S.loss_nonneg j).trans (loss_le_cap a hh g j)
  unfold chosenLoss
  split <;> simp [h]

def raiseBy (j : J) (m r t : ℝ) :=
  20*T*(((a.Z j).rates.c:ℝ)-chosenLoss a j m r t)/3 -
    2*extraE a j + 20*V*D.offset j m r t/12

theorem raise_bounds (hh : D.Distinct) (g : D.Regular) (j : J) (m r t : ℝ) :
    0 ≤ raiseBy a j m r t ∧ raiseBy a j m r t ≤ ((a.Z j).rates.transfer:ℝ) := by
  have hc := (a.Z j).calibrated
  obtain ⟨hn,hp⟩ := chosen_bounds a hh g j m r t
  have hu := D.offset_cap j m r t
  have hm := (D.offset_bounds j m r t).1
  have hne := (allowance a hh g j).nonnegative
  unfold raiseBy
  simp only [Rates.transfer,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,
    Rates.real_T,Rates.real_V,hc.cap,hc.lower]
  unfold lossCap T at hp
  ring_nf at hp
  unfold T V
  constructor <;> linarith only [hn,hp,hm,hu,hne]

variable {P : Plan J A} {j : J} {r t : ℝ}

theorem adjust_floor (hh : D.Distinct) (g : D.Regular)
    (h : S.Seed P j (a.Z j) (extraE a j) (extraK a j) r t)
    (m : ℝ) {target : J → ℝ} (val : target j = raiseBy a j m r t) (b : Bool) :
    (0 ≤ D.augment P target j b ∧ D.augment P target j b ≤ 1) ∧
    D.augment P target j b * D.headroom P j b = target j := by
  obtain ⟨hn,hp⟩ := raise_bounds a hh g j m r t
  rw [← val] at hn hp
  have he := h.space b
  have room := (a.Z j).checked.room
  have hu : 0 < D.headroom P j b := by linarith only [he,hp,hn,room]
  unfold augment
  refine ⟨⟨div_nonneg hn hu.le,(div_le_iff₀ hu).mpr ?_⟩,div_mul_cancel₀ _ hu.ne'⟩
  linarith only [he,hp,room]

theorem lifted_floor (hh : D.Distinct) (g : D.Regular)
    (h : S.Seed P j (a.Z j) (extraE a j) (extraK a j) r t)
    (m : ℝ) {target : J → ℝ} (val : target j = raiseBy a j m r t) :
    D.Lifted (D.enhance P (D.augment P target)) j (a.Z j).rates (extraE a j)
      (extraK a j) (target j) r t := by
  have eq (b) := (adjust_floor a hh g h m val b).2
  have hx := (raise_bounds a hh g j m r t).2
  constructor
  · rw [D.enhanced_mark hh,eq,eq]
    linarith only [h.mark]
  · intro b
    obtain ⟨i,hi⟩ := h.slot b
    refine ⟨i,?_⟩
    rw [D.enhanced_slot hh,eq]
    unfold Rates.preliminary at hi
    unfold Rates.slotPaid
    split_ifs at hi ⊢ <;> linarith only [hi,hx,val]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.lifted_floor
