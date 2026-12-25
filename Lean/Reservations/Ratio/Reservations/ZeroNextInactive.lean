import Reservations.ZeroNextUnique

/-!
# §13. Shift by a companion mark

In the first two exceptional configurations the initial upper triple
can never be active. The remaining higher arm costs at most 1/8. To
exceed the base rate, both panels must be double.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}


theorem extra_arm (hh : D.Distinct) (B : Arm D j M p) (tw : twice D (remRow D j M p)) :
    ∃ C : Arm D j M p, B.t ≠ C.t := by
  obtain ⟨X,Y,ne⟩ := double_arms hh tw
  by_cases e : B.t = X.t
  · exact ⟨Y,e.symm ▸ ne⟩
  exact ⟨X,e⟩

def inactive (B : Arm D j M p) := firstShift B ∨ bothShift B

theorem inactive_off {B : Arm D j M p} (s : inactive B)
    (x : Mask A) (t : J → Bool) : ¬takes B x t := by
  intro on
  have zero : x (remRow D j M (!p)) = 0 := by
    rcases s with s|s
    · unfold firstShift at s
      rw [s,on.2.2.1]
    unfold bothShift at s
    rw [s,map_add,on.2.1,on.2.2.1,zero_add]
  rw [←rem_flip,map_add,on.1,add_zero] at zero
  exact on.2.2.2.1 zero

theorem inactive_only (hh : D.Distinct) {B : Arm D j M p} (s : inactive B)
    (C : Arm D j M p) (bc : B.t ≠ C.t) (x : Mask A) (t : J → Bool) :
    panel D j M p x t ↔ takes C x t := by
  rw [side_iff hh B C bc,or_iff_right (inactive_off s x t)]

theorem inactive_data (reg : D.Regular) (hh : D.Distinct)
    (h : Higher D j M p) {B : Arm D j M p} (s : inactive B) :
    tripleRate D j ≤ 11/32 ∧ twice D (remRow D j M p) ∧ twice D (remRow D j M (!p)) := by
  have price := rate_sum h.top p
  have low := side_fits (p:=!p) reg hh h.top h.no (by simpa only [Bool.not_not] using h.low.le)
  have tw : twice D (remRow D j M p) := by
    by_contra single
    have off (x t) : ¬panel D j M p x t := by
      rintro ⟨Y,a⟩
      rw [Y.unique_single hh single B] at a
      exact inactive_off s x t a
    have zero : rate D j M p = 0 := by simp [rate,chargeMean,ind,off,D.mean_const]
    linarith only [h.high,zero,price,low]
  obtain ⟨C,bc⟩ := extra_arm hh B tw
  have cap : rate D j M p ≤ 1/8 := by
    simp only [rate,inactive_only hh s C bc]
    linarith only [arm_upper reg hh h.top h.no C]
  refine ⟨by linarith only [cap,price,low],tw,?_⟩
  by_contra off
  linarith only [h.high,cap,price,single_bound reg hh h.top h.no off]

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.inactive_data
