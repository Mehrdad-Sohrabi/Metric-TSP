import Reservations.Low

/-! The price of a reduction of the head activation argument scales with
the actual row coefficient. Retaining this coefficient pays for the
untested small member's restoration when its partner is large. -/
namespace Reservations.Sites.Low
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

theorem all_mute_bounds :
    headRows.all (fun r => decide (r.hi + fullCoeff r * θ ≤ 0.42)) = true := by
  decide +kernel

theorem mute_bound {j : Rat} (hj : 0 ≤ j) (hy : j ≤ y) :
    j + coeff j * θ ≤ 0.42 := by
  by_cases h : j < 0.24
  · obtain ⟨r,hr,_,_,hu,hc⟩ := lookupHit headRows 0 j complete hj h
    have hh := List.all_eq_true.mp all_mute_bounds r hr
    rw [coeff,hc]
    simp only [decide_eq_true_eq] at hh
    exact Rat.le_trans (Rat.add_le_add_right.mpr (show j ≤ r.hi by grind)) hh
  have hnone : headRows.find? (fun r => decide (j < r.hi)) = none := by
    apply List.find?_eq_none.mpr
    intro r hr
    have hall : headRows.all (fun r => decide (r.hi ≤ 0.24)) = true := by decide +kernel
    have hh := List.all_eq_true.mp hall r hr
    simp only [decide_eq_true_eq] at hh
    grind
  have hl : lookup headRows j = (0,0) := by simp only [lookup,hnone]
  simp only [coeff,hl,Rat.zero_mul,Rat.add_zero]
  exact Rat.le_trans hy (by decide +kernel)
end Reservations.Sites.Low
#print axioms Reservations.Sites.Low.mute_bound
