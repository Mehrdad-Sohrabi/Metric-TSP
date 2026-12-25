import Reservations.SoftNextEnvelope

/-! # Bounds with no additive term -/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 5500000

theorem HeightEnvelope.sharp {p a u z s F : ℕ} (h : HeightEnvelope p a u z s F) :
    z ≤ 3*p ∧ a+p+2*u+2 ≤ 5*p ∧ F+s ≤ 9*p := by
  refine ⟨h.dimensions.1,?_,?_⟩
  · obtain ⟨many,_,low,_,_⟩ := h
    by_cases small : p ≤ 3
    · rcases (by omega : p=2 ∨ p=3) with rfl|rfl <;> omega
    omega
  obtain ⟨many,joint,low,high,mid⟩ := h
  by_cases small : p ≤ 3
  · rcases (by omega : p=2 ∨ p=3) with rfl|rfl <;> omega
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeightEnvelope.sharp
