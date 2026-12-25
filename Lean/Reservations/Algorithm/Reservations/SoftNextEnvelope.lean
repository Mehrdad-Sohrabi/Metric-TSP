import Reservations.SoftNextOnePaid

/-! # A linear bound in the number of isolates on every remaining local comparison -/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 6000000

structure HeightEnvelope (p a u z s F : ℕ) : Prop where
  multi : 2 ≤ p
  joint : F+s ≤ z+2*a+4*u+2*p
  low : 237*a+216*u+9*z+69*s < 334*p+152
  high : 280*z+216*u+51*s < 334*p+152+449*a
  middle : 280*z+216*u < 334*p+152+115*a+283*s

theorem envelope_test {p a m u z s F L Q : ℕ} (hi : 2 ≤ p) (max : m ≤ a+p+2*u+2)
    (bound : F+s ≤ z+2*a+4*u+2*p) (su : L ≤ a+s) (ch : Q ≤ L) (la : Q ≤ 2*a)
    (height : (160*p+871*a+1204*u+489*z < 209*F+76*m+334*Q+158*L ∧
       160*p+871*a+1204*u+218*z < 209*F+76*m+96*Q+44*L) ∨
      (739*p+1160*a+1783*u+489*z < 209*F+365*m+334*Q+158*L ∧
       739*p+1160*a+1783*u+218*z < 209*F+365*m+96*Q+44*L)) :
    HeightEnvelope p a u z s F := by
  refine ⟨hi,bound,?_,?_,?_⟩
  · clear la
    rcases height with ⟨_,h⟩|⟨_,h⟩ <;> omega
  · clear ch
    rcases height with ⟨h,_⟩|⟨h,_⟩ <;> omega
  · clear la
    rcases height with ⟨h,_⟩|⟨h,_⟩ <;> omega

theorem HeightEnvelope.dimensions {p a u z s F : ℕ} (h : HeightEnvelope p a u z s F) :
    z ≤ 3*p ∧ a+p+2*u+2 ≤ 5*p+1 ∧ F+s ≤ 9*p+3 := by
  obtain ⟨many,joint,low,high,mid⟩ := h
  refine ⟨?_,?_,?_⟩
  · clear joint
    omega
  · clear joint high mid
    omega
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeightEnvelope.dimensions
