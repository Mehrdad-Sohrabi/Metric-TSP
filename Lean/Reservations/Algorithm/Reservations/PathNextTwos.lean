import Reservations.PathNextDormant

/-!
# §6.7. Integer constraints with two isolates and no marks
-/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 5200000
set_option maxRecDepth 7600

theorem plain_two_limits {a u z F b s L Q : ℕ}
    (he : b+2*s ≤ 4+4*u)
    (hf : F+s ≤ 2*(a+2+2*u+z)) (hF : F ≤ z+2*(a+u+1)+b)
    (hs : L ≤ a+s) (hr : L ≤ a+u) (hc : Q ≤ L) (hl : Q ≤ 2*a)
    (h₀ : 320+1160*a+1204*u < 209*F)
    (h₁ : 320+1160*a+1204*u+489*z < 209*F+334*Q+158*L)
    (h₂ : 320+1160*a+1204*u+218*z < 209*F+96*Q+44*L)
    (path : 1 ≤ a+u)
    (pairs : a=0 → F+s ≤ z+4*u+4)
    (short : a+u=1 → 1 ≤ z → F+(a+2*u+2)+s ≤ z+2*(a+u+1)+4*u+4) :
    a=0 ∧ u=1 ∧ z=0 ∧ F=8 ∧ s=0 := by
  have c₁ : 250*a+368*u+71*z < 516+283*s := by
    clear hF he hr hl h₀ h₂ path pairs short
    omega
  have c₂ : 368*u+71*z+51*s < 516+84*a := by
    clear hF he hr hc h₀ h₂ path pairs short c₁
    omega
  have c₃ : 250*a+71*z+209*s < 516+124*u := by
    clear hF he hs hl h₀ h₂ path pairs short c₁ c₂
    omega
  have c₄ : 742*a+368*u+209*s < 516+418*z := by
    clear hF he hr hs hl hc h₁ h₂ path pairs short c₁ c₂ c₃
    omega
  have cu : u ≤ 1 := by
    clear hF he hr hs hl hc h₀ h₁ h₂ path pairs short hf
    omega
  have ca : a ≤ 1 := by
    clear hF he hr hs hl hc h₀ h₁ h₂ path pairs short c₂ hf
    omega
  rcases (by omega : a = 0 ∨ a = 1) with rfl|rfl
  · have h := pairs rfl
    omega
  rcases (by omega : u = 0 ∨ u = 1) with rfl|rfl
  · have h := short rfl
    omega
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.plain_two_limits
