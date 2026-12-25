import Reservations.SoftTodayHeightData

/-! # Size of an unpaid block with a single isolated terminal -/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 8000000
set_option maxRecDepth 9600

theorem single_height_limits {a m u z F s L Q : ℕ}
    (hm : 1 ≤ m) (hmax : m≤a+2*u+3) (hpar : m=a+2*u+3 → (a+2*u+3)%2=0)
    (hf : F+s≤2*(a+1+2*u+z)) (hj : F+m+s≤z+2*(a+u+1)+4*u+3)
    (hd : F+2*s ≤ z+2*(a+u+1)+2+4*u)
    (he : s≤2*u+1) (hl : L≤a+s) (hq : Q≤L) (h₂ : Q≤2*a) (h₀ : 1≤z→1≤L)
    (h₁ : L≤a+u+1)
    (trial : 160+1160*a+1204*u < 209*F+365*m)
    (height : (160+871*a+1204*u+489*z<209*F+76*m+334*Q+158*L ∧
      160+871*a+1204*u+218*z<209*F+76*m+96*Q+44*L) ∨
      (739+1160*a+1783*u+489*z<209*F+365*m+334*Q+158*L ∧
        739+1160*a+1783*u+218*z<209*F+365*m+96*Q+44*L)) :
    a ≤ 1 ∧ u ≤ 1 ∧ z ≤ 3 := by
  rcases height with ⟨high,mid⟩|⟨high,mid⟩
  · have m₁ : 313*a+133*m+69*s+9*z < 885+50*u := by
      clear high h₀ hpar h₁ trial hf hd h₂
      omega
    have m₂ : 368*u+71*z+51*s < 258+373*a+76*m := by
      clear mid h₀ hpar h₁ trial hj hd hq
      omega
    have m₃ : 368*u+71*z < 258+39*a+76*m+283*s := by
      clear mid h₀ hpar h₁ trial hj hd h₂
      omega
    have m₄ : 280*z < 676+39*a+50*u+76*m+74*s := by
      clear mid h₀ hpar h₁ trial hj hf h₂ m₁ m₂ m₃
      omega
    have m₅ : 217*a+368*u+165*s < 258+200*z+76*m := by
      clear high h₀ hpar h₁ trial hj hd hq m₁ m₂ m₃ m₄
      omega
    have m₆ : 742*a+418*s < 676+50*u+365*m+209*z := by
      clear high mid h₀ hpar h₁ hj hf hq hl h₂ m₁ m₂ m₃ m₄ m₅
      omega
    have m₇ : 133*m+280*z+51*s < 885+373*a+50*u := by
      clear mid h₀ hpar h₁ trial hd hf hq m₁ m₂ m₃ m₄ m₅ m₆
      omega
    clear high mid h₀ h₁ trial hj hf hq hl h₂ hd
    have h : a≤2 ∧ u≤2 := by
      clear hpar m₄ m₅ m₆ m₇
      omega
    have ha : a≤1 := by
      clear m₇
      by_contra! hn
      have e : a = 2 := by omega
      subst a
      have hm₂ : m ≤ 2 := by omega
      rcases (by omega : u=0 ∨ u=1 ∨ u=2) with rfl|rfl|rfl <;>
        rcases (by omega : m=1 ∨ m=2) with rfl|rfl <;> omega
    have hu : u≤1 := by
      clear m₆ m₇
      by_contra! hn
      have e : u = 2 := by omega
      subst u
      rcases (by omega : a=0 ∨ a=1) with rfl|rfl <;> omega
    refine ⟨ha,hu,?_⟩
    clear m₅ m₆
    rcases (by omega : a=0 ∨ a=1) with rfl|rfl <;>
      rcases (by omega : u=0 ∨ u=1) with rfl|rfl <;> omega
  have m₁ : 602*a+529*u+69*s+9*z < 306+156*m := by
    clear high hf hpar h₀ trial hd h₂
    omega
  have ha : a≤1 := by
    clear high mid hf hj hl hq h₂ h₀ trial hd
    omega
  have m₂ : 321+947*u+51*s+71*z < 84*a+365*m := by
    clear mid h₀ hpar h₁ trial hj hd hq
    omega
  have hu : u≤1 := by
    clear high mid hf hj hl hq h₂ h₀ trial hd
    rcases (by omega : a=0 ∨ a=1) with rfl|rfl <;> omega
  have m₃ : 529*u+280*z+51*s < 306+84*a+156*m := by
    clear mid h₀ hpar h₁ trial hf hd hq
    omega
  refine ⟨ha,hu,?_⟩
  clear mid h₀ h₁ trial hf hd hj high hq h₂ hl
  rcases (by omega : a=0 ∨ a=1) with rfl|rfl <;>
    rcases (by omega : u=0 ∨ u=1) with rfl|rfl <;> omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.single_height_limits
