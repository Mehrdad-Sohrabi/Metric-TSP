import Reservations.PathTodayArithmetic

/-!
# §6.7. Integer consequences of the circuit and contact estimates

The variable s counts nonisolated terminals receiving a completion
edge, L counts intact strings on the circuit, and Q is the number of
intact strings used in the stronger of the two loss estimates.
-/
namespace Reservations.Bands.Region.Schedule
set_option maxHeartbeats 4400000

structure LiveData (t m p k z F b s L Q : Nat) : Prop where
  hk : 1 ≤ k
  ht : p+2*k ≤ t
  disconnected : 2 ≤ p+k
  four : 4 ≤ t
  marks : m ≤ t
  extra : b+2*s ≤ 2*p+4*(k-1)
  contact : F+s ≤ 2*(t-2+z)
  dense : F ≤ z+2*((t-p-2*k)+k)+b
  support : L ≤ t-p-2*k+s
  rank : L ≤ t-p-2*k+k
  live : 1 ≤ z → 1 ≤ L
  charged : Q ≤ L
  large : Q ≤ 2*(t-p-2*k)
  trial : 160*p+1160*(t-p-2*k)+1204*(k-1)+63*m <
    209*F+428*shiftedMarks t m p k
  high : 160*p+1160*(t-p-2*k)+1204*(k-1)+63*m+489*z <
    209*F+428*shiftedMarks t m p k+334*Q+158*L
  middle : 160*p+1160*(t-p-2*k)+1204*(k-1)+63*m+218*z <
    209*F+428*shiftedMarks t m p k+96*Q+44*L

theorem live_small {a m p u z F b s L Q : Nat}
    (hd : 1 ≤ p+u) (ht : 2 ≤ a+p+2*u)
    (he : b+2*s ≤ 2*p+4*u)
    (hf : F+s ≤ 2*(a+p+2*u+z)) (hF : F ≤ z+2*(a+u+1)+b)
    (hs : L ≤ a+s) (hr : L ≤ a+u+1) (hc : Q ≤ L) (hl : Q ≤ 2*a)
    (h₀ : 160*p+1160*a+1204*u < 209*F+365*m)
    (h₁ : 160*p+1160*a+1204*u+489*z < 209*F+365*m+334*Q+158*L) :
    2 ≤ m+p := by
  apply Classical.byContradiction
  intro hn
  have h₂ : 250*a+368*u+71*z < 258*p+365*m+283*s := by
    clear hF he hr hl h₀ hd ht hn
    omega
  have h₃ : 368*u+71*z+51*s < 84*a+258*p+365*m := by
    clear hF he hr hc h₀ hd ht hn h₂
    omega
  have h₄ : 250*a+71*z+209*s < 124*u+258*p+365*m+492 := by
    clear hF he hs hl h₀ hd ht hn h₂ h₃
    omega
  have h₅ : 250*a+280*z < 50*u+418+258*p+365*m+74*s := by
    clear hf hr hl h₀ hd ht hn h₂ h₃ h₄
    omega
  clear hF hs hr hc hl h₁
  have h₆ : 742*a+368*u+209*s < 258*p+365*m+418*z := by
    clear hd ht he hn h₂ h₃ h₄ h₅
    omega
  clear hf h₀
  have h₇ : 122912*u < 11022*a+334*(258*p+365*m) := by
    clear hd ht he hn h₄ h₅ h₆
    omega
  have hu : u ≤ 1 := by
    clear hd ht he h₂ h₃ h₅ h₆
    omega
  rcases (by omega : p = 0 ∨ p = 1) with hp|hp
  · have : u = 1 := by omega
    clear h₄ h₅ h₇
    omega
  have : m = 0 := by omega
  rcases (by omega : u = 0 ∨ u = 1) with hu'|hu'
  · clear h₃ h₄ h₇
    rcases (by omega : s = 0 ∨ s = 1) with h|h <;> omega
  clear h₂ h₃ h₅ h₆
  omega

theorem LiveData.multiple {t m p k z F b s L Q : Nat} (D : LiveData t m p k z F b s L Q) :
    2 ≤ m+p := by
  have hm : shiftedMarks t m p k ≤ m := Nat.min_le_left _ _
  obtain ⟨hk,ht,hd,h4,_,he,hf,hF,hs,hr,_,hc,hl,h₀,h₁,_⟩ := D
  apply live_small (a:=t-p-2*k) (u:=k-1) (s:=s) (b:=b) (z:=z) (L:=L) (Q:=Q) (F:=F)
    (by omega) (by omega) he (by omega) (by omega) hs (by omega) hc hl <;> omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.LiveData.multiple
