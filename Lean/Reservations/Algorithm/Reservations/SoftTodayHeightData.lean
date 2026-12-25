import Reservations.SoftTodayIntegrated

/-!
# The two-exit height test on blocks without isolated terminals

The contact bound and the two circuit prices restrict every unpaid
block of this type to two, three or four pairs of terminals.
-/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 6300000
set_option maxRecDepth 8800

def PairShapes (k m z s F : ℕ) : Prop :=
  (k=2 ∧ (m=3 ∨ m=4) ∧ z≤1 ∧ (1≤z → 1≤s) ∧ 2≤F ∧
    (m=3 → 4≤F) ∧ (1≤z → 3≤F)) ∨
  (k=3 ∧ m=6 ∧ z=0 ∧ s≤1 ∧ 7≤F) ∨
  (k=4 ∧ m=8 ∧ z=0 ∧ s=0 ∧ F=12)

theorem pair_limits {a m u z F s L Q : ℕ} (hu : 1≤u)
    (hm : 2≤m) (hmax : m≤a+2*u+2) (hpar : m=a+2*u+2 → a%2=0)
    (hf : F+s≤2*(a+2*u+z)) (hj : F+m+s≤z+2*(a+u+1)+4*u)
    (he : s≤2*u) (hl : L≤a+s) (hq : Q≤L) (h₂ : Q≤2*a) (h₀ : 1≤z→1≤L)
    (height : (871*a+1204*u+489*z<209*F+76*m+334*Q+158*L ∧
      871*a+1204*u+218*z<209*F+76*m+96*Q+44*L) ∨
      (1160*a+1783*u+489*z<209*F+365*m+334*Q+158*L ∧
        1160*a+1783*u+218*z<209*F+365*m+96*Q+44*L)) :
    a=0 ∧ PairShapes (u+1) m z s F := by
  rcases height with ⟨high,mid⟩|⟨high,mid⟩
  · exfalso
    clear hpar h₀
    have m₁ : 313*a+133*m+69*s+9*z < 418+50*u := by omega
    have m₂ : 368*u+71*z+51*s < 373*a+76*m := by omega
    clear high mid hf hj hl hq h₂
    have hu₀ : u=1 := by omega
    have ha : a=0 := by omega
    omega
  have m₁ : 602*a+529*u+69*s+9*z < 418+156*m := by
    clear high hf hpar h₀
    omega
  have ha : a=0 := by
    clear high mid hf hj hl hq h₂ h₀
    omega
  refine ⟨ha,?_⟩
  subst a
  clear hpar hq
  have m₂ : 947*u+51*s+71*z < 365*m := by omega
  have m₃ : 529*u+51*s+280*z < 418+156*m := by omega
  unfold PairShapes
  omega

theorem LiveData.pairs {t m k z F b s L Q : ℕ}
    (D : LiveData t m 0 k z F b s L Q)
    (hpar : m=t → t%2=0)
    (hj : F+m+s ≤ z+2*(t-0-2*k+k)+4*(k-1)+3*0)
    (h : HeightTest t m 0 k z F L Q) :
    t=2*k ∧ PairShapes k m z s F := by
  have hml := D.multiple
  obtain ⟨hk,ht,hd,_,hmax,he,hf,_,hl,_,h₀,hq,h₂,_⟩ := D
  have hm : 2 ≤ m := by omega
  have e := pair_limits (a:=t-0-2*k) (u:=k-1) (by omega) hm (by omega) (by omega)
    (F:=F) (z:=z) (s:=s) (by omega) (by omega) (by omega) hl hq h₂ h₀ (by simpa [HeightTest] using h)
  rw [Nat.sub_add_cancel hk] at e
  exact ⟨by omega,e.2⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.LiveData.pairs
