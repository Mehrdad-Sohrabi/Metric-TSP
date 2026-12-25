import Reservations.PathAdvancePairLayer

/-! # Integer restrictions for a layer that exceeds its share of the acyclic budget -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace Orientation

theorem series_cases {a k d m j s v : ℤ}
    (ha : 0 ≤ a) (hk : 2 ≤ k) (hd : d + 1 ≤ k)
    (hm : 0 ≤ m) (hj : 0 ≤ j)
    (hv : 0 ≤ v) (r : 2*(k+m)-a-j ≤ 3*s+2*v)
    (chord : 3*d ≤ k+j+v+s+2*a)
    (bad : 619610*a+239220*k-258320-117000*d <
      292*(712*k+1212*a-144*m-356*j-856*v-282*s)) :
    a = 0 ∧ k ≤ 9 ∧ v = 0 ∧ m ≤ 1 ∧ j ≤ 3 ∧ k+m ≤ s+3 := by
  have left : 86212*k+238258*a+96944*m+76504*j+195056*v-117000*d < 258320 := by
    linarith only [bad,r]
  have right : -51028*k+101018*a+42048*m+21608*j+167608*v+130032*d < 258320 := by
    linarith only [bad,chord]
  have mix : 21023*k+173069*a+70868*m+50428*j+182018*v < 258320 := by
    by_cases pos : 0 ≤ d
    · linarith only [left,right,hm,hj,hv,pos]
    linarith only [left,hk,ha,hm,hj,hv,pos]
  have ae : a = 0 := by
    by_contra no
    have low : k ≤ 4 := by omega
    have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with h|h|h <;> omega
  subst a
  have ve : v = 0 := by
    by_contra no
    have : k = 2 ∨ k = 3 := by omega
    rcases this with h|h <;> omega
  subst v
  have ke : k ≤ 9 := by
    by_contra no
    have : k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases this with h|h|h
    · omega
    · have : d = 6 := by omega
      have : m = 0 ∧ j = 0 := by omega
      omega
    omega
  have me : m ≤ 1 := by
    by_contra no
    have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with h|h|h|h <;> omega
  exact ⟨rfl,ke,rfl,me,by omega,by omega⟩

end Orientation
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Orientation.series_cases
