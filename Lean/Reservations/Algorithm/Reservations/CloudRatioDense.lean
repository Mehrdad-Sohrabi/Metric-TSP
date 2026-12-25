import Reservations.CloudRatioPrice

/-!
# At most one uncounted terminal in an active block

The retained graph is connected at this layer. The resulting two
rank formulas and the bound on untested incidences absorb the entire
layer price, including the small case with two isolates.
-/
namespace Reservations.Bands.Region.Schedule.DensityTest

set_option maxHeartbeats 3000000

theorem dense_bound {a k p d z L y U V u m j b s : ℤ} (h : Profile a k p d z L y U V)
    (hj : 0 ≤ j) (hu : j ≤ u) (hm : m = p+j-u)
    (hb : b = m+k-j+u-1) (hs : m+k-1 ≤ s) (ex : y+z-j ≤ U) :
    292*demand a k m j b s ≤ budget a k d L U V := by
  obtain ⟨ha,hk,hp,hd,hd',hz,hl,hy,ht,main,paid,live,seen,few,total⟩ := h
  unfold demand budget
  by_cases one : k = 1
  · rw [ite_eq_left one] at main
    split <;> omega
  rw [ite_eq_right one] at main
  split <;> omega

theorem dense {a k p d z L y U V u m j b s : ℤ} (h : Profile a k p d z L y U V)
    (hj : 0 ≤ j) (hu : j ≤ u) (_hu' : u ≤ 1) (hm : m = p+j-u)
    (hb : b = m+k-j+u-1) (hs : m+k-1 ≤ s) (ex : y+z-j ≤ U)
    (_parity : u = 0 → ∃ x : ℤ, p+a = 2*x) :
    292*demand a k m j b s ≤ budget a k d L U V := by
  exact dense_bound h hj hu hm hb hs ex

end Reservations.Bands.Region.Schedule.DensityTest
#print axioms Reservations.Bands.Region.Schedule.DensityTest.dense
