import Reservations.CloudRatioPrice

/-! # Mark layers with at least two uncounted terminals

The joint use of the discount count and the restriction on unmarked
poles supplies the missing coefficient when most links are discounted. -/
namespace Reservations.Bands.Region.Schedule.DensityTest
set_option maxHeartbeats 3000000

theorem sparse {a k p d z L y U V m j b s w : ℤ}
    (h : Profile a k p d z L y U V)
    (_hj : 0 ≤ j) (hm : 0 ≤ m)
    (hw : 0 ≤ w) (_hs : 0 ≤ s)
    (ex : y+z-j ≤ U)
    (hb : w = b+s-2*(m+k)+j)
    (r : 2*(m+k)-a-j ≤ 3*s+2*w)
    (first : m+k+1 ≤ b+j)
    (chord : 3*d ≤ k+j+w+s+2*a+2*z) :
    292*demand a k m j b s ≤ budget a k d L U V := by
  obtain ⟨ha,hk,hp,hd,hd',hz,hl,hy,ht,main,paid,live,seen,few,total⟩ := h
  unfold demand budget
  by_cases one : k = 1
  · rw [ite_eq_left one] at main
    rcases eq_or_lt_of_le hl with h|h
    · rw [ite_eq_left h.symm]
      linarith
    rw [ite_eq_right h.ne']
    have : 2 ≤ L := by omega
    linarith
  have k₂ : 2 ≤ k := by omega
  rw [ite_eq_right one] at main
  by_cases single : L = 1
  swap
  · rw [ite_eq_right single]
    have : 2 ≤ L := by omega
    linarith
  rw [ite_eq_left single]
  rcases (show a = 0 ∨ 1 ≤ a by omega) with az|apos
  · rcases (show k ≤ 4 ∨ 5 ≤ k by omega) with k4|k5
    · rcases (show b ≤ 4 ∨ 5 ≤ b by omega) with b4|b5
      · rcases (show k ≤ 3 ∨ 4 ≤ k by omega) with k3|k4'
        · rcases (show b ≤ 3 ∨ 4 ≤ b by omega) with b3|b4'
          · rcases (show k ≤ 2 ∨ 3 ≤ k by omega) with k2|k3' <;> linarith
          linarith
        linarith
      linarith
    linarith
  rcases (show k ≤ 5 ∨ 6 ≤ k by omega) with k5|k6
  · rcases (show b ≤ 6 ∨ 7 ≤ b by omega) with b6|b7
    · rcases (show k ≤ 4 ∨ 5 ≤ k by omega) with k4|k5' <;> linarith
    linarith
  linarith

end Reservations.Bands.Region.Schedule.DensityTest
#print axioms Reservations.Bands.Region.Schedule.DensityTest.sparse
