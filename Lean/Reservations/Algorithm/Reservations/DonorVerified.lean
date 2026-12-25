import Reservations.DonorAbsentProof
import Reservations.DonorPresentProof
import Reservations.DonorMiddle
import Reservations.DonorSharedBits

/-! # Both §13 columns, checked against the 177 and 181 records -/
namespace Reservations.DonorTickets

def checkedColumns : Charts where
  ports := fun b => if b then Present.ports else Absent.ports
  records := fun b => if b then Present.raw else Absent.raw
  checked := by
    intro b
    cases b
    · exact Absent.verified
    · exact Present.verified
  sep := by
    intro b
    cases b
    · exact Absent.allRows.unique
    · exact Present.allRows.unique

theorem checked_four {J : Type} {adjacent : J → J → Prop} {mass : J → J → ℝ}
    {room : J → ℕ → ℝ} (A : Reading checkedColumns adjacent mass room)
    (sym : ∀ {i j}, adjacent i j → adjacent j i)
    {i j k l : J} {w t s u : ℕ}
    (e : adjacent i j) (f : adjacent j k) (g : adjacent k l)
    (ne : i ≠ k) (ne' : j ≠ l) (hw : 1 ≤ w ∧ w ≤ 2)
    (ht : 1 ≤ t ∧ t ≤ 2) (hs : 1 ≤ s ∧ s ≤ 2) (hu : 1 ≤ u ∧ u ≤ 2) :
    (w:ℝ)*t*mass i j/2 + (t:ℝ)*s*mass j k/2 + (s:ℝ)*u*mass k l/2 ≤
    room i w + room j t + room k s + room l u :=
  A.four sym e f g ne ne' hw ht hs hu

end Reservations.DonorTickets
#print axioms Reservations.DonorTickets.checkedColumns
#print axioms Reservations.DonorTickets.checked_four
