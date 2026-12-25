import Reservations.DonorWordCheck
import Reservations.DonorWordAbsentProof
import Reservations.DonorWordPresentProof

/-! # Realizing the two score tables of §13

This kernel certificate verifies the 24 displayed upper bounds for
two through four owners on any sequence of compatible records. The
input needed from a physical instance is local: its record, which
incidence is used, the vertex price and the single-edge count.
-/
namespace Reservations.DonorTickets.Score

def actual : Table where
  sides b := if b then Present.sides else Absent.sides
  same := by
    intro b
    cases b
    · exact Absent.projection
    · exact Present.projection
  borders := by
    intro b
    cases b
    · exact Absent.borders
    · exact Present.borders
  inside := by
    intro b
    cases b
    · exact Absent.inside
    · exact Present.inside

/-- The same twelve entries as in the combined table in PrimaryLocalWords. -/
def ceiling (k w : ℕ) := max (limit false k w) (limit true k w)

theorem under (I : Bool) (k w : ℕ) :
    (limit I k w : ℝ) ≤ (ceiling k w : ℝ) := by
  rw [ceiling,Nat.cast_le]
  cases I
  · exact le_max_left .. 
  · exact le_max_right ..

theorem capacity (I : Bool) (k w : ℕ) : limit I k w ≤ 2112*w := by
  unfold limit
  split <;> omega

theorem tight : limit false 4 6 = 2112*6 := by decide +kernel

theorem lengths :
    (checkedColumns.records false).length = 177 ∧ (checkedColumns.records true).length = 181 ∧
    (actual.sides false).length = 213 ∧ (actual.sides true).length = 197 := by
  refine ⟨Absent.dimensions.1,Present.dimensions.1,?_,?_⟩
  · rw [←List.length_map (f:=Side.port),actual.same]
    exact Absent.dimensions.2
  · rw [←List.length_map (f:=Side.port),actual.same]
    exact Present.dimensions.2

end Reservations.DonorTickets.Score
#print axioms Reservations.DonorTickets.Score.actual
#print axioms Reservations.DonorTickets.Score.lengths
