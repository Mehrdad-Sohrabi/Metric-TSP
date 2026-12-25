import Reservations.PathRetainedProfile
import Reservations.PathFocused

/-!
# Restrictions in terms of the number of interior links
No term accounting for the number of skipped strings is lost when
the heavy forest is valued by its actual incidences.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 5500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem length_limit {t m p k z F N e : ℕ} (ht : 3 ≤ t) (hm : m ≤ t)
    (ha : m = t → t%2 = 0 ∧ 2*z ≤ t+2)
    (hp : p+2*k ≤ t) (hk : 1 ≤ k)
    (hn : N = (t-p-2*k)+k+z+e) (hf : F ≤ z+2*((t-p-2*k)+k)+e)
    (hl : ¬LowTest t m p k z F) (hv : ¬ RetainedTest t m p k z F N) :
    t ≤ 8+3*e ∧ p ≤ 4+3*e ∧ z ≤ 5+3*e := by
  unfold LowTest RetainedTest contactMarks at *
  by_cases he : m = t
  · obtain ⟨ht,hz⟩ := ha he
    have ht' : t ≤ 9+2*e := by omega
    have hp' : p ≤ 5+2*e := by omega
    have hq : p = 5 → e > 0 := by
      by_cases hs : t ≤ 7 <;> omega
    refine ⟨?_,?_,?_⟩ <;> omega
  refine ⟨?_,?_,?_⟩ <;> omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.length_limit
