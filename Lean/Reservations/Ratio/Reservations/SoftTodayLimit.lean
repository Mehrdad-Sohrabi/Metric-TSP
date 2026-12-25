import Reservations.SoftTodayTips
import Reservations.PathContactFlags
import Reservations.PathTodayMiddle

/-!
# Size of an unpaid connected terminal configuration

The component of all terminals is spanned by the heavy forest whenever
there are no isolates and only one heavy class. Consequently its two
extreme terminals contribute two successes, except at unmarked ends.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4400000

theorem few_connected {t m z F : ℕ} (hh : ConnectedRemainder t m z F)
    (hf : F+2 ≤ z+2*(t-1)+(t-m))
    (mid : ¬ MiddleTest t m 0 1 z F (z+2*(t-1)))
    (shift : ¬ ShiftedTest t m 0 1 z F (z+2*(t-1))) :
    t ≤ 4 := by
  unfold ConnectedRemainder at hh
  by_contra! h
  have ht : t = 5 := by omega
  subst t
  have hm : m = 4 := by omega
  subst m
  unfold MiddleTest shiftedMarks at mid
  unfold ShiftedTest shiftedMarks at shift
  omega

namespace PriceRun
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree)

include A

theorem connected_portion (hj : q.relevant J) (hi : (q.isolates J).card = 0)
    (hk : (q.heavyClasses (B.heavy J) J).card = 1) :
    q.portion P.tree J = B.heavy J := by
  have hb := (mem_filter.mp hj.1).1
  have sub := B.fixed_on A.extendsFixed hb
  have hc := q.completion_count hj.1 (B.basis _ hb) (q.portion_forest A.tree hb) sub
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) sub

theorem connected_dense_count (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hi : (q.isolates J).card = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 1) :
    P.dense J = q.cycles J + 2*((q.terminals J).card-1) ∧ P.failures J + 2 ≤
      P.dense J + ((q.terminals J).card - (q.marked J).card) := by
  have hb := (mem_filter.mp hj.1).1
  have eq := P.connected_portion A hj hi hk
  have ht := q.portion_forest A.tree hb
  have he := P.inner_le_completions hj A
  have hf := P.dense_eq hx hq hj A
  have hn := q.relevant_two hj
  rw [eq,Finset.sdiff_self,card_empty] at he
  rw [eq] at ht
  refine ⟨by omega,?_⟩
  rw [failures,dense,eq,← card_sdiff_of_subset (q.mark_terminal_base J)]
  exact terminal_successes_with_exceptions hj.1 (B.basis _ hb) ht hn

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.connected_dense_count
