import Reservations.PathContactFlags

/-!
# Bounds on all parameters except actual interior failures
The number of terminals, the number of isolates and the cycle rank of
an unpaid block are bounded in terms of a single count. This count is
zero when every string has only one ordinary vertex.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem residual_parameters {t m p k z F D b : ℕ} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (hm : m ≤ t) (hf : F ≤ D) (hd : D = z+2*(t-p-2*k+k)+b)
    (ht : ¬ TrialTest t m p k z F D) :
    p ≤ 6+2*b ∧ t ≤ 21+7*b ∧ z ≤ 28+7*b ∧ (m = 0 → t ≤ 6+2*b) := by
  have hn : ¬ (102201*b + 137816*contactMarks t m p k + 237424 ≤
      20286*m + 51520*p + 142366*(t-p-2*k) + 150264*(k-1) + 67298*(D-F)) :=
    fun h => ht (trial_any_cycles hk hf hd h)
  unfold TrialTest contactMarks at ht
  unfold contactMarks at hn
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  intro h
  omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree)
include A

theorem outside_profile (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h : ¬ P.contactProfile J) :
    (q.isolates J).card ≤ 6+2*P.innerFailures J ∧
      (q.terminals J).card ≤ 21+7*P.innerFailures J ∧
      q.cycles J ≤ 28+7*P.innerFailures J ∧
      ((q.marked J).card = 0 → (q.terminals J).card ≤ 6+2*P.innerFailures J) := by
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 (B.basis _ (mem_filter.mp hj.1).1) (q.relevant_two hj)
  have hm := card_le_card (q.mark_terminal_base J)
  exact residual_parameters hk (by omega) hm (P.fails_le_dense J) (P.dense_eq hx hq hj A)
    (fun h' => h (.inr (.inr h')))

theorem short_strings (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h : ¬ P.contactProfile J) (hs : (J ∩ q.ordinary).card = (q.strings J).card) :
    (q.isolates J).card ≤ 6 ∧ (q.terminals J).card ≤ 21 ∧ q.cycles J ≤ 28 ∧
      ((q.marked J).card = 0 → (q.terminals J).card ≤ 6) := by
  have hi := P.inner_le_length hx hq hj
  have hb := P.outside_profile A hx hq hj h
  rw [show P.innerFailures J = 0 by omega] at hb
  simpa only [mul_zero,add_zero] using hb

theorem isolate_profile (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hp : 7 + 2*P.innerFailures J ≤ (q.isolates J).card) : P.contactProfile J := by
  by_contra h
  have := P.outside_profile A hx hq hj h
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.outside_profile
