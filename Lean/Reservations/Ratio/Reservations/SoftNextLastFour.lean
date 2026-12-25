import Reservations.SoftNextLarge

/-! # A single narrow numerical case remains for four terminals -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}

theorem one_class_bounds {m z F b s L Q d : ℕ} (h : LiveData 4 m 1 1 z F b s L Q)
    (mark : 1 ≤ m) (hm : m ≤ 2)
    (test : HeightTest 4 m 1 1 z F L Q)
    (joint : F+d+s ≤ z+6) (many : 1 ≤ z → 2 ≤ d) :
    m = 1 ∧ z = 1 ∧ F = 5 ∧ s = 0 ∧ L = 1 := by
  have tr := h.middle
  have su := h.support
  have ch := h.charged
  have co := h.contact
  have ra := h.rank
  have hi := h.high
  have lv := h.live
  have t := h.trial
  unfold shiftedMarks at tr hi t
  unfold HeightTest at test
  have pos : 1 ≤ z := by omega
  have d2 := many pos
  rcases test with test|test <;> omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem four_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (four : (q.terminals J).card = 4)
    (h : 0 < P.localGap A G J) :
    (q.marked J).card = 1 ∧ q.cycles J = 1 ∧ P.failures J = 5 ∧
      P.terminalCount J = 0 ∧ liveCount B J = 1 := by
  have one := P.single_of_pos A G hx hq hs hf hsat hp hj hi h
  have hk : (q.heavyClasses (B.heavy J) J).card = 1 := by
    have := one.1
    omega
  have small : (q.marked J).card ≤ 2 := by
    by_contra! big
    exact h.not_ge (P.three_four_paid A G hx hq hs hf hsat hp hj hi four big)
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have rel := r.prior.shape.support.shape.focused.rel
  have data := r.data
  have test := P.height_of_pos A G hx hq hs hf hsat rel (by omega) h
  have joint := P.large_joint_count A hx hq rel
  unfold liveData at data
  rw [four,hi,hk] at data test joint
  apply one_class_bounds data one.2.2 small test joint
  intro hz
  have hb := (mem_filter.mp hj).1
  have hh := B.basis _ hb
  have ht := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  have := q.completion_count hj hh ht keep
  have := q.rank_excess rel hh ht keep
  exact two_noniso_of_three_strings rel hi four one.2.2 (by omega)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.four_of_pos
