import Reservations.SoftNextPairsWithIsolates

/-! # Five terminals with one isolate force equality in the failure count -/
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

theorem five_limits {m z F b s L Q : ℕ} (D : LiveData 5 m 1 2 z F b s L Q)
    (max : m ≤ 4) (test : HeightTest 5 m 1 2 z F L Q)
    (joint : F+s ≤ z+6) :
    z = 0 ∧ 2 ≤ m ∧ F+s = 6 ∧ (s = 0 ∨ s = 1 ∧ m = 4) := by
  have tr := D.trial
  have ch := D.large
  have su := D.support
  have ra := D.rank
  have lv := D.live
  unfold shiftedMarks at tr
  unfold HeightTest at test
  rcases test with test|test <;> omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem five_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (five : (q.terminals J).card = 5)
    (h : 0 < P.localGap A G J) :
    q.cycles J = 0 ∧ 2 ≤ (q.marked J).card ∧ P.failures J + P.terminalCount J = 6 ∧
      (P.terminalCount J = 0 ∨ P.terminalCount J = 1 ∧ (q.marked J).card = 4) := by
  have hk := (P.single_pair_of_pos A G hx hq hs hf hsat hp hj hi h).2.1
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have rel := r.prior.shape.support.shape.focused.rel
  have data := r.data
  have test := P.height_of_pos A G hx hq hs hf hsat rel (by omega) h
  have joint := P.pair_joint A hx hq rel (by omega) (by omega)
  have odd := q.odd_mark_bound (mem_filter.mp hj).1 (by omega)
  unfold liveData at data
  rw [five,hi,hk] at data test
  rw [hi,hk] at joint
  exact five_limits data (by omega) test joint

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.five_of_pos
