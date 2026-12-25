import Reservations.SoftNextSixBounds

/-! # Six marked terminals are necessary for a gap with one isolate -/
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
namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem six_marked_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (h : 0 < P.localGap A G J) :
    (q.terminals J).card = 6 ∧ (q.heavyClasses (B.heavy J) J).card = 2 ∧
    (q.marked J).card = 6 ∧ 1 ≤ q.cycles J ∧ q.cycles J ≤ 2 ∧
    P.failures J + P.terminalCount J = q.cycles J + 7 ∧ P.terminalCount J ≤ 1 ∧
    liveCount B J = 1 + P.terminalCount J ∧ chargedCount B J = liveCount B J ∧
    (P.terminalCount J = 0 → q.cycles J = 1) := by
  obtain ⟨six,hk,_⟩ := P.six_only_of_pos A G hx hq hs hf hsat hp hj hi h
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have rel := r.prior.shape.support.shape.focused.rel
  have data := r.data
  have test := P.height_of_pos A G hx hq hs hf hsat rel (by omega) h
  have joint := P.terminal_joint_simple A hx hq rel
  have direct := P.direct_joint A hx hq rel (card_pos.mp (by omega))
  unfold liveData at data
  rw [six,hi,hk] at data test direct joint
  exact ⟨six,hk,six_limits data
    ((q.circuit J).live_zero rel (B.basis _ (mem_filter.mp hj).1)) test direct joint⟩

theorem single_unmarked_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (miss : ¬ q.terminals J ⊆ q.marked J) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  obtain ⟨six,_,marks,_⟩ := P.six_marked_of_pos A G hx hq hs hf hsat hp hj hi h
  exact miss (eq_of_subset_of_card_le (q.mark_terminal_base _) (by omega)).ge

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.single_unmarked_paid
#print axioms Reservations.Bands.Region.Schedule.PriceRun.six_marked_of_pos
