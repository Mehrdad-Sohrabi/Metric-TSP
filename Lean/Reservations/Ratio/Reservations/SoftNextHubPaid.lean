import Reservations.SoftNextHubTrials
import Reservations.SoftNextOne

/-! # The remaining single-isolate comparisons require more failed tests than skipped strings -/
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

theorem rank_short {t m k z F b s L Q : ℕ} (h : LiveData t m 1 k z F b s L Q)
    (small : t=4 ∧ k=1 ∨ (t=5 ∨ t=6) ∧ k=2) : z < F := by
  have mid := h.middle
  have max := h.marks
  have count := h.rank
  have paid := h.charged
  unfold shiftedMarks at mid
  rcases small with ⟨rfl,rfl⟩|⟨h',rfl⟩
  · omega
  rcases h' with rfl|rfl <;> omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem single_missed (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (h : 0 < P.localGap A G J) :
    q.cycles J < P.failures J := by
  have data := (P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h).data
  unfold liveData at data
  rw [hi] at data
  exact rank_short data (P.single_of_pos A G hx hq hs hf hsat hp hj hi h).1

theorem central_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) {X} (g : q.CentralBlock J X) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  have hb := (mem_filter.mp hj).1
  exact (P.single_missed A G hx hq hs hf hsat hp hj hi h).not_ge
    (g.failures_le (B.basis _ hb) (q.portion_forest A.tree hb)
      (B.fixed_on A.extendsFixed hb) (P.order.priority hx hq J hb))

theorem marked_four_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (four : (q.terminals J).card = 4)
    (all : (q.marked J).card = 4) : P.localGap A G J ≤ 0 := by
  by_contra! h
  have hr := (P.openPrice_of_pos A G hx hq hs hf hsat hp hj h).support.shape.focused.rel
  obtain ⟨X,hx'⟩ := card_pos.mp (show 0 < (q.isolates J).card by omega)
  exact h.not_ge (P.central_paid A G hx hq hs hf hsat hp hj hi
    (central_of_four hr four (eq_of_subset_of_card_le (q.mark_terminal_base J)
      (by omega)).ge hx'))

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.single_missed
#print axioms Reservations.Bands.Region.Schedule.PriceRun.marked_four_paid
