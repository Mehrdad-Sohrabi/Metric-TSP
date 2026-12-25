import Reservations.SoftTodayCounts
import Reservations.SoftTodayLimit
import Reservations.PathTodayProfiles

/-!
# The connected price remainder has three terminals and two marks

The number of successful terminal links in a spanning heavy tree is at
least the number of terminals of degree at least three. At a marked
terminal the degree is odd, so a single such terminal cannot occur.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 5100000
set_option maxRecDepth 9500

def ThreeMarkedRemainder (t m z F h : ℕ) :=
  t = 3 ∧ m = 2 ∧
    ((z = 1 ∧ F = 3 ∧ h = 2) ∨
      (z = 2 ∧ 3 ≤ F ∧ F ≤ 4 ∧ (F = 4 → h = 2)) ∨
      (z = 3 ∧ F = 5 ∧ h = 2))

theorem three_after_tips {t m z F h : ℕ} (hc : ConnectedRemainder t m z F)
    (small : t ≤ 4) (hm : m ≤ h) (many : 2 ≤ h) (hf : F+h ≤ z+2*(t-1))
    (hl : t = 4 → m = 4 → z = 3 → 6 ≤ F)
    (hs : ¬ ShiftedTest t m 0 1 z F (z+2*(t-1))) :
    ThreeMarkedRemainder t m z F h := by
  unfold ConnectedRemainder at hc
  unfold ShiftedTest shiftedMarks at hs
  unfold ThreeMarkedRemainder
  rcases (by omega : t = 3 ∨ t = 4) with rfl|rfl
  · omega
  rcases (by omega : m = 3 ∨ m = 4) with rfl|rfl <;> omega

namespace PriceRun
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

include A in
theorem PriceRemainder.marked_three (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : P.PriceRemainder J) (hi : (q.isolates J).card = 0)
    (hk : (q.heavyClasses (B.heavy J) J).card = 1) :
    ThreeMarkedRemainder (q.terminals J).card (q.marked J).card (q.cycles J) (P.failures J)
      (q.largeEnds J).card := by
  have hj := h.shape.focused.rel
  have hc := h.connected hi hk
  have eq := P.connected_portion A hj hi hk
  have hb := (mem_filter.mp hj.1).1
  have ht := q.portion_forest A.tree hb
  rw [eq] at ht
  obtain ⟨hd,hf⟩ := P.connected_dense_count A hx hq hj hi hk
  have hf' : P.failures J + (q.largeEnds J).card ≤ P.dense J := by
    rw [failures,dense,eq]
    exact largeEnd_successes hj.1 (B.basis _ hb) ht (q.relevant_two hj)
  have hm := h.noMiddle
  have hs := h.outside
  rw [middleProfile,hi,hk,hd] at hm
  rw [shiftedProfile,hi,hk,hd] at hs
  rw [hd] at hf hf'
  exact three_after_tips hc (few_connected hc hf hm hs) (card_le_card (q.mark_large _))
    (two_large_ends hj.1 (card_pos.mp hc.bounds.1)) hf' (h.last hi hk).2.2 hs

theorem connected_marked_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel) (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 1)
    (out : ¬ ThreeMarkedRemainder (q.terminals J).card (q.marked J).card (q.cycles J)
      (P.failures J) (q.largeEnds J).card) : P.localGap A G J ≤ 0 := by
  by_contra! h
  exact out (PriceRemainder.marked_three P A hx hq
    (P.priceRemainder_of_pos A G hx hq hs hf hsat hp hj h) hi hk)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.connected_marked_paid
