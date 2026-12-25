import Reservations.SoftTodayHeightData

/-!
# Section 6.7. Reducing blocks without isolated terminals to at most four terminal pairs

Use the integrated two-exit comparison on the actual discounted search. The same
terminal contacts are used by the height and trial bounds.
-/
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

def pairProfile (J) :=
  let k := (q.heavyClasses (B.heavy J) J).card
  (q.terminals J).card = 2*k ∧ PairShapes k (q.marked J).card (q.cycles J)
    (P.terminalCount J) (P.failures J)

theorem pairs_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 0) (h : 0 < P.localGap A G J) :
    P.pairProfile J := by
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have rel := r.prior.shape.support.shape.focused.rel
  have ht := r.prior.shape.support.shape.focused.pending.2.1
  have data := r.data
  have hgt := P.height_of_pos A G hx hq hs hf hsat rel ht h
  have joint := P.terminal_joint_simple A hx hq rel
  unfold liveData at data
  rw [hi] at hgt data joint
  apply data.pairs _ joint hgt
  intro hm
  by_contra hodd
  have := q.odd_mark_bound (mem_filter.mp hj).1 (by omega)
  omega

theorem nonpair_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 0) (reject : ¬ P.pairProfile J) : P.localGap A G J ≤ 0 :=
  le_of_not_gt fun h => reject (P.pairs_of_pos A G hx hq hs hf hsat hp hj hi h)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.nonpair_paid
