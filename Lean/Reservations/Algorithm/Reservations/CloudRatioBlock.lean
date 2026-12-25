import Reservations.CloudRatioLayer
import Reservations.CloudRatioLedger
import Reservations.CloudRatioScale

/-! # The local fee bound in the case of a positive surplus -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
open DensityTest
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}
namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

include N in
theorem cycle_block_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (ht : 3 ≤ (q.twoTerminals J).card)
    (many : 2 ≤ (q.isolates J).card) (hz : 1 ≤ q.cycles J) :
    P.localGap A G J ≤ q.regionalExtra J := by
  obtain ⟨C⟩ := N.has_trace
  have jt := N.path.rel
  have fee := P.cycle_trace_net A G N C hx hq hsat
  have forest := P.cycle_forest N C hx hq hs ht many hz
  rw [sum_add_distrib] at forest
  have bonus := P.effective_end N C hx hq ht
  have iso : 0 ≤ ∑ U ∈ q.isolates J, unitVa x U :=
    sum_nonneg fun _ hu => q.unitVa_nn_at hx
      (q.blocks.sub _ (mem_filter.mp jt.1).1 (mem_sdiff.mp (mem_filter.mp hu).1).1)
  have count : ((q.twoTerminals J).card:ℝ) =
      (q.spare (B.heavy J) J:ℝ) + 2*((q.heavyClasses (B.heavy J) J).card:ℝ) := by
    rw [twoTerminals,card_sdiff_of_subset
      (show q.isolates J ⊆ q.terminals J from filter_subset _ _)]
    have h := q.classes_bound jt.1 N.path.base (q.relevant_two jt)
    exact_mod_cast (show (((q.terminals J).card - (q.isolates J).card:ℕ):ℤ) =
      q.spare (B.heavy J) J + 2*(q.heavyClasses (B.heavy J) J).card by unfold spare; omega)
  have cost := scaled_cost (P.densityProfile N hs ht many hz).1
    (e:=∑ U ∈ N.owners, ((N.exceptional U).card:ℝ)) (v:=N.visibleStops.card)
    (f:=Column.f) (t:=Paths.Global.T)
    (by unfold BranchBatch.exceptionBalance; push_cast; rfl)
    (by unfold BranchBatch.visibleBalance; push_cast; rfl)
    (by norm_num [Column.f,Column.v,Column.zeta,Column.mu,Column.rho])
    (by norm_num [Paths.Global.T,Paths.Price.T,Column.f,Column.v,Column.zeta,Column.mu,Column.rho])
  rw [BranchBatch.exactStop,count] at fee
  unfold layerBudget at forest
  simp only [Int.cast_natCast,show ((liveCount B J:ℤ) = 1) ↔ liveCount B J = 1 by omega] at cost
  linarith only [fee,forest,cost,bonus,iso]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.cycle_block_paid
