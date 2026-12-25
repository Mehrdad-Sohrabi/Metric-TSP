import Reservations.CloudRatioSparse
import Reservations.CloudRatioDense
import Reservations.CloudRatioProfile
import Reservations.CloudLayerDense
import Reservations.PathAdvancePairLayer

/-! # All mark layers in a block with a heavy cycle

The layer charge is uniform in the threshold. Marked isolated vertices
are charged at 1.25 and all other marks at 1.185. The remaining 0.065
is the separate end allowance. -/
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

def layerBudget :=
  budget (q.spare (B.heavy J) J) (q.heavyClasses (B.heavy J) J).card
    (P.discounted J).card (liveCount B J) N.exceptionBalance N.visibleBalance

theorem cycle_layer (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : S.Ordinary) (ht : 3 ≤ (q.twoTerminals J).card)
    (hp : 2 ≤ (q.isolates J).card) (hz : 1 ≤ q.cycles J)
    {D : Labels q.final.card} (g : q.Assignments J D)
    (o : q.Orientation (B.heavy J) J) (w : ℝ) :
    1.185*count (q.marked J) (q.height J) w ≤
      0.856*rank (B.heavy J) (o.edges w) + 1.140*rank (B.heavy J ∪ D) (o.edges w) +
      (P.layerBudget N:ℝ)/292000 +
      (-0.065)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  obtain ⟨prof,bound⟩ := P.densityProfile N hs ht hp hz
  have hj := N.path.rel
  have hh := N.path.base
  have ex := bound w
  have level : 292*demand (q.spare (B.heavy J) J) (q.heavyClasses (B.heavy J) J).card
      (q.countedIsolates J w).card (q.uncountedHeavy J w).card (o.rB w) (o.rS D w) ≤
      P.layerBudget N := by
    by_cases hu : 2 ≤ (q.uncounted J w).card
    · have r := o.R1 g hj.1 hh hu (o.imageOK hj.1 hh g w)
      exact DensityTest.sparse prof (by omega) (by omega) r.1
        (componentRank_nonneg (q.indexed_mono subset_union_left) J) ex rfl r.2
        (o.first_extra g hj hh hu) (P.basis_discount_rank hx hq hs N.path o g hu)
    have few : (q.uncounted J w).card ≤ 1 := by omega
    obtain ⟨hb,hD,_⟩ := o.ranks_one g hj.1 hh few
    have total := q.uncounted_total hj.1 hh w
    have sub := card_le_card (show q.uncountedHeavy J w ⊆ q.uncounted J w from sdiff_subset)
    exact DensityTest.dense_bound prof (by omega) (by omega : ((q.uncountedHeavy J w).card:ℤ) ≤
      (q.uncounted J w).card) (by omega) hb (by omega) ex
  have price := (Int.cast_le (R:=ℝ)).mpr level
  rw [o.rB_eq hj.1 hh w,o.rS_eq g hj.1 hh w,counted_isolated_layer,
    q.counted_total hj.1 hh w]
  unfold demand at price
  push_cast at price ⊢
  linarith only [price]

theorem cycle_forest (C : N.TracePlan) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : S.Ordinary) (ht : 3 ≤ (q.twoTerminals J).card)
    (hp : 2 ≤ (q.isolates J).card) (hz : 1 ≤ q.cycles J) :
    (∑ W ∈ q.isolates J, (C.combined W + C.rescuedFee W)) + q.allMarks J ≤
      B.completionCap J + q.directBudget J + (P.layerBudget N:ℝ)/1000000 +
      0.065*q.endHeight J := by
  have h := C.rebate_forest hx hq 1.185 (-0.065) ((P.layerBudget N:ℝ)/292000)
    (fun _ g o w => P.cycle_layer N hx hq hs ht hp hz g o w)
  have hn : 0 ≤ P.layerBudget N := budget_nn (P.densityProfile N hs ht hp hz).1
  have h' : (0:ℝ) ≤ P.layerBudget N := by exact_mod_cast hn
  norm_num [Column.ell] at h
  linarith only [h,h']

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.cycle_forest
