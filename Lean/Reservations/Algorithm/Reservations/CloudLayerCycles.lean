import Reservations.CloudLayerSharp
import Reservations.CloudAcyclicRank
import Reservations.PathAdvanceEndAccounts

/-!
# Recovering the discount inside the two-rank integral

Charge 0.1325 of the second rank to the discount count and 0.1515
to the second R1 inequality. The result absorbs the entire discount
in the comparison ledger while retaining a payment per marked isolate.
The argument allows arbitrary cycles in the heavy pool.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H S T : Labels q.final.card} {B : q.BlockTrees}

private theorem sparse_uncounted (sparse : (q.marked J).card + 2 ≤ (q.terminals J).card)
    (w : ℝ) : 2 ≤ (q.uncounted J w).card := by
  have diff := card_sdiff_add_card_eq_card (q.counted_sub J w)
  have lim := card_le_card (show q.counted J w ⊆ q.marked J from filter_subset _ _)
  unfold uncounted
  omega

theorem counted_isolated_layer (q : Schedule R R.children) (J : Finset (Piece n)) (w : ℝ) :
    count (q.isolates J ∩ q.marked J) (q.height J) w =
      ((q.countedIsolates J w).card:ℝ) := by
  have eq : ((q.isolates J ∩ q.marked J).filter fun W => w ≤ q.height J W) =
      q.countedIsolates J w := by
    ext W
    simp only [mem_filter,mem_inter,countedIsolates,counted,and_assoc]
  rw [Paths.Graphic.count,eq]

namespace PriceRun
variable {D : q.PriceSeed} (P : PriceRun D B)

theorem discount_layer_many (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (b : q.BranchForest (B.heavy J) T J)
    (g : q.Assignments J S) (o : q.Orientation (B.heavy J) J) {w : ℝ}
    (hu : 2 ≤ (q.uncounted J w).card) :
    1.039*count (q.marked J) (q.height J) w ≤
    0.856*rank (B.heavy J) (o.edges w) + 1.140*rank (B.heavy J ∪ S) (o.edges w) +
      (1.3545*(q.spare (B.heavy J) J:ℝ) + 0.3975*((q.heavyClasses (B.heavy J) J).card:ℝ) -
        0.3975*((P.discounted J).card:ℝ) + 0.265*(q.cycles J:ℝ)) +
      (-0.774)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  have r := o.R1 g b.rel.1 b.base hu (o.imageOK b.rel.1 b.base g w)
  have chord := P.basis_discount_rank hx hq hs b o g hu
  dsimp only [Orientation.surplus] at r chord
  have first := (Int.cast_le (R:=ℝ)).mpr r.1
  have second := (Int.cast_le (R:=ℝ)).mpr r.2
  have discounts := (Int.cast_le (R:=ℝ)).mpr chord
  rw [o.rB_eq b.rel.1 b.base w,o.rS_eq g b.rel.1 b.base w,counted_isolated_layer,
    q.counted_total b.rel.1 b.base w]
  push_cast at first second discounts ⊢
  linarith only [first,second,discounts]

theorem discount_forest {M : q.BranchBatch (B.heavy J) T J} (C : M.TracePlan)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (sparse : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    (∑ W ∈ q.isolates J, (C.combined W + C.rescuedFee W)) + q.allMarks J +
      0.07938*((q.isolates J ∩ q.marked J).card:ℝ) + 0.116013*((P.discounted J).card:ℝ) ≤
    B.completionCap J + q.directBudget J + 0.39545*(q.spare (B.heavy J) J:ℝ) +
      0.11605*((q.heavyClasses (B.heavy J) J).card:ℝ) + 0.07737*(q.cycles J:ℝ) +
      0.211*q.endHeight J := by
  have h := C.rebate_forest hx hq 1.039 (-0.774) _
    (fun _ g o w => P.discount_layer_many hx hq hs M.path g o (sparse_uncounted sparse w))
  have hj := M.path.rel
  have nn : 0 ≤ (q.spare (B.heavy J) J:ℝ) := by
    exact_mod_cast q.spare_nn hj.1 M.path.base (q.relevant_two hj)
  norm_num [Column.ell] at h
  linarith only [h,nn,isolate_height hx hq hj,
    Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card,
    Nat.cast_nonneg (α:=ℝ) (P.discounted J).card,
    Nat.cast_nonneg (α:=ℝ) (q.heavyClasses (B.heavy J) J).card,
    Nat.cast_nonneg (α:=ℝ) (q.cycles J)]

end PriceRun

theorem Orientation.rebate_layer_many (o : q.Orientation H J)
    (g : q.Assignments J S) (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    {w : ℝ} (hu : 2 ≤ (q.uncounted J w).card) :
    0.95*count (q.marked J) (q.height J) w ≤
      0.856*rank H (o.edges w)+1.140*rank (H ∪ S) (o.edges w)+1.044*(q.spare H J:ℝ) +
      (-0.95)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  have r := o.R1 g hj.1 hh hu (o.imageOK hj.1 hh g w)
  have base : 0 ≤ o.rS S w := componentRank_nonneg (q.indexed_mono subset_union_left) J
  dsimp only [Orientation.surplus] at r
  have first := (Int.cast_le (R:=ℝ)).mpr r.1
  have second := (Int.cast_le (R:=ℝ)).mpr r.2
  have third := (Int.cast_le (R:=ℝ)).mpr base
  rw [o.rB_eq hj.1 hh w,o.rS_eq g hj.1 hh w,counted_isolated_layer,q.counted_total hj.1 hh w]
  push_cast at first second third ⊢
  linarith only [first,second,third]

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch (B.heavy J) T J} (C : M.TracePlan)

theorem rebate_end_forest (hx : x ∈ subtourLP n) (hq : q.Full)
    (sparse : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    (∑ W ∈ q.isolates J, (C.combined W + C.rescuedFee W)) + q.allMarks J +
      0.65*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) ≤
    B.completionCap J + q.directBudget J + 0.305*(q.spare (B.heavy J) J:ℝ) +
      0.3*q.endHeight J := by
  have hj := M.path.rel
  have hh := M.path.base
  have nn : 0 ≤ (q.spare (B.heavy J) J:ℝ) := by
    exact_mod_cast q.spare_nn hj.1 hh (q.relevant_two hj)
  have h := C.rebate_forest hx hq 0.95 (-0.95) (1.044*(q.spare (B.heavy J) J:ℝ)) (by
    intro S g o w
    have hu := sparse_uncounted sparse w
    exact o.rebate_layer_many g hj hh hu)
  norm_num [Column.ell] at h
  linarith only [h,nn]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.discount_forest
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.rebate_end_forest
