import Reservations.CloudLayerCycles
import Reservations.PathOneExit

/-!
# Recovering discounts when all or almost all terminals are marked

At a layer with at most one uncounted terminal the retained block
is connected, so the off-core correction vanishes. Applying the
component estimate directly then bounds the discounts. For blocks
with at least three isolates, the ordinary one-exit ranks cover all
of this price and still give a positive rebate at each marked isolate.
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

namespace PriceRun
variable {D : q.PriceSeed} (P : PriceRun D B)

theorem dense_discount_rank (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (b : q.BranchForest (B.heavy J) T J)
    (g : q.Assignments J S) (o : q.Orientation (B.heavy J) J) {w : ℝ}
    (hu : (q.uncounted J w).card ≤ 1) :
    3*((P.discounted J).card:ℤ) + 3 ≤ (q.isolates J).card +
      2*((q.heavyClasses (B.heavy J) J).card:ℤ) + 2*q.spare (B.heavy J) J +
      2*q.cycles J + 2*(q.uncountedHeavy J w).card := by
  have layer := g.layer b.rel.1 b.base o w
  have hA := retains_connected_one layer.core.connected layer.kept hu
  have hJU := layer.outside_one hu
  have total := o.pool_terminal_total hx hq b w
  have bound := P.basis_clusters hs b.rel b.first o w
  unfold Orientation.offCore Orientation.terminalCore at total
  rw [unabsorbed_all hA layer.sub hJU,card_empty] at total
  rw [clusters_all hA (hJU.mono sdiff_subset),card_singleton] at bound
  unfold spare at total ⊢
  omega

theorem dense_discount_layer (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (b : q.BranchForest (B.heavy J) T J) (hp : 3 ≤ (q.isolates J).card)
    (S : Labels q.final.card) (g : q.Assignments J S) (o : q.Orientation (B.heavy J) J) (w : ℝ) :
    1.039*count (q.marked J) (q.height J) w ≤
    0.856*rank (B.heavy J) (o.edges w) + 1.140*rank (B.heavy J ∪ S) (o.edges w) +
      (1.3545*(q.spare (B.heavy J) J:ℝ) + 0.3975*((q.heavyClasses (B.heavy J) J).card:ℝ) -
        0.3975*((P.discounted J).card:ℝ) + 0.265*(q.cycles J:ℝ)) +
      (-0.308)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  by_cases hu : 2 ≤ (q.uncounted J w).card
  · have h := P.discount_layer_many hx hq hs b g o hu
    have nn : 0 ≤ count (q.isolates J ∩ q.marked J) (q.height J) w := Nat.cast_nonneg _
    linarith only [h,nn]
  have few : (q.uncounted J w).card ≤ 1 := by omega
  have chord := P.dense_discount_rank hx hq hs b g o few
  have hj := b.rel
  have hh := b.base
  obtain ⟨hB,hS,_⟩ := o.ranks_one g hj.1 hh few
  have discounts := (Int.cast_le (R:=ℝ)).mpr chord
  have count_eq := congrArg (fun m : ℤ => (m:ℝ)) (q.uncounted_total hj.1 hh w)
  have hk := (Nat.cast_le (α:=ℝ)).mpr (q.classes_positive hj.2.1 (B.heavy J))
  have high := (Nat.cast_le (α:=ℝ)).mpr hp
  have ha := (Int.cast_le (R:=ℝ)).mpr (q.spare_nn hj.1 hh (q.relevant_two hj))
  rw [o.rB_eq hj.1 hh w,o.rS_eq g hj.1 hh w,counted_isolated_layer,
    q.counted_total hj.1 hh w,hB,hS]
  push_cast at discounts count_eq hk high ha ⊢
  linarith only [discounts,count_eq,hk,high,ha,
    Nat.cast_nonneg (α:=ℝ) (q.uncounted J w).card,
    Nat.cast_nonneg (α:=ℝ) (q.uncountedHeavy J w).card,
    Nat.cast_nonneg (α:=ℝ) (unabsorbed (q.indexed (B.heavy J ∪ S)) J (q.uncounted J w)).card]

theorem dense_discount_forest {M : q.BranchBatch (B.heavy J) T J} (C : M.TracePlan)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (hp : 3 ≤ (q.isolates J).card) :
    (∑ W ∈ q.isolates J, (C.combined W + C.rescuedFee W)) + q.allMarks J +
      0.01367*((q.isolates J ∩ q.marked J).card:ℝ) + 0.116013*((P.discounted J).card:ℝ) ≤
    B.completionCap J + q.directBudget J + 0.39545*(q.spare (B.heavy J) J:ℝ) +
      0.11605*((q.heavyClasses (B.heavy J) J).card:ℝ) + 0.07737*(q.cycles J:ℝ) +
      0.211*q.endHeight J := by
  have h := C.rebate_forest hx hq 1.039 (-0.308) _ (P.dense_discount_layer hx hq hs M.path hp)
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

theorem Orientation.dense_end_layer (o : q.Orientation H J)
    (g : q.Assignments J S) (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (hp : 3 ≤ (q.isolates J).card) (w : ℝ) :
    0.95*count (q.marked J) (q.height J) w ≤
      0.856*rank H (o.edges w)+1.140*rank (H ∪ S) (o.edges w)+1.044*(q.spare H J:ℝ) +
      (-0.412)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  by_cases hu : 2 ≤ (q.uncounted J w).card
  · have h := o.rebate_layer_many g hj hh hu
    have nn : 0 ≤ count (q.isolates J ∩ q.marked J) (q.height J) w := Nat.cast_nonneg _
    linarith only [h,nn]
  have few : (q.uncounted J w).card ≤ 1 := by omega
  obtain ⟨hB,hS,_⟩ := o.ranks_one g hj.1 hh few
  have count_eq := congrArg (fun m : ℤ => (m:ℝ)) (q.uncounted_total hj.1 hh w)
  have hk := (Nat.cast_le (α:=ℝ)).mpr (q.classes_positive hj.2.1 H)
  have high := (Nat.cast_le (α:=ℝ)).mpr hp
  have ha := (Int.cast_le (R:=ℝ)).mpr (q.spare_nn hj.1 hh (q.relevant_two hj))
  rw [o.rB_eq hj.1 hh w,o.rS_eq g hj.1 hh w,counted_isolated_layer,
    q.counted_total hj.1 hh w,hB,hS]
  push_cast at count_eq hk high ha ⊢
  linarith only [count_eq,hk,high,ha,
    Nat.cast_nonneg (α:=ℝ) (q.uncounted J w).card,
    Nat.cast_nonneg (α:=ℝ) (q.uncountedHeavy J w).card,
    Nat.cast_nonneg (α:=ℝ) (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J w)).card]

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch (B.heavy J) T J} (C : M.TracePlan)

theorem dense_end_forest (hx : x ∈ subtourLP n) (hq : q.Full) (hp : 3 ≤ (q.isolates J).card) :
    (∑ W ∈ q.isolates J, (C.combined W + C.rescuedFee W)) + q.allMarks J +
      0.112*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) ≤
    B.completionCap J + q.directBudget J + 0.305*(q.spare (B.heavy J) J:ℝ) +
      0.3*q.endHeight J := by
  have hj := M.path.rel
  have hh := M.path.base
  have nn : 0 ≤ (q.spare (B.heavy J) J:ℝ) := by
    exact_mod_cast q.spare_nn hj.1 hh (q.relevant_two hj)
  have h := C.rebate_forest hx hq 0.95 (-0.412) _
    (fun _ g o => o.dense_end_layer g hj hh hp)
  norm_num [Column.ell] at h
  linarith only [h,nn]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.dense_discount_forest
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.dense_end_forest
