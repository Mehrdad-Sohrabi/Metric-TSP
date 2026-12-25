import Reservations.SweepPrice
import Reservations.OnFlows

/-!
# Building `Diagram.OnFlows` from unit prices and one scalar inequality

The `pay` field of `OnFlows` asks, for every laminar packing, for a corrected
cover within `J·tab.value z`. The corrected sweep with no advance purchases is
such a cover once its price bound from `sweep_price_bound` is below that
amount. This constructor needs, besides the diagram data, the virtual-tree
properties, a unit price for each original tail cell and for each node and
wall cell, and the resulting scalar inequality, uniformly over all rows.
-/
noncomputable section
namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

section Cap
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V}

theorem volumeCap_nonneg {x : Edge n → ℝ} (hx : x ∈ subtourLP n) (r : Fin n)
    {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) {U : Finset (Cities n)} (hU : U.Nonempty)
    (hl : Fin.last n ∉ U) :
    0 ≤ PrimaryFlow.Program.volumeCap x r z U := by
  have cut := (split_feasible hx r).2.2 U hU (fun h => hl (h ▸ mem_univ _))
  have he : Retention.eta z < 2 := by rw [Retention.threshold]; linarith [hz.2]
  unfold PrimaryFlow.Program.volumeCap
  exact le_min (by linarith) (div_nonneg (le_max_left _ _) (by linarith))

/-- The node and wall cell of every row with a wall of size one. -/
def allWallKeys (H : Cells (Cities n) V) (S : ∀ q, Finset (Test (V q))) [Fintype P] :
    Finset (P × Finset (Cities n)) :=
  (univ.filter fun r : Rows S => r.snd.val.wallSize = 1).image
    fun r => (r.fst,outer H r \ inner H r)

end Cap

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}

/-- `OnFlows` from the diagram data, the virtual-tree properties, unit prices for
restorations and supplementary columns, and the scalar price inequality. -/
theorem OnFlows.of_prices {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype C] [Fintype P] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))}
    (ok : D.Admissible) (lam : D.Nested)
    (size : a.count + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least) (off : ∀ i, ¬(a.least i).IsDiag)
    (tree : Original F.buy a.least Set.univ)
    (pool : PrimaryFlow F x c a.s) (est : D.ProjAt c) (vir : D.Virtual)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, 0 < pool.weight l → costs F c (pool.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows S, r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      costs F c (pool.least D all r) ≤ wall (r.fst,outer H r \ inner H r))
    (final : (Column.J:ℝ)*pool.loss a.ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails D, unit U * PrimaryFlow.Program.volumeCap x F.root z U) +
      (∑ k ∈ allWallKeys H S, wall k * PrimaryFlow.Program.volumeCap x F.root z k.2) ≤
      (Column.J:ℝ)*tab.value z) :
    OnFlows a tab z := by
  refine .diagram D ok lam size all good off tree pool ?_ est
  intro _ y _ la
  refine ⟨pool.sweep D all y hx hz 0 le_rfl,?_⟩
  have h := pool.sweep_price_bound all vir lam hx hz la 0 le_rfl a.ledger.m unit unn price
    wall wnn (fun r _ one large => supply r one large)
  have sub : PrimaryFlow.wallKeys H S y ⊆ allWallKeys H S := by
    intro k hk
    unfold PrimaryFlow.wallKeys at hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2.2⟩,rfl⟩
  have mono : (∑ k ∈ PrimaryFlow.wallKeys H S y,
      wall k * PrimaryFlow.Program.volumeCap x F.root z k.2) ≤
      ∑ k ∈ allWallKeys H S, wall k * PrimaryFlow.Program.volumeCap x F.root z k.2 := by
    refine sum_le_sum_of_subset_of_nonneg sub fun k hk _ => ?_
    unfold allWallKeys at hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    obtain ⟨ne,last⟩ := PrimaryFlow.wall_cell D (mem_filter.mp hr).2
    exact mul_nonneg (wnn _) (volumeCap_nonneg hx F.root hz ne last)
  have zero : costs F c ⬝ᵥ (0 : C → ℝ) = 0 := dotProduct_zero _
  rw [zero,add_zero] at h
  linarith only [h,mono,final]

end Reservations.Purchase.Offer.Diagram
