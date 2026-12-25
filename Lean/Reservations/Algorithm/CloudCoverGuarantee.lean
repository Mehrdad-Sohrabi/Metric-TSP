import CloudCoverSupport
import Reservations.CloudRestoreRate

/-! The finite linear program must use the actual wall columns.
Expose the supporting prices from the limited restoration sweep
before projecting the data to an existential diagram. -/
noncomputable section

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical
open Paper.DirectedLP
set_option maxHeartbeats 3100000

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}


def ceiling (a : Grid.CommonLinks L K₀) (tab : Retention.Table) (z : ℝ) :=
  2*(Column.p:ℝ)*(1-Retention.eta z/2)⁻¹ +
    (Column.J:ℝ)*(2*a.ledger.F + tab.value z)

theorem support_advance {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hc : IsMetric c) (norm : lpCost c x = 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype C] [Fintype P] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))}
    (lam : D.Nested)
    (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least) 
    (pool : PrimaryFlow F x c a.s) (vir : D.Virtual)
    (v : C → ℝ) (vnn : 0 ≤ v)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (allowance : Finset (Cities n) → ℝ) (permitted : ∀ U, PrimaryFlow.Permitted D pool z U (allowance U))
    (price : ∀ l, 0 < pool.weight l → costs F c (pool.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows S, r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) +
        (incidence S (F.arcs H) F.target *ᵥ v) (.inl r) < 1 →
      costs F c (pool.least D all r) ≤ wall (r.fst,outer H r \ inner H r))
    (final : (Column.J:ℝ)*pool.loss a.ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails D, unit U * allowance U) +
      (∑ k ∈ allWallKeys H S, wall k * PrimaryFlow.Program.volumeCap x F.root z k.2) +
      costs F c ⬝ᵥ v ≤ (Column.J:ℝ)*tab.value z) :
    Supported F H S c (ceiling a tab z) := by
  refine PrimaryFlow.offer D (A:=pool) (B:=2*a.ledger.F+tab.value z) hc hx norm hz good all ?_
  intro y _ la
  refine ⟨pool.sweep D all y hx hz v vnn,PrimaryFlow.Restore.fixed (m:=a.ledger.m) (b:=tab.value z)
      (pool.sweep D all y hx hz v vnn) ?_⟩
  have h := pool.sweep_limited_advance all vir lam hx hz la v vnn a.ledger.m unit unn allowance permitted price
    wall wnn (fun r _ one large short => supply r one large short)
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
  exact h.trans ((add_le_add (add_le_add le_rfl mono) le_rfl).trans final)

theorem support_splits {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hc : IsMetric c) (norm : lpCost c x = 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {P C Aux : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype C] [Fintype Aux] [Fintype P] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))}
    (sps : Aux → Special D)
    (lam : D.Nested)
    (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least)
    (pool : PrimaryFlow F x c a.s)
    (uniq : ∀ j j', F.scope j = .extra → F.scope j' = .extra → F.edge j = F.edge j' →
      costs F c j = costs F c j')
    (vir : D.Virtual)
    (v : C ⊕ Aux → ℝ) (vnn : 0 ≤ v) (R : Set (Rows S))
    (covered : ∀ r ∈ R, 1 ≤ incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) +
      (incidence S ((F.withAux fun a => (sps a).col c).arcs H)
        (F.withAux fun a => (sps a).col c).target *ᵥ v) (.inl r))
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (allowance : Finset (Cities n) → ℝ) (permitted : ∀ U, PrimaryFlow.Permitted D pool z U (allowance U))
    (price : ∀ l, 0 < pool.weight l → costs F c (pool.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (cand : ∀ r : Rows S, r ∉ R → r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      ∃ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
          (F.withAux fun a => (sps a).col c).target (.inl r) j = 1 ∧
        costs (F.withAux fun a => (sps a).col c) c j ≤ wall (r.fst,outer H r \ inner H r))
    (final : (Column.J:ℝ)*pool.loss a.ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails D, unit U * allowance U) +
      (∑ k ∈ allWallKeys H S, wall k * PrimaryFlow.Program.volumeCap x F.root z k.2) +
      costs (F.withAux fun a => (sps a).col c) c ⬝ᵥ v ≤ (Column.J:ℝ)*tab.value z) :
    Supported (F.withAux (fun k => (sps k).col c)) H S c (ceiling a tab z) := by
  let aux := fun k => (sps k).col c
  refine support_advance (a:=a) (tab:=tab) hc norm hz (D.withAux F aux) (withAux_nested D lam)
    all (withAux_good F aux good (fun k => (sps k).good c)) (pool.withAux aux)
    (withAux_virtual D vir) v vnn unit unn allowance permitted
    (fun l hl => (PrimaryFlow.withAux_column_cost pool uniq hl).trans_le (price l hl))
    wall wnn ?_ final
  intro r one large short
  by_cases hR : r ∈ R
  · exact absurd (covered r hR) (not_le.mpr short)
  · obtain ⟨j,hj,hc⟩ := cand r hR one large
    exact (least_le_candidate (pool.withAux _) (D.withAux F _) all r hj).trans hc

end Reservations.Purchase.Offer.Diagram
#print axioms Reservations.Purchase.Offer.Diagram.support_splits
