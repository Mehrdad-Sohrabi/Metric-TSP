import Reservations.CloudRestoreStock
import Reservations.AdvanceSweep
import Reservations.SpecialAssembly

/-! The common-pool sweep with an individually certified volume bound
on each restoration tail. Auxiliary wall purchases remain unchanged. -/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [∀ q, DecidableEq (V q)] [Fintype C]
   {A : PrimaryFlow F x c s} (D : Diagram F H)
   {S : ∀ q, Finset (Test (V q))} {z : ℝ} {y : Rows S ⊕ Dir I → ℝ}

namespace Program
variable (Q : A.Program H S z y) [Fintype P]

variable [LinearOrder Q.events]

theorem limited_cost (vir : D.Virtual) (lam : D.Nested)
    (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y) (ord : Q.Ordered D)
    (unit : Finset (Cities n) → ℝ) (nn : ∀ U, 0 ≤ unit U)
    (allowance : Finset (Cities n) → ℝ) (permitted : ∀ U, Permitted D A z U (allowance U))
    (price : ∀ l, 0 < A.weight l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1)) :
    Q.restoreCost ≤ ∑ U ∈ tails D, unit U * allowance U := by
  have step : Q.restoreCost ≤
      ∑ t, ∑ U ∈ tails D, if group D U (Q.scan.atom t) then unit U * Q.scan.buy t else 0 := by
    refine sum_le_sum fun t _ => ?_
    obtain ⟨⟨r,b⟩,hy,one,off⟩ := t
    cases b with
    | inr j =>
      simp [Program.scan,group]
    | inl l =>
      have pos : 0 < A.weight l := (mem_filter.mp (show l ∈ A.losses H r.snd.val from off)).2.1
      have mem : D.tail l.1 ∈ tails D := mem_image.mpr ⟨l.1,mem_univ _,rfl⟩
      rw [sum_eq_single_of_mem _ mem (fun U _ ne => by
        simp only [Program.scan,group]
        exact ite_eq_right (fun h => ne h.symm))]
      simp only [Program.scan,Sum.isLeft_inl,↓reduceIte,group]
      exact mul_le_mul_of_nonneg_right (price l pos) (Q.scan.nonneg _)
  refine step.trans ?_
  rw [sum_comm]
  refine sum_le_sum fun U hU => ?_
  obtain ⟨d,_,rfl⟩ := mem_image.mp hU
  have vol := Q.limited_volume D vir lam ok hx hz la ord d (permitted _)
  have eq : (∑ t, if group D (D.tail d) (Q.scan.atom t) then unit (D.tail d) * Q.scan.buy t
      else 0) = unit (D.tail d) * Q.scan.total Q.scan.buy (group D (D.tail d)) := by
    unfold Heads.Scan.total
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [eq]
  exact mul_le_mul_of_nonneg_left vol (nn _)

end Program

variable {D}
variable [Fintype P] (A) (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))

/-- The price of the sweep with the restoration part bounded tail cell by tail cell.
What remains are the supplementary purchases and the advance vector. -/
theorem sweep_limited (vir : D.Virtual) (lam : D.Nested)
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    (v : C → ℝ) (nn : 0 ≤ v) (m : I → ℝ)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (allowance : Finset (Cities n) → ℝ) (permitted : ∀ U, Permitted D A z U (allowance U))
    (price : ∀ l, 0 < A.weight l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1)) :
    let Q := A.choose D ok z y v nn
    letI := Q.order D
    (A.sweep D ok y hx hz v nn).balance m ≤
      (Column.J:ℝ)*A.loss m + (∑ U ∈ Program.tails D, unit U * allowance U) +
        Q.supplyCost + Diagram.costs F c ⬝ᵥ v := by
  intro Q
  let _ := Q.order D
  rw [sweep_price,residualPrice]
  change (Column.J:ℝ)*A.loss m + (∑ t, Diagram.costs F c (A.label (Q.scan.atom t))*Q.scan.buy t) +
    Diagram.costs F c ⬝ᵥ v ≤ _
  rw [Q.split_cost]
  have h := Q.limited_cost D vir lam ok hx hz la (Q.by_order D) unit unn allowance permitted price
  linarith only [h]

/-- The price of the corrected sweep with an advance vector `v`: unit prices for the
cheapest supplementary columns are needed only at rows that `v` leaves deficient. -/
theorem sweep_limited_advance (vir : D.Virtual) (lam : D.Nested)
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    (v : C → ℝ) (nn : 0 ≤ v) (m : I → ℝ)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (allowance : Finset (Cities n) → ℝ) (permitted : ∀ U, Permitted D A z U (allowance U))
    (price : ∀ l, 0 < A.weight l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows S, 0 < y (.inl r) → r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      incoming x F.root (factor z) (inner H r) (outer H r) +
        (incidence S (F.arcs H) F.target *ᵥ v) (.inl r) < 1 →
      Diagram.costs F c (A.least D ok r) ≤ wall (r.fst,outer H r \ inner H r)) :
    (A.sweep D ok y hx hz v nn).balance m ≤
      (Column.J:ℝ)*A.loss m + (∑ U ∈ Program.tails D, unit U * allowance U) +
        (∑ k ∈ wallKeys H S y, wall k * Program.volumeCap x F.root z k.2) +
        Diagram.costs F c ⬝ᵥ v := by
  have h := A.sweep_limited ok vir lam hx hz la v nn m unit unn allowance permitted price
  let Q := A.choose D ok z y v nn
  let _ := Q.order D
  have hs := Q.supply_cost_adv D ok hx hz la (Q.by_order D) wall wnn (by
    intro r hy one large short j hj
    rw [mem_singleton.mp hj]
    exact supply r hy one large short)
  exact h.trans (by linarith only [hs])

end Reservations.Purchase.Offer.PrimaryFlow

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}

/-- `OnFlows` from the diagram data, the virtual-tree properties, an advance vector `v`,
unit prices for restorations and for the supplementary columns at the rows that `v`
leaves deficient, and the scalar price inequality including the cost of `v`. -/
theorem OnFlows.of_limited_advance {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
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
    OnFlows a tab z := by
  refine .diagram D ok lam size all good off tree pool ?_ est
  intro _ y _ la
  refine ⟨pool.sweep D all y hx hz v vnn,?_⟩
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
  linarith only [h,mono,final]

end Reservations.Purchase.Offer.Diagram

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}

/-- `OnFlows` on a diagram extended by auxiliary columns: the data of the original diagram,
split data and price bounds for the new columns, an advance vector, supplementary prices at
the rows it leaves deficient, the signed input and the scalar inequality. -/
theorem OnFlows.with_limit_aux {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {P C Aux : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    (aux : Aux → AuxCol n (Fin a.count) P)
    [Fintype C] [Fintype Aux] [Fintype P] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))}
    (noaux : ∀ j A, F.buy j ≠ .auxiliary A)
    (data : ∀ a', Nonempty (SplitData (D.withAux F aux) (.inr a') (aux a').split))
    (lam : D.Nested)
    (size : a.count + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least)
    (agood : ∀ a' i b, c ((aux a').split.label i b) ≤ (aux a').split.upper i)
    (off : ∀ i, ¬(a.least i).IsDiag)
    (tree : Original F.buy a.least Set.univ)
    (pool : PrimaryFlow F x c a.s)
    (uniq : ∀ j j', F.scope j = .extra → F.scope j' = .extra → F.edge j = F.edge j' →
      costs F c j = costs F c j')
    (est : (D.withAux F aux).ProjAt c) (vir : D.Virtual)
    (v : C ⊕ Aux → ℝ) (vnn : 0 ≤ v)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (allowance : Finset (Cities n) → ℝ) (permitted : ∀ U, PrimaryFlow.Permitted D pool z U (allowance U))
    (price : ∀ l, 0 < pool.weight l → costs F c (pool.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows S, r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) +
        (incidence S ((F.withAux aux).arcs H) (F.withAux aux).target *ᵥ v) (.inl r) < 1 →
      costs (F.withAux aux) c ((pool.withAux aux).least (D.withAux F aux) all r) ≤
        wall (r.fst,outer H r \ inner H r))
    (final : (Column.J:ℝ)*pool.loss a.ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails D, unit U * allowance U) +
      (∑ k ∈ allWallKeys H S, wall k * PrimaryFlow.Program.volumeCap x F.root z k.2) +
      costs (F.withAux aux) c ⬝ᵥ v ≤ (Column.J:ℝ)*tab.value z) :
    OnFlows a tab z :=
  OnFlows.of_limited_advance hz (D.withAux F aux) (withAux_admissible D noaux data)
    (withAux_nested D lam) size all (withAux_good F aux good agood) off
    (original_withAux F aux tree) (pool.withAux aux) est (withAux_virtual D vir) v vnn unit unn allowance permitted
    (fun l hl => (PrimaryFlow.withAux_column_cost pool uniq hl).trans_le (price l hl))
    wall wnn supply final

end Reservations.Purchase.Offer.Diagram

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}

/-- `OnFlows` with special walls. The diagram is extended by the auxiliary columns of a family
of special walls. An advance vector `v` covers a set `R` of rows. Every other wall row whose
wall cut exceeds `2 + η`, and which `v` leaves deficient, has an entering column costing at most
the price of its wall. What remains is the signed input and the scalar inequality. -/
theorem OnFlows.special_limited {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {P C Aux : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype C] [Fintype Aux] [Fintype P] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))}
    (sps : Aux → Special D)
    (noaux : ∀ j A, F.buy j ≠ .auxiliary A)
    (lam : D.Nested)
    (size : a.count + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least)
    (off : ∀ i, ¬(a.least i).IsDiag)
    (tree : Original F.buy a.least Set.univ)
    (pool : PrimaryFlow F x c a.s)
    (uniq : ∀ j j', F.scope j = .extra → F.scope j' = .extra → F.edge j = F.edge j' →
      costs F c j = costs F c j')
    (est : (D.withAux F (fun a => (sps a).col c)).ProjAt c) (vir : D.Virtual)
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
    OnFlows a tab z := by
  refine OnFlows.with_limit_aux hz D (fun a => (sps a).col c) noaux (fun a' => ⟨Special.data sps c a'⟩) lam size all
    good (fun a' i b => (sps a').good c i b) off tree pool uniq est vir v vnn unit unn allowance permitted price wall
    wnn ?_ final
  intro r one large short
  by_cases hR : r ∈ R
  · exact absurd (covered r hR) (not_le.mpr short)
  · obtain ⟨j,hj,hc⟩ := cand r hR one large
    exact (least_le_candidate (pool.withAux _) (D.withAux F _) all r hj).trans hc

end Reservations.Purchase.Offer.Diagram

#print axioms Reservations.Purchase.Offer.Diagram.OnFlows.special_limited
