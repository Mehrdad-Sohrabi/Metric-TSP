import Reservations.StopFloor
/-! # Charging only the labels that survive the strict stopping test -/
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

theorem payable_cost (vir : D.Virtual) (lam : D.Nested)
    (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y) (ord : Q.Ordered D)
    (unit : Finset (Cities n) → ℝ) (nn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, A.Payable D l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1)) :
    Q.restoreCost ≤ ∑ U ∈ tails D, unit U * volumeCap x F.root z U := by
  have step : Q.restoreCost ≤
      ∑ t, ∑ U ∈ tails D, if group D U (Q.scan.atom t) then unit U * Q.scan.buy t else 0 := by
    refine sum_le_sum fun t _ => ?_
    obtain ⟨⟨r,b⟩,hy,one,off⟩ := t
    cases b with
    | inr j =>
      simp [Program.scan,group]
    | inl l =>
      let t' : Q.events := ⟨(r,.inl l),hy,one,off⟩
      have nn' := Q.scan.nonneg t'
      have cap : Diagram.costs F c (A.column l) * Q.scan.buy t' ≤
          unit (D.tail l.1) * Q.scan.buy t' := by
        rcases nn'.eq_or_lt with zero|pos
        · rw [← zero,mul_zero,mul_zero]
        exact mul_le_mul_of_nonneg_right (price l (Q.payable D vir lam ok hx hz ord rfl pos)) nn'
      have mem : D.tail l.1 ∈ tails D := mem_image.mpr ⟨l.1,mem_univ _,rfl⟩
      rw [sum_eq_single_of_mem _ mem (fun U _ ne => by
        simp only [Program.scan,group]
        exact ite_eq_right (fun h => ne h.symm))]
      simp only [Program.scan,Sum.isLeft_inl,↓reduceIte,group]
      exact cap
  refine step.trans ?_
  rw [sum_comm]
  refine sum_le_sum fun U hU => ?_
  obtain ⟨d,_,rfl⟩ := mem_image.mp hU
  have vol := Q.restored_volume D vir lam ok hx hz la ord d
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
theorem sweep_payable (vir : D.Virtual) (lam : D.Nested)
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    (v : C → ℝ) (nn : 0 ≤ v) (m : I → ℝ)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, A.Payable D l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1)) :
    let Q := A.choose D ok z y v nn
    letI := Q.order D
    (A.sweep D ok y hx hz v nn).balance m ≤
      (Column.J:ℝ)*A.loss m + (∑ U ∈ Program.tails D, unit U * Program.volumeCap x F.root z U) +
        Q.supplyCost + Diagram.costs F c ⬝ᵥ v := by
  intro Q
  let _ := Q.order D
  rw [sweep_price,residualPrice]
  change (Column.J:ℝ)*A.loss m + (∑ t, Diagram.costs F c (A.label (Q.scan.atom t))*Q.scan.buy t) +
    Diagram.costs F c ⬝ᵥ v ≤ _
  rw [Q.split_cost]
  have h := Q.payable_cost D vir lam ok hx hz la (Q.by_order D) unit unn price
  linarith only [h]

theorem sweep_payable_bound (vir : D.Virtual) (lam : D.Nested)
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    (v : C → ℝ) (nn : 0 ≤ v) (m : I → ℝ)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, A.Payable D l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows S, 0 < y (.inl r) → r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      Diagram.costs F c (A.least D ok r) ≤ wall (r.fst,outer H r \ inner H r)) :
    (A.sweep D ok y hx hz v nn).balance m ≤
      (Column.J:ℝ)*A.loss m + (∑ U ∈ Program.tails D, unit U * Program.volumeCap x F.root z U) +
        (∑ k ∈ wallKeys H S y, wall k * Program.volumeCap x F.root z k.2) +
        Diagram.costs F c ⬝ᵥ v := by
  have h := A.sweep_payable ok vir lam hx hz la v nn m unit unn price
  let Q := A.choose D ok z y v nn
  let _ := Q.order D
  have hs := Q.supply_cost D ok hx hz la (Q.by_order D) wall wnn (by
    intro r hy one large j hj
    rw [mem_singleton.mp hj]
    exact supply r hy one large)
  exact h.trans (by linarith only [hs])

end Reservations.Purchase.Offer.PrimaryFlow

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}

/-- `OnFlows` from the diagram data, the virtual-tree properties, unit prices for
restorations and supplementary columns, and the scalar price inequality. -/
theorem OnFlows.of_payable {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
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
    (price : ∀ l, pool.Payable D l → costs F c (pool.column l) ≤ unit (D.tail l.1))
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
  have h := pool.sweep_payable_bound all vir lam hx hz la 0 le_rfl a.ledger.m unit unn price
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

#print axioms Reservations.Purchase.Offer.Diagram.OnFlows.of_payable
