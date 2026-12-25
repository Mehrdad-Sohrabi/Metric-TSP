import Reservations.SpecialSplit

/-!
# Assembling `OnFlows` with special walls

* `advance_sum`: advance vectors for finitely many walls add up. The sum is
  nonnegative, still covers every row that one of them covered, and costs the
  sum of their costs.
* `least_le_candidate`: the supplementary column chosen at a row costs at most any
  column entering that row, for instance an auxiliary arc between flexible
  directions on the two sides, as rules (i) and (ii) provide.
* `OnFlows.special`: `OnFlows` on a diagram extended by the auxiliary columns of
  a family of special walls. The inputs are the original diagram data, an
  advance vector covering a set `R` of rows, and an entering column of bounded
  cost at every other large deficient row. The remaining inputs are the signed
  input `ProjAt` and the scalar inequality.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type} {H : Cells (Cities n) V}

/-- Advance vectors of several walls add up. -/
theorem advance_sum {ρ κ T : Type} [Fintype κ] (M : ρ → κ → ℝ) (hM : ∀ r j, 0 ≤ M r j)
    (cost : κ → ℝ) (walls : Finset T) (v : T → κ → ℝ) (vnn : ∀ t ∈ walls, 0 ≤ v t)
    (base : ρ → ℝ) (R : T → Set ρ)
    (cover : ∀ t ∈ walls, ∀ r ∈ R t, 1 ≤ base r + ∑ j, M r j * v t j) :
    0 ≤ (fun j => ∑ t ∈ walls, v t j) ∧
      (∀ t ∈ walls, ∀ r ∈ R t, 1 ≤ base r + ∑ j, M r j * ∑ t' ∈ walls, v t' j) ∧
      ∑ j, cost j * (∑ t ∈ walls, v t j) = ∑ t ∈ walls, ∑ j, cost j * v t j := by
  refine ⟨fun j => sum_nonneg fun t ht => vnn t ht j,fun t ht r hr => ?_,?_⟩
  · refine (cover t ht r hr).trans (add_le_add le_rfl (sum_le_sum fun j _ => ?_))
    refine mul_le_mul_of_nonneg_left ?_ (hM r j)
    exact single_le_sum (f := fun t' => v t' j) (fun t' ht' => vnn t' ht' j) ht
  · simp_rw [mul_sum]
    exact sum_comm

variable {F : Offer n I P C} [Fintype C] {x c : Edge n → ℝ} {s : I → ℝ} [Fintype I]
  [DecidableEq I] [Fintype P] [∀ q, DecidableEq (V q)] {S : ∀ q, Finset (Test (V q))}

/-- The chosen supplementary column costs at most any column entering the row. -/
theorem least_le_candidate (A : PrimaryFlow F x c s) (D : Diagram F H)
    (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q)) (r : Rows S) {j : C}
    (hj : incidence S (F.arcs H) F.target (.inl r) j = 1) :
    Diagram.costs F c (A.least D ok r) ≤ Diagram.costs F c j :=
  (A.cheapest D ok r).2 j (mem_filter.mpr ⟨mem_univ _,hj⟩)

end Reservations.Purchase.Offer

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
theorem OnFlows.special {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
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
    (price : ∀ l, 0 < pool.weight l → costs F c (pool.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (cand : ∀ r : Rows S, r ∉ R → r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      ∃ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
          (F.withAux fun a => (sps a).col c).target (.inl r) j = 1 ∧
        costs (F.withAux fun a => (sps a).col c) c j ≤ wall (r.fst,outer H r \ inner H r))
    (final : (Column.J:ℝ)*pool.loss a.ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails D, unit U * PrimaryFlow.Program.volumeCap x F.root z U) +
      (∑ k ∈ allWallKeys H S, wall k * PrimaryFlow.Program.volumeCap x F.root z k.2) +
      costs (F.withAux fun a => (sps a).col c) c ⬝ᵥ v ≤ (Column.J:ℝ)*tab.value z) :
    OnFlows a tab z := by
  refine OnFlows.withAux hz D (fun a => (sps a).col c) noaux (fun a' => ⟨Special.data sps c a'⟩) lam size all
    good (fun a' i b => (sps a').good c i b) off tree pool uniq est vir v vnn unit unn price wall
    wnn ?_ final
  intro r one large short
  by_cases hR : r ∈ R
  · exact absurd (covered r hR) (not_le.mpr short)
  · obtain ⟨j,hj,hc⟩ := cand r hR one large
    exact (least_le_candidate (pool.withAux _) (D.withAux F _) all r hj).trans hc

end Reservations.Purchase.Offer.Diagram
