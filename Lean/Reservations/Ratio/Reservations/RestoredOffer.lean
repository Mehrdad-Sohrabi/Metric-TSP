import Reservations.WallRestoration

/-! # From tested corrections to the price of a fractional offer -/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1700000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
  {F : Offer n I P C} {H : Cells (Cities n) V}
  (D : Diagram F H) {x c : Edge n → ℝ} {s : I → ℝ} {z : ℝ}
  [Fintype P] [Fintype I] [DecidableEq I] [Fintype C] {A : PrimaryFlow F x c s}
  [∀ q, DecidableEq (V q)] {S : ∀ q, Finset (Test (V q))}
  {least : I → Edge n} {B : ℝ} {y : Rows S ⊕ Dir I → ℝ}

def Restore.price (R : A.Restore H S z y) :=
  (Column.J:ℝ)*A.deficit + Diagram.costs F c ⬝ᵥ R.restore + Diagram.costs F c ⬝ᵥ R.special

theorem Restore.quote (R : A.Restore H S z y)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (good : ∀ j, (F.buy j).Good c least) :
    Diagram.costs F c ⬝ᵥ R.vector ≤ 2*(Column.p:ℝ)*factor z + R.price := by
  have h := A.total hc hx unit hz good
  rw [vector,dotProduct_add,dotProduct_add,price]
  linarith only [h]

theorem offer (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (good : ∀ j, (F.buy j).Good c least)
    (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (pay : ∀ y ∈ TDI.packing (incidence S (F.arcs H) F.target) (Diagram.costs F c),
      Laminar y → ∃ R : A.Restore H S z y, R.price ≤ (Column.J:ℝ)*B) :
    let M := incidence S (F.arcs H) F.target
    ∀ y ∈ TDI.packing M (Diagram.costs F c), Laminar y → ∃ v : C → ℝ, 0 ≤ v ∧
      (∀ i, 0 < y i → demand S i ≤ (M *ᵥ v) i) ∧
      Diagram.costs F c ⬝ᵥ v ≤ 2*(Column.p:ℝ)*factor z + (Column.J:ℝ)*B := by
  intro M y hy lam
  obtain ⟨R,h⟩ := pay y hy lam
  exact ⟨R.vector,R.nn_vector hx hz,R.sufficient D hx hz ok,
    (R.quote hc hx unit hz good).trans (add_le_add le_rfl h)⟩

end Reservations.Purchase.Offer.PrimaryFlow
