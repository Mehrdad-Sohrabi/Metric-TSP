import Reservations.WallOrder

/-!
# The actual residual price after an ordered wall sweep

A nonnegative set of purchases can be made in advance. The unused part
of every wall test is then filled using the primary portions and the
cheapest available column at that test. Only the resulting price has
to be bounded.
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [Fintype C] [∀ q, DecidableEq (V q)]
   {S : ∀ q, Finset (Test (V q))} (A : PrimaryFlow F x c s) {z : ℝ}
   [Fintype P] (D : Diagram F H) (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
   (y : Rows S ⊕ Dir I → ℝ)

def sweep (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (v : C → ℝ) (nn : 0 ≤ v) : A.Restore H S z y :=
  let Q := A.choose D ok z y v nn
  letI := Q.order D
  Q.corrected hx hz

def residualPrice (z : ℝ) (v : C → ℝ) (nn : 0 ≤ v) (m : I → ℝ) :=
  let Q := A.choose D ok z y v nn
  letI := Q.order D
  (Column.J:ℝ)*A.loss m + (∑ t, Diagram.costs F c (A.label (Q.scan.atom t))*Q.scan.buy t) +
    Diagram.costs F c ⬝ᵥ v

theorem sweep_price (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (v : C → ℝ) (nn : 0 ≤ v) (m : I → ℝ) :
    (A.sweep D ok y hx hz v nn).balance m = A.residualPrice D ok y z v nn m := by
  let Q := A.choose D ok z y v nn
  letI := Q.order D
  exact congrArg (fun t : ℝ => (Column.J:ℝ)*A.loss m + t + Diagram.costs F c ⬝ᵥ v)
    (Q.scan.amount A.label (Diagram.costs F c))

end Reservations.Purchase.Offer.PrimaryFlow
