import Reservations.WallScan
import Reservations.TailCharges

/-! # Bounding actual restoration costs by prices per discarded tail -/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow.Program
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [Fintype C] [∀ q, DecidableEq (V q)]
   {S : ∀ q, Finset (Test (V q))} {A : PrimaryFlow F x c s} {z : ℝ}

variable {G : Type} {y : Rows S ⊕ Dir I → ℝ} (Q : A.Program H S z y) [Fintype P]
   [LinearOrder Q.events] [Fintype G]

theorem quote_bound (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (group : Token n I C → G) (unit cap : G → ℝ) (nn : ∀ g, 0 ≤ unit g)
    (label_bound : ∀ t, 0 < Q.scan.buy t →
      Diagram.costs F c (A.label (Q.scan.atom t)) ≤ unit (group (Q.scan.atom t)))
    (volume_bound : ∀ g, Q.scan.total Q.scan.buy (fun b => group b = g) ≤ cap g)
    (m : I → ℝ) :
    (Q.corrected hx hz).balance m ≤
      (Column.J:ℝ)*A.loss m + (∑ g, unit g*cap g) + Diagram.costs F c ⬝ᵥ Q.initial := by
  have h := Q.scan.through_price A.label (Diagram.costs F c) unit group label_bound
  exact add_le_add (add_le_add le_rfl (h.trans (sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (volume_bound g) (nn g)))) le_rfl

end Reservations.Purchase.Offer.PrimaryFlow.Program
